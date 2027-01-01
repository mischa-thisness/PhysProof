import PhysProof.Foundations.Pregeometry.ConformalCausalAndSprinklingFaithfulness

/-! Single-Set Interval Volume Faithfulness — If Ω > 0 is continuous on ℝ⁴, finite pairs in a 4D Ω·η diamond have positive strict Alexandrov volume, and ε > 0, Poisson faithfulness prob → 1 as ρ → ∞; all-pairs & general metrics open. -/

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

private theorem volume_event4_singleton (x : Event4) :
    (volume : Measure Event4) {x} = 0 := by
  have hsub : ({x} : Set Event4) ⊆ nullCone4 x := by
    intro z hz
    simp only [mem_singleton_iff] at hz
    subst hz
    simp [nullCone4]
  exact measure_mono_null hsub (volume_nullCone4 x)

private theorem volume_strictAlexandrovInterval_eq_alexandrovInterval
    (Ω : Coordinates → ℝ) (p q : Event4) :
    (metricFieldSpacetime Ω).volume
        (strictAlexandrovInterval (metricFieldSpacetime Ω) p q) =
      (metricFieldSpacetime Ω).volume
        (alexandrovInterval (metricFieldSpacetime Ω) p q) := by
  set e := PhysProof.SpacetimePointDictionary.event4ToCoordinates
  set A : Set Coordinates := e '' strictAlexandrovInterval (metricFieldSpacetime Ω) p q
  set B : Set Coordinates := e '' alexandrovInterval (metricFieldSpacetime Ω) p q
  have hAB : A ⊆ B :=
    Set.image_mono fun z hz => ⟨hz.1, hz.2.1⟩
  have hdiff : B \ A ⊆ ({e p} : Set Coordinates) ∪ {e q} := by
    rintro y ⟨⟨z, hz, rfl⟩, hnotA⟩
    by_cases hzp : z = p
    · exact Or.inl (by simp [hzp])
    · by_cases hzq : z = q
      · exact Or.inr (by simp [hzq])
      · exact (hnotA ⟨z, ⟨hz.1, hz.2, hzp, hzq⟩, rfl⟩).elim
  have hAE : A =ᵐ[(volume : Measure Coordinates)] B := by
    rw [ae_eq_set]
    refine ⟨by rw [Set.sdiff_eq_empty.mpr hAB, measure_empty], ?_⟩
    exact measure_mono_null hdiff
      (measure_union_null (measure_singleton _) (measure_singleton _))
  change (CurvedVolumeMetricRecovery.lorentzianVolume (conformallyFlatMetric4 Ω) A).toReal =
    (CurvedVolumeMetricRecovery.lorentzianVolume (conformallyFlatMetric4 Ω) B).toReal
  unfold CurvedVolumeMetricRecovery.lorentzianVolume
  rw [setLIntegral_congr hAE]

private theorem volume_empty_metricFieldSpacetime (Ω : Coordinates → ℝ) :
    (metricFieldSpacetime Ω).volume ∅ = 0 := by
  change (CurvedVolumeMetricRecovery.lorentzianVolume (conformallyFlatMetric4 Ω)
    (PhysProof.SpacetimePointDictionary.event4ToCoordinates '' ∅)).toReal = 0
  simp [CurvedVolumeMetricRecovery.lorentzianVolume]

private theorem strictAlexandrovInterval_pos_vol_implies_causalOrder
    {Ω : Coordinates → ℝ} {p q : Event4}
    (hV : 0 < (metricFieldSpacetime Ω).volume
      (strictAlexandrovInterval (metricFieldSpacetime Ω) p q)) :
    (metricFieldSpacetime Ω).causalOrder p q ∧ p ≠ q := by
  have hne_set : (strictAlexandrovInterval (metricFieldSpacetime Ω) p q).Nonempty := by
    rw [← Set.ne_empty_iff_nonempty]
    intro hemp
    rw [hemp, volume_empty_metricFieldSpacetime] at hV
    exact lt_irrefl 0 hV
  obtain ⟨z, hpz, hzq, hzp, _⟩ := hne_set
  refine ⟨(metricFieldSpacetime Ω).causal_trans p z q hpz hzq, fun hpq => ?_⟩
  subst hpq
  exact hzp ((metricFieldSpacetime Ω).causal_antisymm p z hpz hzq).symm

private theorem conformalVolumeMeasure4_singleton (Ω : Coordinates → ℝ) (x : Event4) :
    conformalVolumeMeasure4 Ω {x} = 0 := by
  unfold conformalVolumeMeasure4
  rw [withDensity_apply _ (measurableSet_singleton x)]
  exact setLIntegral_measure_zero _ _ (volume_event4_singleton x)

private theorem normalizedConformal_nullSingleton (Ω : Coordinates → ℝ) (D : Diamond4) :
    NullSingletonClass
      ((((conformalVolumeMeasure4 Ω).restrict D.region) Set.univ)⁻¹ •
        ((conformalVolumeMeasure4 Ω).restrict D.region)) := by
  refine ⟨fun x => ?_⟩
  rw [smul_apply, Measure.restrict_apply (measurableSet_singleton x),
    measure_mono_null inter_subset_left (conformalVolumeMeasure4_singleton Ω x), smul_zero]

private theorem ae_good_sample
    (Ω : Coordinates → ℝ) (D : Diamond4)
    (hfin : IsFiniteMeasure ((conformalVolumeMeasure4 Ω).restrict D.region))
    (hne : NeZero ((conformalVolumeMeasure4 Ω).restrict D.region))
    (P : Finset (Event4 × Event4)) (ρ : ℝ≥0) :
    ∀ᵐ s ∂(@PoissonSpatial.finiteVolumeLaw Event4 _ ρ
      ((conformalVolumeMeasure4 Ω).restrict D.region) hfin hne),
      Function.Injective (samplePrefix4 s.1 s.2) ∧
      ∀ pq ∈ P, ∀ i : Fin s.1, s.2 i ≠ pq.1 ∧ s.2 i ≠ pq.2 := by
  set ν : Measure Event4 := (conformalVolumeMeasure4 Ω).restrict D.region
  set μ : Measure Event4 := (ν Set.univ)⁻¹ • ν
  let : NullSingletonClass μ := normalizedConformal_nullSingleton Ω D
  have hinj : ∀ᵐ s ∂(@PoissonSpatial.finiteVolumeLaw Event4 _ ρ ν hfin hne),
      Function.Injective (samplePrefix4 s.1 s.2) :=
    PoissonSpatial.spatialLaw_ae_noCollisions (ρ * (ν Set.univ).toNNReal) μ
  have havoid_pt : ∀ a : Event4,
      ∀ᵐ s ∂(@PoissonSpatial.finiteVolumeLaw Event4 _ ρ ν hfin hne),
        ∀ i : ℕ, s.2 i ≠ a := by
    intro a
    have h1 : ∀ i : ℕ, ∀ᵐ x ∂PoissonSpatial.placementLaw μ, x i ≠ a := fun i =>
      (measurePreserving_eval_infinitePi (fun _ : ℕ => μ) i).quasiMeasurePreserving.ae
        (μ.ae_ne a)
    have h2 : ∀ᵐ x ∂PoissonSpatial.placementLaw μ, ∀ i : ℕ, x i ≠ a :=
      ae_all_iff.mpr h1
    exact (Measure.quasiMeasurePreserving_snd
      (μ := poissonMeasure (ρ * (ν Set.univ).toNNReal))).ae h2
  have havoid_all : ∀ᵐ s ∂(@PoissonSpatial.finiteVolumeLaw Event4 _ ρ ν hfin hne),
      ∀ pq ∈ (P : Set (Event4 × Event4)),
        (∀ i : ℕ, s.2 i ≠ pq.1) ∧ (∀ i : ℕ, s.2 i ≠ pq.2) :=
    (ae_ball_iff P.countable_toSet).mpr fun pq _ =>
      (havoid_pt pq.1).and (havoid_pt pq.2)
  filter_upwards [hinj, havoid_all] with s hsinj hsavoid
  refine ⟨hsinj, fun pq hpq i => ?_⟩
  have hpair := hsavoid pq hpq
  exact ⟨hpair.1 i.val, hpair.2 i.val⟩

private theorem range_sprinkledFaithfulEmbedding4 (S : Finset Event4) (Ω : Coordinates → ℝ) :
    Set.range (@FaithfulEmbedding.map _ (sprinkledCausalSet4 S) _
      (sprinkledFaithfulEmbedding4 S Ω)) = (S : Set Event4) := by
  ext x
  simp only [Set.mem_range]
  constructor
  · rintro ⟨a, rfl⟩
    exact a.mem
  · intro hx
    exact ⟨⟨x, hx⟩, rfl⟩

private theorem ncard_sprinkledFinset4_inter_strictAlexandrovInterval
    (Ω : Coordinates → ℝ) (s : ℕ × (ℕ → Event4)) (p q : Event4)
    (hinj : Function.Injective (samplePrefix4 s.1 s.2))
    (havoid : ∀ i : Fin s.1, s.2 i ≠ p ∧ s.2 i ≠ q) :
    (((sprinkledFinset4 s : Set Event4) ∩
      strictAlexandrovInterval (metricFieldSpacetime Ω) p q).ncard : ℝ) =
      intervalSprinkledCount (metricFieldSpacetime Ω) p q s := by
  classical
  set M := metricFieldSpacetime Ω
  set A : Set Event4 := alexandrovInterval M p q
  set As : Set Event4 := strictAlexandrovInterval M p q
  have hinter : (sprinkledFinset4 s : Set Event4) ∩ As =
      (((sprinkledFinset4 s).filter (· ∈ A) : Finset Event4) : Set Event4) := by
    ext z
    simp only [Set.mem_inter_iff, Finset.mem_coe, Finset.mem_filter]
    constructor
    · rintro ⟨hzS, hzAs⟩
      exact ⟨hzS, hzAs.1, hzAs.2.1⟩
    · rintro ⟨hzS, hzA⟩
      obtain ⟨idx, -, rfl⟩ := Finset.mem_image.mp hzS
      exact ⟨hzS, hzA.1, hzA.2, (havoid idx).1, (havoid idx).2⟩
  rw [hinter, Set.ncard_coe_finset]
  change (((sprinkledFinset4 s).filter (· ∈ A)).card : ℝ) = PoissonSpatial.countIn A s
  rw [PoissonSpatial.countIn_eq_card]
  congr 1
  refine (Finset.card_bij
    (fun (i : ℕ) (hi : i ∈ (Finset.range s.1).filter (fun i => s.2 i ∈ A)) => s.2 i)
    ?_ ?_ ?_).symm
  · intro i hi
    rcases Finset.mem_filter.mp hi with ⟨hr, hmem⟩
    refine Finset.mem_filter.mpr ⟨?_, hmem⟩
    exact Finset.mem_image.mpr ⟨⟨i, Finset.mem_range.mp hr⟩, Finset.mem_univ _, rfl⟩
  · intro i₁ hi₁ i₂ hi₂ heq
    have hlt₁ : i₁ < s.1 := Finset.mem_range.mp (Finset.mem_filter.mp hi₁).1
    have hlt₂ : i₂ < s.1 := Finset.mem_range.mp (Finset.mem_filter.mp hi₂).1
    exact congrArg Fin.val (hinj (show samplePrefix4 s.1 s.2 ⟨i₁, hlt₁⟩ =
      samplePrefix4 s.1 s.2 ⟨i₂, hlt₂⟩ from heq))
  · intro z hz
    rcases Finset.mem_filter.mp hz with ⟨hzS, hzA⟩
    obtain ⟨idx, -, hidx⟩ := Finset.mem_image.mp hzS
    refine ⟨idx.val, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr idx.isLt, ?_⟩, hidx⟩
    change samplePrefix4 s.1 s.2 idx ∈ A
    rwa [hidx]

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
  refine ⟨fun pq hpq =>
    strictAlexandrovInterval_pos_vol_implies_causalOrder (hVmin.trans_le (hvol pq hpq)), ?_⟩
  obtain ⟨hfin, hne, hF⟩ :=
    metricFieldSpacetime_exists_intervalSprinklingFaithful hΩ_cont hΩ_pos D
  refine ⟨hfin, hne, ?_⟩
  let law : ℝ≥0 → Measure (ℕ × (ℕ → Event4)) := fun ρ =>
    @PoissonSpatial.finiteVolumeLaw Event4 _ ρ
      ((conformalVolumeMeasure4 Ω).restrict D.region) hfin hne
  let Good : ℝ≥0 → Set (ℕ × (ℕ → Event4)) := fun ρ =>
    {s | SingleSetVolumeFaithfulEmbedding
      (sprinkledFaithfulEmbedding4 (sprinkledFinset4 s) Ω) P (ρ : ℝ) ε}
  have hbound : ∀ ρ : ℝ≥0, 0 < ρ →
      1 - (P.card : ℝ) / ((ρ : ℝ) * ε ^ 2 * Vmin) ≤ (law ρ).real (Good ρ) := by
    intro ρ hρ
    let : IsProbabilityMeasure (law ρ) :=
      PoissonSpatial.finiteVolumeLaw_isProbabilityMeasure ρ _
    have hρ_real : (0 : ℝ) < (ρ : ℝ) := by exact_mod_cast hρ
    set M := metricFieldSpacetime Ω
    set V : Event4 × Event4 → ℝ := fun pq => M.volume (alexandrovInterval M pq.1 pq.2)
    set Egood : Set (ℕ × (ℕ → Event4)) :=
      {s | Function.Injective (samplePrefix4 s.1 s.2) ∧
        ∀ pq ∈ P, ∀ i : Fin s.1, s.2 i ≠ pq.1 ∧ s.2 i ≠ pq.2}
    set Bad : Event4 × Event4 → Set (ℕ × (ℕ → Event4)) := fun pq =>
      {s | ε * V pq ≤ |intervalVolumeEstimator M ρ pq.1 pq.2 s - V pq|}
    have hEgood_null : law ρ Egoodᶜ = 0 :=
      ae_iff.mp (ae_good_sample Ω D hfin hne P ρ)
    have hsub : (Good ρ)ᶜ ⊆ Egoodᶜ ∪ ⋃ pq ∈ P, Bad pq := by
      intro s hs
      by_cases hsg : s ∈ Egood
      · right
        have hnot : ¬ SingleSetIntervalVolumeFaithful M
            (sprinkledFinset4 s : Set Event4) P (ρ : ℝ) ε := by
          intro hgood
          apply hs
          change SingleSetIntervalVolumeFaithful M
            (Set.range (@FaithfulEmbedding.map _ (sprinkledCausalSet4 (sprinkledFinset4 s)) _
              (sprinkledFaithfulEmbedding4 (sprinkledFinset4 s) Ω))) P (ρ : ℝ) ε
          rwa [range_sprinkledFaithfulEmbedding4]
        have hex : ∃ pq ∈ P,
            ¬ |(((sprinkledFinset4 s : Set Event4) ∩
                strictAlexandrovInterval M pq.1 pq.2).ncard : ℝ) -
                (ρ : ℝ) * M.volume (strictAlexandrovInterval M pq.1 pq.2)| ≤
              ε * (ρ : ℝ) * M.volume (strictAlexandrovInterval M pq.1 pq.2) := by
          by_contra hall
          push Not at hall
          exact hnot ⟨hρ_real, hε, fun pq hpq =>
            ⟨(sprinkledFinset4 s).finite_toSet.inter_of_left _, hall pq hpq⟩⟩
        obtain ⟨pq, hpq, hfail⟩ := hex
        rw [not_le, ncard_sprinkledFinset4_inter_strictAlexandrovInterval Ω s pq.1 pq.2
            hsg.1 (hsg.2 pq hpq),
          volume_strictAlexandrovInterval_eq_alexandrovInterval Ω pq.1 pq.2] at hfail
        refine Set.mem_biUnion hpq ?_
        change ε * V pq ≤ |intervalVolumeEstimator M ρ pq.1 pq.2 s - V pq|
        have hest : intervalVolumeEstimator M ρ pq.1 pq.2 s =
            intervalSprinkledCount M pq.1 pq.2 s / (ρ : ℝ) := by
          unfold intervalVolumeEstimator
          rw [ite_eq_right hρ_real.ne']
        have hdiff : |intervalSprinkledCount M pq.1 pq.2 s / (ρ : ℝ) - V pq| =
            |intervalSprinkledCount M pq.1 pq.2 s - (ρ : ℝ) * V pq| / (ρ : ℝ) := by
          rw [show intervalSprinkledCount M pq.1 pq.2 s / (ρ : ℝ) - V pq =
              (intervalSprinkledCount M pq.1 pq.2 s - (ρ : ℝ) * V pq) / (ρ : ℝ) by
              field_simp [hρ_real.ne'],
            abs_div, abs_of_pos hρ_real]
        rw [hest, hdiff, le_div_iff₀ hρ_real]
        have hmul : ε * V pq * (ρ : ℝ) = ε * (ρ : ℝ) * V pq := by ring
        rw [hmul]
        exact hfail.le
      · exact Or.inl hsg
    have hbad_pq : ∀ pq ∈ P, (law ρ).real (Bad pq) ≤ 1 / ((ρ : ℝ) * ε ^ 2 * Vmin) := by
      intro pq hpq
      have hV_ge : Vmin ≤ V pq := by
        have h := hvol pq hpq
        rwa [volume_strictAlexandrovInterval_eq_alexandrovInterval Ω pq.1 pq.2] at h
      have hV_pos : 0 < V pq := hVmin.trans_le hV_ge
      have hcheb := (@intervalVolumeEstimator_chebyshev_and_tendsto
        (metricFieldSpacetime Ω) (inferInstanceAs (MeasurableSpace Event4))
        D.region law hF pq.1 pq.2 (hmem pq hpq).1 (hmem pq hpq).2
        (ε * V pq) (mul_pos hε hV_pos)).1 ρ hρ
      have hsimp : V pq / ((ρ : ℝ) * (ε * V pq) ^ 2) = 1 / ((ρ : ℝ) * ε ^ 2 * V pq) := by
        field_simp [hV_pos.ne', hρ_real.ne', hε.ne']
      have hmono : 1 / ((ρ : ℝ) * ε ^ 2 * V pq) ≤ 1 / ((ρ : ℝ) * ε ^ 2 * Vmin) :=
        one_div_le_one_div_of_le (by positivity)
          (mul_le_mul_of_nonneg_left hV_ge (by positivity))
      exact hcheb.trans (hsimp.le.trans hmono)
    have hbad_le : (law ρ).real (Good ρ)ᶜ ≤ ∑ pq ∈ P, (law ρ).real (Bad pq) := by
      have h1 : law ρ (Good ρ)ᶜ ≤ law ρ Egoodᶜ + ∑ pq ∈ P, law ρ (Bad pq) :=
        (measure_mono hsub).trans ((measure_union_le _ _).trans
          (add_le_add le_rfl (measure_biUnion_finset_le P Bad)))
      rw [hEgood_null, zero_add] at h1
      have hfin_sum : ∑ pq ∈ P, law ρ (Bad pq) ≠ ⊤ :=
        ENNReal.sum_ne_top.mpr fun pq _ => measure_ne_top _ _
      calc (law ρ).real (Good ρ)ᶜ
          = (law ρ (Good ρ)ᶜ).toReal := rfl
        _ ≤ (∑ pq ∈ P, law ρ (Bad pq)).toReal := ENNReal.toReal_mono hfin_sum h1
        _ = ∑ pq ∈ P, (law ρ).real (Bad pq) :=
            ENNReal.toReal_sum fun pq _ => measure_ne_top _ _
    have hsum_le : ∑ pq ∈ P, (law ρ).real (Bad pq) ≤
        (P.card : ℝ) / ((ρ : ℝ) * ε ^ 2 * Vmin) := by
      calc ∑ pq ∈ P, (law ρ).real (Bad pq)
          ≤ ∑ _pq ∈ P, (1 : ℝ) / ((ρ : ℝ) * ε ^ 2 * Vmin) :=
            Finset.sum_le_sum fun pq hpq => hbad_pq pq hpq
        _ = (P.card : ℝ) / ((ρ : ℝ) * ε ^ 2 * Vmin) := by
            rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]
    have hcov : (1 : ℝ) ≤ (law ρ).real (Good ρ) + (law ρ).real (Good ρ)ᶜ := by
      have h1 : law ρ Set.univ ≤ law ρ (Good ρ) + law ρ (Good ρ)ᶜ := by
        simpa only [union_compl_self] using
          measure_union_le (μ := law ρ) (Good ρ) (Good ρ)ᶜ
      have h2 : (1 : ℝ≥0∞) ≤ law ρ (Good ρ) + law ρ (Good ρ)ᶜ := by
        rwa [measure_univ] at h1
      have h3 := ENNReal.toReal_mono
        (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, measure_ne_top _ _⟩) h2
      rwa [ENNReal.toReal_one,
        ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)] at h3
    linarith
  refine ⟨hbound, ?_⟩
  have hcoe : Tendsto (fun ρ : ℝ≥0 => (ρ : ℝ)) atTop atTop :=
    NNReal.tendsto_coe_atTop.mpr tendsto_id
  have hden : Tendsto (fun ρ : ℝ≥0 => (ρ : ℝ) * (ε ^ 2 * Vmin)) atTop atTop :=
    hcoe.atTop_mul_const (mul_pos (sq_pos_of_pos hε) hVmin)
  have hfrac : Tendsto (fun ρ : ℝ≥0 => (P.card : ℝ) / ((ρ : ℝ) * ε ^ 2 * Vmin)) atTop (𝓝 0) := by
    simpa only [mul_assoc] using (tendsto_const_nhds (x := (P.card : ℝ))).div_atTop hden
  have hlow : Tendsto (fun ρ : ℝ≥0 => 1 - (P.card : ℝ) / ((ρ : ℝ) * ε ^ 2 * Vmin))
      atTop (𝓝 1) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub hfrac
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ≥0)] with ρ hρ
    exact hbound ρ hρ
  · exact Eventually.of_forall fun _ => measureReal_le_one

private theorem conformalVolumeMeasure4_one_eq_volume :
    conformalVolumeMeasure4 (fun _ => 1) = (volume : Measure Event4) := by
  have hvol1 : ∀ x : Coordinates,
      CurvedVolumeMetricRecovery.volDensity (conformallyFlatMetric4 (fun _ => 1)) x = 1 := by
    intro x
    have h := (conformallyFlatMetric4_isMetricOn contDiff_const (fun _ => one_pos)).2 x
    simpa using h
  refine Measure.ext fun s hs => ?_
  unfold conformalVolumeMeasure4
  rw [withDensity_apply _ hs]
  simp_rw [hvol1, ENNReal.ofReal_one]
  exact setLIntegral_one s

private theorem finiteVolumeLaw_congr_measure {X : Type*} [MeasurableSpace X]
    (ρ : ℝ≥0) {ν₁ ν₂ : Measure X}
    (hfin₁ : IsFiniteMeasure ν₁) (hne₁ : NeZero ν₁)
    (hfin₂ : IsFiniteMeasure ν₂) (hne₂ : NeZero ν₂)
    (h : ν₁ = ν₂) :
    @PoissonSpatial.finiteVolumeLaw X _ ρ ν₁ hfin₁ hne₁ =
      @PoissonSpatial.finiteVolumeLaw X _ ρ ν₂ hfin₂ hne₂ := by
  subst h
  rfl

private theorem minkowski_strict_volumes_witness :
    minkowskiMetricSpacetime.volume
        (strictAlexandrovInterval minkowskiMetricSpacetime
          unitDiamond4.past unitDiamond4.future) = Real.pi / 24 ∧
    minkowskiMetricSpacetime.volume
        (strictAlexandrovInterval minkowskiMetricSpacetime
          unitDiamond4.past witnessMidpoint4) = Real.pi / 384 ∧
    minkowskiMetricSpacetime.volume
        (strictAlexandrovInterval minkowskiMetricSpacetime
          witnessMidpoint4 unitDiamond4.future) = Real.pi / 384 := by
  have hfull : minkowskiMetricSpacetime.volume
      (strictAlexandrovInterval minkowskiMetricSpacetime
        unitDiamond4.past unitDiamond4.future) = Real.pi / 24 := by
    change (metricFieldSpacetime (fun _ => 1)).volume
        (strictAlexandrovInterval (metricFieldSpacetime (fun _ => 1))
          unitDiamond4.past unitDiamond4.future) = Real.pi / 24
    rw [volume_strictAlexandrovInterval_eq_alexandrovInterval (fun _ => 1)]
    change minkowskiMetricSpacetime.volume unitDiamond4.region = Real.pi / 24
    rw [(minkowskiMetricSpacetime_volume_diamond unitDiamond4).1, unitDiamond4_properTime]
    ring
  have hlow : minkowskiMetricSpacetime.volume
      (strictAlexandrovInterval minkowskiMetricSpacetime
        unitDiamond4.past witnessMidpoint4) = Real.pi / 384 := by
    let D : Diamond4 := ⟨unitDiamond4.past, witnessMidpoint4, by
      simp [unitDiamond4, witnessMidpoint4, Chronological4]⟩
    have hτ : D.properTime = 1 / 2 := by
      unfold Diamond4.properTime Diamond4.deltaT Diamond4.deltaX
      simp only [D, unitDiamond4, witnessMidpoint4, sub_zero, norm_zero, sq, mul_zero]
      rw [show (1 / 2 : ℝ) * (1 / 2) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    change (metricFieldSpacetime (fun _ => 1)).volume
        (strictAlexandrovInterval (metricFieldSpacetime (fun _ => 1))
          unitDiamond4.past witnessMidpoint4) = Real.pi / 384
    rw [volume_strictAlexandrovInterval_eq_alexandrovInterval (fun _ => 1)]
    change minkowskiMetricSpacetime.volume D.region = Real.pi / 384
    rw [(minkowskiMetricSpacetime_volume_diamond D).1, hτ]
    ring
  have hhigh : minkowskiMetricSpacetime.volume
      (strictAlexandrovInterval minkowskiMetricSpacetime
        witnessMidpoint4 unitDiamond4.future) = Real.pi / 384 := by
    let D : Diamond4 := ⟨witnessMidpoint4, unitDiamond4.future, by
      simp [unitDiamond4, witnessMidpoint4, Chronological4]; norm_num⟩
    have hτ : D.properTime = 1 / 2 := by
      unfold Diamond4.properTime Diamond4.deltaT Diamond4.deltaX
      simp only [D, unitDiamond4, witnessMidpoint4, sub_zero, norm_zero, sq, mul_zero]
      rw [show ((1 : ℝ) - 1 / 2) * (1 - 1 / 2) = (1 / 2) ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
    change (metricFieldSpacetime (fun _ => 1)).volume
        (strictAlexandrovInterval (metricFieldSpacetime (fun _ => 1))
          witnessMidpoint4 unitDiamond4.future) = Real.pi / 384
    rw [volume_strictAlexandrovInterval_eq_alexandrovInterval (fun _ => 1)]
    change minkowskiMetricSpacetime.volume D.region = Real.pi / 384
    rw [(minkowskiMetricSpacetime_volume_diamond D).1, hτ]
    ring
  exact ⟨hfull, hlow, hhigh⟩

private theorem mem_witnessProbePairs4_iff (pq : Event4 × Event4) :
    pq ∈ witnessProbePairs4 ↔
      pq = (unitDiamond4.past, unitDiamond4.future) ∨
      pq = (unitDiamond4.past, witnessMidpoint4) ∨
      pq = (witnessMidpoint4, unitDiamond4.future) := by
  classical
  simp only [witnessProbePairs4, Finset.mem_insert, Finset.mem_singleton]

private theorem witnessProbePairs4_card_and_mem :
    witnessProbePairs4.card = 3 ∧
    (∀ pq ∈ witnessProbePairs4, pq.1 ∈ unitDiamond4.region ∧ pq.2 ∈ unitDiamond4.region) := by
  have hp : unitDiamond4.past ∈ unitDiamond4.region :=
    ⟨precedes4_refl _, unitDiamond4.timelike.le⟩
  have hq : unitDiamond4.future ∈ unitDiamond4.region :=
    ⟨unitDiamond4.timelike.le, precedes4_refl _⟩
  have hm : witnessMidpoint4 ∈ unitDiamond4.region := by
    change Precedes4 ((0 : ℝ), (0 : Space3)) ((1 / 2 : ℝ), (0 : Space3)) ∧
      Precedes4 ((1 / 2 : ℝ), (0 : Space3)) ((1 : ℝ), (0 : Space3))
    unfold Precedes4
    norm_num
  have hcard : witnessProbePairs4.card = 3 := by
    classical
    unfold witnessProbePairs4
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp only [Finset.mem_singleton, Prod.mk.injEq]
      rintro ⟨h1, -⟩
      have h0 : (0 : ℝ) = 1 / 2 := congrArg Prod.fst h1
      norm_num at h0
    · simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
      rintro (⟨-, h2⟩ | ⟨h1, -⟩)
      · have h0 : (1 : ℝ) = 1 / 2 := congrArg Prod.fst h2
        norm_num at h0
      · have h0 : (0 : ℝ) = 1 / 2 := congrArg Prod.fst h1
        norm_num at h0
  refine ⟨hcard, ?_⟩
  intro pq hpq
  classical
  simp only [witnessProbePairs4, Finset.mem_insert, Finset.mem_singleton] at hpq
  rcases hpq with rfl | rfl | rfl
  · exact ⟨hp, hq⟩
  · exact ⟨hp, hm⟩
  · exact ⟨hm, hq⟩

private theorem wellSpreadWitnessSet4_counts :
    wellSpreadWitnessSet4.card = 16 ∧
    ((wellSpreadWitnessSet4 : Set Event4) ∩
      strictAlexandrovInterval minkowskiMetricSpacetime
        unitDiamond4.past unitDiamond4.future).ncard = 16 ∧
    ((wellSpreadWitnessSet4 : Set Event4) ∩
      strictAlexandrovInterval minkowskiMetricSpacetime
        unitDiamond4.past witnessMidpoint4).ncard = 1 ∧
    ((wellSpreadWitnessSet4 : Set Event4) ∩
      strictAlexandrovInterval minkowskiMetricSpacetime
        witnessMidpoint4 unitDiamond4.future).ncard = 1 := by
  classical
  let f : Fin 14 → Event4 := fun k =>
    ((1 / 2 : ℝ), ((((k.val : ℝ) + 1) / 100) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)))
  have hnorm_f : ∀ k : Fin 14, ‖(f k).2‖ = ((k.val : ℝ) + 1) / 100 := by
    intro k
    dsimp only [f]
    rw [norm_smul, Real.norm_of_nonneg (by positivity), PiLp.norm_single, norm_one, mul_one]
  have hf_inj : Function.Injective f := by
    intro k₁ k₂ h
    have h0 := congrArg (fun z : Event4 => ‖z.2‖) h
    rw [hnorm_f k₁, hnorm_f k₂] at h0
    have hval : (k₁.val : ℝ) = (k₂.val : ℝ) := by linarith
    exact Fin.ext (Nat.cast_injective hval)
  have hcard : wellSpreadWitnessSet4.card = 16 := by
    unfold wellSpreadWitnessSet4
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_fin]
    · simp only [Finset.mem_image, Finset.mem_univ, true_and]
      rintro ⟨k, hk⟩
      have h0 : (1 / 2 : ℝ) = 3 / 4 := congrArg Prod.fst hk
      norm_num at h0
    · simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and]
      rintro (h | ⟨k, hk⟩)
      · have h0 : (1 / 4 : ℝ) = 3 / 4 := congrArg Prod.fst h
        norm_num at h0
      · have h0 : (1 / 2 : ℝ) = 1 / 4 := congrArg Prod.fst hk
        norm_num at h0
  have hfull : (wellSpreadWitnessSet4 : Set Event4) ∩
      strictAlexandrovInterval minkowskiMetricSpacetime
        unitDiamond4.past unitDiamond4.future = (wellSpreadWitnessSet4 : Set Event4) := by
    refine Set.inter_eq_left.mpr fun z hz => ?_
    simp only [wellSpreadWitnessSet4, Finset.mem_coe, Finset.mem_insert,
      Finset.mem_image, Finset.mem_univ, true_and] at hz
    rcases hz with rfl | rfl | ⟨k, rfl⟩
    · refine ⟨?_, ?_, ?_, ?_⟩
      · change Precedes4 ((0 : ℝ), (0 : Space3)) ((1 / 4 : ℝ), (0 : Space3))
        unfold Precedes4; norm_num
      · change Precedes4 ((1 / 4 : ℝ), (0 : Space3)) ((1 : ℝ), (0 : Space3))
        unfold Precedes4; norm_num
      · intro h; have h0 := congrArg Prod.fst h; dsimp [unitDiamond4] at h0; norm_num at h0
      · intro h; have h0 := congrArg Prod.fst h; dsimp [unitDiamond4] at h0; norm_num at h0
    · refine ⟨?_, ?_, ?_, ?_⟩
      · change Precedes4 ((0 : ℝ), (0 : Space3)) ((3 / 4 : ℝ), (0 : Space3))
        unfold Precedes4; norm_num
      · change Precedes4 ((3 / 4 : ℝ), (0 : Space3)) ((1 : ℝ), (0 : Space3))
        unfold Precedes4; norm_num
      · intro h; have h0 := congrArg Prod.fst h; dsimp [unitDiamond4] at h0; norm_num at h0
      · intro h; have h0 := congrArg Prod.fst h; dsimp [unitDiamond4] at h0; norm_num at h0
    · have hk : (k.val : ℝ) ≤ 13 := by exact_mod_cast Nat.le_of_lt_succ k.isLt
      have hnf : ‖(f k).2‖ = ((k.val : ℝ) + 1) / 100 := hnorm_f k
      refine ⟨?_, ?_, ?_, ?_⟩
      · change ‖(f k).2 - 0‖ ≤ (1 / 2 : ℝ) - 0
        rw [sub_zero, sub_zero, hnf]; linarith
      · change ‖0 - (f k).2‖ ≤ (1 : ℝ) - 1 / 2
        rw [zero_sub, norm_neg, hnf]; linarith
      · intro h; have h0 : (1 / 2 : ℝ) = 0 := congrArg Prod.fst h; norm_num at h0
      · intro h; have h0 : (1 / 2 : ℝ) = 1 := congrArg Prod.fst h; norm_num at h0
  have hlow : (wellSpreadWitnessSet4 : Set Event4) ∩
      strictAlexandrovInterval minkowskiMetricSpacetime
        unitDiamond4.past witnessMidpoint4 = {((1 / 4 : ℝ), (0 : Space3))} := by
    ext z
    simp only [Set.mem_singleton_iff]
    constructor
    · rintro ⟨hzS, hzI⟩
      simp only [wellSpreadWitnessSet4, Finset.mem_coe, Finset.mem_insert,
        Finset.mem_image, Finset.mem_univ, true_and] at hzS
      rcases hzS with rfl | rfl | ⟨k, rfl⟩
      · rfl
      · exfalso
        have hle : ‖(0 : Space3) - 0‖ ≤ (1 / 2 : ℝ) - 3 / 4 := hzI.2.1
        norm_num at hle
      · exfalso
        have hle : ‖(0 : Space3) - (f k).2‖ ≤ (1 / 2 : ℝ) - 1 / 2 := hzI.2.1
        rw [zero_sub, norm_neg, hnorm_f k] at hle
        have hpos : (0 : ℝ) < ((k.val : ℝ) + 1) / 100 := by positivity
        linarith
    · rintro rfl
      refine ⟨by simp [wellSpreadWitnessSet4], ?_, ?_, ?_, ?_⟩
      · change Precedes4 ((0 : ℝ), (0 : Space3)) ((1 / 4 : ℝ), (0 : Space3))
        unfold Precedes4; norm_num
      · change Precedes4 ((1 / 4 : ℝ), (0 : Space3)) ((1 / 2 : ℝ), (0 : Space3))
        unfold Precedes4; norm_num
      · intro h; have h0 := congrArg Prod.fst h; dsimp [unitDiamond4] at h0; norm_num at h0
      · intro h; have h0 := congrArg Prod.fst h; dsimp [witnessMidpoint4] at h0; norm_num at h0
  have hhigh : (wellSpreadWitnessSet4 : Set Event4) ∩
      strictAlexandrovInterval minkowskiMetricSpacetime
        witnessMidpoint4 unitDiamond4.future = {((3 / 4 : ℝ), (0 : Space3))} := by
    ext z
    simp only [Set.mem_singleton_iff]
    constructor
    · rintro ⟨hzS, hzI⟩
      simp only [wellSpreadWitnessSet4, Finset.mem_coe, Finset.mem_insert,
        Finset.mem_image, Finset.mem_univ, true_and] at hzS
      rcases hzS with rfl | rfl | ⟨k, rfl⟩
      · exfalso
        have hle : ‖(0 : Space3) - 0‖ ≤ (1 / 4 : ℝ) - 1 / 2 := hzI.1
        norm_num at hle
      · rfl
      · exfalso
        have hle : ‖(f k).2 - 0‖ ≤ (1 / 2 : ℝ) - 1 / 2 := hzI.1
        rw [sub_zero, hnorm_f k] at hle
        have hpos : (0 : ℝ) < ((k.val : ℝ) + 1) / 100 := by positivity
        linarith
    · rintro rfl
      refine ⟨by simp [wellSpreadWitnessSet4], ?_, ?_, ?_, ?_⟩
      · change Precedes4 ((1 / 2 : ℝ), (0 : Space3)) ((3 / 4 : ℝ), (0 : Space3))
        unfold Precedes4; norm_num
      · change Precedes4 ((3 / 4 : ℝ), (0 : Space3)) ((1 : ℝ), (0 : Space3))
        unfold Precedes4; norm_num
      · intro h; have h0 := congrArg Prod.fst h; dsimp [witnessMidpoint4] at h0; norm_num at h0
      · intro h; have h0 := congrArg Prod.fst h; dsimp [unitDiamond4] at h0; norm_num at h0
  refine ⟨hcard, ?_, ?_, ?_⟩
  · rw [hfull, Set.ncard_coe_finset, hcard]
  · rw [hlow, Set.ncard_singleton]
  · rw [hhigh, Set.ncard_singleton]

private theorem clusteredBadWitnessSet4_counts :
    clusteredBadWitnessSet4.card = 16 ∧
    ((clusteredBadWitnessSet4 : Set Event4) ∩
      strictAlexandrovInterval minkowskiMetricSpacetime
        unitDiamond4.past unitDiamond4.future).ncard = 16 ∧
    ((clusteredBadWitnessSet4 : Set Event4) ∩
      strictAlexandrovInterval minkowskiMetricSpacetime
        unitDiamond4.past witnessMidpoint4).ncard = 16 ∧
    ((clusteredBadWitnessSet4 : Set Event4) ∩
      strictAlexandrovInterval minkowskiMetricSpacetime
        witnessMidpoint4 unitDiamond4.future).ncard = 0 := by
  classical
  let g : Fin 16 → Event4 := fun k =>
    (((1 / 4 : ℝ) + (k.val : ℝ) / 1000), (0 : Space3))
  have hg_inj : Function.Injective g := by
    intro k₁ k₂ h
    have h0 := congrArg Prod.fst h
    dsimp only [g] at h0
    have hval : (k₁.val : ℝ) = (k₂.val : ℝ) := by linarith
    exact Fin.ext (Nat.cast_injective hval)
  have hcard : clusteredBadWitnessSet4.card = 16 := by
    unfold clusteredBadWitnessSet4
    rw [Finset.card_image_of_injective _ hg_inj, Finset.card_univ, Fintype.card_fin]
  have hfull : (clusteredBadWitnessSet4 : Set Event4) ∩
      strictAlexandrovInterval minkowskiMetricSpacetime
        unitDiamond4.past unitDiamond4.future = (clusteredBadWitnessSet4 : Set Event4) := by
    refine Set.inter_eq_left.mpr fun z hz => ?_
    simp only [clusteredBadWitnessSet4, Finset.mem_coe, Finset.mem_image,
      Finset.mem_univ, true_and] at hz
    obtain ⟨k, rfl⟩ := hz
    have hk0 : (0 : ℝ) ≤ (k.val : ℝ) := Nat.cast_nonneg _
    have hk15 : (k.val : ℝ) ≤ 15 := by exact_mod_cast Nat.le_of_lt_succ k.isLt
    refine ⟨?_, ?_, ?_, ?_⟩
    · change ‖(0 : Space3) - 0‖ ≤ (1 / 4 : ℝ) + (k.val : ℝ) / 1000 - 0
      rw [sub_self, norm_zero]; linarith
    · change ‖(0 : Space3) - 0‖ ≤ (1 : ℝ) - ((1 / 4 : ℝ) + (k.val : ℝ) / 1000)
      rw [sub_self, norm_zero]; linarith
    · intro h; have h0 := congrArg Prod.fst h; dsimp [unitDiamond4] at h0; linarith
    · intro h; have h0 := congrArg Prod.fst h; dsimp [unitDiamond4] at h0; linarith
  have hlow : (clusteredBadWitnessSet4 : Set Event4) ∩
      strictAlexandrovInterval minkowskiMetricSpacetime
        unitDiamond4.past witnessMidpoint4 = (clusteredBadWitnessSet4 : Set Event4) := by
    refine Set.inter_eq_left.mpr fun z hz => ?_
    simp only [clusteredBadWitnessSet4, Finset.mem_coe, Finset.mem_image,
      Finset.mem_univ, true_and] at hz
    obtain ⟨k, rfl⟩ := hz
    have hk0 : (0 : ℝ) ≤ (k.val : ℝ) := Nat.cast_nonneg _
    have hk15 : (k.val : ℝ) ≤ 15 := by exact_mod_cast Nat.le_of_lt_succ k.isLt
    refine ⟨?_, ?_, ?_, ?_⟩
    · change ‖(0 : Space3) - 0‖ ≤ (1 / 4 : ℝ) + (k.val : ℝ) / 1000 - 0
      rw [sub_self, norm_zero]; linarith
    · change ‖(0 : Space3) - 0‖ ≤ (1 / 2 : ℝ) - ((1 / 4 : ℝ) + (k.val : ℝ) / 1000)
      rw [sub_self, norm_zero]; linarith
    · intro h; have h0 := congrArg Prod.fst h; dsimp [unitDiamond4] at h0; linarith
    · intro h; have h0 := congrArg Prod.fst h; dsimp [witnessMidpoint4] at h0; linarith
  have hhigh : (clusteredBadWitnessSet4 : Set Event4) ∩
      strictAlexandrovInterval minkowskiMetricSpacetime
        witnessMidpoint4 unitDiamond4.future = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    rintro z ⟨hzS, hzI⟩
    simp only [clusteredBadWitnessSet4, Finset.mem_coe, Finset.mem_image,
      Finset.mem_univ, true_and] at hzS
    obtain ⟨k, rfl⟩ := hzS
    have hk15 : (k.val : ℝ) ≤ 15 := by exact_mod_cast Nat.le_of_lt_succ k.isLt
    have hle : ‖(0 : Space3) - 0‖ ≤ ((1 / 4 : ℝ) + (k.val : ℝ) / 1000) - 1 / 2 := hzI.1
    rw [sub_self, norm_zero] at hle
    linarith
  refine ⟨hcard, ?_, ?_, ?_⟩
  · rw [hfull, Set.ncard_coe_finset, hcard]
  · rw [hlow, Set.ncard_coe_finset, hcard]
  · rw [hhigh, Set.ncard_empty]

private theorem singleSetIntervalVolumeFaithful_minkowski_iff
    (X : Set Event4) (P : Finset (Event4 × Event4)) (ρ ε : ℝ) :
    SingleSetIntervalVolumeFaithful minkowskiMetricSpacetime X P ρ ε ↔
      0 < ρ ∧ 0 < ε ∧
      ∀ pq ∈ P,
        (X ∩ strictAlexandrovInterval minkowskiMetricSpacetime pq.1 pq.2).Finite ∧
        |((X ∩ strictAlexandrovInterval minkowskiMetricSpacetime pq.1 pq.2).ncard : ℝ) -
            ρ * minkowskiMetricSpacetime.volume
              (strictAlexandrovInterval minkowskiMetricSpacetime pq.1 pq.2)| ≤
          ε * ρ * minkowskiMetricSpacetime.volume
            (strictAlexandrovInterval minkowskiMetricSpacetime pq.1 pq.2) :=
  Iff.rfl

private theorem singleSetIntervalFaithful_negative_controls_helper :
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
        infiniteClusterWitnessSet4 witnessProbePairs4 ρ ε) := by
  obtain ⟨hvol_full, hvol_low, hvol_high⟩ := minkowski_strict_volumes_witness
  obtain ⟨-, -, hcb_low, hcb_high⟩ := clusteredBadWitnessSet4_counts
  have hpi : 0 < Real.pi := Real.pi_pos
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro ρ ε hεlt h
    unfold SingleSetVolumeFaithfulEmbedding at h
    rw [range_sprinkledFaithfulEmbedding4] at h
    change SingleSetIntervalVolumeFaithful minkowskiMetricSpacetime
      (clusteredBadWitnessSet4 : Set Event4) witnessProbePairs4 ρ ε at h
    rw [singleSetIntervalVolumeFaithful_minkowski_iff] at h
    rcases h with ⟨hρpos, -, hall⟩
    have hmem3 : (witnessMidpoint4, unitDiamond4.future) ∈ witnessProbePairs4 :=
      (mem_witnessProbePairs4_iff _).mpr (Or.inr (Or.inr rfl))
    have h3 := (hall _ hmem3).2
    dsimp only at h3
    rw [hcb_high, hvol_high, Nat.cast_zero, zero_sub, abs_neg] at h3
    have hprod : 0 < ρ * (Real.pi / 384) := by positivity
    rw [abs_of_pos hprod] at h3
    nlinarith
  · intro ε hεlt h
    unfold SingleSetVolumeFaithfulEmbedding at h
    rw [range_sprinkledFaithfulEmbedding4] at h
    change SingleSetIntervalVolumeFaithful minkowskiMetricSpacetime
      (clusteredBadWitnessSet4 : Set Event4) witnessProbePairs4 (384 / Real.pi) ε at h
    rw [singleSetIntervalVolumeFaithful_minkowski_iff] at h
    have hmem2 : (unitDiamond4.past, witnessMidpoint4) ∈ witnessProbePairs4 :=
      (mem_witnessProbePairs4_iff _).mpr (Or.inr (Or.inl rfl))
    have h2 := (h.2.2 _ hmem2).2
    dsimp only at h2
    rw [hcb_low, hvol_low] at h2
    have hmul : (384 / Real.pi) * (Real.pi / 384) = 1 := by
      field_simp [Real.pi_ne_zero]
    rw [show ((16 : ℕ) : ℝ) = 16 by norm_num, hmul, mul_assoc, hmul, mul_one] at h2
    rw [show (16 : ℝ) - 1 = 15 by norm_num, abs_of_pos (by norm_num : (0 : ℝ) < 15)] at h2
    linarith
  · intro ρ ε hεlt h
    unfold SingleSetVolumeFaithfulEmbedding at h
    rw [range_sprinkledFaithfulEmbedding4] at h
    have h' := (singleSetIntervalVolumeFaithful_minkowski_iff
      (emptyInteriorWitnessSet4 : Set Event4)
      {(unitDiamond4.past, unitDiamond4.future)} ρ ε).mp h
    rcases h' with ⟨hρpos, -, hall⟩
    have h1 := (hall _ (Finset.mem_singleton_self _)).2
    dsimp only at h1
    have hinter_emp : (emptyInteriorWitnessSet4 : Set Event4) ∩
        strictAlexandrovInterval minkowskiMetricSpacetime
          unitDiamond4.past unitDiamond4.future = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]
      rintro z ⟨hzS, hzI⟩
      classical
      simp only [emptyInteriorWitnessSet4, Finset.mem_coe, Finset.mem_insert,
        Finset.mem_singleton] at hzS
      rcases hzS with rfl | rfl
      · exact hzI.2.2.1 rfl
      · exact hzI.2.2.2 rfl
    rw [hinter_emp, Set.ncard_empty, Nat.cast_zero, zero_sub, abs_neg, hvol_full] at h1
    have hprod : 0 < ρ * (Real.pi / 24) := by positivity
    rw [abs_of_pos hprod] at h1
    nlinarith
  · intro ρ ε h
    rw [singleSetIntervalVolumeFaithful_minkowski_iff] at h
    have hmem1 : (unitDiamond4.past, unitDiamond4.future) ∈ witnessProbePairs4 :=
      (mem_witnessProbePairs4_iff _).mpr (Or.inl rfl)
    have hfin := (h.2.2 _ hmem1).1
    dsimp only at hfin
    have hsub : infiniteClusterWitnessSet4 ⊆
        strictAlexandrovInterval minkowskiMetricSpacetime
          unitDiamond4.past unitDiamond4.future := by
      rintro z ⟨n, rfl⟩
      have hrec_pos : (0 : ℝ) < 1 / ((n : ℝ) + 10) := by positivity
      have hrec_le : 1 / ((n : ℝ) + 10) ≤ 1 / 10 :=
        one_div_le_one_div_of_le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) n])
      refine ⟨?_, ?_, ?_, ?_⟩
      · change ‖(0 : Space3) - 0‖ ≤ (1 / 4 : ℝ) + 1 / ((n : ℝ) + 10) - 0
        rw [sub_self, norm_zero]; linarith
      · change ‖(0 : Space3) - 0‖ ≤ (1 : ℝ) - ((1 / 4 : ℝ) + 1 / ((n : ℝ) + 10))
        rw [sub_self, norm_zero]; linarith
      · intro heq; have h0 := congrArg Prod.fst heq; dsimp [unitDiamond4] at h0; linarith
      · intro heq; have h0 := congrArg Prod.fst heq; dsimp [unitDiamond4] at h0; linarith
    rw [Set.inter_eq_left.mpr hsub] at hfin
    have hinj : Function.Injective
        (fun n : ℕ => (((1 / 4 : ℝ) + 1 / ((n : ℝ) + 10)), (0 : Space3))) := by
      intro m n heq
      have h0 := congrArg Prod.fst heq
      dsimp only at h0
      have h1 : (1 : ℝ) / ((m : ℝ) + 10) = 1 / ((n : ℝ) + 10) := by linarith
      have h2 : (m : ℝ) + 10 = (n : ℝ) + 10 := by
        have := congrArg Inv.inv h1
        simpa [one_div] using this
      exact Nat.cast_injective (by linarith : (m : ℝ) = (n : ℝ))
    exact (Set.infinite_range_of_injective hinj) hfin

private theorem singleSetIntervalFaithful_flat_poisson_helper :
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
  obtain ⟨hcardP, hmemP⟩ := witnessProbePairs4_card_and_mem
  obtain ⟨hvol_full, hvol_low, hvol_high⟩ := minkowski_strict_volumes_witness
  have hpi : 0 < Real.pi := Real.pi_pos
  have hvol_min : ∀ pq ∈ witnessProbePairs4,
      Real.pi / 384 ≤ (metricFieldSpacetime (fun _ => 1)).volume
        (strictAlexandrovInterval (metricFieldSpacetime (fun _ => 1)) pq.1 pq.2) := by
    intro pq hpq
    rcases (mem_witnessProbePairs4_iff pq).mp hpq with rfl | rfl | rfl
    · change Real.pi / 384 ≤ minkowskiMetricSpacetime.volume
        (strictAlexandrovInterval minkowskiMetricSpacetime
          unitDiamond4.past unitDiamond4.future)
      rw [hvol_full]; linarith
    · change Real.pi / 384 ≤ minkowskiMetricSpacetime.volume
        (strictAlexandrovInterval minkowskiMetricSpacetime
          unitDiamond4.past witnessMidpoint4)
      rw [hvol_low]
    · change Real.pi / 384 ≤ minkowskiMetricSpacetime.volume
        (strictAlexandrovInterval minkowskiMetricSpacetime
          witnessMidpoint4 unitDiamond4.future)
      rw [hvol_high]
  obtain ⟨-, hfin, hne, hlaw_bound, hlaw_tendsto⟩ :=
    poissonSprinkling_singleSetIntervalFaithful_tendsto_one
      (Ω := fun _ => 1) continuous_const (fun _ => one_pos)
      unitDiamond4 witnessProbePairs4 hmemP (Vmin := Real.pi / 384) (by positivity)
      hvol_min (ε := 1 / 2) (by norm_num)
  have hlaw_eq : ∀ ρ : ℝ≥0,
      @PoissonSpatial.finiteVolumeLaw Event4 _ ρ
        ((conformalVolumeMeasure4 (fun _ => 1)).restrict unitDiamond4.region) hfin hne =
      poissonLaw4 unitDiamond4 (intensity4 unitDiamond4 ρ) := by
    intro ρ
    rw [poissonLaw4_eq_finiteVolume unitDiamond4 ρ]
    exact finiteVolumeLaw_congr_measure ρ hfin hne
      (regionVolume4_finite unitDiamond4) (regionVolume4_neZero unitDiamond4)
      (by rw [conformalVolumeMeasure4_one_eq_volume])
  refine ⟨?_, ?_⟩
  · dsimp only at hlaw_tendsto
    simpa only [hlaw_eq] using hlaw_tendsto
  · have hb := hlaw_bound 4000 (by norm_num)
    dsimp only at hb
    rw [hlaw_eq 4000, hcardP] at hb
    have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
    have hnum : (1 / 2 : ℝ) <
        1 - ((3 : ℕ) : ℝ) / (((4000 : ℝ≥0) : ℝ) * (1 / 2 : ℝ) ^ 2 * (Real.pi / 384)) := by
      have hden_pos : 0 < ((4000 : ℝ≥0) : ℝ) * (1 / 2 : ℝ) ^ 2 * (Real.pi / 384) := by
        norm_num; positivity
      rw [lt_sub_iff_add_lt]
      have hhalf : (1 / 2 : ℝ) + ((3 : ℕ) : ℝ) /
          (((4000 : ℝ≥0) : ℝ) * (1 / 2 : ℝ) ^ 2 * (Real.pi / 384)) < 1 ↔
          ((3 : ℕ) : ℝ) / (((4000 : ℝ≥0) : ℝ) * (1 / 2 : ℝ) ^ 2 * (Real.pi / 384)) < 1 / 2 := by
        constructor <;> intro h <;> linarith
      rw [hhalf, div_lt_iff₀ hden_pos]
      norm_num
      linarith
    exact hnum.trans_le (by simpa only [NNReal.coe_ofNat] using hb)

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
  obtain ⟨hcardP, hmemP⟩ := witnessProbePairs4_card_and_mem
  obtain ⟨hvol_full, hvol_low, hvol_high⟩ := minkowski_strict_volumes_witness
  obtain ⟨hws_card, hws_full, hws_low, hws_high⟩ := wellSpreadWitnessSet4_counts
  obtain ⟨hcb_card, hcb_full, -, -⟩ := clusteredBadWitnessSet4_counts
  obtain ⟨hcb_neg1, hcb_neg2, hemp_neg, hinf_neg⟩ :=
    singleSetIntervalFaithful_negative_controls_helper
  obtain ⟨htendsto_flat, h4000⟩ := singleSetIntervalFaithful_flat_poisson_helper
  have hpi : 0 < Real.pi := Real.pi_pos
  have hws_faithful : ∀ ε : ℝ, 0 < ε →
      SingleSetVolumeFaithfulEmbedding
        (sprinkledFaithfulEmbedding4 wellSpreadWitnessSet4 (fun _ => 1))
        witnessProbePairs4 (384 / Real.pi) ε := by
    intro ε hε
    unfold SingleSetVolumeFaithfulEmbedding
    rw [range_sprinkledFaithfulEmbedding4]
    change SingleSetIntervalVolumeFaithful minkowskiMetricSpacetime
      (wellSpreadWitnessSet4 : Set Event4) witnessProbePairs4 (384 / Real.pi) ε
    rw [singleSetIntervalVolumeFaithful_minkowski_iff]
    refine ⟨by positivity, hε, fun pq hpq => ?_⟩
    refine ⟨wellSpreadWitnessSet4.finite_toSet.inter_of_left _, ?_⟩
    rcases (mem_witnessProbePairs4_iff pq).mp hpq with rfl | rfl | rfl
    · dsimp only
      rw [hws_full, hvol_full]
      have hmul : (384 / Real.pi) * (Real.pi / 24) = 16 := by
        field_simp [Real.pi_ne_zero]; ring
      rw [show ((16 : ℕ) : ℝ) = 16 by norm_num, hmul, sub_self, abs_zero]
      positivity
    · dsimp only
      rw [hws_low, hvol_low]
      have hmul : (384 / Real.pi) * (Real.pi / 384) = 1 := by
        field_simp [Real.pi_ne_zero]
      rw [Nat.cast_one, hmul, sub_self, abs_zero]
      positivity
    · dsimp only
      rw [hws_high, hvol_high]
      have hmul : (384 / Real.pi) * (Real.pi / 384) = 1 := by
        field_simp [Real.pi_ne_zero]
      rw [Nat.cast_one, hmul, sub_self, abs_zero]
      positivity
  have hws_no_vfe : IsEmpty (@VolumeFaithfulEmbedding (SprinkledEvent4 wellSpreadWitnessSet4)
      (sprinkledCausalSet4 wellSpreadWitnessSet4) minkowskiMetricSpacetime) := by
    let : CausalSet (SprinkledEvent4 wellSpreadWitnessSet4) :=
      sprinkledCausalSet4 wellSpreadWitnessSet4
    exact metricFieldSpacetime_no_volumeFaithfulEmbedding
      (⟨((1 / 4 : ℝ), (0 : Space3)), by simp [wellSpreadWitnessSet4]⟩ :
        SprinkledEvent4 wellSpreadWitnessSet4) (fun _ => 1)
  exact ⟨hcardP, hmemP, hvol_full, hvol_low, hvol_high, hws_card, hws_faithful, hws_no_vfe,
    hcb_card, hcb_full, hcb_neg1, hcb_neg2, hemp_neg, hinf_neg, htendsto_flat, h4000⟩

assert_no_sorry poissonSprinkling_singleSetIntervalFaithful_tendsto_one
assert_no_sorry singleSetIntervalFaithful_controls_and_nonfaithful_witness

assert_pure_kernel strictAlexandrovInterval
assert_pure_kernel SingleSetIntervalVolumeFaithful
assert_pure_kernel SingleSetVolumeFaithfulEmbedding
assert_pure_kernel witnessMidpoint4
assert_pure_kernel witnessProbePairs4
assert_pure_kernel wellSpreadWitnessSet4
assert_pure_kernel clusteredBadWitnessSet4
assert_pure_kernel emptyInteriorWitnessSet4
assert_pure_kernel infiniteClusterWitnessSet4
assert_pure_kernel poissonSprinkling_singleSetIntervalFaithful_tendsto_one
assert_pure_kernel singleSetIntervalFaithful_controls_and_nonfaithful_witness

assert_statement_coupled poissonSprinkling_singleSetIntervalFaithful_tendsto_one
  [conformalVolumeMeasure4, metricFieldSpacetime, strictAlexandrovInterval,
    PoissonSpatial.finiteVolumeLaw, SingleSetVolumeFaithfulEmbedding,
    sprinkledFaithfulEmbedding4, sprinkledFinset4]
assert_statement_coupled singleSetIntervalFaithful_controls_and_nonfaithful_witness
  [witnessProbePairs4, unitDiamond4, minkowskiMetricSpacetime, strictAlexandrovInterval,
    witnessMidpoint4, wellSpreadWitnessSet4, SingleSetVolumeFaithfulEmbedding,
    sprinkledFaithfulEmbedding4, VolumeFaithfulEmbedding, sprinkledCausalSet4,
    clusteredBadWitnessSet4, emptyInteriorWitnessSet4, SingleSetIntervalVolumeFaithful,
    infiniteClusterWitnessSet4, poissonLaw4, intensity4, sprinkledFinset4]

end PhysProof.Pregeometry.SingleSetIntervalVolumeFaithfulness
