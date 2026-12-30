import PhysProof.Linter
import PhysProof.Foundations.Pregeometry.RandomOrderGeometryRecovery
import PhysProof.Foundations.Pregeometry.PoissonSpatial
import PhysProof.Foundations.Metatheory.StatementCoupling
import PhysProof.Util.AssertPureKernel
import Mathlib.Util.AssertNoSorry

/-! Poisson-Sprinkling Geometry Recovery — At a fixed ρ > 0, unlabelled Poisson causal-set laws fix finite-volume 4D Ω·η metrics up to isometry; law-level only, conformally flat ℝ⁴ only, 1+1D affine rigidity fails, Hauptvermutung open. -/

noncomputable section

namespace PhysProof.Pregeometry.PoissonSprinklingGeometryRecovery

open Set Filter Topology MeasureTheory ProbabilityTheory Function
open scoped ContDiff ENNReal NNReal ProbabilityTheory

section Definitions

def poissonWeight (ρ V : ℝ) (k : ℕ) : ℝ :=
  Real.exp (-(ρ * V)) * (ρ * V) ^ k / (Nat.factorial k : ℝ)

def relabelOrderTable {k : ℕ} (σ : Equiv.Perm (Fin k)) (T : Fin k → Fin k → Bool) :
    Fin k → Fin k → Bool :=
  fun i j => T (σ⁻¹ i) (σ⁻¹ j)

def OrderTableIso {k : ℕ} (T₁ T₂ : Fin k → Fin k → Bool) : Prop :=
  ∃ σ : Equiv.Perm (Fin k), relabelOrderTable σ T₁ = T₂

def permSetoid (k : ℕ) : Setoid (Fin k → Fin k → Bool) where
  r := OrderTableIso
  iseqv := ⟨
    fun T => ⟨1, funext fun _ => funext fun _ => rfl⟩,
    fun {T₁ T₂} ⟨σ, h⟩ => ⟨σ⁻¹, by
      funext i j
      rw [← h]
      simp [relabelOrderTable]⟩,
    fun {T₁ T₂ T₃} ⟨σ, h₁⟩ ⟨τ, h₂⟩ => ⟨τ * σ, by
      funext i j
      rw [← h₂, ← h₁]
      simp [relabelOrderTable]⟩⟩

abbrev UnlabelledOrderTable (k : ℕ) : Type :=
  Quotient (permSetoid k)

def forgetLabels (k : ℕ) : (Fin k → Fin k → Bool) → UnlabelledOrderTable k :=
  Quotient.mk (permSetoid k)

def forgetSigmaLabels :
    (Σ k : ℕ, (Fin k → Fin k → Bool)) → (Σ k : ℕ, UnlabelledOrderTable k) :=
  fun p => ⟨p.1, forgetLabels p.1 p.2⟩

open Classical in
def orderTableOrbitCard {k : ℕ} (T : Fin k → Fin k → Bool) : ℕ :=
  (Finset.univ.filter (OrderTableIso T)).card

def normalizeMeasure {α : Type*} [MeasurableSpace α] (μ : Measure α) : Measure α :=
  (μ Set.univ)⁻¹ • μ

def unlabelledOrderTableLaw {k : ℕ} (P : Measure (Fin k → Fin k → Bool)) :
    Measure (UnlabelledOrderTable k) :=
  P.map (forgetLabels k)

def unlabelledCausalOrderTableLaw (μ : Measure MinkowskiSpace) (k : ℕ) :
    Measure (UnlabelledOrderTable k) :=
  unlabelledOrderTableLaw (RandomOrderGeometryRecovery.causalOrderTableLaw μ k)

def unlabelledConformallyFlatOrderTableLaw (Ω : MinkowskiSpace → ℝ) (k : ℕ) :
    Measure (UnlabelledOrderTable k) :=
  unlabelledOrderTableLaw (RandomOrderGeometryRecovery.conformallyFlatOrderTableLaw Ω k)

def unlabelledPlaneOrderTableLaw (μ : Measure (ℝ × ℝ)) (k : ℕ) :
    Measure (UnlabelledOrderTable k) :=
  unlabelledOrderTableLaw (RandomOrderGeometryRecovery.planeOrderTableLaw μ k)

def poissonOrderTableLaw (ρ V : ℝ) (L : (k : ℕ) → Measure (Fin k → Fin k → Bool)) :
    Measure (Σ k : ℕ, (Fin k → Fin k → Bool)) :=
  Measure.sum fun k : ℕ =>
    ENNReal.ofReal (poissonWeight ρ V k) • (L k).map (Sigma.mk k)

def unlabelledPoissonOrderTableLaw (ρ V : ℝ) (L : (k : ℕ) → Measure (Fin k → Fin k → Bool)) :
    Measure (Σ k : ℕ, UnlabelledOrderTable k) :=
  (poissonOrderTableLaw ρ V L).map forgetSigmaLabels

def sampleOrderTable {α : Type*}
    (table : ∀ k : ℕ, (Fin k → α) → (Fin k → Fin k → Bool))
    (w : ℕ × (ℕ → α)) : Σ k : ℕ, (Fin k → Fin k → Bool) :=
  ⟨w.1, table w.1 (fun i : Fin w.1 => w.2 i.val)⟩

def labelledMinkowskiPoissonLaw (ρ : ℝ) (μ : Measure MinkowskiSpace) :
    Measure (Σ k : ℕ, (Fin k → Fin k → Bool)) :=
  poissonOrderTableLaw ρ (μ Set.univ).toReal
    (RandomOrderGeometryRecovery.causalOrderTableLaw (normalizeMeasure μ))

def unlabelledMinkowskiPoissonLaw (ρ : ℝ) (μ : Measure MinkowskiSpace) :
    Measure (Σ k : ℕ, UnlabelledOrderTable k) :=
  unlabelledPoissonOrderTableLaw ρ (μ Set.univ).toReal
    (RandomOrderGeometryRecovery.causalOrderTableLaw (normalizeMeasure μ))

def labelledConformallyFlatPoissonLaw (ρ : ℝ) (Ω : MinkowskiSpace → ℝ) :
    Measure (Σ k : ℕ, (Fin k → Fin k → Bool)) :=
  poissonOrderTableLaw ρ
    (CurvedVolumeMetricRecovery.lorentzianVolume
      (fun x => Ω x • CurvedNullToTensor.minkowskiMat) Set.univ).toReal
    (RandomOrderGeometryRecovery.conformallyFlatOrderTableLaw Ω)

def unlabelledConformallyFlatPoissonLaw (ρ : ℝ) (Ω : MinkowskiSpace → ℝ) :
    Measure (Σ k : ℕ, UnlabelledOrderTable k) :=
  unlabelledPoissonOrderTableLaw ρ
    (CurvedVolumeMetricRecovery.lorentzianVolume
      (fun x => Ω x • CurvedNullToTensor.minkowskiMat) Set.univ).toReal
    (RandomOrderGeometryRecovery.conformallyFlatOrderTableLaw Ω)

def labelledPlanePoissonLaw (ρ : ℝ) (μ : Measure (ℝ × ℝ)) :
    Measure (Σ k : ℕ, (Fin k → Fin k → Bool)) :=
  poissonOrderTableLaw ρ (μ Set.univ).toReal
    (RandomOrderGeometryRecovery.planeOrderTableLaw (normalizeMeasure μ))

def unlabelledPlanePoissonLaw (ρ : ℝ) (μ : Measure (ℝ × ℝ)) :
    Measure (Σ k : ℕ, UnlabelledOrderTable k) :=
  unlabelledPoissonOrderTableLaw ρ (μ Set.univ).toReal
    (RandomOrderGeometryRecovery.planeOrderTableLaw (normalizeMeasure μ))

end Definitions

section PrivateHelpers

private theorem measurableSet_sigma_discrete {β : ℕ → Type*}
    [∀ k, MeasurableSpace (β k)] [∀ k, DiscreteMeasurableSpace (β k)]
    (s : Set (Σ k : ℕ, β k)) : MeasurableSet s :=
  MeasurableSpace.measurableSet_iInf.2 fun k =>
    (show MeasurableSet (Sigma.mk k ⁻¹' s) from MeasurableSet.of_discrete)

private theorem measurable_sigma_mk {β : ℕ → Type*} [∀ k, MeasurableSpace (β k)] (k : ℕ) :
    Measurable (Sigma.mk k : β k → Σ m, β m) :=
  fun _ hs => MeasurableSpace.measurableSet_iInf.1 hs k

private theorem measurable_sigma_fst {β : ℕ → Type*}
    [∀ k, MeasurableSpace (β k)] [∀ k, DiscreteMeasurableSpace (β k)] :
    Measurable (Sigma.fst : (Σ k : ℕ, β k) → ℕ) :=
  fun _ _ => measurableSet_sigma_discrete _

private theorem measurable_forgetLabels (k : ℕ) : Measurable (forgetLabels k) :=
  measurable_quotient_mk''

private theorem measurable_forgetSigmaLabels : Measurable forgetSigmaLabels :=
  fun _ _ => measurableSet_sigma_discrete _

private theorem measurable_relabelOrderTable {k : ℕ} (σ : Equiv.Perm (Fin k)) :
    Measurable (relabelOrderTable σ) :=
  measurable_of_finite _

private theorem measure_ext_of_singleton_discrete {α : Type*} [MeasurableSpace α]
    [Countable α] [DiscreteMeasurableSpace α]
    {P Q : Measure α} (h : ∀ a : α, P {a} = Q {a}) : P = Q := by
  ext s _
  have hs : s = ⋃ a ∈ s, ({a} : Set α) := (Set.biUnion_of_singleton s).symm
  have hdisj : s.PairwiseDisjoint fun a : α => ({a} : Set α) :=
    fun _ _ _ _ hab => Set.disjoint_singleton.2 hab
  rw [hs, measure_biUnion (Set.to_countable s) hdisj (fun _ _ => MeasurableSet.of_discrete),
    measure_biUnion (Set.to_countable s) hdisj (fun _ _ => MeasurableSet.of_discrete)]
  exact tsum_congr fun a => h a.val

private theorem measure_ext_of_singleton_sigma {β : ℕ → Type*}
    [∀ k, MeasurableSpace (β k)] [∀ k, DiscreteMeasurableSpace (β k)] [∀ k, Countable (β k)]
    {P Q : Measure (Σ k : ℕ, β k)} (h : ∀ x : Σ k : ℕ, β k, P {x} = Q {x}) : P = Q := by
  ext s _
  have hs : s = ⋃ x ∈ s, ({x} : Set (Σ k : ℕ, β k)) := (Set.biUnion_of_singleton s).symm
  have hdisj : s.PairwiseDisjoint fun x : Σ k : ℕ, β k => ({x} : Set (Σ k : ℕ, β k)) :=
    fun _ _ _ _ hxy => Set.disjoint_singleton.2 hxy
  rw [hs, measure_biUnion (Set.to_countable s) hdisj (fun _ _ => measurableSet_sigma_discrete _),
    measure_biUnion (Set.to_countable s) hdisj (fun _ _ => measurableSet_sigma_discrete _)]
  exact tsum_congr fun x => h x.val

private theorem measurable_decide_of_measurableSet {α : Type*} [MeasurableSpace α]
    {p : α → Prop} [DecidablePred p] (hp : MeasurableSet {a | p a}) :
    Measurable fun a => decide (p a) := by
  classical
  intro s _
  have hsplit : (fun a => decide (p a)) ⁻¹' s =
      (if true ∈ s then {a | p a} else ∅) ∪ (if false ∈ s then {a | ¬ p a} else ∅) := by
    ext a
    by_cases ha : p a <;> simp [ha]
  rw [hsplit]
  refine MeasurableSet.union ?_ ?_
  · split_ifs
    · exact hp
    · exact MeasurableSet.empty
  · split_ifs
    · exact hp.compl
    · exact MeasurableSet.empty

private theorem measurable_causalOrderTable {k : ℕ} :
    Measurable (RandomOrderGeometryRecovery.causalOrderTable (k := k)) := by
  classical
  refine Measurable.of_eval fun i => Measurable.of_eval fun j => ?_
  refine measurable_decide_of_measurableSet ?_
  have hcont : Continuous fun x : Fin k → MinkowskiSpace => (x i, x j) :=
    (continuous_apply i).prodMk (continuous_apply j)
  exact (LCQFT.isClosed_minkowskiPrecedes.preimage hcont).measurableSet

private theorem measurable_curvedChronologicalOrderTable {Ω : MinkowskiSpace → ℝ}
    (hΩ : ∀ x, 0 < Ω x) {k : ℕ} :
    Measurable (RandomOrderGeometryRecovery.curvedChronologicalOrderTable Ω (k := k)) := by
  classical
  refine Measurable.of_eval fun i => Measurable.of_eval fun j => ?_
  refine measurable_decide_of_measurableSet ?_
  have heq : {x : Fin k → MinkowskiSpace |
      AlexandrovZeeman.CurvedChronological
        (fun z u v => Ω z * AlexandrovZeeman.minkowskiInner u v) (x i) (x j)} =
      {x : Fin k → MinkowskiSpace | AlexandrovZeeman.Chronological (x i) (x j)} := by
    ext x
    exact AlexandrovZeeman.curvedChronological_conformallyFlat_iff hΩ (x i) (x j)
  rw [heq]
  have h1 : IsOpen {x : Fin k → MinkowskiSpace | (x i) 0 < (x j) 0} :=
    isOpen_lt ((continuous_apply 0).comp (continuous_apply i))
      ((continuous_apply 0).comp (continuous_apply j))
  have h2 : IsOpen {x : Fin k → MinkowskiSpace |
      AlexandrovZeeman.minkowskiQuad (x j - x i) < 0} := by
    have hcont : Continuous fun x : Fin k → MinkowskiSpace =>
        AlexandrovZeeman.minkowskiQuad (x j - x i) := by
      unfold AlexandrovZeeman.minkowskiQuad AlexandrovZeeman.minkowskiInner
      fun_prop
    exact isOpen_lt hcont continuous_const
  exact (h1.inter h2).measurableSet

private theorem measurable_planeOrderTable {k : ℕ} :
    Measurable (RandomOrderGeometryRecovery.planeOrderTable (k := k)) := by
  classical
  refine Measurable.of_eval fun i => Measurable.of_eval fun j => ?_
  refine measurable_decide_of_measurableSet ?_
  have hclosed : IsClosed {p : (ℝ × ℝ) × (ℝ × ℝ) | LCQFT.PlanePrecedes p.1 p.2} := by
    have heq : {p : (ℝ × ℝ) × (ℝ × ℝ) | LCQFT.PlanePrecedes p.1 p.2} =
        {p : (ℝ × ℝ) × (ℝ × ℝ) | p.1.1 + p.1.2 ≤ p.2.1 + p.2.2} ∩
        {p : (ℝ × ℝ) × (ℝ × ℝ) | p.1.1 - p.1.2 ≤ p.2.1 - p.2.2} := by
      ext p
      exact LCQFT.planePrecedes_iff p.1 p.2
    rw [heq]
    exact (isClosed_le (by fun_prop) (by fun_prop)).inter (isClosed_le (by fun_prop) (by fun_prop))
  have hcont : Continuous fun x : Fin k → ℝ × ℝ => (x i, x j) :=
    (continuous_apply i).prodMk (continuous_apply j)
  exact (hclosed.preimage hcont).measurableSet

private theorem volDensity_conformal4 {Ω : MinkowskiSpace → ℝ} {x : MinkowskiSpace}
    (hΩ : 0 < Ω x) :
    CurvedVolumeMetricRecovery.volDensity
      (fun z => Ω z • CurvedNullToTensor.minkowskiMat) x = (Ω x) ^ 2 := by
  unfold CurvedVolumeMetricRecovery.volDensity
  rw [Matrix.det_smul, Fintype.card_fin, CurvedVolumeMetricRecovery.minkowskiMat_det,
    mul_neg, mul_one, abs_neg, abs_of_pos (pow_pos hΩ 4)]
  have hpow : (Ω x) ^ 4 = ((Ω x) ^ 2) ^ 2 := by ring
  rw [hpow, Real.sqrt_sq (sq_nonneg _)]

private theorem lorentzianVolumeMeasure_apply {Ω : MinkowskiSpace → ℝ}
    {S : Set MinkowskiSpace} (hS : MeasurableSet S) :
    RandomOrderGeometryRecovery.lorentzianVolumeMeasure Ω S =
      CurvedVolumeMetricRecovery.lorentzianVolume
        (fun z => Ω z • CurvedNullToTensor.minkowskiMat) S :=
  withDensity_apply _ hS

private theorem normalizedLorentzianMeasure_eq_normalize (Ω : MinkowskiSpace → ℝ) :
    RandomOrderGeometryRecovery.normalizedLorentzianMeasure Ω =
      normalizeMeasure (RandomOrderGeometryRecovery.lorentzianVolumeMeasure Ω) := by
  unfold RandomOrderGeometryRecovery.normalizedLorentzianMeasure normalizeMeasure
  rw [lorentzianVolumeMeasure_apply MeasurableSet.univ]

private theorem normalizedLorentzianMeasure_isFiniteMeasure (Ω : MinkowskiSpace → ℝ) :
    IsFiniteMeasure (RandomOrderGeometryRecovery.normalizedLorentzianMeasure Ω) := by
  constructor
  unfold RandomOrderGeometryRecovery.normalizedLorentzianMeasure
  rw [smul_apply, smul_eq_mul, lorentzianVolumeMeasure_apply MeasurableSet.univ]
  exact lt_of_le_of_lt (ENNReal.inv_mul_le_one _) ENNReal.one_lt_top

private theorem lorentzianVolume_univ_pos {Ω : MinkowskiSpace → ℝ}
    (hΩ_cont : Continuous Ω) (hΩ : ∀ x, 0 < Ω x) :
    0 < CurvedVolumeMetricRecovery.lorentzianVolume
      (fun z => Ω z • CurvedNullToTensor.minkowskiMat) Set.univ := by
  have hdens : (fun x => ENNReal.ofReal
      (CurvedVolumeMetricRecovery.volDensity
        (fun z => Ω z • CurvedNullToTensor.minkowskiMat) x)) =
      fun x => ENNReal.ofReal ((Ω x) ^ 2) :=
    funext fun x => by rw [volDensity_conformal4 (hΩ x)]
  have hmeas : Measurable (fun x => ENNReal.ofReal ((Ω x) ^ 2)) :=
    ENNReal.measurable_ofReal.comp (hΩ_cont.pow 2).measurable
  rw [← lorentzianVolumeMeasure_apply MeasurableSet.univ]
  unfold RandomOrderGeometryRecovery.lorentzianVolumeMeasure
  rw [hdens, withDensity_apply _ MeasurableSet.univ, pos_iff_ne_zero]
  intro h0
  rw [lintegral_eq_zero_iff hmeas] at h0
  have hae : ∀ᵐ x ∂(volume.restrict (Set.univ : Set MinkowskiSpace)), False :=
    h0.mono fun x hx => (ENNReal.ofReal_pos.2 (sq_pos_of_pos (hΩ x))).ne' hx
  simp [ae_iff] at hae

private theorem normalizedLorentzianMeasure_isProbability {Ω : MinkowskiSpace → ℝ}
    (hΩ_cont : Continuous Ω) (hΩ : ∀ x, 0 < Ω x)
    (hfin : CurvedVolumeMetricRecovery.lorentzianVolume
      (fun z => Ω z • CurvedNullToTensor.minkowskiMat) Set.univ < ⊤) :
    IsProbabilityMeasure (RandomOrderGeometryRecovery.normalizedLorentzianMeasure Ω) := by
  constructor
  unfold RandomOrderGeometryRecovery.normalizedLorentzianMeasure
  rw [smul_apply, smul_eq_mul, lorentzianVolumeMeasure_apply MeasurableSet.univ]
  exact ENNReal.inv_mul_cancel (lorentzianVolume_univ_pos hΩ_cont hΩ).ne' hfin.ne

private theorem normalizeMeasure_isProbability {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsFiniteMeasure μ] (hpos : 0 < μ Set.univ) :
    IsProbabilityMeasure (normalizeMeasure μ) := by
  constructor
  unfold normalizeMeasure
  rw [smul_apply, smul_eq_mul]
  exact ENNReal.inv_mul_cancel hpos.ne' (measure_ne_top μ Set.univ)

private theorem isProbabilityMeasure_pi_finZero {α : Type*} [MeasurableSpace α]
    (μ : Measure α) :
    IsProbabilityMeasure (Measure.pi fun _ : Fin 0 => μ) := by
  constructor
  have h : (Set.univ : Set (Fin 0 → α)) = Set.univ.pi (fun _ => Set.univ) := by ext; simp
  rw [h, @Measure.pi_pi (Fin 0) (fun _ => α) _ _ (fun _ => μ) (fun i => Fin.elim0 i) _]
  simp

private theorem isProbabilityMeasure_map_finZero {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (f : (Fin 0 → α) → (Fin 0 → Fin 0 → Bool)) :
    IsProbabilityMeasure ((Measure.pi fun _ : Fin 0 => μ).map f) := by
  have : IsProbabilityMeasure (Measure.pi fun _ : Fin 0 => μ) :=
    isProbabilityMeasure_pi_finZero μ
  have hf : Measurable f := by
    intro s _
    by_cases h : f Fin.elim0 ∈ s
    · have : f ⁻¹' s = Set.univ := by
        ext x
        simp [Subsingleton.elim x Fin.elim0, h]
      rw [this]
      exact MeasurableSet.univ
    · have : f ⁻¹' s = ∅ := by
        ext x
        simp [Subsingleton.elim x Fin.elim0, h]
      rw [this]
      exact MeasurableSet.empty
  exact ⟨by rw [Measure.map_apply hf MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩

private theorem measure_eq_of_isProbabilityMeasure_subsingleton {α : Type*} [MeasurableSpace α]
    [Subsingleton α] (a₀ : α) {P Q : Measure α}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] : P = Q := by
  ext s _
  by_cases h : a₀ ∈ s
  · have hs : s = Set.univ := by
      ext x
      simp [Subsingleton.elim x a₀, h]
    rw [hs, measure_univ, measure_univ]
  · have hs : s = ∅ := by
      ext x
      simp [Subsingleton.elim x a₀, h]
    rw [hs, measure_empty, measure_empty]

private theorem prob_map {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} [IsProbabilityMeasure μ] {f : α → β} (hf : Measurable f) :
    IsProbabilityMeasure (μ.map f) :=
  ⟨by rw [Measure.map_apply hf MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩

private theorem orderTableOrbitCard_pos {k : ℕ} (T : Fin k → Fin k → Bool) :
    0 < orderTableOrbitCard T := by
  classical
  unfold orderTableOrbitCard
  exact Finset.card_pos.2 ⟨T, Finset.mem_filter.2 ⟨Finset.mem_univ T, (permSetoid k).iseqv.refl T⟩⟩

private theorem measurable_sampleOrderTable {α : Type*} [MeasurableSpace α]
    (table : ∀ k : ℕ, (Fin k → α) → (Fin k → Fin k → Bool))
    (htable : ∀ k : ℕ, Measurable (table k)) :
    Measurable (sampleOrderTable table) := by
  apply measurable_from_prod_countable_right
  intro k
  let mkK : (Fin k → Fin k → Bool) → (Σ m, (Fin m → Fin m → Bool)) :=
    Sigma.mk (β := fun m => Fin m → Fin m → Bool) k
  change Measurable (mkK ∘ table k ∘ (fun (x : ℕ → α) (i : Fin k) => x i.val))
  exact (measurable_sigma_mk (β := fun m => Fin m → Fin m → Bool) k).comp
    ((htable k).comp (Measurable.of_eval fun i => measurable_pi_apply i.val))

private theorem infinitePi_map_finRestrict {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] (k : ℕ) :
    (Measure.infinitePi fun _ : ℕ => μ).map (fun (x : ℕ → α) (i : Fin k) => x i.val) =
      Measure.pi fun _ : Fin k => μ := by
  have hmeas : Measurable (fun (x : ℕ → α) (i : Fin k) => x i.val) :=
    Measurable.of_eval fun i => measurable_pi_apply i.val
  refine (Measure.pi_eq fun s hs => ?_).symm
  rw [Measure.map_apply hmeas (MeasurableSet.univ_pi hs)]
  have hpre : (fun (x : ℕ → α) (i : Fin k) => x i.val) ⁻¹' Set.univ.pi s =
      Set.pi (Finset.range k : Set ℕ)
        (fun n => if h : n < k then s ⟨n, h⟩ else Set.univ) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies, Finset.mem_coe,
      Finset.mem_range]
    constructor
    · intro hx n hn
      simp only [hn, ↓reduceDIte]
      exact hx ⟨n, hn⟩
    · intro hx i
      have hi := hx i.val i.isLt
      simp only [i.isLt, ↓reduceDIte] at hi
      exact hi
  rw [hpre, Measure.infinitePi_pi]
  · calc
      ∏ n ∈ Finset.range k, μ (if h : n < k then s ⟨n, h⟩ else Set.univ)
          = ∏ n ∈ (Finset.range k).attach,
              μ (if h : n.val < k then s ⟨n.val, h⟩ else Set.univ) :=
            (Finset.prod_attach (Finset.range k) _).symm
      _ = ∏ i : Fin k, μ (s i) := by
            refine Finset.prod_bij
              (fun n _ => ⟨n.val, Finset.mem_range.1 n.property⟩) ?_ ?_ ?_ ?_
            · intro _ _; exact Finset.mem_univ _
            · intro a _ b _ hab
              exact Subtype.ext (congrArg Fin.val hab)
            · intro i _
              exact ⟨⟨i.val, Finset.mem_range.2 i.isLt⟩, Finset.mem_attach _ _, rfl⟩
            · intro n _
              have hn : n.val < k := Finset.mem_range.1 n.property
              simp [hn]
  · intro n hn
    have hlt : n < k := Finset.mem_range.1 hn
    simp only [hlt, ↓reduceDIte]
    exact hs ⟨n, hlt⟩

private theorem unlabelledPoissonOrderTableLaw_slice (ρ V : ℝ)
    (L : (k : ℕ) → Measure (Fin k → Fin k → Bool)) (k : ℕ) :
    unlabelledPoissonOrderTableLaw ρ V L {p : Σ m, UnlabelledOrderTable m | p.1 = k} =
      ENNReal.ofReal (poissonWeight ρ V k) * L k Set.univ := by
  unfold unlabelledPoissonOrderTableLaw poissonOrderTableLaw
  rw [Measure.map_apply measurable_forgetSigmaLabels (measurableSet_sigma_discrete _),
    Measure.sum_apply _ (measurableSet_sigma_discrete _), tsum_eq_single k]
  · rw [smul_apply, smul_eq_mul,
      Measure.map_apply (measurable_sigma_mk k) (measurableSet_sigma_discrete _)]
    have hpre : Sigma.mk k ⁻¹'
        (forgetSigmaLabels ⁻¹' {p : Σ m, UnlabelledOrderTable m | p.1 = k}) = Set.univ := by
      ext T
      simp [forgetSigmaLabels]
    rw [hpre]
  · intro m hm
    rw [smul_apply, smul_eq_mul,
      Measure.map_apply (measurable_sigma_mk m) (measurableSet_sigma_discrete _)]
    have hpre : Sigma.mk m ⁻¹'
        (forgetSigmaLabels ⁻¹' {p : Σ j, UnlabelledOrderTable j | p.1 = k}) = ∅ := by
      ext T
      simp [forgetSigmaLabels, hm]
    rw [hpre, measure_empty, mul_zero]

private theorem isOrthochronousLorentz_inv_az
    {L : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ)}
    (hL : AlexandrovZeeman.IsOrthochronousLorentz L) :
    AlexandrovZeeman.IsOrthochronousLorentz hL.toLinearEquiv.symm.toLinearMap := by
  let e := hL.toLinearEquiv
  refine ⟨fun u v => ?_, ?_⟩
  · have h1 := hL.1 (e.symm u) (e.symm v)
    change AlexandrovZeeman.minkowskiInner (e (e.symm u)) (e (e.symm v)) =
      AlexandrovZeeman.minkowskiInner (e.symm u) (e.symm v) at h1
    rw [e.apply_symm_apply, e.apply_symm_apply] at h1
    exact h1.symm
  · have h1 := hL.1 (e.symm (Pi.single 0 1)) (Pi.single 0 1)
    change AlexandrovZeeman.minkowskiInner (e (e.symm (Pi.single 0 1))) (L (Pi.single 0 1)) =
      AlexandrovZeeman.minkowskiInner (e.symm (Pi.single 0 1)) (Pi.single 0 1) at h1
    rw [e.apply_symm_apply, AlexandrovZeeman.minkowskiInner_single_zero,
      AlexandrovZeeman.minkowskiInner_symm, AlexandrovZeeman.minkowskiInner_single_zero] at h1
    change 0 < e.symm (Pi.single 0 1) 0
    linarith [hL.2]

private theorem isOrthochronousLorentz_time_pos_of_timelike
    {L : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ)}
    (hL : AlexandrovZeeman.IsOrthochronousLorentz L)
    {v : Fin 4 → ℝ} (hv0 : 0 < v 0) (hvq : AlexandrovZeeman.minkowskiInner v v < 0) :
    0 < L v 0 := by
  have hnn : 0 ≤ L v 0 := hL.time_nonneg hv0.le hvq.le
  refine lt_of_le_of_ne hnn fun h0 => ?_
  have hq : AlexandrovZeeman.minkowskiQuad (L v) < 0 := by
    unfold AlexandrovZeeman.minkowskiQuad
    rw [hL.1]
    exact hvq
  rw [AlexandrovZeeman.minkowskiQuad_eq, ← h0] at hq
  have hss := AlexandrovZeeman.spatialSq_nonneg (L v)
  linarith

private theorem chronological_iff_of_conformallyFlat_isometry
    {Ω₁ Ω₂ : MinkowskiSpace → ℝ}
    (hΩ₁ : ∀ x, 0 < Ω₁ x) (hΩ₂ : ∀ y, 0 < Ω₂ y)
    {f : MinkowskiSpace → MinkowskiSpace}
    (hf_smooth : ContDiff ℝ ∞ f) (hf_homeo : IsHomeomorph f)
    (hfut : ∀ x, 0 < fderiv ℝ f x (Pi.single 0 1) 0)
    (hiso : ∀ x u v,
      Ω₂ (f x) * AlexandrovZeeman.minkowskiInner (fderiv ℝ f x u) (fderiv ℝ f x v) =
        Ω₁ x * AlexandrovZeeman.minkowskiInner u v) :
    ∀ x y, AlexandrovZeeman.Chronological x y ↔ AlexandrovZeeman.Chronological (f x) (f y) := by
  have hL_at : ∀ x : MinkowskiSpace,
      let r := Real.sqrt (Ω₂ (f x) / Ω₁ x)
      0 < r ∧ AlexandrovZeeman.IsOrthochronousLorentz (r • (fderiv ℝ f x).toLinearMap) := by
    intro x
    set r := Real.sqrt (Ω₂ (f x) / Ω₁ x) with hr_def
    have hfrac : 0 < Ω₂ (f x) / Ω₁ x := div_pos (hΩ₂ (f x)) (hΩ₁ x)
    have hrpos : 0 < r := Real.sqrt_pos.2 hfrac
    have hrsq : r * r = Ω₂ (f x) / Ω₁ x := Real.mul_self_sqrt hfrac.le
    refine ⟨hrpos, fun u v => ?_, ?_⟩
    · change AlexandrovZeeman.minkowskiInner (r • fderiv ℝ f x u) (r • fderiv ℝ f x v) =
        AlexandrovZeeman.minkowskiInner u v
      rw [AlexandrovZeeman.minkowskiInner_smul_left, AlexandrovZeeman.minkowskiInner_smul_right]
      have h1 := hiso x u v
      have hden : Ω₁ x ≠ 0 := (hΩ₁ x).ne'
      calc
        r * (r * AlexandrovZeeman.minkowskiInner (fderiv ℝ f x u) (fderiv ℝ f x v))
            = (r * r) * AlexandrovZeeman.minkowskiInner (fderiv ℝ f x u) (fderiv ℝ f x v) := by
              ring
        _ = (Ω₂ (f x) / Ω₁ x) *
              AlexandrovZeeman.minkowskiInner (fderiv ℝ f x u) (fderiv ℝ f x v) := by
              rw [hrsq]
        _ = (Ω₂ (f x) * AlexandrovZeeman.minkowskiInner (fderiv ℝ f x u) (fderiv ℝ f x v)) /
              Ω₁ x := by
              ring
        _ = (Ω₁ x * AlexandrovZeeman.minkowskiInner u v) / Ω₁ x := by rw [h1]
        _ = AlexandrovZeeman.minkowskiInner u v := mul_div_cancel_left₀ _ hden
    · simp only [LinearMap.smul_apply, ContinuousLinearMap.coe_coe, Pi.smul_apply, smul_eq_mul]
      exact mul_pos hrpos (hfut x)
  let hhomeo := hf_homeo.homeomorph
  have hsymm_eq : ∀ x, hhomeo.symm (f x) = x := fun x => hhomeo.symm_apply_apply x
  have hfsymm_eq : ∀ y, f (hhomeo.symm y) = y := fun y => hhomeo.apply_symm_apply y
  have hinv_fderiv : ∀ y : MinkowskiSpace,
      ∃ Ainv : MinkowskiSpace →L[ℝ] MinkowskiSpace,
        HasFDerivAt hhomeo.symm Ainv y ∧
        ∀ w, 0 < w 0 → Ω₂ y * AlexandrovZeeman.minkowskiInner w w < 0 →
          0 < Ainv w 0 ∧
            Ω₁ (hhomeo.symm y) * AlexandrovZeeman.minkowskiInner (Ainv w) (Ainv w) < 0 := by
    intro y
    set x := hhomeo.symm y
    obtain ⟨hrpos, hL⟩ := hL_at x
    set r := Real.sqrt (Ω₂ (f x) / Ω₁ x)
    let Le := hL.toLinearEquiv
    let Aeq_lin : MinkowskiSpace ≃ₗ[ℝ] MinkowskiSpace :=
      { toLinearMap := (fderiv ℝ f x).toLinearMap
        invFun := fun v => r • Le.symm v
        left_inv := fun u => by
          change r • Le.symm (fderiv ℝ f x u) = u
          have h1 : Le u = r • (fderiv ℝ f x u) := rfl
          have h2 : Le.symm (fderiv ℝ f x u) = r⁻¹ • u := by
            apply Le.injective
            rw [Le.apply_symm_apply, map_smul, h1, smul_smul, inv_mul_cancel₀ hrpos.ne', one_smul]
          rw [h2, smul_smul, mul_inv_cancel₀ hrpos.ne', one_smul]
        right_inv := fun v => by
          change fderiv ℝ f x (r • Le.symm v) = v
          have h1 : Le (Le.symm v) = v := Le.apply_symm_apply v
          change r • (fderiv ℝ f x (Le.symm v)) = v at h1
          rw [map_smul]
          exact h1 }
    let Aeq : MinkowskiSpace ≃L[ℝ] MinkowskiSpace := Aeq_lin.toContinuousLinearEquiv
    have hfd : HasFDerivAt f (Aeq : MinkowskiSpace →L[ℝ] MinkowskiSpace) (hhomeo.symm y) :=
      (hf_smooth.differentiable (by simp) x).hasFDerivAt
    have hginv : HasFDerivAt hhomeo.symm (Aeq.symm : MinkowskiSpace →L[ℝ] MinkowskiSpace) y :=
      hfd.of_local_left_inverse hhomeo.symm.continuous.continuousAt
        (Eventually.of_forall hfsymm_eq)
    refine ⟨Aeq.symm, hginv, fun w hw0 hwq => ?_⟩
    have hLinv := isOrthochronousLorentz_inv_az hL
    have hwq_m : AlexandrovZeeman.minkowskiInner w w < 0 :=
      neg_of_mul_neg_right hwq (hΩ₂ y).le
    have hpos := isOrthochronousLorentz_time_pos_of_timelike hLinv hw0 hwq_m
    have hsymm_apply : (Aeq.symm : MinkowskiSpace →L[ℝ] MinkowskiSpace) w = r • Le.symm w := rfl
    rw [hsymm_apply]
    refine ⟨?_, ?_⟩
    · simp only [Pi.smul_apply, smul_eq_mul]
      exact mul_pos hrpos hpos
    · rw [AlexandrovZeeman.minkowskiInner_smul_left, AlexandrovZeeman.minkowskiInner_smul_right]
      have hLinv_q : AlexandrovZeeman.minkowskiInner (Le.symm w) (Le.symm w) =
          AlexandrovZeeman.minkowskiInner w w := hLinv.1 w w
      rw [hLinv_q]
      exact mul_neg_of_pos_of_neg (hΩ₁ x)
        (mul_neg_of_pos_of_neg hrpos (mul_neg_of_pos_of_neg hrpos hwq_m))
  choose Ainv hAinv_fd hAinv_prop using hinv_fderiv
  intro x y
  constructor
  · intro hxy
    rw [← AlexandrovZeeman.curvedChronological_conformallyFlat_iff hΩ₂]
    refine Relation.TransGen.single
      ⟨fun t => f (x + t • (y - x)), fun t => fderiv ℝ f (x + t • (y - x)) (y - x),
        by simp, by simp, ?_, fun t _ => ?_⟩
    · exact hf_smooth.continuous.comp_continuousOn (by fun_prop)
    · have hline : HasDerivWithinAt (fun s : ℝ => x + s • (y - x)) (y - x) (Set.Icc 0 1) t := by
        simpa using (((hasDerivAt_id t).smul_const (y - x)).const_add x).hasDerivWithinAt
      have hfd : HasFDerivAt f (fderiv ℝ f (x + t • (y - x))) (x + t • (y - x)) :=
        (hf_smooth.differentiable (by simp) _).hasFDerivAt
      refine ⟨hfd.comp_hasDerivWithinAt t hline, ?_, ?_⟩
      · obtain ⟨hrpos, hL⟩ := hL_at (x + t • (y - x))
        have hpos := isOrthochronousLorentz_time_pos_of_timelike hL (sub_pos.2 hxy.1) hxy.2
        simp only [LinearMap.smul_apply, ContinuousLinearMap.coe_coe, Pi.smul_apply,
          smul_eq_mul] at hpos
        exact pos_of_mul_pos_right hpos hrpos.le
      · dsimp only
        rw [hiso]
        exact mul_neg_of_pos_of_neg (hΩ₁ _) hxy.2
  · intro hxy
    rw [← AlexandrovZeeman.curvedChronological_conformallyFlat_iff hΩ₁]
    have hseg : AlexandrovZeeman.TimelikeCurveSegment
        (fun z u v => Ω₁ z * AlexandrovZeeman.minkowskiInner u v)
        (hhomeo.symm (f x)) (hhomeo.symm (f y)) := by
      refine ⟨fun t => hhomeo.symm (f x + t • (f y - f x)),
        fun t => Ainv (f x + t • (f y - f x)) (f y - f x),
        by simp, by simp, ?_, fun t _ => ?_⟩
      · exact hhomeo.symm.continuous.comp_continuousOn (by fun_prop)
      · have hline : HasDerivWithinAt (fun s : ℝ => f x + s • (f y - f x))
            (f y - f x) (Set.Icc 0 1) t := by
          simpa using (((hasDerivAt_id t).smul_const (f y - f x)).const_add (f x)).hasDerivWithinAt
        obtain ⟨h0', hq'⟩ := hAinv_prop (f x + t • (f y - f x)) (f y - f x)
          (sub_pos.2 hxy.1) (mul_neg_of_pos_of_neg (hΩ₂ _) hxy.2)
        exact ⟨(hAinv_fd _).comp_hasDerivWithinAt t hline, h0', hq'⟩
    rw [hsymm_eq x, hsymm_eq y] at hseg
    exact Relation.TransGen.single hseg

end PrivateHelpers

section PoissonWeightsAndAction

theorem poissonWeight_nonneg {ρ V : ℝ} (hρ : 0 ≤ ρ) (hV : 0 ≤ V) (k : ℕ) :
    0 ≤ poissonWeight ρ V k := by
  unfold poissonWeight
  positivity

theorem poissonWeight_pos {ρ V : ℝ} (hρ : 0 < ρ) (hV : 0 < V) (k : ℕ) :
    0 < poissonWeight ρ V k := by
  unfold poissonWeight
  positivity

theorem poissonWeight_zero (ρ V : ℝ) :
    poissonWeight ρ V 0 = Real.exp (-(ρ * V)) := by
  simp [poissonWeight]

theorem hasSum_poissonWeight (ρ V : ℝ) :
    HasSum (poissonWeight ρ V) 1 := by
  have h := (NormedSpace.expSeries_div_hasSum_exp (ρ * V)).mul_left (Real.exp (-(ρ * V)))
  convert h using 1
  · ext k
    simp [poissonWeight, mul_div_assoc]
  · rw [← Real.exp_eq_exp_ℝ, ← Real.exp_add, neg_add_cancel, Real.exp_zero]

theorem tsum_poissonWeight (ρ V : ℝ) :
    ∑' k : ℕ, poissonWeight ρ V k = 1 :=
  (hasSum_poissonWeight ρ V).tsum_eq

theorem relabelOrderTable_one {k : ℕ} (T : Fin k → Fin k → Bool) :
    relabelOrderTable 1 T = T :=
  rfl

theorem relabelOrderTable_mul {k : ℕ} (σ τ : Equiv.Perm (Fin k)) (T : Fin k → Fin k → Bool) :
    relabelOrderTable (σ * τ) T = relabelOrderTable σ (relabelOrderTable τ T) := by
  funext i j
  rfl

theorem forgetLabels_not_injective_two :
    ∃ T₁ T₂ : Fin 2 → Fin 2 → Bool, T₁ ≠ T₂ ∧ forgetLabels 2 T₁ = forgetLabels 2 T₂ := by
  let T₁ : Fin 2 → Fin 2 → Bool := fun i j => decide (i = 0 ∧ j = 1)
  let T₂ : Fin 2 → Fin 2 → Bool := fun i j => decide (i = 1 ∧ j = 0)
  refine ⟨T₁, T₂, ?_, ?_⟩
  · intro h
    have h01 := congrFun (congrFun h 0) 1
    simp [T₁, T₂] at h01
  · refine Quotient.sound ⟨Equiv.swap (0 : Fin 2) 1, ?_⟩
    funext i j
    fin_cases i <;> fin_cases j <;> decide

end PoissonWeightsAndAction

section Exchangeability

theorem orderTableLaw_permInvariant {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [SigmaFinite μ]
    {k : ℕ} {table : (Fin k → α) → (Fin k → Fin k → Bool)}
    (htable : Measurable table)
    (hequiv : ∀ (σ : Equiv.Perm (Fin k)) (x : Fin k → α),
      relabelOrderTable σ (table x) = table (fun i => x (σ⁻¹ i)))
    (σ : Equiv.Perm (Fin k)) :
    ((Measure.pi fun _ : Fin k => μ).map table).map (relabelOrderTable σ) =
      (Measure.pi fun _ : Fin k => μ).map table := by
  let permPi : (Fin k → α) → (Fin k → α) := fun x i => x (σ⁻¹ i)
  have hperm_meas : Measurable permPi :=
    Measurable.of_eval fun i => measurable_pi_apply (σ⁻¹ i)
  have hpi_inv : (Measure.pi fun _ : Fin k => μ).map permPi = Measure.pi fun _ : Fin k => μ := by
    refine (Measure.pi_eq fun s hs => ?_).symm
    rw [Measure.map_apply hperm_meas (MeasurableSet.univ_pi hs)]
    have hpre : permPi ⁻¹' Set.univ.pi s = Set.univ.pi (fun j => s (σ j)) := by
      ext x
      simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies, permPi]
      constructor
      · intro h j
        simpa using h (σ j)
      · intro h i
        simpa using h (σ⁻¹ i)
    rw [hpre, Measure.pi_pi]
    exact Equiv.prod_comp σ (fun i => μ (s i))
  have hcomp : relabelOrderTable σ ∘ table = table ∘ permPi := funext fun x => hequiv σ x
  rw [Measure.map_map (measurable_relabelOrderTable σ) htable, hcomp,
    ← Measure.map_map htable hperm_meas, hpi_inv]

theorem causalOrderTableLaw_permInvariant
    {μ : Measure MinkowskiSpace} [SigmaFinite μ] (k : ℕ) (σ : Equiv.Perm (Fin k)) :
    (RandomOrderGeometryRecovery.causalOrderTableLaw μ k).map (relabelOrderTable σ) =
      RandomOrderGeometryRecovery.causalOrderTableLaw μ k :=
  orderTableLaw_permInvariant measurable_causalOrderTable (fun _ _ => rfl) σ

theorem conformallyFlatOrderTableLaw_permInvariant
    {Ω : MinkowskiSpace → ℝ} (hΩ : ∀ x, 0 < Ω x) (k : ℕ) (σ : Equiv.Perm (Fin k)) :
    (RandomOrderGeometryRecovery.conformallyFlatOrderTableLaw Ω k).map (relabelOrderTable σ) =
      RandomOrderGeometryRecovery.conformallyFlatOrderTableLaw Ω k := by
  have : IsFiniteMeasure (RandomOrderGeometryRecovery.normalizedLorentzianMeasure Ω) :=
    normalizedLorentzianMeasure_isFiniteMeasure Ω
  exact orderTableLaw_permInvariant (measurable_curvedChronologicalOrderTable hΩ)
    (fun _ _ => rfl) σ

theorem planeOrderTableLaw_permInvariant
    {μ : Measure (ℝ × ℝ)} [SigmaFinite μ] (k : ℕ) (σ : Equiv.Perm (Fin k)) :
    (RandomOrderGeometryRecovery.planeOrderTableLaw μ k).map (relabelOrderTable σ) =
      RandomOrderGeometryRecovery.planeOrderTableLaw μ k :=
  orderTableLaw_permInvariant measurable_planeOrderTable (fun _ _ => rfl) σ

theorem unlabelledOrderTableLaw_singleton_eq_orbitCard_mul {k : ℕ}
    {P : Measure (Fin k → Fin k → Bool)}
    (hinv : ∀ σ : Equiv.Perm (Fin k), P.map (relabelOrderTable σ) = P)
    (T : Fin k → Fin k → Bool) :
    unlabelledOrderTableLaw P {forgetLabels k T} = (orderTableOrbitCard T : ℝ≥0∞) * P {T} := by
  classical
  let S : Finset (Fin k → Fin k → Bool) := Finset.univ.filter (OrderTableIso T)
  have hpre : forgetLabels k ⁻¹' {forgetLabels k T} = (S : Set (Fin k → Fin k → Bool)) := by
    ext T'
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Finset.mem_coe, S, Finset.mem_filter,
      Finset.mem_univ, true_and, forgetLabels]
    rw [Quotient.eq]
    exact ⟨fun h => (permSetoid k).iseqv.symm h, fun h => (permSetoid k).iseqv.symm h⟩
  have hunion : (S : Set (Fin k → Fin k → Bool)) =
      ⋃ T' ∈ S, ({T'} : Set (Fin k → Fin k → Bool)) := by
    ext x
    simp
  have hdisj : (S : Set (Fin k → Fin k → Bool)).PairwiseDisjoint
      fun T' => ({T'} : Set (Fin k → Fin k → Bool)) :=
    fun _ _ _ _ hne => Set.disjoint_singleton.2 hne
  have hterm : ∀ T' ∈ S, P {T'} = P {T} := by
    intro T' hT'
    obtain ⟨σ, hσ⟩ := (Finset.mem_filter.1 hT').2
    have hpreσ : relabelOrderTable σ ⁻¹' {T'} = {T} := by
      ext U
      simp only [Set.mem_preimage, Set.mem_singleton_iff]
      constructor
      · intro hU
        have h1 := congrArg (relabelOrderTable σ⁻¹) (hU.trans hσ.symm)
        rw [← relabelOrderTable_mul, ← relabelOrderTable_mul, inv_mul_cancel,
          relabelOrderTable_one, relabelOrderTable_one] at h1
        exact h1
      · rintro rfl
        exact hσ
    conv_lhs => rw [← hinv σ]
    rw [Measure.map_apply (measurable_relabelOrderTable σ) MeasurableSet.of_discrete, hpreσ]
  unfold unlabelledOrderTableLaw
  rw [Measure.map_apply (measurable_forgetLabels k) MeasurableSet.of_discrete, hpre, hunion,
    measure_biUnion_finset hdisj (fun _ _ => MeasurableSet.of_discrete),
    Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
  rfl

theorem unlabelledOrderTableLaw_eq_iff_of_permInvariant {k : ℕ}
    {P Q : Measure (Fin k → Fin k → Bool)}
    (hP : ∀ σ : Equiv.Perm (Fin k), P.map (relabelOrderTable σ) = P)
    (hQ : ∀ σ : Equiv.Perm (Fin k), Q.map (relabelOrderTable σ) = Q) :
    unlabelledOrderTableLaw P = unlabelledOrderTableLaw Q ↔ P = Q := by
  constructor
  · intro h
    refine measure_ext_of_singleton_discrete fun T => ?_
    have hT := congrArg (fun m : Measure (UnlabelledOrderTable k) => m {forgetLabels k T}) h
    rw [unlabelledOrderTableLaw_singleton_eq_orbitCard_mul hP T,
      unlabelledOrderTableLaw_singleton_eq_orbitCard_mul hQ T] at hT
    exact (ENNReal.mul_right_inj (Nat.cast_ne_zero.2 (orderTableOrbitCard_pos T).ne')
      (ENNReal.natCast_ne_top _)).1 hT
  · rintro rfl
    rfl

theorem unlabelledCausalOrderTableLaw_eq_iff_labelled
    {μ ν : Measure MinkowskiSpace} [SigmaFinite μ] [SigmaFinite ν] (k : ℕ) :
    unlabelledCausalOrderTableLaw μ k = unlabelledCausalOrderTableLaw ν k ↔
      RandomOrderGeometryRecovery.causalOrderTableLaw μ k =
        RandomOrderGeometryRecovery.causalOrderTableLaw ν k :=
  unlabelledOrderTableLaw_eq_iff_of_permInvariant
    (causalOrderTableLaw_permInvariant k) (causalOrderTableLaw_permInvariant k)

theorem unlabelledConformallyFlatOrderTableLaw_eq_iff_labelled
    {Ω₁ Ω₂ : MinkowskiSpace → ℝ}
    (hΩ₁ : ∀ x, 0 < Ω₁ x) (hΩ₂ : ∀ y, 0 < Ω₂ y) (k : ℕ) :
    unlabelledConformallyFlatOrderTableLaw Ω₁ k = unlabelledConformallyFlatOrderTableLaw Ω₂ k ↔
      RandomOrderGeometryRecovery.conformallyFlatOrderTableLaw Ω₁ k =
        RandomOrderGeometryRecovery.conformallyFlatOrderTableLaw Ω₂ k :=
  unlabelledOrderTableLaw_eq_iff_of_permInvariant
    (conformallyFlatOrderTableLaw_permInvariant hΩ₁ k)
    (conformallyFlatOrderTableLaw_permInvariant hΩ₂ k)

end Exchangeability

section PoissonSprinklingLaws

theorem poissonOrderTableLaw_singleton (ρ V : ℝ)
    (L : (k : ℕ) → Measure (Fin k → Fin k → Bool)) (k : ℕ) (T : Fin k → Fin k → Bool) :
    poissonOrderTableLaw ρ V L {⟨k, T⟩} =
      ENNReal.ofReal (poissonWeight ρ V k) * L k {T} := by
  unfold poissonOrderTableLaw
  rw [Measure.sum_apply _ (measurableSet_sigma_discrete _), tsum_eq_single k]
  · rw [smul_apply, smul_eq_mul,
      Measure.map_apply (measurable_sigma_mk k) (measurableSet_sigma_discrete _)]
    have hpre : Sigma.mk k ⁻¹' ({⟨k, T⟩} : Set (Σ m, (Fin m → Fin m → Bool))) = {T} := by
      ext U
      simp
    rw [hpre]
  · intro m hm
    rw [smul_apply, smul_eq_mul,
      Measure.map_apply (measurable_sigma_mk m) (measurableSet_sigma_discrete _)]
    have hpre : Sigma.mk m ⁻¹' ({⟨k, T⟩} : Set (Σ j, (Fin j → Fin j → Bool))) = ∅ := by
      ext U
      simp [hm]
    rw [hpre, measure_empty, mul_zero]

theorem unlabelledPoissonOrderTableLaw_singleton (ρ V : ℝ)
    (L : (k : ℕ) → Measure (Fin k → Fin k → Bool)) (k : ℕ) (q : UnlabelledOrderTable k) :
    unlabelledPoissonOrderTableLaw ρ V L {⟨k, q⟩} =
      ENNReal.ofReal (poissonWeight ρ V k) * unlabelledOrderTableLaw (L k) {q} := by
  unfold unlabelledPoissonOrderTableLaw poissonOrderTableLaw
  rw [Measure.map_apply measurable_forgetSigmaLabels (measurableSet_sigma_discrete _),
    Measure.sum_apply _ (measurableSet_sigma_discrete _), tsum_eq_single k]
  · rw [smul_apply, smul_eq_mul,
      Measure.map_apply (measurable_sigma_mk k) (measurableSet_sigma_discrete _)]
    have hpre : Sigma.mk k ⁻¹'
        (forgetSigmaLabels ⁻¹' ({⟨k, q⟩} : Set (Σ m, UnlabelledOrderTable m))) =
        forgetLabels k ⁻¹' {q} := by
      ext U
      simp [forgetSigmaLabels]
    rw [hpre]
    unfold unlabelledOrderTableLaw
    rw [Measure.map_apply (measurable_forgetLabels k) MeasurableSet.of_discrete]
  · intro m hm
    rw [smul_apply, smul_eq_mul,
      Measure.map_apply (measurable_sigma_mk m) (measurableSet_sigma_discrete _)]
    have hpre : Sigma.mk m ⁻¹'
        (forgetSigmaLabels ⁻¹' ({⟨k, q⟩} : Set (Σ j, UnlabelledOrderTable j))) = ∅ := by
      ext U
      simp [forgetSigmaLabels, hm]
    rw [hpre, measure_empty, mul_zero]

theorem poissonOrderTableLaw_isProbabilityMeasure {ρ V : ℝ} (hρ : 0 ≤ ρ) (hV : 0 ≤ V)
    {L : (k : ℕ) → Measure (Fin k → Fin k → Bool)} (hL : ∀ k, IsProbabilityMeasure (L k)) :
    IsProbabilityMeasure (poissonOrderTableLaw ρ V L) := by
  constructor
  unfold poissonOrderTableLaw
  rw [Measure.sum_apply _ MeasurableSet.univ]
  have hterm : ∀ k : ℕ,
      (ENNReal.ofReal (poissonWeight ρ V k) •
        (L k).map (Sigma.mk (β := fun m => Fin m → Fin m → Bool) k)) Set.univ =
        ENNReal.ofReal (poissonWeight ρ V k) := by
    intro k
    have := hL k
    rw [smul_apply, smul_eq_mul,
      Measure.map_apply (measurable_sigma_mk (β := fun m => Fin m → Fin m → Bool) k)
        MeasurableSet.univ,
      Set.preimage_univ, measure_univ, mul_one]
  simp_rw [hterm]
  rw [← ENNReal.ofReal_tsum_of_nonneg (poissonWeight_nonneg hρ hV)
      (hasSum_poissonWeight ρ V).summable,
    tsum_poissonWeight, ENNReal.ofReal_one]

theorem unlabelledPoissonOrderTableLaw_isProbabilityMeasure {ρ V : ℝ} (hρ : 0 ≤ ρ) (hV : 0 ≤ V)
    {L : (k : ℕ) → Measure (Fin k → Fin k → Bool)} (hL : ∀ k, IsProbabilityMeasure (L k)) :
    IsProbabilityMeasure (unlabelledPoissonOrderTableLaw ρ V L) := by
  have := poissonOrderTableLaw_isProbabilityMeasure hρ hV hL
  exact prob_map measurable_forgetSigmaLabels

theorem unlabelledPoissonOrderTableLaw_map_fst {ρ V : ℝ} (hρ : 0 ≤ ρ) (hV : 0 ≤ V)
    {L : (k : ℕ) → Measure (Fin k → Fin k → Bool)} (hL : ∀ k, IsProbabilityMeasure (L k)) :
    (unlabelledPoissonOrderTableLaw ρ V L).map Sigma.fst =
      ProbabilityTheory.poissonMeasure (Real.toNNReal (ρ * V)) := by
  refine measure_ext_of_singleton_discrete fun k => ?_
  have := hL k
  rw [Measure.map_apply measurable_sigma_fst (measurableSet_singleton k)]
  change unlabelledPoissonOrderTableLaw ρ V L {p : Σ m, UnlabelledOrderTable m | p.1 = k} = _
  rw [unlabelledPoissonOrderTableLaw_slice, measure_univ, mul_one,
    ProbabilityTheory.poissonMeasure_singleton,
    Real.coe_toNNReal _ (mul_nonneg hρ hV)]
  rfl

theorem finiteVolumeLaw_map_sampleOrderTable_eq {α : Type*} [MeasurableSpace α]
    (ρ : ℝ≥0) (μ : Measure α) [IsFiniteMeasure μ] [NeZero μ]
    (table : ∀ k : ℕ, (Fin k → α) → (Fin k → Fin k → Bool))
    (htable : ∀ k : ℕ, Measurable (table k)) :
    (PoissonSpatial.finiteVolumeLaw ρ μ).map (sampleOrderTable table) =
      poissonOrderTableLaw (ρ : ℝ) (μ Set.univ).toReal
        (fun k => (Measure.pi fun _ : Fin k => normalizeMeasure μ).map (table k)) := by
  have hμ_pos : 0 < μ Set.univ := pos_iff_ne_zero.2 (Measure.measure_univ_ne_zero.2 (NeZero.ne μ))
  have : IsProbabilityMeasure (normalizeMeasure μ) := normalizeMeasure_isProbability hμ_pos
  refine measure_ext_of_singleton_sigma ?_
  rintro ⟨k, T⟩
  rw [Measure.map_apply (measurable_sampleOrderTable table htable) (measurableSet_sigma_discrete _),
    poissonOrderTableLaw_singleton]
  have hpre : sampleOrderTable table ⁻¹' ({⟨k, T⟩} : Set (Σ m, (Fin m → Fin m → Bool))) =
      ({k} : Set ℕ) ×ˢ
        ((fun (x : ℕ → α) (i : Fin k) => x i.val) ⁻¹' (table k ⁻¹' {T})) := by
    ext ⟨m, x⟩
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_prod, sampleOrderTable]
    constructor
    · intro h
      have hmk : m = k := congrArg Sigma.fst h
      subst hmk
      exact ⟨rfl, eq_of_heq (Sigma.mk.inj h).2⟩
    · rintro ⟨rfl, hT⟩
      exact Sigma.ext rfl (heq_of_eq hT)
  rw [hpre]
  unfold PoissonSpatial.finiteVolumeLaw PoissonSpatial.spatialLaw PoissonSpatial.placementLaw
  change ((ProbabilityTheory.poissonMeasure (ρ * (μ Set.univ).toNNReal)).prod
      (Measure.infinitePi fun _ : ℕ => normalizeMeasure μ)) _ = _
  rw [Measure.prod_prod, ProbabilityTheory.poissonMeasure_singleton]
  have hrate : ((ρ * (μ Set.univ).toNNReal : ℝ≥0) : ℝ) = (ρ : ℝ) * (μ Set.univ).toReal := by
    rw [NNReal.coe_mul]
    rfl
  rw [hrate]
  have hres_meas : Measurable (fun (x : ℕ → α) (i : Fin k) => x i.val) :=
    Measurable.of_eval fun i => measurable_pi_apply i.val
  have hT_meas : MeasurableSet (table k ⁻¹' {T}) := htable k MeasurableSet.of_discrete
  rw [← Measure.map_apply hres_meas hT_meas, infinitePi_map_finRestrict (normalizeMeasure μ) k,
    ← Measure.map_apply (htable k) MeasurableSet.of_discrete]
  rfl

theorem finiteVolumeLaw_map_unlabelledOrderTable_eq {α : Type*} [MeasurableSpace α]
    (ρ : ℝ≥0) (μ : Measure α) [IsFiniteMeasure μ] [NeZero μ]
    (table : ∀ k : ℕ, (Fin k → α) → (Fin k → Fin k → Bool))
    (htable : ∀ k : ℕ, Measurable (table k)) :
    (PoissonSpatial.finiteVolumeLaw ρ μ).map (forgetSigmaLabels ∘ sampleOrderTable table) =
      unlabelledPoissonOrderTableLaw (ρ : ℝ) (μ Set.univ).toReal
        (fun k => (Measure.pi fun _ : Fin k => normalizeMeasure μ).map (table k)) := by
  rw [← Measure.map_map measurable_forgetSigmaLabels (measurable_sampleOrderTable table htable),
    finiteVolumeLaw_map_sampleOrderTable_eq ρ μ table htable]
  rfl

theorem conformallyFlat_spatialPoisson_eq_unlabelledLaw (ρ : ℝ≥0)
    {Ω : MinkowskiSpace → ℝ}
    [IsFiniteMeasure (RandomOrderGeometryRecovery.lorentzianVolumeMeasure Ω)]
    [NeZero (RandomOrderGeometryRecovery.lorentzianVolumeMeasure Ω)]
    (hΩ : ∀ x, 0 < Ω x) :
    (PoissonSpatial.finiteVolumeLaw ρ
      (RandomOrderGeometryRecovery.lorentzianVolumeMeasure Ω)).map
      (forgetSigmaLabels ∘
        sampleOrderTable
          (fun _ x => RandomOrderGeometryRecovery.curvedChronologicalOrderTable Ω x)) =
      unlabelledConformallyFlatPoissonLaw (ρ : ℝ) Ω := by
  rw [finiteVolumeLaw_map_unlabelledOrderTable_eq ρ
    (RandomOrderGeometryRecovery.lorentzianVolumeMeasure Ω)
    (fun _ x => RandomOrderGeometryRecovery.curvedChronologicalOrderTable Ω x)
    (fun _ => measurable_curvedChronologicalOrderTable hΩ)]
  have hL : (fun k => (Measure.pi fun _ : Fin k =>
        normalizeMeasure (RandomOrderGeometryRecovery.lorentzianVolumeMeasure Ω)).map
        (RandomOrderGeometryRecovery.curvedChronologicalOrderTable Ω)) =
      RandomOrderGeometryRecovery.conformallyFlatOrderTableLaw Ω := by
    funext k
    unfold RandomOrderGeometryRecovery.conformallyFlatOrderTableLaw
    rw [normalizedLorentzianMeasure_eq_normalize Ω]
  rw [hL]
  unfold unlabelledConformallyFlatPoissonLaw
  rw [lorentzianVolumeMeasure_apply MeasurableSet.univ]

theorem volume_eq_of_unlabelledPoissonOrderTableLaw_eq {ρ V₁ V₂ : ℝ} (hρ : 0 < ρ)
    {L₁ L₂ : (k : ℕ) → Measure (Fin k → Fin k → Bool)}
    (hL₁ : IsProbabilityMeasure (L₁ 0)) (hL₂ : IsProbabilityMeasure (L₂ 0))
    (heq : unlabelledPoissonOrderTableLaw ρ V₁ L₁ = unlabelledPoissonOrderTableLaw ρ V₂ L₂) :
    V₁ = V₂ := by
  have h0 := congrArg
    (fun m : Measure (Σ k : ℕ, UnlabelledOrderTable k) => m {p | p.1 = 0}) heq
  rw [unlabelledPoissonOrderTableLaw_slice, unlabelledPoissonOrderTableLaw_slice,
    hL₁.measure_univ, hL₂.measure_univ, mul_one, mul_one,
    poissonWeight_zero, poissonWeight_zero] at h0
  have hexp : Real.exp (-(ρ * V₁)) = Real.exp (-(ρ * V₂)) :=
    (ENNReal.ofReal_eq_ofReal_iff (Real.exp_pos _).le (Real.exp_pos _).le).1 h0
  have hneg : -(ρ * V₁) = -(ρ * V₂) := Real.exp_injective hexp
  exact mul_left_cancel₀ hρ.ne' (neg_inj.1 hneg)

theorem poissonOrderTableLaw_eq_iff {ρ V₁ V₂ : ℝ} (hρ : 0 < ρ) (hV₁ : 0 < V₁)
    {L₁ L₂ : (k : ℕ) → Measure (Fin k → Fin k → Bool)}
    (hL₁ : IsProbabilityMeasure (L₁ 0)) (hL₂ : IsProbabilityMeasure (L₂ 0)) :
    poissonOrderTableLaw ρ V₁ L₁ = poissonOrderTableLaw ρ V₂ L₂ ↔
      V₁ = V₂ ∧ ∀ k : ℕ, L₁ k = L₂ k := by
  constructor
  · intro heq
    have hU : unlabelledPoissonOrderTableLaw ρ V₁ L₁ = unlabelledPoissonOrderTableLaw ρ V₂ L₂ :=
      congrArg (Measure.map forgetSigmaLabels) heq
    have hV : V₁ = V₂ := volume_eq_of_unlabelledPoissonOrderTableLaw_eq hρ hL₁ hL₂ hU
    subst hV
    refine ⟨rfl, fun k => measure_ext_of_singleton_discrete fun T => ?_⟩
    have hT := congrArg
      (fun m : Measure (Σ j : ℕ, (Fin j → Fin j → Bool)) => m {⟨k, T⟩}) heq
    rw [poissonOrderTableLaw_singleton, poissonOrderTableLaw_singleton] at hT
    exact (ENNReal.mul_right_inj
      (ENNReal.ofReal_pos.2 (poissonWeight_pos hρ hV₁ k)).ne' ENNReal.ofReal_ne_top).1 hT
  · rintro ⟨rfl, hL⟩
    congr 1
    funext k
    exact hL k

theorem unlabelledPoissonOrderTableLaw_eq_iff_labelled {ρ V₁ V₂ : ℝ}
    {L₁ L₂ : (k : ℕ) → Measure (Fin k → Fin k → Bool)}
    (hinv₁ : ∀ k σ, (L₁ k).map (relabelOrderTable σ) = L₁ k)
    (hinv₂ : ∀ k σ, (L₂ k).map (relabelOrderTable σ) = L₂ k) :
    unlabelledPoissonOrderTableLaw ρ V₁ L₁ = unlabelledPoissonOrderTableLaw ρ V₂ L₂ ↔
      poissonOrderTableLaw ρ V₁ L₁ = poissonOrderTableLaw ρ V₂ L₂ := by
  constructor
  · intro h
    refine measure_ext_of_singleton_sigma ?_
    rintro ⟨k, T⟩
    have hq := congrArg
      (fun m : Measure (Σ j : ℕ, UnlabelledOrderTable j) => m {⟨k, forgetLabels k T⟩}) h
    rw [unlabelledPoissonOrderTableLaw_singleton, unlabelledPoissonOrderTableLaw_singleton,
      unlabelledOrderTableLaw_singleton_eq_orbitCard_mul (hinv₁ k) T,
      unlabelledOrderTableLaw_singleton_eq_orbitCard_mul (hinv₂ k) T,
      mul_left_comm (ENNReal.ofReal (poissonWeight ρ V₁ k)),
      mul_left_comm (ENNReal.ofReal (poissonWeight ρ V₂ k)),
      ← poissonOrderTableLaw_singleton, ← poissonOrderTableLaw_singleton] at hq
    exact (ENNReal.mul_right_inj (Nat.cast_ne_zero.2 (orderTableOrbitCard_pos T).ne')
      (ENNReal.natCast_ne_top _)).1 hq
  · intro h
    unfold unlabelledPoissonOrderTableLaw
    rw [h]

theorem unlabelledPoissonOrderTableLaw_eq_iff {ρ V₁ V₂ : ℝ} (hρ : 0 < ρ) (hV₁ : 0 < V₁)
    {L₁ L₂ : (k : ℕ) → Measure (Fin k → Fin k → Bool)}
    (hL₁ : IsProbabilityMeasure (L₁ 0)) (hL₂ : IsProbabilityMeasure (L₂ 0))
    (hinv₁ : ∀ k σ, (L₁ k).map (relabelOrderTable σ) = L₁ k)
    (hinv₂ : ∀ k σ, (L₂ k).map (relabelOrderTable σ) = L₂ k) :
    unlabelledPoissonOrderTableLaw ρ V₁ L₁ = unlabelledPoissonOrderTableLaw ρ V₂ L₂ ↔
      V₁ = V₂ ∧ ∀ k : ℕ, L₁ k = L₂ k := by
  rw [unlabelledPoissonOrderTableLaw_eq_iff_labelled hinv₁ hinv₂,
    poissonOrderTableLaw_eq_iff hρ hV₁ hL₁ hL₂]

end PoissonSprinklingLaws

section GeometryRecovery

theorem minkowski_volume_eq_of_unlabelled_poissonSprinkling_eq
    {ρ : ℝ} (hρ : 0 < ρ)
    {μ ν : Measure MinkowskiSpace} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (heq : unlabelledMinkowskiPoissonLaw ρ μ = unlabelledMinkowskiPoissonLaw ρ ν) :
    μ Set.univ = ν Set.univ := by
  have htoReal : (μ Set.univ).toReal = (ν Set.univ).toReal :=
    volume_eq_of_unlabelledPoissonOrderTableLaw_eq hρ
      (isProbabilityMeasure_map_finZero _ _) (isProbabilityMeasure_map_finZero _ _) heq
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top μ Set.univ)
    (measure_ne_top ν Set.univ)).1 htoReal

theorem minkowski_unlabelled_poissonSprinkling_iff_lorentz_dilation
    {ρ : ℝ} (hρ : 0 < ρ)
    {μ ν : Measure MinkowskiSpace}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    [Measure.IsOpenPosMeasure μ] [Measure.IsOpenPosMeasure ν] :
    unlabelledMinkowskiPoissonLaw ρ μ = unlabelledMinkowskiPoissonLaw ρ ν ↔
      ∃ c : ℝ, 0 < c ∧ ∃ L : MinkowskiSpace →ₗ[ℝ] MinkowskiSpace,
        LCQFT.IsOrthochronousLorentz L ∧ ∃ a : MinkowskiSpace,
          ν = μ.map (fun x => c • L x + a) := by
  have hμ_pos : 0 < μ Set.univ := isOpen_univ.measure_pos μ ⟨0, mem_univ 0⟩
  have hν_pos : 0 < ν Set.univ := isOpen_univ.measure_pos ν ⟨0, mem_univ 0⟩
  have hμ_real_pos : 0 < (μ Set.univ).toReal :=
    ENNReal.toReal_pos hμ_pos.ne' (measure_ne_top μ Set.univ)
  have : IsProbabilityMeasure (normalizeMeasure μ) := normalizeMeasure_isProbability hμ_pos
  have : IsProbabilityMeasure (normalizeMeasure ν) := normalizeMeasure_isProbability hν_pos
  have : Measure.IsOpenPosMeasure (normalizeMeasure μ) :=
    Measure.isOpenPosMeasure_smul μ (ENNReal.inv_ne_zero.2 (measure_ne_top μ Set.univ))
  have : Measure.IsOpenPosMeasure (normalizeMeasure ν) :=
    Measure.isOpenPosMeasure_smul ν (ENNReal.inv_ne_zero.2 (measure_ne_top ν Set.univ))
  rw [unlabelledMinkowskiPoissonLaw, unlabelledMinkowskiPoissonLaw,
    unlabelledPoissonOrderTableLaw_eq_iff hρ hμ_real_pos
      (isProbabilityMeasure_map_finZero _ _) (isProbabilityMeasure_map_finZero _ _)
      (causalOrderTableLaw_permInvariant) (causalOrderTableLaw_permInvariant)]
  constructor
  · rintro ⟨htoReal, hlaw⟩
    have hvol : μ Set.univ = ν Set.univ :=
      (ENNReal.toReal_eq_toReal_iff' (measure_ne_top μ Set.univ)
        (measure_ne_top ν Set.univ)).1 htoReal
    obtain ⟨c, hc, L, hL, a, hmap⟩ :=
      RandomOrderGeometryRecovery.lorentz_dilation_of_causalOrderTableLaw_eq hlaw
    refine ⟨c, hc, L, hL, a, ?_⟩
    have hf_meas : Measurable (fun x : MinkowskiSpace => c • L x + a) :=
      ((LinearMap.continuous_of_finiteDimensional (c • L)).add continuous_const).measurable
    have hsmul := congrArg (fun m : Measure MinkowskiSpace => (μ Set.univ) • m) hmap
    dsimp only [normalizeMeasure] at hsmul
    rw [hvol, smul_smul, ENNReal.mul_inv_cancel hν_pos.ne' (measure_ne_top ν Set.univ), one_smul,
      ← hvol, Measure.map_smul _ hf_meas.aemeasurable, smul_smul,
      ENNReal.mul_inv_cancel hμ_pos.ne' (measure_ne_top μ Set.univ), one_smul] at hsmul
    exact hsmul
  · rintro ⟨c, hc, L, hL, a, hmap⟩
    have hf_meas : Measurable (fun x : MinkowskiSpace => c • L x + a) :=
      ((LinearMap.continuous_of_finiteDimensional (c • L)).add continuous_const).measurable
    have hvol : μ Set.univ = ν Set.univ := by
      rw [hmap, Measure.map_apply hf_meas MeasurableSet.univ, Set.preimage_univ]
    have hnorm : normalizeMeasure ν = (normalizeMeasure μ).map (fun x => c • L x + a) := by
      unfold normalizeMeasure
      rw [← hvol, hmap, Measure.map_smul _ hf_meas.aemeasurable]
    exact ⟨congrArg ENNReal.toReal hvol, fun k =>
      RandomOrderGeometryRecovery.causalOrderTableLaw_eq_of_lorentz_dilation hc hL hnorm k⟩

theorem conformallyFlat_volume_eq_of_unlabelled_poissonSprinkling_eq
    {ρ : ℝ} (hρ : 0 < ρ)
    {Ω₁ Ω₂ : MinkowskiSpace → ℝ}
    (hfin₁ : CurvedVolumeMetricRecovery.lorentzianVolume
      (fun x => Ω₁ x • CurvedNullToTensor.minkowskiMat) Set.univ < ⊤)
    (hfin₂ : CurvedVolumeMetricRecovery.lorentzianVolume
      (fun y => Ω₂ y • CurvedNullToTensor.minkowskiMat) Set.univ < ⊤)
    (heq : unlabelledConformallyFlatPoissonLaw ρ Ω₁ = unlabelledConformallyFlatPoissonLaw ρ Ω₂) :
    CurvedVolumeMetricRecovery.lorentzianVolume
        (fun x => Ω₁ x • CurvedNullToTensor.minkowskiMat) Set.univ =
      CurvedVolumeMetricRecovery.lorentzianVolume
        (fun y => Ω₂ y • CurvedNullToTensor.minkowskiMat) Set.univ := by
  have htoReal := volume_eq_of_unlabelledPoissonOrderTableLaw_eq hρ
    (isProbabilityMeasure_map_finZero _ _) (isProbabilityMeasure_map_finZero _ _) heq
  exact (ENNReal.toReal_eq_toReal_iff' hfin₁.ne hfin₂.ne).1 htoReal

theorem conformallyFlat_unlabelled_poissonSprinkling_iff_isometry
    {ρ : ℝ} (hρ : 0 < ρ)
    {Ω₁ Ω₂ : MinkowskiSpace → ℝ}
    (hΩ₁_cont : Continuous Ω₁) (hΩ₂_cont : Continuous Ω₂)
    (hΩ₁ : ∀ x, 0 < Ω₁ x) (hΩ₂ : ∀ y, 0 < Ω₂ y)
    (hfin₁ : CurvedVolumeMetricRecovery.lorentzianVolume
      (fun x => Ω₁ x • CurvedNullToTensor.minkowskiMat) Set.univ < ⊤)
    (hfin₂ : CurvedVolumeMetricRecovery.lorentzianVolume
      (fun y => Ω₂ y • CurvedNullToTensor.minkowskiMat) Set.univ < ⊤) :
    unlabelledConformallyFlatPoissonLaw ρ Ω₁ = unlabelledConformallyFlatPoissonLaw ρ Ω₂ ↔
      ∃ f : MinkowskiSpace → MinkowskiSpace,
        Function.Bijective f ∧ ContDiff ℝ ∞ f ∧ IsHomeomorph f ∧
        (∀ x, 0 < fderiv ℝ f x (Pi.single 0 1) 0) ∧
        ∀ x u v,
          Ω₂ (f x) * AlexandrovZeeman.minkowskiInner (fderiv ℝ f x u) (fderiv ℝ f x v) =
            Ω₁ x * AlexandrovZeeman.minkowskiInner u v := by
  let V₁ := CurvedVolumeMetricRecovery.lorentzianVolume
    (fun x => Ω₁ x • CurvedNullToTensor.minkowskiMat) Set.univ
  have hV₁_pos : 0 < V₁ := lorentzianVolume_univ_pos hΩ₁_cont hΩ₁
  have hV₁_real_pos : 0 < V₁.toReal := ENNReal.toReal_pos hV₁_pos.ne' hfin₁.ne
  rw [unlabelledConformallyFlatPoissonLaw, unlabelledConformallyFlatPoissonLaw,
    unlabelledPoissonOrderTableLaw_eq_iff hρ hV₁_real_pos
      (isProbabilityMeasure_map_finZero _ _) (isProbabilityMeasure_map_finZero _ _)
      (conformallyFlatOrderTableLaw_permInvariant hΩ₁)
      (conformallyFlatOrderTableLaw_permInvariant hΩ₂),
    ← RandomOrderGeometryRecovery.conformallyFlat_volume_orderTableLaw_eq_iff_isometry
      hΩ₁_cont hΩ₂_cont hΩ₁ hΩ₂ hfin₁]
  exact and_congr (ENNReal.toReal_eq_toReal_iff' hfin₁.ne hfin₂.ne) Iff.rfl

theorem conformallyFlat_unlabelled_poissonSprinkling_iff_lorentz_dilation_isometry
    {ρ : ℝ} (hρ : 0 < ρ)
    {Ω₁ Ω₂ : MinkowskiSpace → ℝ}
    (hΩ₁_cont : Continuous Ω₁) (hΩ₂_cont : Continuous Ω₂)
    (hΩ₁ : ∀ x, 0 < Ω₁ x) (hΩ₂ : ∀ y, 0 < Ω₂ y)
    (hfin₁ : CurvedVolumeMetricRecovery.lorentzianVolume
      (fun x => Ω₁ x • CurvedNullToTensor.minkowskiMat) Set.univ < ⊤)
    (hfin₂ : CurvedVolumeMetricRecovery.lorentzianVolume
      (fun y => Ω₂ y • CurvedNullToTensor.minkowskiMat) Set.univ < ⊤) :
    unlabelledConformallyFlatPoissonLaw ρ Ω₁ = unlabelledConformallyFlatPoissonLaw ρ Ω₂ ↔
      ∃ c : ℝ, 0 < c ∧ ∃ L : MinkowskiSpace →ₗ[ℝ] MinkowskiSpace,
        AlexandrovZeeman.IsOrthochronousLorentz L ∧ ∃ a : MinkowskiSpace,
          ∀ x, c ^ 2 * Ω₂ (c • L x + a) = Ω₁ x := by
  rw [conformallyFlat_unlabelled_poissonSprinkling_iff_isometry
    hρ hΩ₁_cont hΩ₂_cont hΩ₁ hΩ₂ hfin₁ hfin₂]
  constructor
  · rintro ⟨f, hb, hsmooth, hhomeo, hfut, hiso⟩
    have hchr := chronological_iff_of_conformallyFlat_isometry hΩ₁ hΩ₂ hsmooth hhomeo hfut hiso
    obtain ⟨c, hc, Λ, hΛ, a, hf⟩ := (AlexandrovZeeman.alexandrov_zeeman_4d f).1 ⟨hb, hchr⟩
    let A : MinkowskiSpace →L[ℝ] MinkowskiSpace := (c • Λ.toLinearMap).toContinuousLinearMap
    have hf_eq : f = fun x => A x + a := funext hf
    have hfderiv : ∀ x, fderiv ℝ f x = A := fun x => by
      rw [hf_eq]
      exact (A.hasFDerivAt.add_const a).fderiv
    refine ⟨c, hc, Λ.toLinearMap, hΛ, a, fun x => ?_⟩
    have h0 := hiso x (Pi.single 0 1) (Pi.single 0 1)
    rw [hf x, hfderiv x] at h0
    change Ω₂ (c • Λ x + a) *
      AlexandrovZeeman.minkowskiInner (c • Λ.toLinearMap (Pi.single 0 1))
        (c • Λ.toLinearMap (Pi.single 0 1)) =
      Ω₁ x * AlexandrovZeeman.minkowskiInner (Pi.single 0 1) (Pi.single 0 1) at h0
    rw [AlexandrovZeeman.minkowskiInner_smul_left, AlexandrovZeeman.minkowskiInner_smul_right,
      hΛ.1, AlexandrovZeeman.minkowskiInner_single_zero] at h0
    simp only [Pi.single_eq_same] at h0
    change Ω₂ (c • Λ.toLinearMap x + a) * (c * (c * -1)) = Ω₁ x * -1 at h0
    nlinarith
  · rintro ⟨c, hc, L, hL, a, hΩeq⟩
    let Le : MinkowskiSpace ≃ₗ[ℝ] MinkowskiSpace := hL.toLinearEquiv
    let f : MinkowskiSpace → MinkowskiSpace := fun x => c • L x + a
    let fInv : MinkowskiSpace → MinkowskiSpace := fun y => Le.symm (c⁻¹ • (y - a))
    have hleft : ∀ x, fInv (f x) = x := fun x => by
      simp only [fInv, f, add_sub_cancel_right, inv_smul_smul₀ hc.ne']
      exact Le.symm_apply_apply x
    have hright : ∀ y, f (fInv y) = y := fun y => by
      change c • Le (Le.symm (c⁻¹ • (y - a))) + a = y
      rw [Le.apply_symm_apply, smul_inv_smul₀ hc.ne', sub_add_cancel]
    have hbij : Function.Bijective f :=
      Function.bijective_iff_has_inverse.2 ⟨fInv, hleft, hright⟩
    let A : MinkowskiSpace →L[ℝ] MinkowskiSpace := (c • L).toContinuousLinearMap
    have hf_eq : f = fun x => A x + a := rfl
    have hfderiv : ∀ x, fderiv ℝ f x = A := fun x => by
      rw [hf_eq]
      exact (A.hasFDerivAt.add_const a).fderiv
    have hsmooth : ContDiff ℝ ∞ f := by
      rw [hf_eq]
      exact A.contDiff.add contDiff_const
    have hhomeo : IsHomeomorph f := by
      let H : MinkowskiSpace ≃ₜ MinkowskiSpace :=
        { toFun := f
          invFun := fInv
          left_inv := hleft
          right_inv := hright
          continuous_toFun := hsmooth.continuous
          continuous_invFun :=
            (LinearMap.continuous_of_finiteDimensional Le.symm.toLinearMap).comp (by fun_prop) }
      exact H.isHomeomorph
    refine ⟨f, hbij, hsmooth, hhomeo, fun x => ?_, fun x u v => ?_⟩
    · rw [hfderiv x]
      change 0 < c * L (Pi.single 0 1) 0
      exact mul_pos hc hL.2
    · rw [hfderiv x]
      change Ω₂ (c • L x + a) *
        AlexandrovZeeman.minkowskiInner (c • L u) (c • L v) =
        Ω₁ x * AlexandrovZeeman.minkowskiInner u v
      rw [AlexandrovZeeman.minkowskiInner_smul_left, AlexandrovZeeman.minkowskiInner_smul_right,
        hL.1 u v, ← hΩeq x]
      ring

theorem conformallyFlat_labelled_poissonSprinkling_iff_isometry
    {ρ : ℝ} (hρ : 0 < ρ)
    {Ω₁ Ω₂ : MinkowskiSpace → ℝ}
    (hΩ₁_cont : Continuous Ω₁) (hΩ₂_cont : Continuous Ω₂)
    (hΩ₁ : ∀ x, 0 < Ω₁ x) (hΩ₂ : ∀ y, 0 < Ω₂ y)
    (hfin₁ : CurvedVolumeMetricRecovery.lorentzianVolume
      (fun x => Ω₁ x • CurvedNullToTensor.minkowskiMat) Set.univ < ⊤)
    (hfin₂ : CurvedVolumeMetricRecovery.lorentzianVolume
      (fun y => Ω₂ y • CurvedNullToTensor.minkowskiMat) Set.univ < ⊤) :
    labelledConformallyFlatPoissonLaw ρ Ω₁ = labelledConformallyFlatPoissonLaw ρ Ω₂ ↔
      ∃ f : MinkowskiSpace → MinkowskiSpace,
        Function.Bijective f ∧ ContDiff ℝ ∞ f ∧ IsHomeomorph f ∧
        (∀ x, 0 < fderiv ℝ f x (Pi.single 0 1) 0) ∧
        ∀ x u v,
          Ω₂ (f x) * AlexandrovZeeman.minkowskiInner (fderiv ℝ f x u) (fderiv ℝ f x v) =
            Ω₁ x * AlexandrovZeeman.minkowskiInner u v := by
  unfold labelledConformallyFlatPoissonLaw
  rw [← unlabelledPoissonOrderTableLaw_eq_iff_labelled
    (conformallyFlatOrderTableLaw_permInvariant hΩ₁)
    (conformallyFlatOrderTableLaw_permInvariant hΩ₂)]
  exact conformallyFlat_unlabelled_poissonSprinkling_iff_isometry
    hρ hΩ₁_cont hΩ₂_cont hΩ₁ hΩ₂ hfin₁ hfin₂

theorem conformallyFlat_unlabelled_poissonSprinkling_density_independent
    {ρ ρ' : ℝ} (hρ : 0 < ρ) (hρ' : 0 < ρ')
    {Ω₁ Ω₂ : MinkowskiSpace → ℝ}
    (hfin₁ : CurvedVolumeMetricRecovery.lorentzianVolume
      (fun x => Ω₁ x • CurvedNullToTensor.minkowskiMat) Set.univ < ⊤)
    (hfin₂ : CurvedVolumeMetricRecovery.lorentzianVolume
      (fun y => Ω₂ y • CurvedNullToTensor.minkowskiMat) Set.univ < ⊤) :
    unlabelledConformallyFlatPoissonLaw ρ Ω₁ = unlabelledConformallyFlatPoissonLaw ρ Ω₂ ↔
      unlabelledConformallyFlatPoissonLaw ρ' Ω₁ = unlabelledConformallyFlatPoissonLaw ρ' Ω₂ := by
  have himp : ∀ {r r' : ℝ}, 0 < r → 0 < r' →
      unlabelledConformallyFlatPoissonLaw r Ω₁ = unlabelledConformallyFlatPoissonLaw r Ω₂ →
      unlabelledConformallyFlatPoissonLaw r' Ω₁ = unlabelledConformallyFlatPoissonLaw r' Ω₂ := by
    intro r r' hr _ heq
    let V₁ : ℝ := (CurvedVolumeMetricRecovery.lorentzianVolume
      (fun x => Ω₁ x • CurvedNullToTensor.minkowskiMat) Set.univ).toReal
    let V₂ : ℝ := (CurvedVolumeMetricRecovery.lorentzianVolume
      (fun y => Ω₂ y • CurvedNullToTensor.minkowskiMat) Set.univ).toReal
    have hV_enn : CurvedVolumeMetricRecovery.lorentzianVolume
          (fun x => Ω₁ x • CurvedNullToTensor.minkowskiMat) Set.univ =
        CurvedVolumeMetricRecovery.lorentzianVolume
          (fun y => Ω₂ y • CurvedNullToTensor.minkowskiMat) Set.univ :=
      conformallyFlat_volume_eq_of_unlabelled_poissonSprinkling_eq hr hfin₁ hfin₂ heq
    have hV : V₁ = V₂ := congrArg ENNReal.toReal hV_enn
    refine measure_ext_of_singleton_sigma ?_
    rintro ⟨k, q⟩
    unfold unlabelledConformallyFlatPoissonLaw
    rw [unlabelledPoissonOrderTableLaw_singleton, unlabelledPoissonOrderTableLaw_singleton]
    change ENNReal.ofReal (poissonWeight r' V₁ k) *
        unlabelledConformallyFlatOrderTableLaw Ω₁ k {q} =
      ENNReal.ofReal (poissonWeight r' V₂ k) *
        unlabelledConformallyFlatOrderTableLaw Ω₂ k {q}
    rw [hV]
    by_cases hV0 : V₂ = 0
    · cases k with
      | zero =>
        have : IsProbabilityMeasure
            (RandomOrderGeometryRecovery.conformallyFlatOrderTableLaw Ω₁ 0) :=
          isProbabilityMeasure_map_finZero _ _
        have : IsProbabilityMeasure
            (RandomOrderGeometryRecovery.conformallyFlatOrderTableLaw Ω₂ 0) :=
          isProbabilityMeasure_map_finZero _ _
        have : IsProbabilityMeasure (unlabelledConformallyFlatOrderTableLaw Ω₁ 0) :=
          prob_map (measurable_forgetLabels 0)
        have : IsProbabilityMeasure (unlabelledConformallyFlatOrderTableLaw Ω₂ 0) :=
          prob_map (measurable_forgetLabels 0)
        have hsub : Subsingleton (UnlabelledOrderTable 0) :=
          ⟨fun a b => Quotient.inductionOn₂ a b fun x y => by
            rw [Subsingleton.elim x y]⟩
        have h0 : unlabelledConformallyFlatOrderTableLaw Ω₁ 0 =
            unlabelledConformallyFlatOrderTableLaw Ω₂ 0 :=
          measure_eq_of_isProbabilityMeasure_subsingleton q
        rw [h0]
      | succ n =>
        simp [hV0, poissonWeight]
    · have hV₂_pos : 0 < V₂ := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hV0)
      have hq := congrArg
        (fun m : Measure (Σ j : ℕ, UnlabelledOrderTable j) => m {⟨k, q⟩}) heq
      unfold unlabelledConformallyFlatPoissonLaw at hq
      rw [unlabelledPoissonOrderTableLaw_singleton, unlabelledPoissonOrderTableLaw_singleton] at hq
      change ENNReal.ofReal (poissonWeight r V₁ k) *
          unlabelledConformallyFlatOrderTableLaw Ω₁ k {q} =
        ENNReal.ofReal (poissonWeight r V₂ k) *
          unlabelledConformallyFlatOrderTableLaw Ω₂ k {q} at hq
      rw [hV] at hq
      have hlaw_q : unlabelledConformallyFlatOrderTableLaw Ω₁ k {q} =
          unlabelledConformallyFlatOrderTableLaw Ω₂ k {q} :=
        (ENNReal.mul_right_inj
          (ENNReal.ofReal_pos.2 (poissonWeight_pos hr hV₂_pos k)).ne' ENNReal.ofReal_ne_top).1 hq
      rw [hlaw_q]
  exact ⟨himp hρ hρ', himp hρ' hρ⟩

end GeometryRecovery

section ControlsAndWitnesses

theorem fixed_k_unlabelled_not_enough_for_isometry :
    let Ω₁ : MinkowskiSpace → ℝ := fun x => Real.exp (-(∑ i : Fin 4, (x i) ^ 2))
    let Ω₂ : MinkowskiSpace → ℝ := fun x => 2 * Ω₁ x
    (∀ x, 0 < Ω₁ x) ∧ (∀ y, 0 < Ω₂ y) ∧
    Continuous Ω₁ ∧ Continuous Ω₂ ∧
    CurvedVolumeMetricRecovery.lorentzianVolume
      (fun x => Ω₁ x • CurvedNullToTensor.minkowskiMat) Set.univ < ⊤ ∧
    CurvedVolumeMetricRecovery.lorentzianVolume
      (fun y => Ω₂ y • CurvedNullToTensor.minkowskiMat) Set.univ < ⊤ ∧
    (∀ k : ℕ, unlabelledConformallyFlatOrderTableLaw Ω₁ k =
      unlabelledConformallyFlatOrderTableLaw Ω₂ k) ∧
    CurvedVolumeMetricRecovery.lorentzianVolume
      (fun y => Ω₂ y • CurvedNullToTensor.minkowskiMat) Set.univ =
      ENNReal.ofReal 4 * CurvedVolumeMetricRecovery.lorentzianVolume
        (fun x => Ω₁ x • CurvedNullToTensor.minkowskiMat) Set.univ ∧
    CurvedVolumeMetricRecovery.lorentzianVolume
      (fun x => Ω₁ x • CurvedNullToTensor.minkowskiMat) Set.univ ≠
      CurvedVolumeMetricRecovery.lorentzianVolume
        (fun y => Ω₂ y • CurvedNullToTensor.minkowskiMat) Set.univ ∧
    (∀ ρ : ℝ, 0 < ρ →
      unlabelledConformallyFlatPoissonLaw ρ Ω₁ ≠ unlabelledConformallyFlatPoissonLaw ρ Ω₂) ∧
    ¬ ∃ f : MinkowskiSpace → MinkowskiSpace,
        Function.Bijective f ∧ ContDiff ℝ ∞ f ∧ IsHomeomorph f ∧
        (∀ x, 0 < fderiv ℝ f x (Pi.single 0 1) 0) ∧
        ∀ x u v,
          Ω₂ (f x) * AlexandrovZeeman.minkowskiInner (fderiv ℝ f x u) (fderiv ℝ f x v) =
            Ω₁ x * AlexandrovZeeman.minkowskiInner u v := by
  intro Ω₁ Ω₂
  obtain ⟨hΩ₁, hΩ₂, hΩ₁_cont, hΩ₂_cont, hfin₁, hfin₂, hlaw, hV_ne, hno_iso⟩ :=
    RandomOrderGeometryRecovery.conformallyFlat_4d_homothety_not_isometry_control
  have hunlab : ∀ k : ℕ, unlabelledConformallyFlatOrderTableLaw Ω₁ k =
      unlabelledConformallyFlatOrderTableLaw Ω₂ k :=
    fun k => congrArg unlabelledOrderTableLaw (hlaw k)
  have hV₂_eq : CurvedVolumeMetricRecovery.lorentzianVolume
        (fun y => Ω₂ y • CurvedNullToTensor.minkowskiMat) Set.univ =
      ENNReal.ofReal 4 * CurvedVolumeMetricRecovery.lorentzianVolume
        (fun x => Ω₁ x • CurvedNullToTensor.minkowskiMat) Set.univ := by
    unfold CurvedVolumeMetricRecovery.lorentzianVolume
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_congr_fun MeasurableSet.univ fun x _ => ?_
    rw [volDensity_conformal4 (hΩ₂ x), volDensity_conformal4 (hΩ₁ x)]
    dsimp only [Ω₂]
    rw [mul_pow, ENNReal.ofReal_mul (by norm_num)]
    norm_num
  have hpois_ne : ∀ ρ : ℝ, 0 < ρ →
      unlabelledConformallyFlatPoissonLaw ρ Ω₁ ≠ unlabelledConformallyFlatPoissonLaw ρ Ω₂ :=
    fun ρ hρ heq =>
      hV_ne (conformallyFlat_volume_eq_of_unlabelled_poissonSprinkling_eq hρ hfin₁ hfin₂ heq)
  exact ⟨hΩ₁, hΩ₂, hΩ₁_cont, hΩ₂_cont, hfin₁, hfin₂, hunlab, hV₂_eq, hV_ne, hpois_ne, hno_iso⟩

theorem plane_unlabelled_poissonSprinkling_not_affine :
    ∃ μ ν : Measure (ℝ × ℝ),
      IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
      Measure.IsOpenPosMeasure μ ∧ Measure.IsOpenPosMeasure ν ∧
      μ ≪ volume ∧ ν ≪ volume ∧
      μ Set.univ = ν Set.univ ∧
      (∀ ρ : ℝ, 0 < ρ →
        unlabelledPlanePoissonLaw ρ μ = unlabelledPlanePoissonLaw ρ ν ∧
        labelledPlanePoissonLaw ρ μ = labelledPlanePoissonLaw ρ ν) ∧
      ¬ ∃ (F : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ) (a : ℝ × ℝ),
        ν = μ.map (fun z => F z + a) := by
  obtain ⟨μ, ν, hμ_prob, hν_prob, hμ_open, hν_open, hμ_ac, hν_ac, hlaw, hno_aff⟩ :=
    RandomOrderGeometryRecovery.plane_random_order_not_affine_absolutely_continuous
  have hvol : μ Set.univ = ν Set.univ := by rw [hμ_prob.measure_univ, hν_prob.measure_univ]
  have hnormμ : normalizeMeasure μ = μ := by
    unfold normalizeMeasure
    rw [hμ_prob.measure_univ, inv_one, one_smul]
  have hnormν : normalizeMeasure ν = ν := by
    unfold normalizeMeasure
    rw [hν_prob.measure_univ, inv_one, one_smul]
  refine ⟨μ, ν, hμ_prob, hν_prob, hμ_open, hν_open, hμ_ac, hν_ac, hvol, fun ρ _ => ?_, hno_aff⟩
  have hlab : labelledPlanePoissonLaw ρ μ = labelledPlanePoissonLaw ρ ν := by
    have hlaw_fun : RandomOrderGeometryRecovery.planeOrderTableLaw μ =
        RandomOrderGeometryRecovery.planeOrderTableLaw ν := funext hlaw
    unfold labelledPlanePoissonLaw
    rw [hvol, hnormμ, hnormν, hlaw_fun]
  exact ⟨congrArg (Measure.map forgetSigmaLabels) hlab, hlab⟩

theorem zero_density_poissonSprinkling_collapses_control :
    let Ω₁ : MinkowskiSpace → ℝ := fun x => Real.exp (-(∑ i : Fin 4, (x i) ^ 2))
    let Ω₂ : MinkowskiSpace → ℝ := fun x => 2 * Ω₁ x
    CurvedVolumeMetricRecovery.lorentzianVolume
      (fun x => Ω₁ x • CurvedNullToTensor.minkowskiMat) Set.univ ≠
      CurvedVolumeMetricRecovery.lorentzianVolume
        (fun y => Ω₂ y • CurvedNullToTensor.minkowskiMat) Set.univ ∧
    unlabelledConformallyFlatPoissonLaw 0 Ω₁ = unlabelledConformallyFlatPoissonLaw 0 Ω₂ := by
  intro Ω₁ Ω₂
  obtain ⟨-, -, -, -, -, -, -, hV_ne, -⟩ :=
    RandomOrderGeometryRecovery.conformallyFlat_4d_homothety_not_isometry_control
  refine ⟨hV_ne, measure_ext_of_singleton_sigma ?_⟩
  rintro ⟨k, q⟩
  unfold unlabelledConformallyFlatPoissonLaw
  rw [unlabelledPoissonOrderTableLaw_singleton, unlabelledPoissonOrderTableLaw_singleton]
  cases k with
  | zero =>
    have : IsProbabilityMeasure
        (RandomOrderGeometryRecovery.conformallyFlatOrderTableLaw Ω₁ 0) :=
      isProbabilityMeasure_map_finZero _ _
    have : IsProbabilityMeasure
        (RandomOrderGeometryRecovery.conformallyFlatOrderTableLaw Ω₂ 0) :=
      isProbabilityMeasure_map_finZero _ _
    have : IsProbabilityMeasure
        (unlabelledOrderTableLaw
          (RandomOrderGeometryRecovery.conformallyFlatOrderTableLaw Ω₁ 0)) :=
      prob_map (measurable_forgetLabels 0)
    have : IsProbabilityMeasure
        (unlabelledOrderTableLaw
          (RandomOrderGeometryRecovery.conformallyFlatOrderTableLaw Ω₂ 0)) :=
      prob_map (measurable_forgetLabels 0)
    have hsub : Subsingleton (UnlabelledOrderTable 0) :=
      ⟨fun a b => Quotient.inductionOn₂ a b fun x y => by rw [Subsingleton.elim x y]⟩
    have h0 : unlabelledOrderTableLaw
          (RandomOrderGeometryRecovery.conformallyFlatOrderTableLaw Ω₁ 0) =
        unlabelledOrderTableLaw
          (RandomOrderGeometryRecovery.conformallyFlatOrderTableLaw Ω₂ 0) :=
      measure_eq_of_isProbabilityMeasure_subsingleton q
    simp [poissonWeight, h0]
  | succ n =>
    simp [poissonWeight]

theorem conformallyFlat_poissonSprinkling_recovery_witness {ρ : ℝ} (hρ : 0 < ρ) :
    let Ω₁ : MinkowskiSpace → ℝ := fun x => Real.exp (-(∑ i : Fin 4, (x i) ^ 2))
    let Λ := (AlexandrovZeeman.boost01_isOrthochronousLorentz 1).toLinearEquiv
    let f : MinkowskiSpace → MinkowskiSpace := fun x => (2 : ℝ) • Λ x + ![1, 2, 3, 4]
    let fInv : MinkowskiSpace → MinkowskiSpace := fun y => Λ.symm ((2 : ℝ)⁻¹ • (y - ![1, 2, 3, 4]))
    let Ω₂ : MinkowskiSpace → ℝ := fun y => (1 / 4 : ℝ) * Ω₁ (fInv y)
    (∀ x, 0 < Ω₁ x) ∧ (∀ y, 0 < Ω₂ y) ∧
    Continuous Ω₁ ∧ Continuous Ω₂ ∧
    Ω₁ 0 ≠ Ω₁ (Pi.single 0 1) ∧ Ω₁ ≠ Ω₂ ∧
    CurvedVolumeMetricRecovery.lorentzianVolume
      (fun x => Ω₁ x • CurvedNullToTensor.minkowskiMat) Set.univ < ⊤ ∧
    CurvedVolumeMetricRecovery.lorentzianVolume
      (fun y => Ω₂ y • CurvedNullToTensor.minkowskiMat) Set.univ < ⊤ ∧
    IsProbabilityMeasure (unlabelledConformallyFlatPoissonLaw ρ Ω₁) ∧
    IsProbabilityMeasure (unlabelledConformallyFlatPoissonLaw ρ Ω₂) ∧
    (∀ k : ℕ, 0 < ((unlabelledConformallyFlatPoissonLaw ρ Ω₁).map Sigma.fst) {k}) ∧
    unlabelledConformallyFlatPoissonLaw ρ Ω₁ = unlabelledConformallyFlatPoissonLaw ρ Ω₂ ∧
    labelledConformallyFlatPoissonLaw ρ Ω₁ = labelledConformallyFlatPoissonLaw ρ Ω₂ ∧
    Function.Bijective f ∧ ContDiff ℝ ∞ f ∧ IsHomeomorph f ∧
    (∀ x, 0 < fderiv ℝ f x (Pi.single 0 1) 0) ∧
    (∀ x u v,
      Ω₂ (f x) * AlexandrovZeeman.minkowskiInner (fderiv ℝ f x u) (fderiv ℝ f x v) =
        Ω₁ x * AlexandrovZeeman.minkowskiInner u v) ∧
    (∀ x, (2 : ℝ) ^ 2 * Ω₂ ((2 : ℝ) • AlexandrovZeeman.boost01 1 x + ![1, 2, 3, 4]) = Ω₁ x) ∧
    (¬ ∃ g : MinkowskiSpace → MinkowskiSpace, ∀ x, Ω₂ (g x) = Ω₁ x) := by
  intro Ω₁ Λ f fInv Ω₂
  obtain ⟨hΩ₁, hΩ₂, hΩ₁_cont, hΩ₂_cont, hΩ₁_nc, hΩ_ne, hfin₁, hveq, hlaw, hbij, hsmooth, hhomeo,
    hfut, hiso⟩ := RandomOrderGeometryRecovery.conformallyFlat_4d_random_order_isometry_witness
  have hfin₂ : CurvedVolumeMetricRecovery.lorentzianVolume
      (fun y => Ω₂ y • CurvedNullToTensor.minkowskiMat) Set.univ < ⊤ := hveq ▸ hfin₁
  have hprob₁_k : ∀ k : ℕ,
      IsProbabilityMeasure (RandomOrderGeometryRecovery.conformallyFlatOrderTableLaw Ω₁ k) := by
    intro k
    have := normalizedLorentzianMeasure_isProbability hΩ₁_cont hΩ₁ hfin₁
    exact prob_map (measurable_curvedChronologicalOrderTable hΩ₁)
  have hprob₂_k : ∀ k : ℕ,
      IsProbabilityMeasure (RandomOrderGeometryRecovery.conformallyFlatOrderTableLaw Ω₂ k) := by
    intro k
    have := normalizedLorentzianMeasure_isProbability hΩ₂_cont hΩ₂ hfin₂
    exact prob_map (measurable_curvedChronologicalOrderTable hΩ₂)
  have hprob₁ : IsProbabilityMeasure (unlabelledConformallyFlatPoissonLaw ρ Ω₁) :=
    unlabelledPoissonOrderTableLaw_isProbabilityMeasure hρ.le ENNReal.toReal_nonneg hprob₁_k
  have hprob₂ : IsProbabilityMeasure (unlabelledConformallyFlatPoissonLaw ρ Ω₂) :=
    unlabelledPoissonOrderTableLaw_isProbabilityMeasure hρ.le ENNReal.toReal_nonneg hprob₂_k
  have hV₁_real_pos : 0 < (CurvedVolumeMetricRecovery.lorentzianVolume
      (fun x => Ω₁ x • CurvedNullToTensor.minkowskiMat) Set.univ).toReal :=
    ENNReal.toReal_pos (lorentzianVolume_univ_pos hΩ₁_cont hΩ₁).ne' hfin₁.ne
  have hcard_pos : ∀ k : ℕ,
      0 < ((unlabelledConformallyFlatPoissonLaw ρ Ω₁).map Sigma.fst) {k} := by
    intro k
    unfold unlabelledConformallyFlatPoissonLaw
    rw [unlabelledPoissonOrderTableLaw_map_fst hρ.le ENNReal.toReal_nonneg hprob₁_k,
      ProbabilityTheory.poissonMeasure_singleton,
      Real.coe_toNNReal _ (mul_nonneg hρ.le ENNReal.toReal_nonneg)]
    exact ENNReal.ofReal_pos.2 (poissonWeight_pos hρ hV₁_real_pos k)
  have hlab_eq : labelledConformallyFlatPoissonLaw ρ Ω₁ =
      labelledConformallyFlatPoissonLaw ρ Ω₂ := by
    have hlaw_fun : RandomOrderGeometryRecovery.conformallyFlatOrderTableLaw Ω₁ =
        RandomOrderGeometryRecovery.conformallyFlatOrderTableLaw Ω₂ := funext hlaw
    unfold labelledConformallyFlatPoissonLaw
    rw [hveq, hlaw_fun]
  have hunlab_eq : unlabelledConformallyFlatPoissonLaw ρ Ω₁ =
      unlabelledConformallyFlatPoissonLaw ρ Ω₂ :=
    congrArg (Measure.map forgetSigmaLabels) hlab_eq
  have hscale : ∀ x,
      (2 : ℝ) ^ 2 * Ω₂ ((2 : ℝ) • AlexandrovZeeman.boost01 1 x + ![1, 2, 3, 4]) = Ω₁ x := by
    intro x
    have hinv : fInv ((2 : ℝ) • AlexandrovZeeman.boost01 1 x + ![1, 2, 3, 4]) = x := by
      dsimp only [fInv]
      rw [add_sub_cancel_right, inv_smul_smul₀ (by norm_num : (2 : ℝ) ≠ 0)]
      exact Λ.symm_apply_apply x
    dsimp only [Ω₂]
    rw [hinv]
    ring
  have hno_pure : ¬ ∃ g : MinkowskiSpace → MinkowskiSpace, ∀ x, Ω₂ (g x) = Ω₁ x := by
    rintro ⟨g, hg⟩
    have h0 := hg 0
    have hle : Ω₁ (fInv (g 0)) ≤ 1 := by
      dsimp only [Ω₁]
      exact Real.exp_le_one_iff.2 (neg_nonpos.2 (Finset.sum_nonneg fun _ _ => sq_nonneg _))
    have h1 : Ω₁ 0 = 1 := by simp [Ω₁]
    dsimp only [Ω₂] at h0
    linarith
  exact ⟨hΩ₁, hΩ₂, hΩ₁_cont, hΩ₂_cont, hΩ₁_nc, hΩ_ne, hfin₁, hfin₂, hprob₁, hprob₂,
    hcard_pos, hunlab_eq, hlab_eq, hbij, hsmooth, hhomeo, hfut, hiso, hscale, hno_pure⟩

theorem minkowski_poissonSprinkling_recovery_witness {ρ : ℝ} (hρ : 0 < ρ) :
    let μ₀ : Measure MinkowskiSpace :=
      Measure.pi fun _ : Fin 4 => ProbabilityTheory.gaussianReal 0 1
    let μ : Measure MinkowskiSpace := (3 : ℝ≥0∞) • μ₀
    let f : MinkowskiSpace → MinkowskiSpace :=
      fun x => (2 : ℝ) • AlexandrovZeeman.boost01 1 x + ![1, 2, 3, 4]
    let ν : Measure MinkowskiSpace := μ.map f
    IsFiniteMeasure μ ∧ IsFiniteMeasure ν ∧
    Measure.IsOpenPosMeasure μ ∧ Measure.IsOpenPosMeasure ν ∧
    μ Set.univ = 3 ∧ ν Set.univ = 3 ∧ μ ≠ ν ∧
    IsProbabilityMeasure (unlabelledMinkowskiPoissonLaw ρ μ) ∧
    (∀ k : ℕ, 0 < ((unlabelledMinkowskiPoissonLaw ρ μ).map Sigma.fst) {k}) ∧
    unlabelledMinkowskiPoissonLaw ρ μ = unlabelledMinkowskiPoissonLaw ρ ν ∧
    (∃ c : ℝ, 0 < c ∧ ∃ L : MinkowskiSpace →ₗ[ℝ] MinkowskiSpace,
      LCQFT.IsOrthochronousLorentz L ∧ ∃ a : MinkowskiSpace,
        ν = μ.map (fun x => c • L x + a)) := by
  intro μ₀ μ f ν
  obtain ⟨hμ₀_prob, hν₀_prob, hμ₀_open, hν₀_open, hne₀, -, ⟨c, hc, L, hL, a, hmap₀⟩⟩ :=
    RandomOrderGeometryRecovery.flat_4d_random_order_recovery_witness
  have hf_meas : Measurable f :=
    ((LinearMap.continuous_of_finiteDimensional
      ((2 : ℝ) • AlexandrovZeeman.boost01 1)).add continuous_const).measurable
  have hμ_univ : μ Set.univ = 3 := by
    dsimp only [μ]
    rw [smul_apply, smul_eq_mul, hμ₀_prob.measure_univ, mul_one]
  have hν_univ : ν Set.univ = 3 := by
    dsimp only [ν]
    rw [Measure.map_apply hf_meas MeasurableSet.univ, Set.preimage_univ, hμ_univ]
  have hμ_fin : IsFiniteMeasure μ := ⟨by rw [hμ_univ]; norm_num⟩
  have hν_fin : IsFiniteMeasure ν := ⟨by rw [hν_univ]; norm_num⟩
  have hμ_open : Measure.IsOpenPosMeasure μ :=
    Measure.isOpenPosMeasure_smul μ₀ (by norm_num)
  have hν_eq_smul : ν = (3 : ℝ≥0∞) • (μ₀.map f) := by
    dsimp only [ν, μ]
    rw [Measure.map_smul _ hf_meas.aemeasurable]
  have hν_open : Measure.IsOpenPosMeasure ν := by
    rw [hν_eq_smul]
    exact Measure.isOpenPosMeasure_smul (μ₀.map f) (by norm_num)
  have hnormμ : normalizeMeasure μ = μ₀ := by
    unfold normalizeMeasure
    dsimp only [μ]
    rw [hμ_univ, smul_smul, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_smul]
  have hnormν : normalizeMeasure ν = μ₀.map f := by
    unfold normalizeMeasure
    rw [hν_univ, hν_eq_smul, smul_smul,
      ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_smul]
  have hne : μ ≠ ν := by
    intro heq
    have h1 := congrArg normalizeMeasure heq
    rw [hnormμ, hnormν] at h1
    exact hne₀ h1
  have hprob_k : ∀ k : ℕ,
      IsProbabilityMeasure
        (RandomOrderGeometryRecovery.causalOrderTableLaw (normalizeMeasure μ) k) := by
    intro k
    rw [hnormμ]
    exact prob_map measurable_causalOrderTable
  have hprob : IsProbabilityMeasure (unlabelledMinkowskiPoissonLaw ρ μ) :=
    unlabelledPoissonOrderTableLaw_isProbabilityMeasure hρ.le ENNReal.toReal_nonneg hprob_k
  have hμ_real_pos : 0 < (μ Set.univ).toReal := by
    rw [hμ_univ]
    norm_num
  have hcard_pos : ∀ k : ℕ, 0 < ((unlabelledMinkowskiPoissonLaw ρ μ).map Sigma.fst) {k} := by
    intro k
    unfold unlabelledMinkowskiPoissonLaw
    rw [unlabelledPoissonOrderTableLaw_map_fst hρ.le ENNReal.toReal_nonneg hprob_k,
      ProbabilityTheory.poissonMeasure_singleton,
      Real.coe_toNNReal _ (mul_nonneg hρ.le ENNReal.toReal_nonneg)]
    exact ENNReal.ofReal_pos.2 (poissonWeight_pos hρ hμ_real_pos k)
  have hld : ∃ c' : ℝ, 0 < c' ∧ ∃ L' : MinkowskiSpace →ₗ[ℝ] MinkowskiSpace,
      LCQFT.IsOrthochronousLorentz L' ∧ ∃ a' : MinkowskiSpace,
        ν = μ.map (fun x => c' • L' x + a') := by
    have hL_meas : Measurable (fun x : MinkowskiSpace => c • L x + a) :=
      ((LinearMap.continuous_of_finiteDimensional (c • L)).add continuous_const).measurable
    refine ⟨c, hc, L, hL, a, ?_⟩
    rw [hν_eq_smul, hmap₀]
    dsimp only [μ]
    rw [Measure.map_smul _ hL_meas.aemeasurable]
  have hunlab_eq : unlabelledMinkowskiPoissonLaw ρ μ = unlabelledMinkowskiPoissonLaw ρ ν :=
    (minkowski_unlabelled_poissonSprinkling_iff_lorentz_dilation hρ).2 hld
  exact ⟨hμ_fin, hν_fin, hμ_open, hν_open, hμ_univ, hν_univ, hne, hprob, hcard_pos,
    hunlab_eq, hld⟩

end ControlsAndWitnesses

assert_no_sorry poissonWeight_nonneg
assert_no_sorry poissonWeight_pos
assert_no_sorry poissonWeight_zero
assert_no_sorry hasSum_poissonWeight
assert_no_sorry tsum_poissonWeight
assert_no_sorry relabelOrderTable_one
assert_no_sorry relabelOrderTable_mul
assert_no_sorry forgetLabels_not_injective_two
assert_no_sorry orderTableLaw_permInvariant
assert_no_sorry causalOrderTableLaw_permInvariant
assert_no_sorry conformallyFlatOrderTableLaw_permInvariant
assert_no_sorry planeOrderTableLaw_permInvariant
assert_no_sorry unlabelledOrderTableLaw_singleton_eq_orbitCard_mul
assert_no_sorry unlabelledOrderTableLaw_eq_iff_of_permInvariant
assert_no_sorry unlabelledCausalOrderTableLaw_eq_iff_labelled
assert_no_sorry unlabelledConformallyFlatOrderTableLaw_eq_iff_labelled
assert_no_sorry poissonOrderTableLaw_singleton
assert_no_sorry unlabelledPoissonOrderTableLaw_singleton
assert_no_sorry poissonOrderTableLaw_isProbabilityMeasure
assert_no_sorry unlabelledPoissonOrderTableLaw_isProbabilityMeasure
assert_no_sorry unlabelledPoissonOrderTableLaw_map_fst
assert_no_sorry finiteVolumeLaw_map_sampleOrderTable_eq
assert_no_sorry finiteVolumeLaw_map_unlabelledOrderTable_eq
assert_no_sorry conformallyFlat_spatialPoisson_eq_unlabelledLaw
assert_no_sorry volume_eq_of_unlabelledPoissonOrderTableLaw_eq
assert_no_sorry poissonOrderTableLaw_eq_iff
assert_no_sorry unlabelledPoissonOrderTableLaw_eq_iff_labelled
assert_no_sorry unlabelledPoissonOrderTableLaw_eq_iff
assert_no_sorry minkowski_volume_eq_of_unlabelled_poissonSprinkling_eq
assert_no_sorry minkowski_unlabelled_poissonSprinkling_iff_lorentz_dilation
assert_no_sorry conformallyFlat_volume_eq_of_unlabelled_poissonSprinkling_eq
assert_no_sorry conformallyFlat_unlabelled_poissonSprinkling_iff_isometry
assert_no_sorry conformallyFlat_unlabelled_poissonSprinkling_iff_lorentz_dilation_isometry
assert_no_sorry conformallyFlat_labelled_poissonSprinkling_iff_isometry
assert_no_sorry conformallyFlat_unlabelled_poissonSprinkling_density_independent
assert_no_sorry fixed_k_unlabelled_not_enough_for_isometry
assert_no_sorry plane_unlabelled_poissonSprinkling_not_affine
assert_no_sorry zero_density_poissonSprinkling_collapses_control
assert_no_sorry conformallyFlat_poissonSprinkling_recovery_witness
assert_no_sorry minkowski_poissonSprinkling_recovery_witness

assert_pure_kernel poissonWeight
assert_pure_kernel relabelOrderTable
assert_pure_kernel OrderTableIso
assert_pure_kernel permSetoid
assert_pure_kernel UnlabelledOrderTable
assert_pure_kernel forgetLabels
assert_pure_kernel forgetSigmaLabels
assert_pure_kernel orderTableOrbitCard
assert_pure_kernel normalizeMeasure
assert_pure_kernel unlabelledOrderTableLaw
assert_pure_kernel unlabelledCausalOrderTableLaw
assert_pure_kernel unlabelledConformallyFlatOrderTableLaw
assert_pure_kernel unlabelledPlaneOrderTableLaw
assert_pure_kernel poissonOrderTableLaw
assert_pure_kernel unlabelledPoissonOrderTableLaw
assert_pure_kernel sampleOrderTable
assert_pure_kernel labelledMinkowskiPoissonLaw
assert_pure_kernel unlabelledMinkowskiPoissonLaw
assert_pure_kernel labelledConformallyFlatPoissonLaw
assert_pure_kernel unlabelledConformallyFlatPoissonLaw
assert_pure_kernel labelledPlanePoissonLaw
assert_pure_kernel unlabelledPlanePoissonLaw
assert_pure_kernel poissonWeight_nonneg
assert_pure_kernel poissonWeight_pos
assert_pure_kernel poissonWeight_zero
assert_pure_kernel hasSum_poissonWeight
assert_pure_kernel tsum_poissonWeight
assert_pure_kernel relabelOrderTable_one
assert_pure_kernel relabelOrderTable_mul
assert_pure_kernel forgetLabels_not_injective_two
assert_pure_kernel orderTableLaw_permInvariant
assert_pure_kernel causalOrderTableLaw_permInvariant
assert_pure_kernel conformallyFlatOrderTableLaw_permInvariant
assert_pure_kernel planeOrderTableLaw_permInvariant
assert_pure_kernel unlabelledOrderTableLaw_singleton_eq_orbitCard_mul
assert_pure_kernel unlabelledOrderTableLaw_eq_iff_of_permInvariant
assert_pure_kernel unlabelledCausalOrderTableLaw_eq_iff_labelled
assert_pure_kernel unlabelledConformallyFlatOrderTableLaw_eq_iff_labelled
assert_pure_kernel poissonOrderTableLaw_singleton
assert_pure_kernel unlabelledPoissonOrderTableLaw_singleton
assert_pure_kernel poissonOrderTableLaw_isProbabilityMeasure
assert_pure_kernel unlabelledPoissonOrderTableLaw_isProbabilityMeasure
assert_pure_kernel unlabelledPoissonOrderTableLaw_map_fst
assert_pure_kernel finiteVolumeLaw_map_sampleOrderTable_eq
assert_pure_kernel finiteVolumeLaw_map_unlabelledOrderTable_eq
assert_pure_kernel conformallyFlat_spatialPoisson_eq_unlabelledLaw
assert_pure_kernel volume_eq_of_unlabelledPoissonOrderTableLaw_eq
assert_pure_kernel poissonOrderTableLaw_eq_iff
assert_pure_kernel unlabelledPoissonOrderTableLaw_eq_iff_labelled
assert_pure_kernel unlabelledPoissonOrderTableLaw_eq_iff
assert_pure_kernel minkowski_volume_eq_of_unlabelled_poissonSprinkling_eq
assert_pure_kernel minkowski_unlabelled_poissonSprinkling_iff_lorentz_dilation
assert_pure_kernel conformallyFlat_volume_eq_of_unlabelled_poissonSprinkling_eq
assert_pure_kernel conformallyFlat_unlabelled_poissonSprinkling_iff_isometry
assert_pure_kernel conformallyFlat_unlabelled_poissonSprinkling_iff_lorentz_dilation_isometry
assert_pure_kernel conformallyFlat_labelled_poissonSprinkling_iff_isometry
assert_pure_kernel conformallyFlat_unlabelled_poissonSprinkling_density_independent
assert_pure_kernel fixed_k_unlabelled_not_enough_for_isometry
assert_pure_kernel plane_unlabelled_poissonSprinkling_not_affine
assert_pure_kernel zero_density_poissonSprinkling_collapses_control
assert_pure_kernel conformallyFlat_poissonSprinkling_recovery_witness
assert_pure_kernel minkowski_poissonSprinkling_recovery_witness

assert_statement_coupled unlabelledCausalOrderTableLaw_eq_iff_labelled
  [MinkowskiSpace, RandomOrderGeometryRecovery.causalOrderTableLaw, unlabelledCausalOrderTableLaw]
assert_statement_coupled unlabelledConformallyFlatOrderTableLaw_eq_iff_labelled
  [MinkowskiSpace, RandomOrderGeometryRecovery.conformallyFlatOrderTableLaw,
    unlabelledConformallyFlatOrderTableLaw]
assert_statement_coupled finiteVolumeLaw_map_sampleOrderTable_eq
  [PoissonSpatial.finiteVolumeLaw, poissonOrderTableLaw]
assert_statement_coupled finiteVolumeLaw_map_unlabelledOrderTable_eq
  [PoissonSpatial.finiteVolumeLaw, unlabelledPoissonOrderTableLaw]
assert_statement_coupled conformallyFlat_spatialPoisson_eq_unlabelledLaw
  [PoissonSpatial.finiteVolumeLaw, RandomOrderGeometryRecovery.lorentzianVolumeMeasure,
    RandomOrderGeometryRecovery.curvedChronologicalOrderTable,
    unlabelledConformallyFlatPoissonLaw]
assert_statement_coupled unlabelledPoissonOrderTableLaw_eq_iff
  [unlabelledPoissonOrderTableLaw, relabelOrderTable]
assert_statement_coupled unlabelledPoissonOrderTableLaw_eq_iff_labelled
  [unlabelledPoissonOrderTableLaw, poissonOrderTableLaw, relabelOrderTable]
assert_statement_coupled minkowski_volume_eq_of_unlabelled_poissonSprinkling_eq
  [MinkowskiSpace, unlabelledMinkowskiPoissonLaw]
assert_statement_coupled minkowski_unlabelled_poissonSprinkling_iff_lorentz_dilation
  [MinkowskiSpace, unlabelledMinkowskiPoissonLaw, PhysProof.LCQFT.IsOrthochronousLorentz]
assert_statement_coupled conformallyFlat_volume_eq_of_unlabelled_poissonSprinkling_eq
  [MinkowskiSpace, CurvedVolumeMetricRecovery.lorentzianVolume,
    CurvedNullToTensor.minkowskiMat, unlabelledConformallyFlatPoissonLaw]
assert_statement_coupled conformallyFlat_unlabelled_poissonSprinkling_iff_isometry
  [MinkowskiSpace, CurvedVolumeMetricRecovery.lorentzianVolume,
    CurvedNullToTensor.minkowskiMat, AlexandrovZeeman.minkowskiInner,
    unlabelledConformallyFlatPoissonLaw]
assert_statement_coupled conformallyFlat_unlabelled_poissonSprinkling_iff_lorentz_dilation_isometry
  [MinkowskiSpace, CurvedVolumeMetricRecovery.lorentzianVolume,
    CurvedNullToTensor.minkowskiMat, AlexandrovZeeman.IsOrthochronousLorentz,
    unlabelledConformallyFlatPoissonLaw]
assert_statement_coupled conformallyFlat_labelled_poissonSprinkling_iff_isometry
  [MinkowskiSpace, CurvedVolumeMetricRecovery.lorentzianVolume,
    CurvedNullToTensor.minkowskiMat, AlexandrovZeeman.minkowskiInner,
    labelledConformallyFlatPoissonLaw]
assert_statement_coupled conformallyFlat_unlabelled_poissonSprinkling_density_independent
  [MinkowskiSpace, unlabelledConformallyFlatPoissonLaw]
assert_statement_coupled fixed_k_unlabelled_not_enough_for_isometry
  [MinkowskiSpace, CurvedVolumeMetricRecovery.lorentzianVolume,
    CurvedNullToTensor.minkowskiMat, AlexandrovZeeman.minkowskiInner,
    unlabelledConformallyFlatOrderTableLaw, unlabelledConformallyFlatPoissonLaw]
assert_statement_coupled plane_unlabelled_poissonSprinkling_not_affine
  [unlabelledPlanePoissonLaw, labelledPlanePoissonLaw]
assert_statement_coupled zero_density_poissonSprinkling_collapses_control
  [MinkowskiSpace, CurvedVolumeMetricRecovery.lorentzianVolume,
    CurvedNullToTensor.minkowskiMat, unlabelledConformallyFlatPoissonLaw]
assert_statement_coupled conformallyFlat_poissonSprinkling_recovery_witness
  [MinkowskiSpace, CurvedVolumeMetricRecovery.lorentzianVolume,
    CurvedNullToTensor.minkowskiMat, AlexandrovZeeman.minkowskiInner,
    AlexandrovZeeman.boost01, unlabelledConformallyFlatPoissonLaw,
    labelledConformallyFlatPoissonLaw]
assert_statement_coupled minkowski_poissonSprinkling_recovery_witness
  [MinkowskiSpace, unlabelledMinkowskiPoissonLaw, PhysProof.LCQFT.IsOrthochronousLorentz,
    AlexandrovZeeman.boost01]

end PhysProof.Pregeometry.PoissonSprinklingGeometryRecovery
