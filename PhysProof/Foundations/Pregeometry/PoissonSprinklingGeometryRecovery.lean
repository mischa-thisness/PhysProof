import PhysProof.Linter
import PhysProof.Foundations.Pregeometry.RandomOrderGeometryRecovery
import PhysProof.Foundations.Pregeometry.PoissonSpatial
import PhysProof.Foundations.Metatheory.StatementCoupling
import PhysProof.Util.AssertPureKernel
import Mathlib.Util.AssertNoSorry

/-! Poisson-Sprinkling Geometry Recovery — At any fixed ρ > 0, unlabelled Poisson causal-set laws fix finite-volume 4D Ω·η metrics up to isometry; law-level only, conformally flat ℝ⁴ only, fails 1+1D, Hauptvermutung open. -/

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

section PoissonWeightsAndAction

theorem poissonWeight_nonneg {ρ V : ℝ} (hρ : 0 ≤ ρ) (hV : 0 ≤ V) (k : ℕ) :
    0 ≤ poissonWeight ρ V k := by
  sorry

theorem poissonWeight_pos {ρ V : ℝ} (hρ : 0 < ρ) (hV : 0 < V) (k : ℕ) :
    0 < poissonWeight ρ V k := by
  sorry

theorem poissonWeight_zero (ρ V : ℝ) :
    poissonWeight ρ V 0 = Real.exp (-(ρ * V)) := by
  sorry

theorem hasSum_poissonWeight (ρ V : ℝ) :
    HasSum (poissonWeight ρ V) 1 := by
  sorry

theorem tsum_poissonWeight (ρ V : ℝ) :
    ∑' k : ℕ, poissonWeight ρ V k = 1 := by
  sorry

theorem relabelOrderTable_one {k : ℕ} (T : Fin k → Fin k → Bool) :
    relabelOrderTable 1 T = T := by
  sorry

theorem relabelOrderTable_mul {k : ℕ} (σ τ : Equiv.Perm (Fin k)) (T : Fin k → Fin k → Bool) :
    relabelOrderTable (σ * τ) T = relabelOrderTable σ (relabelOrderTable τ T) := by
  sorry

theorem forgetLabels_not_injective_two :
    ∃ T₁ T₂ : Fin 2 → Fin 2 → Bool, T₁ ≠ T₂ ∧ forgetLabels 2 T₁ = forgetLabels 2 T₂ := by
  sorry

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
  sorry

theorem causalOrderTableLaw_permInvariant
    {μ : Measure MinkowskiSpace} [SigmaFinite μ] (k : ℕ) (σ : Equiv.Perm (Fin k)) :
    (RandomOrderGeometryRecovery.causalOrderTableLaw μ k).map (relabelOrderTable σ) =
      RandomOrderGeometryRecovery.causalOrderTableLaw μ k := by
  sorry

theorem conformallyFlatOrderTableLaw_permInvariant
    {Ω : MinkowskiSpace → ℝ} (hΩ : ∀ x, 0 < Ω x) (k : ℕ) (σ : Equiv.Perm (Fin k)) :
    (RandomOrderGeometryRecovery.conformallyFlatOrderTableLaw Ω k).map (relabelOrderTable σ) =
      RandomOrderGeometryRecovery.conformallyFlatOrderTableLaw Ω k := by
  sorry

theorem planeOrderTableLaw_permInvariant
    {μ : Measure (ℝ × ℝ)} [SigmaFinite μ] (k : ℕ) (σ : Equiv.Perm (Fin k)) :
    (RandomOrderGeometryRecovery.planeOrderTableLaw μ k).map (relabelOrderTable σ) =
      RandomOrderGeometryRecovery.planeOrderTableLaw μ k := by
  sorry

theorem unlabelledOrderTableLaw_singleton_eq_orbitCard_mul {k : ℕ}
    {P : Measure (Fin k → Fin k → Bool)}
    (hinv : ∀ σ : Equiv.Perm (Fin k), P.map (relabelOrderTable σ) = P)
    (T : Fin k → Fin k → Bool) :
    unlabelledOrderTableLaw P {forgetLabels k T} = (orderTableOrbitCard T : ℝ≥0∞) * P {T} := by
  sorry

theorem unlabelledOrderTableLaw_eq_iff_of_permInvariant {k : ℕ}
    {P Q : Measure (Fin k → Fin k → Bool)}
    (hP : ∀ σ : Equiv.Perm (Fin k), P.map (relabelOrderTable σ) = P)
    (hQ : ∀ σ : Equiv.Perm (Fin k), Q.map (relabelOrderTable σ) = Q) :
    unlabelledOrderTableLaw P = unlabelledOrderTableLaw Q ↔ P = Q := by
  sorry

theorem unlabelledOrderTableLaw_eq_iff_labelled
    {μ ν : Measure MinkowskiSpace} [SigmaFinite μ] [SigmaFinite ν] (k : ℕ) :
    unlabelledCausalOrderTableLaw μ k = unlabelledCausalOrderTableLaw ν k ↔
      RandomOrderGeometryRecovery.causalOrderTableLaw μ k =
        RandomOrderGeometryRecovery.causalOrderTableLaw ν k := by
  sorry

theorem unlabelledConformallyFlatOrderTableLaw_eq_iff_labelled
    {Ω₁ Ω₂ : MinkowskiSpace → ℝ}
    (hΩ₁ : ∀ x, 0 < Ω₁ x) (hΩ₂ : ∀ y, 0 < Ω₂ y) (k : ℕ) :
    unlabelledConformallyFlatOrderTableLaw Ω₁ k = unlabelledConformallyFlatOrderTableLaw Ω₂ k ↔
      RandomOrderGeometryRecovery.conformallyFlatOrderTableLaw Ω₁ k =
        RandomOrderGeometryRecovery.conformallyFlatOrderTableLaw Ω₂ k := by
  sorry

end Exchangeability

section PoissonSprinklingLaws

theorem poissonOrderTableLaw_singleton (ρ V : ℝ)
    (L : (k : ℕ) → Measure (Fin k → Fin k → Bool)) (k : ℕ) (T : Fin k → Fin k → Bool) :
    poissonOrderTableLaw ρ V L {⟨k, T⟩} =
      ENNReal.ofReal (poissonWeight ρ V k) * L k {T} := by
  sorry

theorem unlabelledPoissonOrderTableLaw_singleton (ρ V : ℝ)
    (L : (k : ℕ) → Measure (Fin k → Fin k → Bool)) (k : ℕ) (q : UnlabelledOrderTable k) :
    unlabelledPoissonOrderTableLaw ρ V L {⟨k, q⟩} =
      ENNReal.ofReal (poissonWeight ρ V k) * unlabelledOrderTableLaw (L k) {q} := by
  sorry

theorem poissonOrderTableLaw_isProbabilityMeasure {ρ V : ℝ} (hρ : 0 ≤ ρ) (hV : 0 ≤ V)
    {L : (k : ℕ) → Measure (Fin k → Fin k → Bool)} (hL : ∀ k, IsProbabilityMeasure (L k)) :
    IsProbabilityMeasure (poissonOrderTableLaw ρ V L) := by
  sorry

theorem unlabelledPoissonOrderTableLaw_isProbabilityMeasure {ρ V : ℝ} (hρ : 0 ≤ ρ) (hV : 0 ≤ V)
    {L : (k : ℕ) → Measure (Fin k → Fin k → Bool)} (hL : ∀ k, IsProbabilityMeasure (L k)) :
    IsProbabilityMeasure (unlabelledPoissonOrderTableLaw ρ V L) := by
  sorry

theorem unlabelledPoissonOrderTableLaw_map_fst {ρ V : ℝ} (hρ : 0 ≤ ρ) (hV : 0 ≤ V)
    {L : (k : ℕ) → Measure (Fin k → Fin k → Bool)} (hL : ∀ k, IsProbabilityMeasure (L k)) :
    (unlabelledPoissonOrderTableLaw ρ V L).map Sigma.fst =
      ProbabilityTheory.poissonMeasure (Real.toNNReal (ρ * V)) := by
  sorry

theorem finiteVolumeLaw_map_sampleOrderTable_eq {α : Type*} [MeasurableSpace α]
    (ρ : ℝ≥0) (μ : Measure α) [IsFiniteMeasure μ] [NeZero μ]
    (table : ∀ k : ℕ, (Fin k → α) → (Fin k → Fin k → Bool))
    (htable : ∀ k : ℕ, Measurable (table k)) :
    (PoissonSpatial.finiteVolumeLaw ρ μ).map (sampleOrderTable table) =
      poissonOrderTableLaw (ρ : ℝ) (μ Set.univ).toReal
        (fun k => (Measure.pi fun _ : Fin k => normalizeMeasure μ).map (table k)) := by
  sorry

theorem finiteVolumeLaw_map_unlabelledOrderTable_eq {α : Type*} [MeasurableSpace α]
    (ρ : ℝ≥0) (μ : Measure α) [IsFiniteMeasure μ] [NeZero μ]
    (table : ∀ k : ℕ, (Fin k → α) → (Fin k → Fin k → Bool))
    (htable : ∀ k : ℕ, Measurable (table k)) :
    (PoissonSpatial.finiteVolumeLaw ρ μ).map (forgetSigmaLabels ∘ sampleOrderTable table) =
      unlabelledPoissonOrderTableLaw (ρ : ℝ) (μ Set.univ).toReal
        (fun k => (Measure.pi fun _ : Fin k => normalizeMeasure μ).map (table k)) := by
  sorry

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
  sorry

theorem volume_eq_of_unlabelledPoissonOrderTableLaw_eq {ρ V₁ V₂ : ℝ} (hρ : 0 < ρ)
    {L₁ L₂ : (k : ℕ) → Measure (Fin k → Fin k → Bool)}
    (hL₁ : IsProbabilityMeasure (L₁ 0)) (hL₂ : IsProbabilityMeasure (L₂ 0))
    (heq : unlabelledPoissonOrderTableLaw ρ V₁ L₁ = unlabelledPoissonOrderTableLaw ρ V₂ L₂) :
    V₁ = V₂ := by
  sorry

theorem poissonOrderTableLaw_eq_iff {ρ V₁ V₂ : ℝ} (hρ : 0 < ρ) (hV₁ : 0 < V₁)
    {L₁ L₂ : (k : ℕ) → Measure (Fin k → Fin k → Bool)}
    (hL₁ : IsProbabilityMeasure (L₁ 0)) (hL₂ : IsProbabilityMeasure (L₂ 0)) :
    poissonOrderTableLaw ρ V₁ L₁ = poissonOrderTableLaw ρ V₂ L₂ ↔
      V₁ = V₂ ∧ ∀ k : ℕ, L₁ k = L₂ k := by
  sorry

theorem unlabelledPoissonOrderTableLaw_eq_iff {ρ V₁ V₂ : ℝ} (hρ : 0 < ρ) (hV₁ : 0 < V₁)
    {L₁ L₂ : (k : ℕ) → Measure (Fin k → Fin k → Bool)}
    (hL₁ : IsProbabilityMeasure (L₁ 0)) (hL₂ : IsProbabilityMeasure (L₂ 0))
    (hinv₁ : ∀ k σ, (L₁ k).map (relabelOrderTable σ) = L₁ k)
    (hinv₂ : ∀ k σ, (L₂ k).map (relabelOrderTable σ) = L₂ k) :
    unlabelledPoissonOrderTableLaw ρ V₁ L₁ = unlabelledPoissonOrderTableLaw ρ V₂ L₂ ↔
      V₁ = V₂ ∧ ∀ k : ℕ, L₁ k = L₂ k := by
  sorry

theorem unlabelledPoissonOrderTableLaw_eq_iff_labelled {ρ V₁ V₂ : ℝ} (hρ : 0 < ρ) (hV₁ : 0 < V₁)
    {L₁ L₂ : (k : ℕ) → Measure (Fin k → Fin k → Bool)}
    (hL₁ : IsProbabilityMeasure (L₁ 0)) (hL₂ : IsProbabilityMeasure (L₂ 0))
    (hinv₁ : ∀ k σ, (L₁ k).map (relabelOrderTable σ) = L₁ k)
    (hinv₂ : ∀ k σ, (L₂ k).map (relabelOrderTable σ) = L₂ k) :
    unlabelledPoissonOrderTableLaw ρ V₁ L₁ = unlabelledPoissonOrderTableLaw ρ V₂ L₂ ↔
      poissonOrderTableLaw ρ V₁ L₁ = poissonOrderTableLaw ρ V₂ L₂ := by
  sorry

end PoissonSprinklingLaws

section GeometryRecovery

theorem minkowski_volume_eq_of_unlabelled_poissonSprinkling_eq
    {ρ : ℝ} (hρ : 0 < ρ)
    {μ ν : Measure MinkowskiSpace} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (heq : unlabelledMinkowskiPoissonLaw ρ μ = unlabelledMinkowskiPoissonLaw ρ ν) :
    μ Set.univ = ν Set.univ := by
  sorry

theorem minkowski_unlabelled_poissonSprinkling_iff_lorentz_dilation
    {ρ : ℝ} (hρ : 0 < ρ)
    {μ ν : Measure MinkowskiSpace}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    [Measure.IsOpenPosMeasure μ] [Measure.IsOpenPosMeasure ν] :
    unlabelledMinkowskiPoissonLaw ρ μ = unlabelledMinkowskiPoissonLaw ρ ν ↔
      ∃ c : ℝ, 0 < c ∧ ∃ L : MinkowskiSpace →ₗ[ℝ] MinkowskiSpace,
        LCQFT.IsOrthochronousLorentz L ∧ ∃ a : MinkowskiSpace,
          ν = μ.map (fun x => c • L x + a) := by
  sorry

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
  sorry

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
  sorry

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
  sorry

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
  sorry

theorem conformallyFlat_unlabelled_poissonSprinkling_density_independent
    {ρ ρ' : ℝ} (hρ : 0 < ρ) (hρ' : 0 < ρ')
    {Ω₁ Ω₂ : MinkowskiSpace → ℝ}
    (hΩ₁_cont : Continuous Ω₁)
    (hΩ₁ : ∀ x, 0 < Ω₁ x) (hΩ₂ : ∀ y, 0 < Ω₂ y)
    (hfin₁ : CurvedVolumeMetricRecovery.lorentzianVolume
      (fun x => Ω₁ x • CurvedNullToTensor.minkowskiMat) Set.univ < ⊤) :
    unlabelledConformallyFlatPoissonLaw ρ Ω₁ = unlabelledConformallyFlatPoissonLaw ρ Ω₂ ↔
      unlabelledConformallyFlatPoissonLaw ρ' Ω₁ = unlabelledConformallyFlatPoissonLaw ρ' Ω₂ := by
  sorry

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
  sorry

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
  sorry

theorem zero_density_poissonSprinkling_collapses_control :
    let Ω₁ : MinkowskiSpace → ℝ := fun x => Real.exp (-(∑ i : Fin 4, (x i) ^ 2))
    let Ω₂ : MinkowskiSpace → ℝ := fun x => 2 * Ω₁ x
    CurvedVolumeMetricRecovery.lorentzianVolume
      (fun x => Ω₁ x • CurvedNullToTensor.minkowskiMat) Set.univ ≠
      CurvedVolumeMetricRecovery.lorentzianVolume
        (fun y => Ω₂ y • CurvedNullToTensor.minkowskiMat) Set.univ ∧
    unlabelledConformallyFlatPoissonLaw 0 Ω₁ = unlabelledConformallyFlatPoissonLaw 0 Ω₂ := by
  sorry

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
  sorry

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
  sorry

end ControlsAndWitnesses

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

end PhysProof.Pregeometry.PoissonSprinklingGeometryRecovery
