import PhysProof.Foundations.Pregeometry.MyrheimMeyerTwoDimensional
import Mathlib.Probability.CDF
import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Measure.Typeclasses.NoAtoms

/-! Four-event diamond test in two dimensions — Characterizes independent 2D null coordinates via a four-event expectation assuming atomless marginals, with C² mixed log-derivative and fixed 4m i.i.d. Hoeffding bounds (left/right rays). -/

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped unitInterval ENNReal ContDiff

namespace PhysProof.Pregeometry.FourEventDiamondTest

def patternI1 {α : Type*} [LE α] : Set (Fin 4 → α × α) :=
  {v | (v 1).1 ≤ (v 0).1 ∧ (v 1).2 ≤ (v 0).2 ∧ (v 2).1 ≤ (v 0).1 ∧ (v 2).2 ≤ (v 0).2}

def patternI2 {α : Type*} [LE α] : Set (Fin 4 → α × α) :=
  {v | (v 1).1 ≤ (v 0).1 ∧ (v 1).2 ≤ (v 0).2 ∧ (v 2).1 ≤ (v 0).1 ∧ (v 3).2 ≤ (v 0).2}

def patternI3 {α : Type*} [LE α] : Set (Fin 4 → α × α) :=
  {v | (v 2).1 ≤ (v 0).1 ∧ (v 2).2 ≤ (v 1).2 ∧ (v 3).1 ≤ (v 0).1 ∧ (v 3).2 ≤ (v 1).2}

theorem pattern_iff_precedes (v : Fin 4 → I × I) :
    (v ∈ patternI1 ↔
      MyrheimMeyerTwoDimensional.Precedes (MyrheimMeyerTwoDimensional.event (v 1))
        (MyrheimMeyerTwoDimensional.event (v 0)) ∧
      MyrheimMeyerTwoDimensional.Precedes (MyrheimMeyerTwoDimensional.event (v 2))
        (MyrheimMeyerTwoDimensional.event (v 0))) ∧
    (v ∈ patternI2 ↔
      MyrheimMeyerTwoDimensional.Precedes (MyrheimMeyerTwoDimensional.event (v 1))
        (MyrheimMeyerTwoDimensional.event (v 0)) ∧
      (v 2).1 ≤ (v 0).1 ∧ (v 3).2 ≤ (v 0).2) ∧
    (v ∈ patternI3 ↔
      MyrheimMeyerTwoDimensional.Precedes (MyrheimMeyerTwoDimensional.event (v 2))
        (MyrheimMeyerTwoDimensional.event ((v 0).1, (v 1).2)) ∧
      MyrheimMeyerTwoDimensional.Precedes (MyrheimMeyerTwoDimensional.event (v 3))
        (MyrheimMeyerTwoDimensional.event ((v 0).1, (v 1).2))) := by
  simp only [patternI1, patternI2, patternI3, Set.mem_setOf_eq,
    MyrheimMeyerTwoDimensional.event_precedes_iff]
  tauto

def fourEventI1 {α : Type*} [MeasurableSpace α] [LE α] (μ : Measure (α × α)) : ℝ :=
  (Measure.pi fun _ : Fin 4 => μ).real patternI1

def fourEventI2 {α : Type*} [MeasurableSpace α] [LE α] (μ : Measure (α × α)) : ℝ :=
  (Measure.pi fun _ : Fin 4 => μ).real patternI2

def fourEventI3 {α : Type*} [MeasurableSpace α] [LE α] (μ : Measure (α × α)) : ℝ :=
  (Measure.pi fun _ : Fin 4 => μ).real patternI3

def fourEventStat {α : Type*} [MeasurableSpace α] [LE α] (μ : Measure (α × α)) : ℝ :=
  fourEventI1 μ + 2 * fourEventI3 μ - 2 * fourEventI2 μ - 1 / 9

def jointCDF (μ : Measure (I × I)) (p : I × I) : ℝ :=
  μ.real (Set.Iic p.1 ×ˢ Set.Iic p.2)

def rankMap (ν : Measure (ℝ × ℝ)) (p : ℝ × ℝ) : I × I :=
  (⟨ProbabilityTheory.cdf (ν.map Prod.fst) p.1,
      ProbabilityTheory.cdf_nonneg _ _, ProbabilityTheory.cdf_le_one _ _⟩,
   ⟨ProbabilityTheory.cdf (ν.map Prod.snd) p.2,
      ProbabilityTheory.cdf_nonneg _ _, ProbabilityTheory.cdf_le_one _ _⟩)

def rankLaw (ν : Measure (ℝ × ℝ)) : Measure (I × I) :=
  ν.map (rankMap ν)

def lightRayRect (a₁ b₁ a₂ b₂ : ℝ) : Set (ℝ × ℝ) :=
  Set.Icc a₁ b₁ ×ˢ Set.Icc a₂ b₂

def openLightRayRect (a₁ b₁ a₂ b₂ : ℝ) : Set (ℝ × ℝ) :=
  Set.Ioo a₁ b₁ ×ˢ Set.Ioo a₂ b₂

def conformalRectRawMeasure (a₁ b₁ a₂ b₂ : ℝ) (Ω : ℝ × ℝ → ℝ) : Measure (ℝ × ℝ) :=
  ((volume : Measure (ℝ × ℝ)).restrict (lightRayRect a₁ b₁ a₂ b₂)).withDensity
    fun p => ENNReal.ofReal (Ω p)

def conformalRectMeasure (a₁ b₁ a₂ b₂ : ℝ) (Ω : ℝ × ℝ → ℝ) : Measure (ℝ × ℝ) :=
  (conformalRectRawMeasure a₁ b₁ a₂ b₂ Ω Set.univ)⁻¹ •
    conformalRectRawMeasure a₁ b₁ a₂ b₂ Ω

def nullLogMixedDeriv (Ω : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  fderiv ℝ (fun q => fderiv ℝ (fun r => Real.log (Ω r)) q (0, 1)) p (1, 0)

def fourEventScore {α : Type*} [LE α] (v : Fin 4 → α × α) : ℝ :=
  patternI1.indicator (fun _ => (1 : ℝ)) v +
    2 * patternI3.indicator (fun _ => (1 : ℝ)) v -
    2 * patternI2.indicator (fun _ => (1 : ℝ)) v - 1 / 9

def groupSlice {α : Type*} {m : ℕ} (k : Fin m) (s : Fin (4 * m) → α × α) : Fin 4 → α × α :=
  fun j => s ⟨4 * k.1 + j.1, by omega⟩

def fourEventEmpirical {α : Type*} [LE α] (m : ℕ) (s : Fin (4 * m) → α × α) : ℝ :=
  (∑ k : Fin m, fourEventScore (groupSlice k s)) / (m : ℝ)

def diagonalCopula : Measure (I × I) :=
  (volume : Measure I).map fun x => (x, x)

def flatHalfDiamondRegion : Set (ℝ × ℝ) :=
  {p | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ≤ 1}

def flatHalfDiamondMeasure : Measure (ℝ × ℝ) :=
  (2 : ℝ≥0∞) • (volume : Measure (ℝ × ℝ)).restrict flatHalfDiamondRegion

def curvedConformalFactor (p : ℝ × ℝ) : ℝ :=
  1 + p.1 * p.2

def reparametrizedFlatFactor (p : ℝ × ℝ) : ℝ :=
  (1 + p.1) * (1 + p.2)

def atomicProductMeasure : Measure (ℝ × ℝ) :=
  (Measure.dirac (0 : ℝ)).prod (Measure.dirac (0 : ℝ))

private theorem isProbabilityMeasure_of_map_fst {α β : Type*}
    [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure (α × β)} {ν : Measure α} [IsProbabilityMeasure ν]
    (hX : μ.map Prod.fst = ν) : IsProbabilityMeasure μ := by
  refine ⟨?_⟩
  have h := congrArg (fun m : Measure α => m Set.univ) hX
  rw [Measure.map_apply measurable_fst MeasurableSet.univ, Set.preimage_univ] at h
  rw [h, measure_univ]

private theorem isProbabilityMeasure_of_map_snd {α β : Type*}
    [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure (α × β)} {ν : Measure β} [IsProbabilityMeasure ν]
    (hY : μ.map Prod.snd = ν) : IsProbabilityMeasure μ := by
  refine ⟨?_⟩
  have h := congrArg (fun m : Measure β => m Set.univ) hY
  rw [Measure.map_apply measurable_snd MeasurableSet.univ, Set.preimage_univ] at h
  rw [h, measure_univ]

private theorem measurableSet_le_preorder {α : Type*} [Preorder α] [TopologicalSpace α]
    [SecondCountableTopology α] [OrderClosedTopology α] [MeasurableSpace α]
    [OpensMeasurableSpace α] :
    MeasurableSet {p : α × α | p.1 ≤ p.2} :=
  OrderClosedTopology.isClosed_le'.measurableSet

private theorem measurableSet_le_fun {α δ : Type*} [Preorder α] [TopologicalSpace α]
    [SecondCountableTopology α] [OrderClosedTopology α] [MeasurableSpace α]
    [OpensMeasurableSpace α] [MeasurableSpace δ]
    {f g : δ → α} (hf : Measurable f) (hg : Measurable g) :
    MeasurableSet {x : δ | f x ≤ g x} :=
  (hf.prodMk hg) measurableSet_le_preorder

private theorem measurableSet_patternI1 {α : Type*} [Preorder α] [TopologicalSpace α]
    [SecondCountableTopology α] [OrderClosedTopology α] [MeasurableSpace α]
    [OpensMeasurableSpace α] :
    MeasurableSet (patternI1 (α := α)) := by
  have h1 : MeasurableSet {v : Fin 4 → α × α | (v 1).1 ≤ (v 0).1} :=
    measurableSet_le_fun (measurable_fst.comp (measurable_pi_apply 1))
      (measurable_fst.comp (measurable_pi_apply 0))
  have h2 : MeasurableSet {v : Fin 4 → α × α | (v 1).2 ≤ (v 0).2} :=
    measurableSet_le_fun (measurable_snd.comp (measurable_pi_apply 1))
      (measurable_snd.comp (measurable_pi_apply 0))
  have h3 : MeasurableSet {v : Fin 4 → α × α | (v 2).1 ≤ (v 0).1} :=
    measurableSet_le_fun (measurable_fst.comp (measurable_pi_apply 2))
      (measurable_fst.comp (measurable_pi_apply 0))
  have h4 : MeasurableSet {v : Fin 4 → α × α | (v 2).2 ≤ (v 0).2} :=
    measurableSet_le_fun (measurable_snd.comp (measurable_pi_apply 2))
      (measurable_snd.comp (measurable_pi_apply 0))
  exact h1.inter (h2.inter (h3.inter h4))

private theorem measurableSet_patternI2 {α : Type*} [Preorder α] [TopologicalSpace α]
    [SecondCountableTopology α] [OrderClosedTopology α] [MeasurableSpace α]
    [OpensMeasurableSpace α] :
    MeasurableSet (patternI2 (α := α)) := by
  have h1 : MeasurableSet {v : Fin 4 → α × α | (v 1).1 ≤ (v 0).1} :=
    measurableSet_le_fun (measurable_fst.comp (measurable_pi_apply 1))
      (measurable_fst.comp (measurable_pi_apply 0))
  have h2 : MeasurableSet {v : Fin 4 → α × α | (v 1).2 ≤ (v 0).2} :=
    measurableSet_le_fun (measurable_snd.comp (measurable_pi_apply 1))
      (measurable_snd.comp (measurable_pi_apply 0))
  have h3 : MeasurableSet {v : Fin 4 → α × α | (v 2).1 ≤ (v 0).1} :=
    measurableSet_le_fun (measurable_fst.comp (measurable_pi_apply 2))
      (measurable_fst.comp (measurable_pi_apply 0))
  have h4 : MeasurableSet {v : Fin 4 → α × α | (v 3).2 ≤ (v 0).2} :=
    measurableSet_le_fun (measurable_snd.comp (measurable_pi_apply 3))
      (measurable_snd.comp (measurable_pi_apply 0))
  exact h1.inter (h2.inter (h3.inter h4))

private theorem measurableSet_patternI3 {α : Type*} [Preorder α] [TopologicalSpace α]
    [SecondCountableTopology α] [OrderClosedTopology α] [MeasurableSpace α]
    [OpensMeasurableSpace α] :
    MeasurableSet (patternI3 (α := α)) := by
  have h1 : MeasurableSet {v : Fin 4 → α × α | (v 2).1 ≤ (v 0).1} :=
    measurableSet_le_fun (measurable_fst.comp (measurable_pi_apply 2))
      (measurable_fst.comp (measurable_pi_apply 0))
  have h2 : MeasurableSet {v : Fin 4 → α × α | (v 2).2 ≤ (v 1).2} :=
    measurableSet_le_fun (measurable_snd.comp (measurable_pi_apply 2))
      (measurable_snd.comp (measurable_pi_apply 1))
  have h3 : MeasurableSet {v : Fin 4 → α × α | (v 3).1 ≤ (v 0).1} :=
    measurableSet_le_fun (measurable_fst.comp (measurable_pi_apply 3))
      (measurable_fst.comp (measurable_pi_apply 0))
  have h4 : MeasurableSet {v : Fin 4 → α × α | (v 3).2 ≤ (v 1).2} :=
    measurableSet_le_fun (measurable_snd.comp (measurable_pi_apply 3))
      (measurable_snd.comp (measurable_pi_apply 1))
  exact h1.inter (h2.inter (h3.inter h4))

private theorem measurePreserving_fin4 {β : Type*} [MeasurableSpace β]
    (μ : Measure β) [IsProbabilityMeasure μ] :
    MeasurePreserving (fun v : Fin 4 → β => (v 0, v 1, v 2, v 3))
      (Measure.pi fun _ : Fin 4 => μ) (μ.prod (μ.prod (μ.prod μ))) := by
  let e : (Fin 4 → β) ≃ᵐ β × β × β × β :=
    { toFun := fun v => (v 0, v 1, v 2, v 3)
      invFun := fun t => ![t.1, t.2.1, t.2.2.1, t.2.2.2]
      left_inv := fun v => by
        funext i
        fin_cases i <;> rfl
      right_inv := fun ⟨a, b, c, d⟩ => rfl
      measurable_toFun :=
        (measurable_pi_apply 0).prodMk
          ((measurable_pi_apply 1).prodMk
            ((measurable_pi_apply 2).prodMk (measurable_pi_apply 3)))
      measurable_invFun := by
        refine Measurable.of_eval fun i => ?_
        fin_cases i
        · exact measurable_fst
        · exact measurable_fst.comp measurable_snd
        · exact measurable_fst.comp (measurable_snd.comp measurable_snd)
        · exact measurable_snd.comp (measurable_snd.comp measurable_snd) }
  have hsymm : MeasurePreserving e.symm (μ.prod (μ.prod (μ.prod μ)))
      (Measure.pi fun _ : Fin 4 => μ) := by
    refine ⟨e.symm.measurable, (Measure.pi_eq fun s hs => ?_).symm⟩
    rw [e.symm.map_apply]
    have hpre : e.symm ⁻¹' Set.univ.pi s = s 0 ×ˢ (s 1 ×ˢ (s 2 ×ˢ s 3)) := by
      ext ⟨a, b, c, d⟩
      simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_prod]
      constructor
      · intro h
        exact ⟨h 0, h 1, h 2, h 3⟩
      · rintro ⟨h0, h1, h2, h3⟩ i
        fin_cases i
        · exact h0
        · exact h1
        · exact h2
        · exact h3
    rw [hpre, Measure.prod_prod, Measure.prod_prod, Measure.prod_prod, Fin.prod_univ_four]
    ring
  exact hsymm.symm e.symm

private theorem measure_ext_of_Iic_prod {α : Type*} [TopologicalSpace α] [MeasurableSpace α]
    [SecondCountableTopology α] [LinearOrder α] [OrderTopology α] [BorelSpace α]
    {μ ν : Measure (α × α)} [IsFiniteMeasure μ]
    (b : ℕ → α) (hb : ∀ x : α, ∃ n : ℕ, x ≤ b n) (hb_mono : Monotone b)
    (h : ∀ x y : α, μ (Set.Iic x ×ˢ Set.Iic y) = ν (Set.Iic x ×ˢ Set.Iic y)) :
    μ = ν := by
  let C1 : Set (Set α) := Set.range Set.Iic
  have hC1_gen : MeasurableSpace.generateFrom C1 = (inferInstance : MeasurableSpace α) := by
    rw [BorelSpace.measurable_eq (α := α), borel_eq_generateFrom_Iic]
  have hC1_span : IsCountablySpanning C1 := by
    refine ⟨fun n => Set.Iic (b n), fun n => ⟨b n, rfl⟩, ?_⟩
    ext x
    simp only [Set.mem_iUnion, Set.mem_Iic, Set.mem_univ, iff_true]
    exact hb x
  have hC1_pi : IsPiSystem C1 := by
    rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ _
    exact ⟨min x y, by rw [Set.Iic_inter_Iic]⟩
  let C : Set (Set (α × α)) := Set.image2 (· ×ˢ ·) C1 C1
  have hC_gen : (inferInstance : MeasurableSpace (α × α)) = MeasurableSpace.generateFrom C :=
    (generateFrom_eq_prod hC1_gen hC1_gen hC1_span hC1_span).symm
  have hC_pi : IsPiSystem C := hC1_pi.prod hC1_pi
  refine Measure.ext_of_generateFrom_of_iUnion C (fun n => Set.Iic (b n) ×ˢ Set.Iic (b n))
    hC_gen hC_pi ?_ ?_ (fun _ => measure_ne_top μ _) ?_
  · ext ⟨x, y⟩
    simp only [Set.mem_iUnion, Set.mem_prod, Set.mem_Iic, Set.mem_univ, iff_true]
    obtain ⟨n1, hn1⟩ := hb x
    obtain ⟨n2, hn2⟩ := hb y
    exact ⟨max n1 n2, hn1.trans (hb_mono (le_max_left _ _)),
      hn2.trans (hb_mono (le_max_right _ _))⟩
  · intro n
    exact ⟨Set.Iic (b n), ⟨b n, rfl⟩, Set.Iic (b n), ⟨b n, rfl⟩, rfl⟩
  · rintro _ ⟨_, ⟨x, rfl⟩, _, ⟨y, rfl⟩, rfl⟩
    exact h x y

private theorem isOpenPosMeasure_unitInterval :
    Measure.IsOpenPosMeasure (volume : Measure I) where
  open_pos U hU hne := by
    obtain ⟨x, hxU⟩ := hne
    rw [isOpen_induced_iff] at hU
    obtain ⟨V, hV, rfl⟩ := hU
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hV x.val hxU
    let lo : ℝ := max 0 (x.val - r / 2)
    let hi : ℝ := min 1 (x.val + r / 2)
    have hlt : lo < hi := by
      have hx0 : (0 : ℝ) ≤ x.val := x.property.1
      have hx1 : x.val ≤ 1 := x.property.2
      simp only [lo, hi, lt_min_iff, max_lt_iff]
      constructor <;> constructor <;> linarith
    have hsub : Set.Ioo lo hi ⊆ Subtype.val '' (Subtype.val ⁻¹' V : Set I) := by
      intro y hy
      have hyI : y ∈ Set.Icc (0 : ℝ) 1 := by
        constructor
        · exact (le_max_left 0 (x.val - r / 2)).trans hy.1.le
        · exact hy.2.le.trans (min_le_left 1 (x.val + r / 2))
      have hyV : y ∈ V := by
        apply hball
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        have h1 : x.val - r / 2 < y := (le_max_right 0 (x.val - r / 2)).trans_lt hy.1
        have h2 : y < x.val + r / 2 := hy.2.trans_le (min_le_right 1 (x.val + r / 2))
        constructor <;> linarith
      exact ⟨⟨y, hyI⟩, hyV, rfl⟩
    rw [unitInterval.volume_apply]
    have hpos : 0 < (volume : Measure ℝ) (Set.Ioo lo hi) := by
      rw [Real.volume_Ioo]
      exact ENNReal.ofReal_pos.2 (sub_pos.2 hlt)
    exact (hpos.trans_le (measure_mono hsub)).ne'

private theorem jointCDF_mono_fst (μ : Measure (I × I)) [IsFiniteMeasure μ]
    {u₁ u₂ : I} (h : u₁ ≤ u₂) (v : I) :
    jointCDF μ (u₁, v) ≤ jointCDF μ (u₂, v) := by
  unfold jointCDF
  exact measureReal_mono (Set.prod_mono (Set.Iic_subset_Iic.2 h) Subset.rfl)

private theorem jointCDF_mono_snd (μ : Measure (I × I)) [IsFiniteMeasure μ]
    (u : I) {v₁ v₂ : I} (h : v₁ ≤ v₂) :
    jointCDF μ (u, v₁) ≤ jointCDF μ (u, v₂) := by
  unfold jointCDF
  exact measureReal_mono (Set.prod_mono Subset.rfl (Set.Iic_subset_Iic.2 h))

private theorem jointCDF_abs_sub_fst_le (μ : Measure (I × I))
    (hX : μ.map Prod.fst = (volume : Measure I)) (u₁ u₂ v : I) :
    |jointCDF μ (u₁, v) - jointCDF μ (u₂, v)| ≤ |(u₁ : ℝ) - u₂| := by
  have : IsProbabilityMeasure μ := isProbabilityMeasure_of_map_fst hX
  suffices hle : ∀ a b : I, a ≤ b → jointCDF μ (b, v) - jointCDF μ (a, v) ≤ (b : ℝ) - a by
    rcases le_total u₁ u₂ with h | h
    · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (jointCDF_mono_fst μ h v)),
        abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (show (u₁ : ℝ) ≤ u₂ from h))]
      exact hle u₁ u₂ h
    · rw [abs_of_nonneg (sub_nonneg.2 (jointCDF_mono_fst μ h v)),
        abs_of_nonneg (sub_nonneg.2 (show (u₂ : ℝ) ≤ u₁ from h))]
      exact hle u₂ u₁ h
  intro a b hab
  unfold jointCDF
  have hsub : Set.Iic a ×ˢ Set.Iic v ⊆ Set.Iic b ×ˢ Set.Iic v :=
    Set.prod_mono (Set.Iic_subset_Iic.2 hab) Subset.rfl
  rw [← measureReal_sdiff hsub (measurableSet_Iic.prod measurableSet_Iic)]
  have hdiff : (Set.Iic b ×ˢ Set.Iic v) \ (Set.Iic a ×ˢ Set.Iic v) ⊆
      Prod.fst ⁻¹' Set.Ioc a b := by
    rintro ⟨x, y⟩ ⟨⟨hxb, hyv⟩, hnot⟩
    refine ⟨?_, hxb⟩
    by_contra hle_xa
    exact hnot ⟨not_lt.1 hle_xa, hyv⟩
  calc
    μ.real ((Set.Iic b ×ˢ Set.Iic v) \ (Set.Iic a ×ˢ Set.Iic v))
        ≤ μ.real (Prod.fst ⁻¹' Set.Ioc a b) := measureReal_mono hdiff
    _ = (μ.map Prod.fst).real (Set.Ioc a b) :=
          (map_measureReal_apply measurable_fst measurableSet_Ioc).symm
    _ = (volume : Measure I).real (Set.Ioc a b) := by rw [hX]
    _ = (b : ℝ) - a := by
          rw [measureReal_def, unitInterval.volume_Ioc,
            ENNReal.toReal_ofReal (sub_nonneg.2 (show (a : ℝ) ≤ b from hab))]

private theorem jointCDF_abs_sub_snd_le (μ : Measure (I × I))
    (hY : μ.map Prod.snd = (volume : Measure I)) (u v₁ v₂ : I) :
    |jointCDF μ (u, v₁) - jointCDF μ (u, v₂)| ≤ |(v₁ : ℝ) - v₂| := by
  have : IsProbabilityMeasure μ := isProbabilityMeasure_of_map_snd hY
  suffices hle : ∀ a b : I, a ≤ b → jointCDF μ (u, b) - jointCDF μ (u, a) ≤ (b : ℝ) - a by
    rcases le_total v₁ v₂ with h | h
    · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (jointCDF_mono_snd μ u h)),
        abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (show (v₁ : ℝ) ≤ v₂ from h))]
      exact hle v₁ v₂ h
    · rw [abs_of_nonneg (sub_nonneg.2 (jointCDF_mono_snd μ u h)),
        abs_of_nonneg (sub_nonneg.2 (show (v₂ : ℝ) ≤ v₁ from h))]
      exact hle v₂ v₁ h
  intro a b hab
  unfold jointCDF
  have hsub : Set.Iic u ×ˢ Set.Iic a ⊆ Set.Iic u ×ˢ Set.Iic b :=
    Set.prod_mono Subset.rfl (Set.Iic_subset_Iic.2 hab)
  rw [← measureReal_sdiff hsub (measurableSet_Iic.prod measurableSet_Iic)]
  have hdiff : (Set.Iic u ×ˢ Set.Iic b) \ (Set.Iic u ×ˢ Set.Iic a) ⊆
      Prod.snd ⁻¹' Set.Ioc a b := by
    rintro ⟨x, y⟩ ⟨⟨hxu, hyb⟩, hnot⟩
    refine ⟨?_, hyb⟩
    by_contra hle_ya
    exact hnot ⟨hxu, not_lt.1 hle_ya⟩
  calc
    μ.real ((Set.Iic u ×ˢ Set.Iic b) \ (Set.Iic u ×ˢ Set.Iic a))
        ≤ μ.real (Prod.snd ⁻¹' Set.Ioc a b) := measureReal_mono hdiff
    _ = (μ.map Prod.snd).real (Set.Ioc a b) :=
          (map_measureReal_apply measurable_snd measurableSet_Ioc).symm
    _ = (volume : Measure I).real (Set.Ioc a b) := by rw [hY]
    _ = (b : ℝ) - a := by
          rw [measureReal_def, unitInterval.volume_Ioc,
            ENNReal.toReal_ofReal (sub_nonneg.2 (show (a : ℝ) ≤ b from hab))]

private theorem continuous_jointCDF (μ : Measure (I × I))
    (hX : μ.map Prod.fst = (volume : Measure I))
    (hY : μ.map Prod.snd = (volume : Measure I)) :
    Continuous (jointCDF μ) := by
  refine (LipschitzWith.of_dist_le_mul (K := 2) fun p q => ?_).continuous
  rw [Real.dist_eq]
  have htri : |jointCDF μ p - jointCDF μ q| ≤
      |jointCDF μ (p.1, p.2) - jointCDF μ (q.1, p.2)| +
        |jointCDF μ (q.1, p.2) - jointCDF μ (q.1, q.2)| := by
    simpa [sub_add_sub_cancel] using
      abs_add_le (jointCDF μ (p.1, p.2) - jointCDF μ (q.1, p.2))
        (jointCDF μ (q.1, p.2) - jointCDF μ (q.1, q.2))
  have h1 := jointCDF_abs_sub_fst_le μ hX p.1 q.1 p.2
  have h2 := jointCDF_abs_sub_snd_le μ hY q.1 p.2 q.2
  have hd1 : |(p.1 : ℝ) - q.1| ≤ dist p q := by
    rw [← Real.dist_eq, ← Subtype.dist_eq, Prod.dist_eq]
    exact le_max_left _ _
  have hd2 : |(p.2 : ℝ) - q.2| ≤ dist p q := by
    rw [← Real.dist_eq, ← Subtype.dist_eq, Prod.dist_eq]
    exact le_max_right _ _
  norm_num
  linarith

private theorem fourEventI1_eq_integral (μ : Measure (I × I))
    (hX : μ.map Prod.fst = (volume : Measure I))
    (hY : μ.map Prod.snd = (volume : Measure I)) :
    fourEventI1 μ = ∫ p : I × I, jointCDF μ p ^ 2 ∂μ := by
  have : IsProbabilityMeasure μ := isProbabilityMeasure_of_map_fst hX
  let S : Set ((I × I) × (I × I) × (I × I) × (I × I)) :=
    {t | t.2.1.1 ≤ t.1.1 ∧ t.2.1.2 ≤ t.1.2 ∧ t.2.2.1.1 ≤ t.1.1 ∧ t.2.2.1.2 ≤ t.1.2}
  have hS : MeasurableSet S := by
    have h1 : MeasurableSet {t : (I × I) × (I × I) × (I × I) × (I × I) | t.2.1.1 ≤ t.1.1} :=
      measurableSet_le_fun (measurable_fst.comp (measurable_fst.comp measurable_snd))
        (measurable_fst.comp measurable_fst)
    have h2 : MeasurableSet {t : (I × I) × (I × I) × (I × I) × (I × I) | t.2.1.2 ≤ t.1.2} :=
      measurableSet_le_fun (measurable_snd.comp (measurable_fst.comp measurable_snd))
        (measurable_snd.comp measurable_fst)
    have h3 : MeasurableSet {t : (I × I) × (I × I) × (I × I) × (I × I) | t.2.2.1.1 ≤ t.1.1} :=
      measurableSet_le_fun
        (measurable_fst.comp (measurable_fst.comp (measurable_snd.comp measurable_snd)))
        (measurable_fst.comp measurable_fst)
    have h4 : MeasurableSet {t : (I × I) × (I × I) × (I × I) × (I × I) | t.2.2.1.2 ≤ t.1.2} :=
      measurableSet_le_fun
        (measurable_snd.comp (measurable_fst.comp (measurable_snd.comp measurable_snd)))
        (measurable_snd.comp measurable_fst)
    exact h1.inter (h2.inter (h3.inter h4))
  have hpre : patternI1 = (fun v : Fin 4 → I × I => (v 0, v 1, v 2, v 3)) ⁻¹' S := rfl
  have hmeas : (Measure.pi fun _ : Fin 4 => μ) patternI1 =
      ∫⁻ p : I × I, ENNReal.ofReal (jointCDF μ p ^ 2) ∂μ := by
    rw [hpre, (measurePreserving_fin4 μ).measure_preimage hS.nullMeasurableSet]
    rw [Measure.prod_apply hS]
    refine lintegral_congr fun p => ?_
    have hsec : Prod.mk p ⁻¹' S =
        (Set.Iic p.1 ×ˢ Set.Iic p.2) ×ˢ ((Set.Iic p.1 ×ˢ Set.Iic p.2) ×ˢ Set.univ) := by
      ext ⟨v1, v2, v3⟩
      simp only [Set.mem_preimage, Set.mem_prod, Set.mem_Iic, Set.mem_univ,
        Set.mem_ofPred_eq, S, and_true]
      tauto
    rw [hsec, Measure.prod_prod, Measure.prod_prod, measure_univ, mul_one]
    have hfin : μ (Set.Iic p.1 ×ˢ Set.Iic p.2) ≠ ⊤ := measure_ne_top _ _
    rw [jointCDF, sq, ENNReal.ofReal_mul measureReal_nonneg, measureReal_def,
      ENNReal.ofReal_toReal hfin]
  have hcont : Continuous (fun p : I × I => jointCDF μ p ^ 2) :=
    (continuous_jointCDF μ hX hY).pow 2
  rw [fourEventI1, measureReal_def, hmeas,
    ← integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => sq_nonneg _)
      hcont.aestronglyMeasurable]

private theorem fourEventI2_eq_integral (μ : Measure (I × I))
    (hX : μ.map Prod.fst = (volume : Measure I))
    (hY : μ.map Prod.snd = (volume : Measure I)) :
    fourEventI2 μ = ∫ p : I × I, jointCDF μ p * ((p.1 : ℝ) * (p.2 : ℝ)) ∂μ := by
  have : IsProbabilityMeasure μ := isProbabilityMeasure_of_map_fst hX
  let S : Set ((I × I) × (I × I) × (I × I) × (I × I)) :=
    {t | t.2.1.1 ≤ t.1.1 ∧ t.2.1.2 ≤ t.1.2 ∧ t.2.2.1.1 ≤ t.1.1 ∧ t.2.2.2.2 ≤ t.1.2}
  have hS : MeasurableSet S := by
    have h1 : MeasurableSet {t : (I × I) × (I × I) × (I × I) × (I × I) | t.2.1.1 ≤ t.1.1} :=
      measurableSet_le_fun (measurable_fst.comp (measurable_fst.comp measurable_snd))
        (measurable_fst.comp measurable_fst)
    have h2 : MeasurableSet {t : (I × I) × (I × I) × (I × I) × (I × I) | t.2.1.2 ≤ t.1.2} :=
      measurableSet_le_fun (measurable_snd.comp (measurable_fst.comp measurable_snd))
        (measurable_snd.comp measurable_fst)
    have h3 : MeasurableSet {t : (I × I) × (I × I) × (I × I) × (I × I) | t.2.2.1.1 ≤ t.1.1} :=
      measurableSet_le_fun
        (measurable_fst.comp (measurable_fst.comp (measurable_snd.comp measurable_snd)))
        (measurable_fst.comp measurable_fst)
    have h4 : MeasurableSet {t : (I × I) × (I × I) × (I × I) × (I × I) | t.2.2.2.2 ≤ t.1.2} :=
      measurableSet_le_fun
        (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_snd)))
        (measurable_snd.comp measurable_fst)
    exact h1.inter (h2.inter (h3.inter h4))
  have hpre : patternI2 = (fun v : Fin 4 → I × I => (v 0, v 1, v 2, v 3)) ⁻¹' S := rfl
  have hmeas : (Measure.pi fun _ : Fin 4 => μ) patternI2 =
      ∫⁻ p : I × I, ENNReal.ofReal (jointCDF μ p * ((p.1 : ℝ) * (p.2 : ℝ))) ∂μ := by
    rw [hpre, (measurePreserving_fin4 μ).measure_preimage hS.nullMeasurableSet]
    rw [Measure.prod_apply hS]
    refine lintegral_congr fun p => ?_
    have hsec : Prod.mk p ⁻¹' S =
        (Set.Iic p.1 ×ˢ Set.Iic p.2) ×ˢ
          ((Prod.fst ⁻¹' Set.Iic p.1) ×ˢ (Prod.snd ⁻¹' Set.Iic p.2)) := by
      ext ⟨v1, v2, v3⟩
      simp only [Set.mem_preimage, Set.mem_prod, Set.mem_Iic, Set.mem_ofPred_eq, S]
      tauto
    rw [hsec, Measure.prod_prod, Measure.prod_prod]
    have hx : μ (Prod.fst ⁻¹' Set.Iic p.1) = ENNReal.ofReal (p.1 : ℝ) := by
      rw [← Measure.map_apply measurable_fst measurableSet_Iic, hX, unitInterval.volume_Iic]
    have hy : μ (Prod.snd ⁻¹' Set.Iic p.2) = ENNReal.ofReal (p.2 : ℝ) := by
      rw [← Measure.map_apply measurable_snd measurableSet_Iic, hY, unitInterval.volume_Iic]
    rw [hx, hy]
    have hfin : μ (Set.Iic p.1 ×ˢ Set.Iic p.2) ≠ ⊤ := measure_ne_top _ _
    rw [jointCDF, ENNReal.ofReal_mul measureReal_nonneg,
      ENNReal.ofReal_mul p.1.property.1, measureReal_def, ENNReal.ofReal_toReal hfin]
  have hcont : Continuous (fun p : I × I => jointCDF μ p * ((p.1 : ℝ) * (p.2 : ℝ))) :=
    (continuous_jointCDF μ hX hY).mul ((continuous_subtypeVal.comp continuous_fst).mul
      (continuous_subtypeVal.comp continuous_snd))
  have hnn : 0 ≤ᵐ[μ] fun p : I × I => jointCDF μ p * ((p.1 : ℝ) * (p.2 : ℝ)) :=
    ae_of_all _ fun p => mul_nonneg (show 0 ≤ jointCDF μ p from measureReal_nonneg)
      (mul_nonneg p.1.property.1 p.2.property.1)
  rw [fourEventI2, measureReal_def, hmeas,
    ← integral_eq_lintegral_of_nonneg_ae hnn hcont.aestronglyMeasurable]

private theorem fourEventI3_eq_integral (μ : Measure (I × I))
    (hX : μ.map Prod.fst = (volume : Measure I))
    (hY : μ.map Prod.snd = (volume : Measure I)) :
    fourEventI3 μ = ∫ p : I × I, jointCDF μ p ^ 2 ∂(volume : Measure (I × I)) := by
  have : IsProbabilityMeasure μ := isProbabilityMeasure_of_map_fst hX
  let S : Set ((I × I) × (I × I) × (I × I) × (I × I)) :=
    {t | t.2.2.1.1 ≤ t.1.1 ∧ t.2.2.1.2 ≤ t.2.1.2 ∧ t.2.2.2.1 ≤ t.1.1 ∧ t.2.2.2.2 ≤ t.2.1.2}
  have hS : MeasurableSet S := by
    have h1 : MeasurableSet {t : (I × I) × (I × I) × (I × I) × (I × I) | t.2.2.1.1 ≤ t.1.1} :=
      measurableSet_le_fun
        (measurable_fst.comp (measurable_fst.comp (measurable_snd.comp measurable_snd)))
        (measurable_fst.comp measurable_fst)
    have h2 : MeasurableSet {t : (I × I) × (I × I) × (I × I) × (I × I) | t.2.2.1.2 ≤ t.2.1.2} :=
      measurableSet_le_fun
        (measurable_snd.comp (measurable_fst.comp (measurable_snd.comp measurable_snd)))
        (measurable_snd.comp (measurable_fst.comp measurable_snd))
    have h3 : MeasurableSet {t : (I × I) × (I × I) × (I × I) × (I × I) | t.2.2.2.1 ≤ t.1.1} :=
      measurableSet_le_fun
        (measurable_fst.comp (measurable_snd.comp (measurable_snd.comp measurable_snd)))
        (measurable_fst.comp measurable_fst)
    have h4 : MeasurableSet {t : (I × I) × (I × I) × (I × I) × (I × I) | t.2.2.2.2 ≤ t.2.1.2} :=
      measurableSet_le_fun
        (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_snd)))
        (measurable_snd.comp (measurable_fst.comp measurable_snd))
    exact h1.inter (h2.inter (h3.inter h4))
  have hpre : patternI3 = (fun v : Fin 4 → I × I => (v 0, v 1, v 2, v 3)) ⁻¹' S := rfl
  have hcont : Continuous (fun p : I × I => jointCDF μ p ^ 2) :=
    (continuous_jointCDF μ hX hY).pow 2
  have hmeas : (Measure.pi fun _ : Fin 4 => μ) patternI3 =
      ∫⁻ p : I × I, ENNReal.ofReal (jointCDF μ p ^ 2) ∂(volume : Measure (I × I)) := by
    rw [hpre, (measurePreserving_fin4 μ).measure_preimage hS.nullMeasurableSet]
    rw [Measure.prod_apply hS]
    have hstep : ∀ p0 : I × I,
        (μ.prod (μ.prod μ)) (Prod.mk p0 ⁻¹' S) =
          ∫⁻ p1 : I × I, ENNReal.ofReal (jointCDF μ (p0.1, p1.2) ^ 2) ∂μ := by
      intro p0
      have hS0 : MeasurableSet (Prod.mk p0 ⁻¹' S) := hS.preimage measurable_prodMk_left
      rw [Measure.prod_apply hS0]
      refine lintegral_congr fun p1 => ?_
      have hsec : Prod.mk p1 ⁻¹' (Prod.mk p0 ⁻¹' S) =
          (Set.Iic p0.1 ×ˢ Set.Iic p1.2) ×ˢ (Set.Iic p0.1 ×ˢ Set.Iic p1.2) := by
        ext ⟨v2, v3⟩
        simp only [Set.mem_preimage, Set.mem_prod, Set.mem_Iic, Set.mem_ofPred_eq, S]
        tauto
      rw [hsec, Measure.prod_prod]
      have hfin : μ (Set.Iic p0.1 ×ˢ Set.Iic p1.2) ≠ ⊤ := measure_ne_top _ _
      rw [jointCDF, sq, ENNReal.ofReal_mul measureReal_nonneg, measureReal_def,
        ENNReal.ofReal_toReal hfin]
    simp_rw [hstep]
    rw [← lintegral_prod
      (fun q : (I × I) × (I × I) => ENNReal.ofReal (jointCDF μ (q.1.1, q.2.2) ^ 2))
      (ENNReal.continuous_ofReal.measurable.comp (hcont.measurable.comp
        ((measurable_fst.comp measurable_fst).prodMk
          (measurable_snd.comp measurable_snd)))).aemeasurable]
    have hmap : (μ.prod μ).map (fun q : (I × I) × (I × I) => (q.1.1, q.2.2)) =
        (volume : Measure (I × I)) := by
      have h1 : (fun q : (I × I) × (I × I) => (q.1.1, q.2.2)) = Prod.map Prod.fst Prod.snd := rfl
      rw [h1, ← Measure.map_prod_map μ μ measurable_fst measurable_snd, hX, hY,
        Measure.volume_eq_prod]
    have hf : Measurable (fun p : I × I => ENNReal.ofReal (jointCDF μ p ^ 2)) :=
      ENNReal.continuous_ofReal.measurable.comp hcont.measurable
    have hg : Measurable (fun q : (I × I) × (I × I) => (q.1.1, q.2.2)) :=
      (measurable_fst.comp measurable_fst).prodMk (measurable_snd.comp measurable_snd)
    rw [← hmap, lintegral_map hf hg]
  rw [fourEventI3, measureReal_def, hmeas,
    ← integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => sq_nonneg _)
      hcont.aestronglyMeasurable]

private theorem integral_unitInterval_pow (n : ℕ) :
    (∫ x : I, (x : ℝ) ^ n ∂(volume : Measure I)) = 1 / ((n : ℝ) + 1) := by
  rw [unitInterval.volume_def, integral_subtype_comap measurableSet_Icc (fun x : ℝ => x ^ n),
    MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
    integral_pow]
  norm_num

private theorem integral_unitInterval_Ici_id (x : I) :
    (∫ u : I, (Set.Ici x).indicator (fun y : I => (y : ℝ)) u ∂(volume : Measure I)) =
      (1 - (x : ℝ) ^ 2) / 2 := by
  have heq : (fun u : I => (Set.Ici x).indicator (fun y : I => (y : ℝ)) u) =
      fun u : I => (Set.Ici (x : ℝ)).indicator (fun y : ℝ => y) (u : ℝ) := by
    funext u
    simp only [Set.indicator_apply, Set.mem_Ici, Subtype.coe_le_coe]
  rw [heq, unitInterval.volume_def,
    integral_subtype_comap measurableSet_Icc ((Set.Ici (x : ℝ)).indicator (fun y : ℝ => y)),
    integral_indicator measurableSet_Ici, Measure.restrict_restrict measurableSet_Ici]
  have hinter : Set.Ici (x : ℝ) ∩ Set.Icc (0 : ℝ) 1 = Set.Icc (x : ℝ) 1 := by
    ext y
    simp only [Set.mem_inter_iff, Set.mem_Ici, Set.mem_Icc]
    constructor
    · rintro ⟨hxy, _, hy1⟩; exact ⟨hxy, hy1⟩
    · rintro ⟨hxy, hy1⟩; exact ⟨hxy, x.property.1.trans hxy, hy1⟩
  rw [hinter, MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le x.property.2, integral_id]
  ring

private theorem integral_jointCDF_mul_prod_volume (μ : Measure (I × I))
    (hX : μ.map Prod.fst = (volume : Measure I))
    (hY : μ.map Prod.snd = (volume : Measure I)) :
    (∫ p : I × I, jointCDF μ p * ((p.1 : ℝ) * (p.2 : ℝ)) ∂(volume : Measure (I × I))) =
      1 / 12 + (1 / 4) * (∫ q : I × I, (q.1 : ℝ) ^ 2 * (q.2 : ℝ) ^ 2 ∂μ) := by
  have : IsProbabilityMeasure μ := isProbabilityMeasure_of_map_fst hX
  let K : (I × I) × (I × I) → ℝ := fun qp =>
    if qp.1.1 ≤ qp.2.1 ∧ qp.1.2 ≤ qp.2.2 then (qp.2.1 : ℝ) * (qp.2.2 : ℝ) else 0
  have hK_meas : Measurable K := by
    have h1 : MeasurableSet {qp : (I × I) × (I × I) | qp.1.1 ≤ qp.2.1} :=
      measurableSet_le_fun (measurable_fst.comp measurable_fst) (measurable_fst.comp measurable_snd)
    have h2 : MeasurableSet {qp : (I × I) × (I × I) | qp.1.2 ≤ qp.2.2} :=
      measurableSet_le_fun (measurable_snd.comp measurable_fst) (measurable_snd.comp measurable_snd)
    refine Measurable.ite (h1.inter h2) ?_ measurable_const
    exact (measurable_subtypeVal.comp (measurable_fst.comp measurable_snd)).mul
      (measurable_subtypeVal.comp (measurable_snd.comp measurable_snd))
  have hK_int : Integrable K (μ.prod (volume : Measure (I × I))) := by
    refine Integrable.of_bound hK_meas.aestronglyMeasurable 1 (ae_of_all _ fun qp => ?_)
    simp only [K, Real.norm_eq_abs]
    split_ifs
    · rw [abs_of_nonneg (mul_nonneg qp.2.1.property.1 qp.2.2.property.1)]
      nlinarith [qp.2.1.property.1, qp.2.1.property.2, qp.2.2.property.1, qp.2.2.property.2]
    · simp
  have hlhs : (∫ p : I × I, jointCDF μ p * ((p.1 : ℝ) * (p.2 : ℝ))
        ∂(volume : Measure (I × I))) =
      ∫ p : I × I, (∫ q : I × I, K (q, p) ∂μ) ∂(volume : Measure (I × I)) := by
    refine integral_congr_ae (ae_of_all _ fun p => ?_)
    dsimp only
    have hind : (fun q : I × I => K (q, p)) =
        (Set.Iic p.1 ×ˢ Set.Iic p.2).indicator (fun _ => (p.1 : ℝ) * (p.2 : ℝ)) := by
      funext q
      simp only [K, Set.indicator_apply, Set.mem_prod, Set.mem_Iic]
    rw [hind, integral_indicator_const _ (measurableSet_Iic.prod measurableSet_Iic),
      smul_eq_mul, jointCDF]
  have hK_swap : Integrable (Function.uncurry fun p q : I × I => K (q, p))
      ((volume : Measure (I × I)).prod μ) := hK_int.swap
  rw [hlhs, integral_integral_swap hK_swap]
  have hinner : ∀ q : I × I,
      (∫ p : I × I, K (q, p) ∂(volume : Measure (I × I))) =
        ((1 - (q.1 : ℝ) ^ 2) / 2) * ((1 - (q.2 : ℝ) ^ 2) / 2) := by
    intro q
    have hsplit : (fun p : I × I => K (q, p)) =
        fun p : I × I =>
          (Set.Ici q.1).indicator (fun u : I => (u : ℝ)) p.1 *
            (Set.Ici q.2).indicator (fun v : I => (v : ℝ)) p.2 := by
      funext p
      by_cases h1 : q.1 ≤ p.1 <;> by_cases h2 : q.2 ≤ p.2 <;>
        simp [K, h1, h2]
    rw [hsplit, Measure.volume_eq_prod,
      integral_prod_mul (f := (Set.Ici q.1).indicator (fun u : I => (u : ℝ)))
        (g := (Set.Ici q.2).indicator (fun v : I => (v : ℝ))),
      integral_unitInterval_Ici_id q.1, integral_unitInterval_Ici_id q.2]
  simp_rw [hinner]
  have hfx : (∫ q : I × I, (q.1 : ℝ) ^ 2 ∂μ) = 1 / 3 := by
    have h := integral_map (μ := μ) (φ := Prod.fst) measurable_fst.aemeasurable
      (f := fun x : I => (x : ℝ) ^ 2) (continuous_subtypeVal.pow 2).aestronglyMeasurable
    rw [hX, integral_unitInterval_pow 2] at h
    norm_num at h
    exact h.symm
  have hfy : (∫ q : I × I, (q.2 : ℝ) ^ 2 ∂μ) = 1 / 3 := by
    have h := integral_map (μ := μ) (φ := Prod.snd) measurable_snd.aemeasurable
      (f := fun y : I => (y : ℝ) ^ 2) (continuous_subtypeVal.pow 2).aestronglyMeasurable
    rw [hY, integral_unitInterval_pow 2] at h
    norm_num at h
    exact h.symm
  have hexpand : (fun q : I × I => ((1 - (q.1 : ℝ) ^ 2) / 2) * ((1 - (q.2 : ℝ) ^ 2) / 2)) =
      fun q : I × I => (1 / 4 : ℝ) * (1 - (q.1 : ℝ) ^ 2 - (q.2 : ℝ) ^ 2 +
        (q.1 : ℝ) ^ 2 * (q.2 : ℝ) ^ 2) := by
    funext q; ring
  rw [hexpand, integral_const_mul]
  have hi1 : Integrable (fun _ : I × I => (1 : ℝ)) μ := integrable_const 1
  have hix : Integrable (fun q : I × I => (q.1 : ℝ) ^ 2) μ :=
    ((continuous_subtypeVal.comp continuous_fst).pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hiy : Integrable (fun q : I × I => (q.2 : ℝ) ^ 2) μ :=
    ((continuous_subtypeVal.comp continuous_snd).pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hixy : Integrable (fun q : I × I => (q.1 : ℝ) ^ 2 * (q.2 : ℝ) ^ 2) μ :=
    (((continuous_subtypeVal.comp continuous_fst).pow 2).mul
      ((continuous_subtypeVal.comp continuous_snd).pow 2)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have h1x : Integrable (fun q : I × I => (1 : ℝ) - (q.1 : ℝ) ^ 2) μ := hi1.sub hix
  have h1xy : Integrable (fun q : I × I => (1 : ℝ) - (q.1 : ℝ) ^ 2 - (q.2 : ℝ) ^ 2) μ :=
    h1x.sub hiy
  rw [integral_add h1xy hixy, integral_sub h1x hiy,
    integral_sub hi1 hix, integral_const, probReal_univ, one_smul, hfx, hfy]
  ring

theorem fourEventStat_eq_integral_and_zero_iff_uniform
    (μ : Measure (I × I))
    (hX : μ.map Prod.fst = (volume : Measure I))
    (hY : μ.map Prod.snd = (volume : Measure I)) :
    fourEventStat μ =
      (∫ p : I × I, (jointCDF μ p - (p.1 : ℝ) * (p.2 : ℝ)) ^ 2 ∂μ) +
        2 * (∫ p : I × I, (jointCDF μ p - (p.1 : ℝ) * (p.2 : ℝ)) ^ 2
          ∂(volume : Measure (I × I))) ∧
    0 ≤ fourEventStat μ ∧
    (fourEventStat μ = 0 ↔ μ = volume) := by
  have : IsProbabilityMeasure μ := isProbabilityMeasure_of_map_fst hX
  have hH_cont : Continuous (jointCDF μ) := continuous_jointCDF μ hX hY
  have hp_cont : Continuous (fun p : I × I => (p.1 : ℝ) * (p.2 : ℝ)) :=
    (continuous_subtypeVal.comp continuous_fst).mul (continuous_subtypeVal.comp continuous_snd)
  have hH2_int_μ : Integrable (fun p : I × I => jointCDF μ p ^ 2) μ :=
    (hH_cont.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hHp_int_μ : Integrable (fun p : I × I => 2 * (jointCDF μ p * ((p.1 : ℝ) * (p.2 : ℝ)))) μ :=
    (continuous_const.mul (hH_cont.mul hp_cont)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hp2_int_μ : Integrable (fun p : I × I => ((p.1 : ℝ) * (p.2 : ℝ)) ^ 2) μ :=
    (hp_cont.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hH2_int_vol : Integrable (fun p : I × I => jointCDF μ p ^ 2) (volume : Measure (I × I)) :=
    (hH_cont.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hHp_int_vol : Integrable (fun p : I × I => 2 * (jointCDF μ p * ((p.1 : ℝ) * (p.2 : ℝ))))
      (volume : Measure (I × I)) :=
    (continuous_const.mul (hH_cont.mul hp_cont)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hp2_int_vol : Integrable (fun p : I × I => ((p.1 : ℝ) * (p.2 : ℝ)) ^ 2)
      (volume : Measure (I × I)) :=
    (hp_cont.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hsq_expand : (fun p : I × I => (jointCDF μ p - (p.1 : ℝ) * (p.2 : ℝ)) ^ 2) =
      fun p : I × I => jointCDF μ p ^ 2 - 2 * (jointCDF μ p * ((p.1 : ℝ) * (p.2 : ℝ))) +
        ((p.1 : ℝ) * (p.2 : ℝ)) ^ 2 := by
    funext p; ring
  have hvol_sq : (∫ p : I × I, ((p.1 : ℝ) * (p.2 : ℝ)) ^ 2
      ∂(volume : Measure (I × I))) = 1 / 9 := by
    have hmul : (fun p : I × I => ((p.1 : ℝ) * (p.2 : ℝ)) ^ 2) =
        fun p : I × I => (p.1 : ℝ) ^ 2 * (p.2 : ℝ) ^ 2 := by
      funext p; ring
    rw [hmul, Measure.volume_eq_prod,
      integral_prod_mul (f := fun x : I => (x : ℝ) ^ 2) (g := fun y : I => (y : ℝ) ^ 2),
      integral_unitInterval_pow 2]
    norm_num
  have h_id : fourEventStat μ =
      (∫ p : I × I, (jointCDF μ p - (p.1 : ℝ) * (p.2 : ℝ)) ^ 2 ∂μ) +
        2 * (∫ p : I × I, (jointCDF μ p - (p.1 : ℝ) * (p.2 : ℝ)) ^ 2
          ∂(volume : Measure (I × I))) := by
    have hsub_μ : Integrable (fun p : I × I =>
        jointCDF μ p ^ 2 - 2 * (jointCDF μ p * ((p.1 : ℝ) * (p.2 : ℝ)))) μ :=
      hH2_int_μ.sub hHp_int_μ
    have hsub_vol : Integrable (fun p : I × I =>
        jointCDF μ p ^ 2 - 2 * (jointCDF μ p * ((p.1 : ℝ) * (p.2 : ℝ))))
        (volume : Measure (I × I)) :=
      hH2_int_vol.sub hHp_int_vol
    rw [hsq_expand, integral_add hsub_μ hp2_int_μ,
      integral_sub hH2_int_μ hHp_int_μ, integral_const_mul,
      integral_add hsub_vol hp2_int_vol,
      integral_sub hH2_int_vol hHp_int_vol, integral_const_mul]
    rw [fourEventStat, fourEventI1_eq_integral μ hX hY, fourEventI2_eq_integral μ hX hY,
      fourEventI3_eq_integral μ hX hY, integral_jointCDF_mul_prod_volume μ hX hY, hvol_sq]
    have hmul_eq : (∫ p : I × I, ((p.1 : ℝ) * (p.2 : ℝ)) ^ 2 ∂μ) =
        ∫ q : I × I, (q.1 : ℝ) ^ 2 * (q.2 : ℝ) ^ 2 ∂μ := by
      refine integral_congr_ae (ae_of_all _ fun p => by ring)
    rw [hmul_eq]
    ring
  have h_nonneg : 0 ≤ fourEventStat μ := by
    rw [h_id]
    exact add_nonneg (integral_nonneg fun _ => sq_nonneg _)
      (mul_nonneg zero_le_two (integral_nonneg fun _ => sq_nonneg _))
  refine ⟨h_id, h_nonneg, ?_⟩
  constructor
  · intro hzero
    rw [h_id] at hzero
    have h1 : 0 ≤ ∫ p : I × I, (jointCDF μ p - (p.1 : ℝ) * (p.2 : ℝ)) ^ 2 ∂μ :=
      integral_nonneg fun _ => sq_nonneg _
    have h2 : 0 ≤ ∫ p : I × I, (jointCDF μ p - (p.1 : ℝ) * (p.2 : ℝ)) ^ 2
        ∂(volume : Measure (I × I)) :=
      integral_nonneg fun _ => sq_nonneg _
    have hvol0 : (∫ p : I × I, (jointCDF μ p - (p.1 : ℝ) * (p.2 : ℝ)) ^ 2
        ∂(volume : Measure (I × I))) = 0 := by linarith
    have hdiff_cont : Continuous (fun p : I × I => (jointCDF μ p - (p.1 : ℝ) * (p.2 : ℝ)) ^ 2) :=
      (hH_cont.sub hp_cont).pow 2
    have hdiff_int : Integrable (fun p : I × I => (jointCDF μ p - (p.1 : ℝ) * (p.2 : ℝ)) ^ 2)
        (volume : Measure (I × I)) :=
      hdiff_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hae : (fun p : I × I => (jointCDF μ p - (p.1 : ℝ) * (p.2 : ℝ)) ^ 2) =ᵐ[volume] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun _ => sq_nonneg _) hdiff_int).1 hvol0
    have : Measure.IsOpenPosMeasure (volume : Measure I) := isOpenPosMeasure_unitInterval
    have : Measure.IsOpenPosMeasure (volume : Measure (I × I)) := by
      rw [Measure.volume_eq_prod]
      infer_instance
    have hall : ∀ p : I × I, (jointCDF μ p - (p.1 : ℝ) * (p.2 : ℝ)) ^ 2 = 0 := by
      have hfun : (fun p : I × I => (jointCDF μ p - (p.1 : ℝ) * (p.2 : ℝ)) ^ 2) = 0 :=
        Measure.eq_of_ae_eq hae hdiff_cont continuous_const
      intro p
      exact congrFun hfun p
    refine measure_ext_of_Iic_prod (fun _ => (1 : I)) (fun x => ⟨0, x.property.2⟩) monotone_const ?_
    intro u v
    have hcdf : μ.real (Set.Iic u ×ˢ Set.Iic v) = (u : ℝ) * (v : ℝ) := by
      have hp0 := hall (u, v)
      have hsub0 : jointCDF μ (u, v) - (u : ℝ) * (v : ℝ) = 0 := sq_eq_zero_iff.1 hp0
      have heq : jointCDF μ (u, v) = (u : ℝ) * (v : ℝ) := by linarith
      exact heq
    have hfin : μ (Set.Iic u ×ˢ Set.Iic v) ≠ ⊤ := measure_ne_top _ _
    rw [← ENNReal.ofReal_toReal hfin, ← measureReal_def, hcdf,
      ENNReal.ofReal_mul u.property.1, Measure.volume_eq_prod, Measure.prod_prod,
      unitInterval.volume_Iic, unitInterval.volume_Iic]
  · intro hvol
    rw [h_id, hvol]
    have hcdf_vol : ∀ p : I × I, jointCDF (volume : Measure (I × I)) p = (p.1 : ℝ) * (p.2 : ℝ) := by
      intro p
      rw [jointCDF, measureReal_def, Measure.volume_eq_prod, Measure.prod_prod,
        unitInterval.volume_Iic, unitInterval.volume_Iic,
        ENNReal.toReal_mul, ENNReal.toReal_ofReal p.1.property.1,
        ENNReal.toReal_ofReal p.2.property.1]
    simp [hcdf_vol]

private theorem singleton_null_of_noAtoms {μ : Measure ℝ} [NoAtoms μ] (x : ℝ) :
    μ {x} = 0 := by
  by_contra h
  exact NoAtoms.not_isAtom {x} (Measure.isAtom_singleton_iff.2 (pos_iff_ne_zero.2 h))

private theorem continuous_cdf_of_noAtoms {μ : Measure ℝ} [IsProbabilityMeasure μ]
    [NoAtoms μ] : Continuous (ProbabilityTheory.cdf μ) := by
  rw [continuous_iff_continuousAt]
  intro x
  rw [(ProbabilityTheory.monotone_cdf μ).continuousAt_iff_leftLim_eq_rightLim]
  rw [(ProbabilityTheory.cdf μ).rightLim_eq x]
  have hsing : (ProbabilityTheory.cdf μ).measure {x} = 0 := by
    rw [ProbabilityTheory.measure_cdf]
    exact singleton_null_of_noAtoms x
  rw [StieltjesFunction.measure_singleton, ENNReal.ofReal_eq_zero, sub_nonpos] at hsing
  exact le_antisymm ((ProbabilityTheory.monotone_cdf μ).leftLim_le le_rfl) hsing

private theorem cdf_preimage_Iic_measure {μ : Measure ℝ} [IsProbabilityMeasure μ]
    [NoAtoms μ] (t : I) :
    μ {x : ℝ | ProbabilityTheory.cdf μ x ≤ t.val} = ENNReal.ofReal t.val := by
  rcases eq_or_lt_of_le t.property.2 with ht1 | ht1
  · have huniv : {x : ℝ | ProbabilityTheory.cdf μ x ≤ t.val} = Set.univ := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true, ht1]
      exact ProbabilityTheory.cdf_le_one μ x
    rw [huniv, measure_univ, ht1, ENNReal.ofReal_one]
  · let S : Set ℝ := {x : ℝ | ProbabilityTheory.cdf μ x ≤ t.val}
    by_cases hSne : S.Nonempty
    · have hS_bdd : BddAbove S := by
        have hlt := (ProbabilityTheory.tendsto_cdf_atTop μ).eventually (Ioi_mem_nhds ht1)
        obtain ⟨B, hB⟩ := Filter.eventually_atTop.1 hlt
        refine ⟨B, fun x hx => ?_⟩
        by_contra hlt_Bx
        have hge : B ≤ x := le_of_not_ge hlt_Bx
        have hgt : t.val < ProbabilityTheory.cdf μ x := hB x hge
        exact not_lt.2 hx hgt
      let s : ℝ := sSup S
      have hS_closed : IsClosed S :=
        isClosed_Iic.preimage (continuous_cdf_of_noAtoms (μ := μ))
      have hs_mem : s ∈ S := hS_closed.csSup_mem hSne hS_bdd
      have hs_eq : ProbabilityTheory.cdf μ s = t.val := by
        refine le_antisymm hs_mem ?_
        by_contra hlt_st
        have hlt_st' : ProbabilityTheory.cdf μ s < t.val := lt_of_not_ge hlt_st
        have hnhds : ∀ᶠ y in nhds s, ProbabilityTheory.cdf μ y < t.val :=
          (continuous_cdf_of_noAtoms (μ := μ)).continuousAt.eventually
            (Iio_mem_nhds hlt_st')
        obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hnhds
        have hmem : s + δ / 2 ∈ S := by
          have hd : dist (s + δ / 2) s < δ := by
            rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hδ)]
            linarith
          exact le_of_lt (hball hd)
        have hle := le_csSup hS_bdd hmem
        linarith
      have hS_eq : S = Set.Iic s := by
        ext x
        constructor
        · intro hx
          exact le_csSup hS_bdd hx
        · intro hxs
          exact (ProbabilityTheory.monotone_cdf μ hxs).trans hs_mem
      change μ S = ENNReal.ofReal t.val
      rw [hS_eq, ← ProbabilityTheory.ofReal_cdf μ s, hs_eq]
    · have hS_empty : S = ∅ := Set.not_nonempty_iff_eq_empty.1 hSne
      have ht0 : t.val = 0 := by
        refine le_antisymm ?_ t.property.1
        by_contra htpos
        have htpos' : 0 < t.val := lt_of_not_ge htpos
        have hlt := (ProbabilityTheory.tendsto_cdf_atBot μ).eventually (Iio_mem_nhds htpos')
        obtain ⟨A, hA⟩ := Filter.eventually_atBot.1 hlt
        have hmem : A ∈ S := le_of_lt (hA A le_rfl)
        exact hSne ⟨A, hmem⟩
      change μ S = ENNReal.ofReal t.val
      rw [hS_empty, measure_empty, ht0, ENNReal.ofReal_zero]

private theorem map_cdf_eq_volume {μ : Measure ℝ} [IsProbabilityMeasure μ] [NoAtoms μ] :
    μ.map (fun x : ℝ => (⟨ProbabilityTheory.cdf μ x,
        ProbabilityTheory.cdf_nonneg μ x, ProbabilityTheory.cdf_le_one μ x⟩ : I)) =
      (volume : Measure I) := by
  let r : ℝ → I := fun x =>
    ⟨ProbabilityTheory.cdf μ x, ProbabilityTheory.cdf_nonneg μ x, ProbabilityTheory.cdf_le_one μ x⟩
  have hr : Measurable r :=
    ((continuous_cdf_of_noAtoms (μ := μ)).subtype_mk _).measurable
  have : IsProbabilityMeasure (μ.map r) :=
    ⟨by rw [Measure.map_apply hr MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  refine Measure.ext_of_Iic _ _ fun t => ?_
  rw [Measure.map_apply hr measurableSet_Iic, unitInterval.volume_Iic]
  exact cdf_preimage_Iic_measure t

private theorem continuous_rankMap (ν : Measure (ℝ × ℝ)) [IsProbabilityMeasure ν]
    [NoAtoms (ν.map Prod.fst)] [NoAtoms (ν.map Prod.snd)] :
    Continuous (rankMap ν) := by
  have : IsProbabilityMeasure (ν.map Prod.fst) :=
    ⟨by rw [Measure.map_apply measurable_fst MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have : IsProbabilityMeasure (ν.map Prod.snd) :=
    ⟨by rw [Measure.map_apply measurable_snd MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have h1 : Continuous (fun p : ℝ × ℝ => ProbabilityTheory.cdf (ν.map Prod.fst) p.1) :=
    (continuous_cdf_of_noAtoms (μ := ν.map Prod.fst)).comp continuous_fst
  have h2 : Continuous (fun p : ℝ × ℝ => ProbabilityTheory.cdf (ν.map Prod.snd) p.2) :=
    (continuous_cdf_of_noAtoms (μ := ν.map Prod.snd)).comp continuous_snd
  exact (h1.subtype_mk _).prodMk (h2.subtype_mk _)

private theorem rankLaw_marginals (ν : Measure (ℝ × ℝ)) [IsProbabilityMeasure ν]
    [NoAtoms (ν.map Prod.fst)] [NoAtoms (ν.map Prod.snd)] :
    (rankLaw ν).map Prod.fst = (volume : Measure I) ∧
    (rankLaw ν).map Prod.snd = (volume : Measure I) := by
  have : IsProbabilityMeasure (ν.map Prod.fst) :=
    ⟨by rw [Measure.map_apply measurable_fst MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have : IsProbabilityMeasure (ν.map Prod.snd) :=
    ⟨by rw [Measure.map_apply measurable_snd MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hr : Measurable (rankMap ν) := (continuous_rankMap ν).measurable
  have hrx : Measurable (fun x : ℝ => (⟨ProbabilityTheory.cdf (ν.map Prod.fst) x,
      ProbabilityTheory.cdf_nonneg _ _, ProbabilityTheory.cdf_le_one _ _⟩ : I)) :=
    ((continuous_cdf_of_noAtoms (μ := ν.map Prod.fst)).subtype_mk _).measurable
  have hry : Measurable (fun y : ℝ => (⟨ProbabilityTheory.cdf (ν.map Prod.snd) y,
      ProbabilityTheory.cdf_nonneg _ _, ProbabilityTheory.cdf_le_one _ _⟩ : I)) :=
    ((continuous_cdf_of_noAtoms (μ := ν.map Prod.snd)).subtype_mk _).measurable
  constructor
  · rw [rankLaw, Measure.map_map measurable_fst hr]
    change ν.map ((fun x : ℝ => (⟨ProbabilityTheory.cdf (ν.map Prod.fst) x,
      ProbabilityTheory.cdf_nonneg _ _, ProbabilityTheory.cdf_le_one _ _⟩ : I)) ∘ Prod.fst) =
      (volume : Measure I)
    rw [← Measure.map_map hrx measurable_fst]
    exact map_cdf_eq_volume
  · rw [rankLaw, Measure.map_map measurable_snd hr]
    change ν.map ((fun y : ℝ => (⟨ProbabilityTheory.cdf (ν.map Prod.snd) y,
      ProbabilityTheory.cdf_nonneg _ _, ProbabilityTheory.cdf_le_one _ _⟩ : I)) ∘ Prod.snd) =
      (volume : Measure I)
    rw [← Measure.map_map hry measurable_snd]
    exact map_cdf_eq_volume

private theorem cdf_tie_null {μ : Measure ℝ} [IsProbabilityMeasure μ] [NoAtoms μ] :
    (μ.prod μ) {p : ℝ × ℝ | ProbabilityTheory.cdf μ p.1 = ProbabilityTheory.cdf μ p.2} = 0 := by
  let r : ℝ → I := fun x =>
    ⟨ProbabilityTheory.cdf μ x, ProbabilityTheory.cdf_nonneg μ x, ProbabilityTheory.cdf_le_one μ x⟩
  have hr : Measurable r :=
    ((continuous_cdf_of_noAtoms (μ := μ)).subtype_mk _).measurable
  have hpre : {p : ℝ × ℝ | ProbabilityTheory.cdf μ p.1 = ProbabilityTheory.cdf μ p.2} =
      Prod.map r r ⁻¹' {q : I × I | q.1 = q.2} := by
    ext ⟨x, y⟩
    simp [r, Subtype.ext_iff]
  have hdiag : MeasurableSet {q : I × I | q.1 = q.2} :=
    measurableSet_eq_fun measurable_fst measurable_snd
  rw [hpre, ← Measure.map_apply (hr.prodMap hr) hdiag,
    ← Measure.map_prod_map μ μ hr hr, map_cdf_eq_volume, ← Measure.volume_eq_prod]
  exact MyrheimMeyerTwoDimensional.coordinate_diagonal_null

private theorem pi_pair_map {β : Type*} [MeasurableSpace β] (ν : Measure β)
    [IsProbabilityMeasure ν] {n : ℕ} (i j : Fin n) (hij : i ≠ j) :
    (Measure.pi fun _ : Fin n => ν).map (fun v => (v i, v j)) = ν.prod ν := by
  have hi := ProbabilityTheory.iIndepFun_pi
    (μ := fun _ : Fin n => ν) (X := fun _ => id) (fun _ => measurable_id.aemeasurable)
  have hp := (ProbabilityTheory.indepFun_iff_map_prod_eq_prod_map_map
    (measurable_pi_apply i).aemeasurable (measurable_pi_apply j).aemeasurable).1
      (hi.indepFun hij)
  simpa only [(measurePreserving_eval (fun _ : Fin n => ν) i).map_eq,
    (measurePreserving_eval (fun _ : Fin n => ν) j).map_eq] using hp

private theorem pi_fin4_no_cdf_ties_ae (ν : Measure (ℝ × ℝ)) [IsProbabilityMeasure ν]
    [NoAtoms (ν.map Prod.fst)] [NoAtoms (ν.map Prod.snd)] :
    ∀ᵐ v : Fin 4 → ℝ × ℝ ∂(Measure.pi fun _ : Fin 4 => ν),
      ∀ i j : Fin 4, i ≠ j →
        ProbabilityTheory.cdf (ν.map Prod.fst) (v i).1 ≠
          ProbabilityTheory.cdf (ν.map Prod.fst) (v j).1 ∧
        ProbabilityTheory.cdf (ν.map Prod.snd) (v i).2 ≠
          ProbabilityTheory.cdf (ν.map Prod.snd) (v j).2 := by
  have : IsProbabilityMeasure (ν.map Prod.fst) :=
    ⟨by rw [Measure.map_apply measurable_fst MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have : IsProbabilityMeasure (ν.map Prod.snd) :=
    ⟨by rw [Measure.map_apply measurable_snd MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  rw [ae_all_iff]
  intro i
  rw [ae_all_iff]
  intro j
  by_cases hij : i = j
  · subst hij
    exact ae_of_all _ fun _ h => (h rfl).elim
  · have hpair := pi_pair_map ν i j hij
    have hmapX : (Measure.pi fun _ : Fin 4 => ν).map (fun v => ((v i).1, (v j).1)) =
        (ν.map Prod.fst).prod (ν.map Prod.fst) := by
      have hcomp : (fun v : Fin 4 → ℝ × ℝ => ((v i).1, (v j).1)) =
          Prod.map Prod.fst Prod.fst ∘ (fun v => (v i, v j)) := rfl
      rw [hcomp, ← Measure.map_map (measurable_fst.prodMap measurable_fst)
        ((measurable_pi_apply i).prodMk (measurable_pi_apply j)), hpair,
        ← Measure.map_prod_map ν ν measurable_fst measurable_fst]
    have hmapY : (Measure.pi fun _ : Fin 4 => ν).map (fun v => ((v i).2, (v j).2)) =
        (ν.map Prod.snd).prod (ν.map Prod.snd) := by
      have hcomp : (fun v : Fin 4 → ℝ × ℝ => ((v i).2, (v j).2)) =
          Prod.map Prod.snd Prod.snd ∘ (fun v => (v i, v j)) := rfl
      rw [hcomp, ← Measure.map_map (measurable_snd.prodMap measurable_snd)
        ((measurable_pi_apply i).prodMk (measurable_pi_apply j)), hpair,
        ← Measure.map_prod_map ν ν measurable_snd measurable_snd]
    have hmeasX : MeasurableSet {p : ℝ × ℝ |
        ProbabilityTheory.cdf (ν.map Prod.fst) p.1 =
          ProbabilityTheory.cdf (ν.map Prod.fst) p.2} :=
      measurableSet_eq_fun
        ((continuous_cdf_of_noAtoms (μ := ν.map Prod.fst)).measurable.comp measurable_fst)
        ((continuous_cdf_of_noAtoms (μ := ν.map Prod.fst)).measurable.comp measurable_snd)
    have hmeasY : MeasurableSet {p : ℝ × ℝ |
        ProbabilityTheory.cdf (ν.map Prod.snd) p.1 =
          ProbabilityTheory.cdf (ν.map Prod.snd) p.2} :=
      measurableSet_eq_fun
        ((continuous_cdf_of_noAtoms (μ := ν.map Prod.snd)).measurable.comp measurable_fst)
        ((continuous_cdf_of_noAtoms (μ := ν.map Prod.snd)).measurable.comp measurable_snd)
    have hfX : Measurable (fun v : Fin 4 → ℝ × ℝ => ((v i).1, (v j).1)) :=
      (measurable_fst.comp (measurable_pi_apply i)).prodMk
        (measurable_fst.comp (measurable_pi_apply j))
    have hfY : Measurable (fun v : Fin 4 → ℝ × ℝ => ((v i).2, (v j).2)) :=
      (measurable_snd.comp (measurable_pi_apply i)).prodMk
        (measurable_snd.comp (measurable_pi_apply j))
    have hnullX : (Measure.pi fun _ : Fin 4 => ν)
        {v | ProbabilityTheory.cdf (ν.map Prod.fst) (v i).1 =
          ProbabilityTheory.cdf (ν.map Prod.fst) (v j).1} = 0 := by
      have h1 := congrArg (fun m : Measure (ℝ × ℝ) => m {p |
        ProbabilityTheory.cdf (ν.map Prod.fst) p.1 =
          ProbabilityTheory.cdf (ν.map Prod.fst) p.2}) hmapX
      rw [Measure.map_apply hfX hmeasX, cdf_tie_null] at h1
      exact h1
    have hnullY : (Measure.pi fun _ : Fin 4 => ν)
        {v | ProbabilityTheory.cdf (ν.map Prod.snd) (v i).2 =
          ProbabilityTheory.cdf (ν.map Prod.snd) (v j).2} = 0 := by
      have h1 := congrArg (fun m : Measure (ℝ × ℝ) => m {p |
        ProbabilityTheory.cdf (ν.map Prod.snd) p.1 =
          ProbabilityTheory.cdf (ν.map Prod.snd) p.2}) hmapY
      rw [Measure.map_apply hfY hmeasY, cdf_tie_null] at h1
      exact h1
    have haeX : ∀ᵐ v ∂(Measure.pi fun _ : Fin 4 => ν),
        ProbabilityTheory.cdf (ν.map Prod.fst) (v i).1 ≠
          ProbabilityTheory.cdf (ν.map Prod.fst) (v j).1 :=
      measure_eq_zero_iff_ae_notMem.1 hnullX
    have haeY : ∀ᵐ v ∂(Measure.pi fun _ : Fin 4 => ν),
        ProbabilityTheory.cdf (ν.map Prod.snd) (v i).2 ≠
          ProbabilityTheory.cdf (ν.map Prod.snd) (v j).2 :=
      measure_eq_zero_iff_ae_notMem.1 hnullY
    filter_upwards [haeX, haeY] with v hvX hvY _
    exact ⟨hvX, hvY⟩

private theorem le_iff_monotone_le_of_ne {f : ℝ → ℝ} (hf : Monotone f) {a b : ℝ}
    (hne : f a ≠ f b) : a ≤ b ↔ f a ≤ f b := by
  constructor
  · exact fun h => hf h
  · intro hle
    by_contra hlt
    exact hne (le_antisymm hle (hf (le_of_not_ge hlt)))

private theorem fourEventStat_eq_rankLaw (ν : Measure (ℝ × ℝ)) [IsProbabilityMeasure ν]
    [NoAtoms (ν.map Prod.fst)] [NoAtoms (ν.map Prod.snd)] :
    fourEventStat ν = fourEventStat (rankLaw ν) := by
  have hr : Measurable (rankMap ν) := (continuous_rankMap ν).measurable
  have : IsProbabilityMeasure (rankLaw ν) :=
    ⟨by rw [rankLaw, Measure.map_apply hr MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hpi : (Measure.pi fun _ : Fin 4 => ν).map (fun v j => rankMap ν (v j)) =
      Measure.pi fun _ : Fin 4 => rankLaw ν :=
    Measure.pi_map_pi (fun _ => hr.aemeasurable)
  have hmap_meas : Measurable (fun (v : Fin 4 → ℝ × ℝ) (j : Fin 4) => rankMap ν (v j)) :=
    Measurable.of_eval fun j => hr.comp (measurable_pi_apply j)
  have hmonoX : Monotone (ProbabilityTheory.cdf (ν.map Prod.fst)) :=
    ProbabilityTheory.monotone_cdf _
  have hmonoY : Monotone (ProbabilityTheory.cdf (ν.map Prod.snd)) :=
    ProbabilityTheory.monotone_cdf _
  have hI1 : fourEventI1 ν = fourEventI1 (rankLaw ν) := by
    rw [fourEventI1, fourEventI1, ← hpi,
      map_measureReal_apply hmap_meas measurableSet_patternI1]
    refine measureReal_congr ?_
    filter_upwards [pi_fin4_no_cdf_ties_ae ν] with v hv
    have h10 := hv 1 0 (by decide)
    have h20 := hv 2 0 (by decide)
    change ((v 1).1 ≤ (v 0).1 ∧ (v 1).2 ≤ (v 0).2 ∧ (v 2).1 ≤ (v 0).1 ∧ (v 2).2 ≤ (v 0).2) ↔
      ((rankMap ν (v 1)).1 ≤ (rankMap ν (v 0)).1 ∧ (rankMap ν (v 1)).2 ≤ (rankMap ν (v 0)).2 ∧
        (rankMap ν (v 2)).1 ≤ (rankMap ν (v 0)).1 ∧ (rankMap ν (v 2)).2 ≤ (rankMap ν (v 0)).2)
    change _ ↔ (ProbabilityTheory.cdf (ν.map Prod.fst) (v 1).1 ≤
          ProbabilityTheory.cdf (ν.map Prod.fst) (v 0).1 ∧
        ProbabilityTheory.cdf (ν.map Prod.snd) (v 1).2 ≤
          ProbabilityTheory.cdf (ν.map Prod.snd) (v 0).2 ∧
        ProbabilityTheory.cdf (ν.map Prod.fst) (v 2).1 ≤
          ProbabilityTheory.cdf (ν.map Prod.fst) (v 0).1 ∧
        ProbabilityTheory.cdf (ν.map Prod.snd) (v 2).2 ≤
          ProbabilityTheory.cdf (ν.map Prod.snd) (v 0).2)
    rw [le_iff_monotone_le_of_ne hmonoX h10.1, le_iff_monotone_le_of_ne hmonoY h10.2,
      le_iff_monotone_le_of_ne hmonoX h20.1, le_iff_monotone_le_of_ne hmonoY h20.2]
  have hI2 : fourEventI2 ν = fourEventI2 (rankLaw ν) := by
    rw [fourEventI2, fourEventI2, ← hpi,
      map_measureReal_apply hmap_meas measurableSet_patternI2]
    refine measureReal_congr ?_
    filter_upwards [pi_fin4_no_cdf_ties_ae ν] with v hv
    have h10 := hv 1 0 (by decide)
    have h20 := hv 2 0 (by decide)
    have h30 := hv 3 0 (by decide)
    change ((v 1).1 ≤ (v 0).1 ∧ (v 1).2 ≤ (v 0).2 ∧ (v 2).1 ≤ (v 0).1 ∧ (v 3).2 ≤ (v 0).2) ↔
      (ProbabilityTheory.cdf (ν.map Prod.fst) (v 1).1 ≤
          ProbabilityTheory.cdf (ν.map Prod.fst) (v 0).1 ∧
        ProbabilityTheory.cdf (ν.map Prod.snd) (v 1).2 ≤
          ProbabilityTheory.cdf (ν.map Prod.snd) (v 0).2 ∧
        ProbabilityTheory.cdf (ν.map Prod.fst) (v 2).1 ≤
          ProbabilityTheory.cdf (ν.map Prod.fst) (v 0).1 ∧
        ProbabilityTheory.cdf (ν.map Prod.snd) (v 3).2 ≤
          ProbabilityTheory.cdf (ν.map Prod.snd) (v 0).2)
    rw [le_iff_monotone_le_of_ne hmonoX h10.1, le_iff_monotone_le_of_ne hmonoY h10.2,
      le_iff_monotone_le_of_ne hmonoX h20.1, le_iff_monotone_le_of_ne hmonoY h30.2]
  have hI3 : fourEventI3 ν = fourEventI3 (rankLaw ν) := by
    rw [fourEventI3, fourEventI3, ← hpi,
      map_measureReal_apply hmap_meas measurableSet_patternI3]
    refine measureReal_congr ?_
    filter_upwards [pi_fin4_no_cdf_ties_ae ν] with v hv
    have h20 := hv 2 0 (by decide)
    have h21 := hv 2 1 (by decide)
    have h30 := hv 3 0 (by decide)
    have h31 := hv 3 1 (by decide)
    change ((v 2).1 ≤ (v 0).1 ∧ (v 2).2 ≤ (v 1).2 ∧ (v 3).1 ≤ (v 0).1 ∧ (v 3).2 ≤ (v 1).2) ↔
      (ProbabilityTheory.cdf (ν.map Prod.fst) (v 2).1 ≤
          ProbabilityTheory.cdf (ν.map Prod.fst) (v 0).1 ∧
        ProbabilityTheory.cdf (ν.map Prod.snd) (v 2).2 ≤
          ProbabilityTheory.cdf (ν.map Prod.snd) (v 1).2 ∧
        ProbabilityTheory.cdf (ν.map Prod.fst) (v 3).1 ≤
          ProbabilityTheory.cdf (ν.map Prod.fst) (v 0).1 ∧
        ProbabilityTheory.cdf (ν.map Prod.snd) (v 3).2 ≤
          ProbabilityTheory.cdf (ν.map Prod.snd) (v 1).2)
    rw [le_iff_monotone_le_of_ne hmonoX h20.1, le_iff_monotone_le_of_ne hmonoY h21.2,
      le_iff_monotone_le_of_ne hmonoX h30.1, le_iff_monotone_le_of_ne hmonoY h31.2]
  rw [fourEventStat, fourEventStat, hI1, hI2, hI3]

private theorem rankLaw_eq_volume_iff_prod (ν : Measure (ℝ × ℝ)) [IsProbabilityMeasure ν]
    [NoAtoms (ν.map Prod.fst)] [NoAtoms (ν.map Prod.snd)] :
    rankLaw ν = (volume : Measure (I × I)) ↔ ν = (ν.map Prod.fst).prod (ν.map Prod.snd) := by
  have : IsProbabilityMeasure (ν.map Prod.fst) :=
    ⟨by rw [Measure.map_apply measurable_fst MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have : IsProbabilityMeasure (ν.map Prod.snd) :=
    ⟨by rw [Measure.map_apply measurable_snd MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  let rX : ℝ → I := fun x =>
    ⟨ProbabilityTheory.cdf (ν.map Prod.fst) x,
      ProbabilityTheory.cdf_nonneg _ _, ProbabilityTheory.cdf_le_one _ _⟩
  let rY : ℝ → I := fun y =>
    ⟨ProbabilityTheory.cdf (ν.map Prod.snd) y,
      ProbabilityTheory.cdf_nonneg _ _, ProbabilityTheory.cdf_le_one _ _⟩
  have hrX : Measurable rX :=
    ((continuous_cdf_of_noAtoms (μ := ν.map Prod.fst)).subtype_mk _).measurable
  have hrY : Measurable rY :=
    ((continuous_cdf_of_noAtoms (μ := ν.map Prod.snd)).subtype_mk _).measurable
  have hrank : rankMap ν = Prod.map rX rY := rfl
  constructor
  · intro hvol
    refine measure_ext_of_Iic_prod (fun n : ℕ => (n : ℝ)) (fun x => exists_nat_ge x)
      Nat.mono_cast fun a b => ?_
    let A : Set (ℝ × ℝ) := Set.Iic a ×ˢ Set.Iic b
    let B : Set (ℝ × ℝ) := rankMap ν ⁻¹' (Set.Iic (rX a) ×ˢ Set.Iic (rY b))
    have hAB : A ⊆ B := by
      rintro ⟨x, y⟩ ⟨hx, hy⟩
      exact ⟨ProbabilityTheory.monotone_cdf _ hx, ProbabilityTheory.monotone_cdf _ hy⟩
    have hA_meas : MeasurableSet A := measurableSet_Iic.prod measurableSet_Iic
    have hB_meas : MeasurableSet B :=
      (continuous_rankMap ν).measurable (measurableSet_Iic.prod measurableSet_Iic)
    let DX : Set ℝ := {x : ℝ | ProbabilityTheory.cdf (ν.map Prod.fst) x ≤ (rX a).val} \ Set.Iic a
    let DY : Set ℝ := {y : ℝ | ProbabilityTheory.cdf (ν.map Prod.snd) y ≤ (rY b).val} \ Set.Iic b
    have hDX_null : (ν.map Prod.fst) DX = 0 := by
      have hsub : Set.Iic a ⊆ {x : ℝ | ProbabilityTheory.cdf (ν.map Prod.fst) x ≤ (rX a).val} :=
        fun x hx => ProbabilityTheory.monotone_cdf _ hx
      rw [measure_sdiff hsub nullMeasurableSet_Iic (measure_ne_top (ν.map Prod.fst) _),
        cdf_preimage_Iic_measure (rX a), ProbabilityTheory.ofReal_cdf, tsub_self]
    have hDY_null : (ν.map Prod.snd) DY = 0 := by
      have hsub : Set.Iic b ⊆ {y : ℝ | ProbabilityTheory.cdf (ν.map Prod.snd) y ≤ (rY b).val} :=
        fun y hy => ProbabilityTheory.monotone_cdf _ hy
      rw [measure_sdiff hsub nullMeasurableSet_Iic (measure_ne_top (ν.map Prod.snd) _),
        cdf_preimage_Iic_measure (rY b), ProbabilityTheory.ofReal_cdf, tsub_self]
    have hDX_meas : MeasurableSet DX :=
      ((continuous_cdf_of_noAtoms (μ := ν.map Prod.fst)).measurable measurableSet_Iic).diff
        measurableSet_Iic
    have hDY_meas : MeasurableSet DY :=
      ((continuous_cdf_of_noAtoms (μ := ν.map Prod.snd)).measurable measurableSet_Iic).diff
        measurableSet_Iic
    have hdiff_sub : B \ A ⊆ (Prod.fst ⁻¹' DX) ∪ (Prod.snd ⁻¹' DY) := by
      rintro ⟨x, y⟩ ⟨⟨hxB, hyB⟩, hnotA⟩
      by_cases hxa : x ≤ a
      · right
        exact ⟨hyB, fun hyb => hnotA ⟨hxa, hyb⟩⟩
      · left
        exact ⟨hxB, hxa⟩
    have hdiff_null : ν (B \ A) = 0 := by
      refine measure_mono_null hdiff_sub (measure_union_null ?_ ?_)
      · rwa [← Measure.map_apply measurable_fst hDX_meas]
      · rwa [← Measure.map_apply measurable_snd hDY_meas]
    have hνAB : ν A = ν B := by
      have h1 := measure_sdiff hAB hA_meas.nullMeasurableSet (measure_ne_top ν A)
      rw [hdiff_null] at h1
      have hle : ν A ≤ ν B := measure_mono hAB
      have h2 := add_tsub_cancel_of_le hle
      rw [h1.symm, add_zero] at h2
      exact h2
    rw [hνAB]
    have hB_eq : ν B = (rankLaw ν) (Set.Iic (rX a) ×ˢ Set.Iic (rY b)) :=
      (Measure.map_apply (continuous_rankMap ν).measurable
        (measurableSet_Iic.prod measurableSet_Iic)).symm
    rw [hB_eq, hvol, Measure.volume_eq_prod, Measure.prod_prod,
      unitInterval.volume_Iic, unitInterval.volume_Iic,
      ProbabilityTheory.ofReal_cdf, ProbabilityTheory.ofReal_cdf, Measure.prod_prod]
  · intro hprod
    rw [rankLaw, hrank, hprod, ← Measure.map_prod_map _ _ hrX hrY,
      map_cdf_eq_volume, map_cdf_eq_volume, Measure.volume_eq_prod]

theorem fourEventStat_atomless_zero_iff_indep
    (ν : Measure (ℝ × ℝ)) [IsProbabilityMeasure ν]
    [NoAtoms (ν.map Prod.fst)] [NoAtoms (ν.map Prod.snd)] :
    fourEventStat ν = fourEventStat (rankLaw ν) ∧
    0 ≤ fourEventStat ν ∧
    (fourEventStat (rankLaw ν) = 0 ↔ ν = (ν.map Prod.fst).prod (ν.map Prod.snd)) ∧
    (fourEventStat ν = 0 ↔ ν = (ν.map Prod.fst).prod (ν.map Prod.snd)) := by
  have hmarg := rankLaw_marginals ν
  have hA := fourEventStat_eq_integral_and_zero_iff_uniform (rankLaw ν) hmarg.1 hmarg.2
  have heq := fourEventStat_eq_rankLaw ν
  have hzero : fourEventStat (rankLaw ν) = 0 ↔ ν = (ν.map Prod.fst).prod (ν.map Prod.snd) :=
    hA.2.2.trans (rankLaw_eq_volume_iff_prod ν)
  refine ⟨heq, ?_, hzero, ?_⟩
  · rw [heq]
    exact hA.2.1
  · rw [heq]
    exact hzero

private theorem noAtoms_of_nullSingleton_real {μ : Measure ℝ} [IsFiniteMeasure μ]
    (h0 : ∀ x : ℝ, μ {x} = 0) : NoAtoms μ := by
  rw [noAtoms_iff_forall_exists]
  intro s hs hpos
  have hne0 : μ s ≠ 0 := hpos.ne'
  have htop : μ s ≠ ⊤ := measure_ne_top μ s
  let ν : Measure ℝ := (μ s)⁻¹ • μ.restrict s
  have : IsProbabilityMeasure ν := by
    refine ⟨?_⟩
    rw [smul_apply, Measure.restrict_apply_univ, smul_eq_mul,
      ENNReal.inv_mul_cancel hne0 htop]
  have hν0 : ∀ x : ℝ, ν {x} = 0 := by
    intro x
    have hle : μ.restrict s {x} ≤ μ {x} := Measure.restrict_apply_le s {x}
    rw [h0 x, nonpos_iff_eq_zero] at hle
    simp [ν, hle]
  have hcont : Continuous (ProbabilityTheory.cdf ν) := by
    rw [continuous_iff_continuousAt]
    intro x
    rw [(ProbabilityTheory.monotone_cdf ν).continuousAt_iff_leftLim_eq_rightLim]
    rw [(ProbabilityTheory.cdf ν).rightLim_eq x]
    have hsing : (ProbabilityTheory.cdf ν).measure {x} = 0 := by
      rw [ProbabilityTheory.measure_cdf]
      exact hν0 x
    rw [StieltjesFunction.measure_singleton, ENNReal.ofReal_eq_zero, sub_nonpos] at hsing
    exact le_antisymm ((ProbabilityTheory.monotone_cdf ν).leftLim_le le_rfl) hsing
  have hbot := (ProbabilityTheory.tendsto_cdf_atBot ν).eventually
    (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  obtain ⟨a, ha⟩ := Filter.eventually_atBot.1 hbot
  have ha_lt : ProbabilityTheory.cdf ν a < 1 / 2 := ha a le_rfl
  have htop_lim := (ProbabilityTheory.tendsto_cdf_atTop ν).eventually
    (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))
  obtain ⟨b, hb⟩ := Filter.eventually_atTop.1 htop_lim
  have hb_gt : 1 / 2 < ProbabilityTheory.cdf ν b := hb b le_rfl
  have hab : a ≤ b := by
    by_contra hlt
    have hmono := ProbabilityTheory.monotone_cdf ν (le_of_not_ge hlt)
    linarith
  have hmid : (1 / 2 : ℝ) ∈ Set.Icc (ProbabilityTheory.cdf ν a) (ProbabilityTheory.cdf ν b) :=
    ⟨ha_lt.le, hb_gt.le⟩
  obtain ⟨c, _, hc⟩ := intermediate_value_Icc hab hcont.continuousOn hmid
  refine ⟨s ∩ Set.Iic c, Set.inter_subset_left, hs.inter measurableSet_Iic, ?_, ?_⟩
  · have hνc : ν (Set.Iic c) = ENNReal.ofReal (1 / 2) := by
      rw [← ProbabilityTheory.ofReal_cdf ν c, hc]
    have hνc' : ν (Set.Iic c) = (μ s)⁻¹ * μ (s ∩ Set.Iic c) := by
      rw [smul_apply, Measure.restrict_apply measurableSet_Iic, Set.inter_comm, smul_eq_mul]
    have hmul : μ (s ∩ Set.Iic c) = μ s * ENNReal.ofReal (1 / 2) := by
      calc
        μ (s ∩ Set.Iic c) = μ s * ((μ s)⁻¹ * μ (s ∩ Set.Iic c)) := by
          rw [← mul_assoc, ENNReal.mul_inv_cancel hne0 htop, one_mul]
        _ = μ s * ENNReal.ofReal (1 / 2) := by rw [← hνc', hνc]
    rw [hmul]
    exact ENNReal.mul_pos hne0 (ENNReal.ofReal_pos.2 (by norm_num)).ne'
  · have hνc : ν (Set.Iic c) = ENNReal.ofReal (1 / 2) := by
      rw [← ProbabilityTheory.ofReal_cdf ν c, hc]
    have hνc' : ν (Set.Iic c) = (μ s)⁻¹ * μ (s ∩ Set.Iic c) := by
      rw [smul_apply, Measure.restrict_apply measurableSet_Iic, Set.inter_comm, smul_eq_mul]
    have hmul : μ (s ∩ Set.Iic c) = μ s * ENNReal.ofReal (1 / 2) := by
      calc
        μ (s ∩ Set.Iic c) = μ s * ((μ s)⁻¹ * μ (s ∩ Set.Iic c)) := by
          rw [← mul_assoc, ENNReal.mul_inv_cancel hne0 htop, one_mul]
        _ = μ s * ENNReal.ofReal (1 / 2) := by rw [← hνc', hνc]
    rw [hmul]
    have hfin_prod : μ s * ENNReal.ofReal (1 / 2) ≠ ⊤ :=
      ENNReal.mul_ne_top htop ENNReal.ofReal_ne_top
    rw [← ENNReal.toReal_lt_toReal hfin_prod htop, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by norm_num)]
    have hpos_real : 0 < (μ s).toReal := ENNReal.toReal_pos hne0 htop
    linarith

private theorem conformalRect_bounds
    (a₁ b₁ a₂ b₂ : ℝ) (hab₁ : a₁ < b₁) (hab₂ : a₂ < b₂)
    (Ω : ℝ × ℝ → ℝ)
    (hΩ_cont : ContinuousOn Ω (lightRayRect a₁ b₁ a₂ b₂))
    (hΩ_pos : ∀ p ∈ lightRayRect a₁ b₁ a₂ b₂, 0 < Ω p) :
    ∃ m M : ℝ, 0 < m ∧ (∀ p ∈ lightRayRect a₁ b₁ a₂ b₂, m ≤ Ω p ∧ Ω p ≤ M) ∧
      conformalRectRawMeasure a₁ b₁ a₂ b₂ Ω Set.univ ≠ 0 ∧
      conformalRectRawMeasure a₁ b₁ a₂ b₂ Ω Set.univ ≠ ⊤ := by
  let R := lightRayRect a₁ b₁ a₂ b₂
  have hR_comp : IsCompact R := isCompact_Icc.prod isCompact_Icc
  have hR_ne : R.Nonempty := ⟨(a₁, a₂), ⟨le_rfl, hab₁.le⟩, ⟨le_rfl, hab₂.le⟩⟩
  obtain ⟨pmin, hpminR, hmin⟩ := hR_comp.exists_isMinOn hR_ne hΩ_cont
  obtain ⟨pmax, _, hmax⟩ := hR_comp.exists_isMaxOn hR_ne hΩ_cont
  have hm : 0 < Ω pmin := hΩ_pos pmin hpminR
  have hvol_eq : (volume : Measure (ℝ × ℝ)) R =
      ENNReal.ofReal (b₁ - a₁) * ENNReal.ofReal (b₂ - a₂) := by
    change (volume : Measure (ℝ × ℝ)) (Set.Icc a₁ b₁ ×ˢ Set.Icc a₂ b₂) = _
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc]
  have hvol_pos : 0 < (volume : Measure (ℝ × ℝ)) R := by
    rw [hvol_eq]
    exact ENNReal.mul_pos (ENNReal.ofReal_pos.2 (sub_pos.2 hab₁)).ne'
      (ENNReal.ofReal_pos.2 (sub_pos.2 hab₂)).ne'
  have hvol_top : (volume : Measure (ℝ × ℝ)) R ≠ ⊤ := by
    rw [hvol_eq]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  have hR_meas : MeasurableSet R := measurableSet_Icc.prod measurableSet_Icc
  have hraw_eq : conformalRectRawMeasure a₁ b₁ a₂ b₂ Ω Set.univ =
      ∫⁻ p in R, ENNReal.ofReal (Ω p) ∂(volume : Measure (ℝ × ℝ)) := by
    rw [conformalRectRawMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hne0 : conformalRectRawMeasure a₁ b₁ a₂ b₂ Ω Set.univ ≠ 0 := by
    rw [hraw_eq]
    have hlow : ENNReal.ofReal (Ω pmin) * (volume : Measure (ℝ × ℝ)) R ≤
        ∫⁻ p in R, ENNReal.ofReal (Ω p) ∂(volume : Measure (ℝ × ℝ)) := by
      calc
        ENNReal.ofReal (Ω pmin) * (volume : Measure (ℝ × ℝ)) R
            = ∫⁻ _ in R, ENNReal.ofReal (Ω pmin) ∂(volume : Measure (ℝ × ℝ)) := by
              rw [setLIntegral_const]
        _ ≤ ∫⁻ p in R, ENNReal.ofReal (Ω p) ∂(volume : Measure (ℝ × ℝ)) :=
              setLIntegral_mono' hR_meas fun p hp => ENNReal.ofReal_le_ofReal (hmin hp)
    exact (lt_of_lt_of_le (ENNReal.mul_pos (ENNReal.ofReal_pos.2 hm).ne' hvol_pos.ne') hlow).ne'
  have htop : conformalRectRawMeasure a₁ b₁ a₂ b₂ Ω Set.univ ≠ ⊤ := by
    rw [hraw_eq]
    have hup : ∫⁻ p in R, ENNReal.ofReal (Ω p) ∂(volume : Measure (ℝ × ℝ)) ≤
        ENNReal.ofReal (Ω pmax) * (volume : Measure (ℝ × ℝ)) R := by
      calc
        ∫⁻ p in R, ENNReal.ofReal (Ω p) ∂(volume : Measure (ℝ × ℝ))
            ≤ ∫⁻ _ in R, ENNReal.ofReal (Ω pmax) ∂(volume : Measure (ℝ × ℝ)) :=
              setLIntegral_mono' hR_meas fun p hp => ENNReal.ofReal_le_ofReal (hmax hp)
        _ = ENNReal.ofReal (Ω pmax) * (volume : Measure (ℝ × ℝ)) R := by
              rw [setLIntegral_const]
    exact ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hvol_top) hup
  exact ⟨Ω pmin, Ω pmax, hm, fun p hp => ⟨hmin hp, hmax hp⟩, hne0, htop⟩

private theorem conformalRectMeasure_prob_and_noAtoms
    (a₁ b₁ a₂ b₂ : ℝ) (hab₁ : a₁ < b₁) (hab₂ : a₂ < b₂)
    (Ω : ℝ × ℝ → ℝ)
    (hΩ_cont : ContinuousOn Ω (lightRayRect a₁ b₁ a₂ b₂))
    (hΩ_pos : ∀ p ∈ lightRayRect a₁ b₁ a₂ b₂, 0 < Ω p) :
    let ν := conformalRectMeasure a₁ b₁ a₂ b₂ Ω
    IsProbabilityMeasure ν ∧ NoAtoms (ν.map Prod.fst) ∧ NoAtoms (ν.map Prod.snd) := by
  obtain ⟨_, _, _, _, hne0, htop⟩ := conformalRect_bounds a₁ b₁ a₂ b₂ hab₁ hab₂ Ω hΩ_cont hΩ_pos
  let ν := conformalRectMeasure a₁ b₁ a₂ b₂ Ω
  have hprob : IsProbabilityMeasure ν := by
    refine ⟨?_⟩
    change ((conformalRectRawMeasure a₁ b₁ a₂ b₂ Ω Set.univ)⁻¹ •
      conformalRectRawMeasure a₁ b₁ a₂ b₂ Ω) Set.univ = 1
    rw [smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel hne0 htop]
  have : IsProbabilityMeasure (ν.map Prod.fst) :=
    ⟨by rw [Measure.map_apply measurable_fst MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have : IsProbabilityMeasure (ν.map Prod.snd) :=
    ⟨by rw [Measure.map_apply measurable_snd MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hX0 : ∀ x : ℝ, (ν.map Prod.fst) {x} = 0 := by
    intro x
    rw [Measure.map_apply measurable_fst (measurableSet_singleton x)]
    have hpre : (Prod.fst : ℝ × ℝ → ℝ) ⁻¹' {x} = ({x} : Set ℝ) ×ˢ (Set.univ : Set ℝ) := by
      ext ⟨u, v⟩; simp
    rw [hpre]
    change ((conformalRectRawMeasure a₁ b₁ a₂ b₂ Ω Set.univ)⁻¹ •
      conformalRectRawMeasure a₁ b₁ a₂ b₂ Ω) _ = 0
    rw [smul_apply, smul_eq_mul]
    have hvol0 : (volume : Measure (ℝ × ℝ)) (({x} : Set ℝ) ×ˢ Set.univ) = 0 := by
      rw [Measure.volume_eq_prod, Measure.prod_prod, measure_singleton, zero_mul]
    have hraw0 : conformalRectRawMeasure a₁ b₁ a₂ b₂ Ω (({x} : Set ℝ) ×ˢ Set.univ) = 0 := by
      have hac : conformalRectRawMeasure a₁ b₁ a₂ b₂ Ω ≪ (volume : Measure (ℝ × ℝ)) :=
        (withDensity_absolutelyContinuous _ _).trans Measure.restrict_le_self.absolutelyContinuous
      exact hac hvol0
    rw [hraw0, mul_zero]
  have hY0 : ∀ y : ℝ, (ν.map Prod.snd) {y} = 0 := by
    intro y
    rw [Measure.map_apply measurable_snd (measurableSet_singleton y)]
    have hpre : (Prod.snd : ℝ × ℝ → ℝ) ⁻¹' {y} = (Set.univ : Set ℝ) ×ˢ ({y} : Set ℝ) := by
      ext ⟨u, v⟩; simp
    rw [hpre]
    change ((conformalRectRawMeasure a₁ b₁ a₂ b₂ Ω Set.univ)⁻¹ •
      conformalRectRawMeasure a₁ b₁ a₂ b₂ Ω) _ = 0
    rw [smul_apply, smul_eq_mul]
    have hvol0 : (volume : Measure (ℝ × ℝ)) (Set.univ ×ˢ ({y} : Set ℝ)) = 0 := by
      rw [Measure.volume_eq_prod, Measure.prod_prod, measure_singleton, mul_zero]
    have hraw0 : conformalRectRawMeasure a₁ b₁ a₂ b₂ Ω (Set.univ ×ˢ ({y} : Set ℝ)) = 0 := by
      have hac : conformalRectRawMeasure a₁ b₁ a₂ b₂ Ω ≪ (volume : Measure (ℝ × ℝ)) :=
        (withDensity_absolutelyContinuous _ _).trans Measure.restrict_le_self.absolutelyContinuous
      exact hac hvol0
    rw [hraw0, mul_zero]
  exact ⟨hprob, noAtoms_of_nullSingleton_real hX0, noAtoms_of_nullSingleton_real hY0⟩

private theorem eqOn_lightRayRect_of_ae_eq
    (a₁ b₁ a₂ b₂ : ℝ) (hab₁ : a₁ < b₁) (hab₂ : a₂ < b₂)
    {φ ψ : ℝ × ℝ → ℝ}
    (hφ : ContinuousOn φ (lightRayRect a₁ b₁ a₂ b₂))
    (hψ : ContinuousOn ψ (lightRayRect a₁ b₁ a₂ b₂))
    (hae : φ =ᵐ[(volume : Measure (ℝ × ℝ)).restrict (lightRayRect a₁ b₁ a₂ b₂)] ψ) :
    Set.EqOn φ ψ (lightRayRect a₁ b₁ a₂ b₂) := by
  let R := lightRayRect a₁ b₁ a₂ b₂
  let U := openLightRayRect a₁ b₁ a₂ b₂
  have hU_open : IsOpen U := isOpen_Ioo.prod isOpen_Ioo
  have hUR : U ⊆ R := Set.prod_mono Set.Ioo_subset_Icc_self Set.Ioo_subset_Icc_self
  have hcl : R ⊆ closure U := by
    rw [show U = Set.Ioo a₁ b₁ ×ˢ Set.Ioo a₂ b₂ from rfl, closure_prod_eq,
      closure_Ioo hab₁.ne, closure_Ioo hab₂.ne]
    exact Subset.rfl
  have hU_eq : Set.EqOn φ ψ U := by
    intro p hp
    by_contra hne
    have hφp : ContinuousAt φ p :=
      hφ.continuousAt (Filter.mem_of_superset (hU_open.mem_nhds hp) hUR)
    have hψp : ContinuousAt ψ p :=
      hψ.continuousAt (Filter.mem_of_superset (hU_open.mem_nhds hp) hUR)
    have hev : ∀ᶠ q in nhds p, q ∈ U ∧ φ q ≠ ψ q :=
      Filter.Eventually.and (hU_open.mem_nhds hp)
        (((hφp.sub hψp).eventually_ne (sub_ne_zero.2 hne)).mono fun _ h => sub_ne_zero.1 h)
    obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1 hev
    have hsub : Metric.ball p r ⊆ {q : ℝ × ℝ | q ∈ R ∧ φ q ≠ ψ q} := by
      intro q hq
      have hq' := hball hq
      exact ⟨hUR hq'.1, hq'.2⟩
    have hR_meas : MeasurableSet R := measurableSet_Icc.prod measurableSet_Icc
    have hnull : (volume : Measure (ℝ × ℝ)) {q : ℝ × ℝ | q ∈ R ∧ φ q ≠ ψ q} = 0 := by
      rw [Filter.EventuallyEq, ae_restrict_iff' hR_meas, ae_iff] at hae
      convert hae using 2
      ext q
      simp only [Set.mem_ofPred_eq, not_imp]
    have hpos : 0 < (volume : Measure (ℝ × ℝ)) (Metric.ball p r) :=
      Metric.measure_ball_pos volume p hr
    exact hpos.ne' (measure_mono_null hsub hnull)
  exact hU_eq.of_subset_closure hφ hψ hUR hcl

private theorem conformalRectMeasure_withDensity
    (a₁ b₁ a₂ b₂ : ℝ) (hab₁ : a₁ < b₁) (hab₂ : a₂ < b₂)
    (Ω : ℝ × ℝ → ℝ)
    (hΩ_cont : ContinuousOn Ω (lightRayRect a₁ b₁ a₂ b₂))
    (hΩ_pos : ∀ p ∈ lightRayRect a₁ b₁ a₂ b₂, 0 < Ω p) :
    let Z : ℝ := (conformalRectRawMeasure a₁ b₁ a₂ b₂ Ω Set.univ).toReal
    0 < Z ∧
    conformalRectMeasure a₁ b₁ a₂ b₂ Ω =
      ((volume : Measure (ℝ × ℝ)).restrict (lightRayRect a₁ b₁ a₂ b₂)).withDensity
        fun p => ENNReal.ofReal (Ω p / Z) := by
  dsimp only
  let R := lightRayRect a₁ b₁ a₂ b₂
  let raw := conformalRectRawMeasure a₁ b₁ a₂ b₂ Ω
  obtain ⟨_, _, _, _, hne0, htop⟩ :=
    conformalRect_bounds a₁ b₁ a₂ b₂ hab₁ hab₂ Ω hΩ_cont hΩ_pos
  have hR_meas : MeasurableSet R := measurableSet_Icc.prod measurableSet_Icc
  let Z : ℝ := (raw Set.univ).toReal
  have hZ_pos : 0 < Z := ENNReal.toReal_pos hne0 htop
  have hZ_eq : ENNReal.ofReal Z = raw Set.univ := ENNReal.ofReal_toReal htop
  have hinv_eq : (raw Set.univ)⁻¹ = ENNReal.ofReal Z⁻¹ := by
    rw [← hZ_eq, ENNReal.ofReal_inv_of_pos hZ_pos]
  have hinv_top : (raw Set.univ)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.2 hne0
  refine ⟨hZ_pos, ?_⟩
  calc
    conformalRectMeasure a₁ b₁ a₂ b₂ Ω = (raw Set.univ)⁻¹ •
          ((volume : Measure (ℝ × ℝ)).restrict R).withDensity
            (fun p => ENNReal.ofReal (Ω p)) := rfl
    _ = ((volume : Measure (ℝ × ℝ)).restrict R).withDensity
          ((raw Set.univ)⁻¹ • fun p => ENNReal.ofReal (Ω p)) :=
          (withDensity_smul' _ _ hinv_top).symm
    _ = ((volume : Measure (ℝ × ℝ)).restrict R).withDensity
          fun p => ENNReal.ofReal (Ω p / Z) := by
          refine withDensity_congr_ae ?_
          filter_upwards [ae_restrict_mem hR_meas] with p hp
          simp only [Pi.smul_apply, smul_eq_mul, hinv_eq,
            ← ENNReal.ofReal_mul (inv_nonneg.2 hZ_pos.le), inv_mul_eq_div]

private theorem conformalRect_prod_imp_factor
    (a₁ b₁ a₂ b₂ : ℝ) (hab₁ : a₁ < b₁) (hab₂ : a₂ < b₂)
    (Ω : ℝ × ℝ → ℝ)
    (hΩ_cont : ContinuousOn Ω (lightRayRect a₁ b₁ a₂ b₂))
    (hΩ_pos : ∀ p ∈ lightRayRect a₁ b₁ a₂ b₂, 0 < Ω p)
    (hprod : conformalRectMeasure a₁ b₁ a₂ b₂ Ω =
      ((conformalRectMeasure a₁ b₁ a₂ b₂ Ω).map Prod.fst).prod
        ((conformalRectMeasure a₁ b₁ a₂ b₂ Ω).map Prod.snd)) :
    ∃ f g : ℝ → ℝ,
      (∀ u ∈ Set.Icc a₁ b₁, 0 < f u) ∧
      (∀ v ∈ Set.Icc a₂ b₂, 0 < g v) ∧
      ∀ u ∈ Set.Icc a₁ b₁, ∀ v ∈ Set.Icc a₂ b₂, Ω (u, v) = f u * g v := by
  let R := lightRayRect a₁ b₁ a₂ b₂
  let ν := conformalRectMeasure a₁ b₁ a₂ b₂ Ω
  obtain ⟨m, M, hm, hbounds, _, _⟩ :=
    conformalRect_bounds a₁ b₁ a₂ b₂ hab₁ hab₂ Ω hΩ_cont hΩ_pos
  have hR_meas : MeasurableSet R := measurableSet_Icc.prod measurableSet_Icc
  let Z : ℝ := (conformalRectRawMeasure a₁ b₁ a₂ b₂ Ω Set.univ).toReal
  have hZ_pos : 0 < Z :=
    (conformalRectMeasure_withDensity a₁ b₁ a₂ b₂ hab₁ hab₂ Ω hΩ_cont hΩ_pos).1
  have hν_wd : ν = ((volume : Measure (ℝ × ℝ)).restrict R).withDensity
      fun p => ENNReal.ofReal (Ω p / Z) :=
    (conformalRectMeasure_withDensity a₁ b₁ a₂ b₂ hab₁ hab₂ Ω hΩ_cont hΩ_pos).2
  let f₀ : ℝ → ℝ := fun u => ∫ v in Set.Icc a₂ b₂, Ω (u, v)
  let g₀ : ℝ → ℝ := fun v => ∫ u in Set.Icc a₁ b₁, Ω (u, v)
  have hf₀_cont : ContinuousOn f₀ (Set.Icc a₁ b₁) := by
    refine continuousOn_of_dominated (bound := fun _ => M) ?_ ?_ (integrable_const M) ?_
    · intro u hu
      have hcu : ContinuousOn (fun v : ℝ => Ω (u, v)) (Set.Icc a₂ b₂) :=
        hΩ_cont.comp (continuousOn_const.prodMk continuousOn_id) fun v hv => ⟨hu, hv⟩
      exact hcu.aestronglyMeasurable measurableSet_Icc
    · intro u hu
      filter_upwards [ae_restrict_mem measurableSet_Icc] with v hv
      rw [Real.norm_eq_abs, abs_of_pos (hΩ_pos (u, v) ⟨hu, hv⟩)]
      exact (hbounds (u, v) ⟨hu, hv⟩).2
    · filter_upwards [ae_restrict_mem measurableSet_Icc] with v hv
      exact hΩ_cont.comp (continuousOn_id.prodMk continuousOn_const) fun u hu => ⟨hu, hv⟩
  have hg₀_cont : ContinuousOn g₀ (Set.Icc a₂ b₂) := by
    refine continuousOn_of_dominated (bound := fun _ => M) ?_ ?_ (integrable_const M) ?_
    · intro v hv
      have hcv : ContinuousOn (fun u : ℝ => Ω (u, v)) (Set.Icc a₁ b₁) :=
        hΩ_cont.comp (continuousOn_id.prodMk continuousOn_const) fun u hu => ⟨hu, hv⟩
      exact hcv.aestronglyMeasurable measurableSet_Icc
    · intro v hv
      filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
      rw [Real.norm_eq_abs, abs_of_pos (hΩ_pos (u, v) ⟨hu, hv⟩)]
      exact (hbounds (u, v) ⟨hu, hv⟩).2
    · filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
      exact hΩ_cont.comp (continuousOn_const.prodMk continuousOn_id) fun v hv => ⟨hu, hv⟩
  have hf₀_pos : ∀ u ∈ Set.Icc a₁ b₁, 0 < f₀ u := by
    intro u hu
    have hcu : ContinuousOn (fun v : ℝ => Ω (u, v)) (Set.Icc a₂ b₂) :=
      hΩ_cont.comp (continuousOn_const.prodMk continuousOn_id) fun v hv => ⟨hu, hv⟩
    have hint : Integrable (fun v : ℝ => Ω (u, v))
        ((volume : Measure ℝ).restrict (Set.Icc a₂ b₂)) :=
      hcu.integrableOn_Icc (μ := volume)
    have hlow : m * (b₂ - a₂) ≤ f₀ u := by
      calc
        m * (b₂ - a₂) = ∫ _ in Set.Icc a₂ b₂, m := by
          rw [setIntegral_const, smul_eq_mul, measureReal_def, Real.volume_Icc,
            ENNReal.toReal_ofReal (sub_nonneg.2 hab₂.le), mul_comm]
        _ ≤ ∫ v in Set.Icc a₂ b₂, Ω (u, v) := by
          refine setIntegral_mono_on (integrableOn_const (hs := measure_Icc_lt_top.ne))
            hint measurableSet_Icc ?_
          intro v hv
          exact (hbounds (u, v) ⟨hu, hv⟩).1
    exact lt_of_lt_of_le (mul_pos hm (sub_pos.2 hab₂)) hlow
  have hg₀_pos : ∀ v ∈ Set.Icc a₂ b₂, 0 < g₀ v := by
    intro v hv
    have hcv : ContinuousOn (fun u : ℝ => Ω (u, v)) (Set.Icc a₁ b₁) :=
      hΩ_cont.comp (continuousOn_id.prodMk continuousOn_const) fun u hu => ⟨hu, hv⟩
    have hint : Integrable (fun u : ℝ => Ω (u, v))
        ((volume : Measure ℝ).restrict (Set.Icc a₁ b₁)) :=
      hcv.integrableOn_Icc (μ := volume)
    have hlow : m * (b₁ - a₁) ≤ g₀ v := by
      calc
        m * (b₁ - a₁) = ∫ _ in Set.Icc a₁ b₁, m := by
          rw [setIntegral_const, smul_eq_mul, measureReal_def, Real.volume_Icc,
            ENNReal.toReal_ofReal (sub_nonneg.2 hab₁.le), mul_comm]
        _ ≤ ∫ u in Set.Icc a₁ b₁, Ω (u, v) := by
          refine setIntegral_mono_on (integrableOn_const (hs := measure_Icc_lt_top.ne))
            hint measurableSet_Icc ?_
          intro u hu
          exact (hbounds (u, v) ⟨hu, hv⟩).1
    exact lt_of_lt_of_le (mul_pos hm (sub_pos.2 hab₁)) hlow
  have hΩ_aem : AEMeasurable (fun p : ℝ × ℝ => ENNReal.ofReal (Ω p / Z))
      ((volume : Measure (ℝ × ℝ)).restrict R) :=
    ENNReal.continuous_ofReal.measurable.comp_aemeasurable
      ((hΩ_cont.div_const Z).aemeasurable hR_meas)
  have hfst_wd : ν.map Prod.fst = ((volume : Measure ℝ).restrict (Set.Icc a₁ b₁)).withDensity
      fun u => ENNReal.ofReal (f₀ u / Z) := by
    ext A hA
    rw [Measure.map_apply measurable_fst hA, hν_wd,
      withDensity_apply _ (measurable_fst hA), withDensity_apply _ hA]
    rw [Measure.restrict_restrict (measurable_fst hA),
      Measure.restrict_restrict hA]
    have hinter : (Prod.fst ⁻¹' A) ∩ R = (A ∩ Set.Icc a₁ b₁) ×ˢ Set.Icc a₂ b₂ := by
      ext ⟨u, v⟩; simp [R, lightRayRect]; tauto
    rw [hinter, Measure.volume_eq_prod, ← Measure.prod_restrict]
    have hΩ_aem' : AEMeasurable (fun p : ℝ × ℝ => ENNReal.ofReal (Ω p / Z))
        (((volume : Measure ℝ).restrict (A ∩ Set.Icc a₁ b₁)).prod
          ((volume : Measure ℝ).restrict (Set.Icc a₂ b₂))) := by
      rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
      exact hΩ_aem.mono_measure (Measure.restrict_mono
        (Set.prod_mono Set.inter_subset_right Subset.rfl) le_rfl)
    rw [lintegral_prod _ hΩ_aem']
    refine setLIntegral_congr_fun (hA.inter measurableSet_Icc) fun u hu => ?_
    have hcu : ContinuousOn (fun v : ℝ => Ω (u, v) / Z) (Set.Icc a₂ b₂) :=
      (hΩ_cont.comp (continuousOn_const.prodMk continuousOn_id)
        fun v hv => ⟨hu.2, hv⟩).div_const Z
    have hint : Integrable (fun v : ℝ => Ω (u, v) / Z)
        ((volume : Measure ℝ).restrict (Set.Icc a₂ b₂)) :=
      hcu.integrableOn_Icc (μ := volume)
    have hnn : 0 ≤ᵐ[(volume : Measure ℝ).restrict (Set.Icc a₂ b₂)] fun v => Ω (u, v) / Z := by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with v hv
      exact div_nonneg (hΩ_pos (u, v) ⟨hu.2, hv⟩).le hZ_pos.le
    rw [← ofReal_integral_eq_lintegral_ofReal hint hnn, integral_div]
  have hsnd_wd : ν.map Prod.snd = ((volume : Measure ℝ).restrict (Set.Icc a₂ b₂)).withDensity
      fun v => ENNReal.ofReal (g₀ v / Z) := by
    ext B hB
    rw [Measure.map_apply measurable_snd hB, hν_wd,
      withDensity_apply _ (measurable_snd hB), withDensity_apply _ hB]
    rw [Measure.restrict_restrict (measurable_snd hB),
      Measure.restrict_restrict hB]
    have hinter : (Prod.snd ⁻¹' B) ∩ R = Set.Icc a₁ b₁ ×ˢ (B ∩ Set.Icc a₂ b₂) := by
      ext ⟨u, v⟩; simp [R, lightRayRect]; tauto
    rw [hinter, Measure.volume_eq_prod, ← Measure.prod_restrict]
    have hΩ_aem' : AEMeasurable (fun p : ℝ × ℝ => ENNReal.ofReal (Ω p / Z))
        (((volume : Measure ℝ).restrict (Set.Icc a₁ b₁)).prod
          ((volume : Measure ℝ).restrict (B ∩ Set.Icc a₂ b₂))) := by
      rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
      exact hΩ_aem.mono_measure (Measure.restrict_mono
        (Set.prod_mono Subset.rfl Set.inter_subset_right) le_rfl)
    rw [lintegral_prod_symm _ hΩ_aem']
    refine setLIntegral_congr_fun (hB.inter measurableSet_Icc) fun v hv => ?_
    have hcv : ContinuousOn (fun u : ℝ => Ω (u, v) / Z) (Set.Icc a₁ b₁) :=
      (hΩ_cont.comp (continuousOn_id.prodMk continuousOn_const)
        fun u hu => ⟨hu, hv.2⟩).div_const Z
    have hint : Integrable (fun u : ℝ => Ω (u, v) / Z)
        ((volume : Measure ℝ).restrict (Set.Icc a₁ b₁)) :=
      hcv.integrableOn_Icc (μ := volume)
    have hnn : 0 ≤ᵐ[(volume : Measure ℝ).restrict (Set.Icc a₁ b₁)] fun u => Ω (u, v) / Z := by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
      exact div_nonneg (hΩ_pos (u, v) ⟨hu, hv.2⟩).le hZ_pos.le
    rw [← ofReal_integral_eq_lintegral_ofReal hint hnn, integral_div]
  have hf₀_aem : AEMeasurable (fun u : ℝ => ENNReal.ofReal (f₀ u / Z))
      ((volume : Measure ℝ).restrict (Set.Icc a₁ b₁)) :=
    ENNReal.continuous_ofReal.measurable.comp_aemeasurable
      ((hf₀_cont.div_const Z).aemeasurable measurableSet_Icc)
  have hg₀_aem : AEMeasurable (fun v : ℝ => ENNReal.ofReal (g₀ v / Z))
      ((volume : Measure ℝ).restrict (Set.Icc a₂ b₂)) :=
    ENNReal.continuous_ofReal.measurable.comp_aemeasurable
      ((hg₀_cont.div_const Z).aemeasurable measurableSet_Icc)
  have hprod_wd : (ν.map Prod.fst).prod (ν.map Prod.snd) =
      ((volume : Measure (ℝ × ℝ)).restrict R).withDensity
        fun p => ENNReal.ofReal ((f₀ p.1 / Z) * (g₀ p.2 / Z)) := by
    rw [hfst_wd, hsnd_wd, prod_withDensity₀ hf₀_aem hg₀_aem, Measure.prod_restrict,
      ← Measure.volume_eq_prod]
    refine withDensity_congr_ae ?_
    filter_upwards [ae_restrict_mem hR_meas] with p hp
    rw [ENNReal.ofReal_mul (div_nonneg (hf₀_pos p.1 hp.1).le hZ_pos.le)]
  have hf_R : ContinuousOn (fun p : ℝ × ℝ => f₀ p.1 / Z) R :=
    (hf₀_cont.div_const Z).comp continuousOn_fst fun p (hp : p ∈ R) => hp.1
  have hg_R : ContinuousOn (fun p : ℝ × ℝ => g₀ p.2 / Z) R :=
    (hg₀_cont.div_const Z).comp continuousOn_snd fun p (hp : p ∈ R) => hp.2
  have hprod_aem : AEMeasurable (fun p : ℝ × ℝ => ENNReal.ofReal ((f₀ p.1 / Z) * (g₀ p.2 / Z)))
      ((volume : Measure (ℝ × ℝ)).restrict R) :=
    ENNReal.continuous_ofReal.measurable.comp_aemeasurable ((hf_R.mul hg_R).aemeasurable hR_meas)
  have hae_enn : (fun p : ℝ × ℝ => ENNReal.ofReal (Ω p / Z)) =ᵐ[
        (volume : Measure (ℝ × ℝ)).restrict R]
      fun p => ENNReal.ofReal ((f₀ p.1 / Z) * (g₀ p.2 / Z)) :=
    (withDensity_eq_iff_of_sigmaFinite hΩ_aem hprod_aem).1 (by
      rw [← hν_wd, ← hprod_wd]
      exact hprod)
  have hae_real : (fun p : ℝ × ℝ => Ω p / Z) =ᵐ[(volume : Measure (ℝ × ℝ)).restrict R]
      fun p => (f₀ p.1 / Z) * (g₀ p.2 / Z) := by
    filter_upwards [hae_enn, ae_restrict_mem hR_meas] with p hp hpR
    have h1 := congrArg ENNReal.toReal hp
    rw [ENNReal.toReal_ofReal (div_nonneg (hΩ_pos p hpR).le hZ_pos.le),
      ENNReal.toReal_ofReal (mul_nonneg (div_nonneg (hf₀_pos p.1 hpR.1).le hZ_pos.le)
        (div_nonneg (hg₀_pos p.2 hpR.2).le hZ_pos.le))] at h1
    exact h1
  have heqOn := eqOn_lightRayRect_of_ae_eq a₁ b₁ a₂ b₂ hab₁ hab₂
    (hΩ_cont.div_const Z) (hf_R.mul hg_R) hae_real
  refine ⟨fun u => f₀ u / Z, g₀, fun u hu => div_pos (hf₀_pos u hu) hZ_pos, hg₀_pos, ?_⟩
  intro u hu v hv
  have hpt := heqOn (x := (u, v)) ⟨hu, hv⟩
  have hZ_ne : Z ≠ 0 := hZ_pos.ne'
  simp only [Pi.mul_apply] at hpt
  field_simp [hZ_ne] at hpt ⊢
  linarith

private theorem conformalRect_factor_imp_prod
    (a₁ b₁ a₂ b₂ : ℝ) (hab₁ : a₁ < b₁) (hab₂ : a₂ < b₂)
    (Ω : ℝ × ℝ → ℝ)
    (hΩ_cont : ContinuousOn Ω (lightRayRect a₁ b₁ a₂ b₂))
    (hΩ_pos : ∀ p ∈ lightRayRect a₁ b₁ a₂ b₂, 0 < Ω p)
    (hfac : ∃ f g : ℝ → ℝ,
      (∀ u ∈ Set.Icc a₁ b₁, 0 < f u) ∧
      (∀ v ∈ Set.Icc a₂ b₂, 0 < g v) ∧
      ∀ u ∈ Set.Icc a₁ b₁, ∀ v ∈ Set.Icc a₂ b₂, Ω (u, v) = f u * g v) :
    conformalRectMeasure a₁ b₁ a₂ b₂ Ω =
      ((conformalRectMeasure a₁ b₁ a₂ b₂ Ω).map Prod.fst).prod
        ((conformalRectMeasure a₁ b₁ a₂ b₂ Ω).map Prod.snd) := by
  let R := lightRayRect a₁ b₁ a₂ b₂
  let raw := conformalRectRawMeasure a₁ b₁ a₂ b₂ Ω
  let ν := conformalRectMeasure a₁ b₁ a₂ b₂ Ω
  obtain ⟨_, _, _, _, hne0, htop⟩ :=
    conformalRect_bounds a₁ b₁ a₂ b₂ hab₁ hab₂ Ω hΩ_cont hΩ_pos
  have hR_meas : MeasurableSet R := measurableSet_Icc.prod measurableSet_Icc
  rcases hfac with ⟨f, g, hf_pos, hg_pos, hfg⟩
  have hv₀ : a₂ ∈ Set.Icc a₂ b₂ := ⟨le_rfl, hab₂.le⟩
  have hu₀ : a₁ ∈ Set.Icc a₁ b₁ := ⟨le_rfl, hab₁.le⟩
  have hf_cont : ContinuousOn f (Set.Icc a₁ b₁) := by
    have hcont_div : ContinuousOn (fun u => Ω (u, a₂) / g a₂) (Set.Icc a₁ b₁) :=
      (hΩ_cont.comp (continuousOn_id.prodMk continuousOn_const) fun u hu => ⟨hu, hv₀⟩).div_const _
    refine hcont_div.congr fun u hu => ?_
    dsimp only
    rw [hfg u hu a₂ hv₀, mul_div_cancel_right₀ _ (hg_pos a₂ hv₀).ne']
  have hg_cont : ContinuousOn g (Set.Icc a₂ b₂) := by
    have hcont_div : ContinuousOn (fun v => Ω (a₁, v) / f a₁) (Set.Icc a₂ b₂) :=
      (hΩ_cont.comp (continuousOn_const.prodMk continuousOn_id) fun v hv => ⟨hu₀, hv⟩).div_const _
    refine hcont_div.congr fun v hv => ?_
    dsimp only
    rw [hfg a₁ hu₀ v hv, mul_div_cancel_left₀ _ (hf_pos a₁ hu₀).ne']
  have hf_aem : AEMeasurable (fun u => ENNReal.ofReal (f u))
      ((volume : Measure ℝ).restrict (Set.Icc a₁ b₁)) :=
    ENNReal.continuous_ofReal.measurable.comp_aemeasurable
      (hf_cont.aemeasurable measurableSet_Icc)
  have hg_aem : AEMeasurable (fun v => ENNReal.ofReal (g v))
      ((volume : Measure ℝ).restrict (Set.Icc a₂ b₂)) :=
    ENNReal.continuous_ofReal.measurable.comp_aemeasurable
      (hg_cont.aemeasurable measurableSet_Icc)
  let μ₁ : Measure ℝ := ((volume : Measure ℝ).restrict (Set.Icc a₁ b₁)).withDensity
    fun u => ENNReal.ofReal (f u)
  let μ₂ : Measure ℝ := ((volume : Measure ℝ).restrict (Set.Icc a₂ b₂)).withDensity
    fun v => ENNReal.ofReal (g v)
  have hraw_prod : raw = μ₁.prod μ₂ := by
    rw [prod_withDensity₀ hf_aem hg_aem, Measure.prod_restrict, ← Measure.volume_eq_prod]
    refine withDensity_congr_ae ?_
    filter_upwards [ae_restrict_mem hR_meas] with p hp
    rw [hfg p.1 hp.1 p.2 hp.2, ENNReal.ofReal_mul (hf_pos p.1 hp.1).le]
  have huniv_prod : raw Set.univ = μ₁ Set.univ * μ₂ Set.univ := by
    rw [hraw_prod, ← Set.univ_prod_univ, Measure.prod_prod]
  have h1_ne0 : μ₁ Set.univ ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at huniv_prod
    exact hne0 huniv_prod
  have h2_ne0 : μ₂ Set.univ ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at huniv_prod
    exact hne0 huniv_prod
  have h1_top : μ₁ Set.univ ≠ ⊤ := by
    intro htop1
    rw [htop1, ENNReal.top_mul h2_ne0] at huniv_prod
    exact htop huniv_prod
  have h2_top : μ₂ Set.univ ≠ ⊤ := by
    intro htop2
    rw [htop2, ENNReal.mul_top h1_ne0] at huniv_prod
    exact htop huniv_prod
  let p₁ : Measure ℝ := (μ₁ Set.univ)⁻¹ • μ₁
  let p₂ : Measure ℝ := (μ₂ Set.univ)⁻¹ • μ₂
  have : IsProbabilityMeasure p₁ :=
    ⟨by rw [smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel h1_ne0 h1_top]⟩
  have : IsProbabilityMeasure p₂ :=
    ⟨by rw [smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel h2_ne0 h2_top]⟩
  have hν_eq : ν = p₁.prod p₂ := by
    rw [show p₁.prod p₂ = ((μ₁ Set.univ)⁻¹ • μ₁).prod ((μ₂ Set.univ)⁻¹ • μ₂) from rfl,
      Measure.prod_smul_left, Measure.prod_smul_right, smul_smul,
      ← ENNReal.mul_inv (Or.inl h1_ne0) (Or.inl h1_top), ← huniv_prod, ← hraw_prod]
    rfl
  have hfst_eq : ν.map Prod.fst = p₁ := by
    rw [hν_eq]
    exact Measure.fst_prod
  have hsnd_eq : ν.map Prod.snd = p₂ := by
    rw [hν_eq]
    exact Measure.snd_prod
  change ν = (ν.map Prod.fst).prod (ν.map Prod.snd)
  rw [hfst_eq, hsnd_eq, hν_eq]

theorem fourEventStat_conformal_rect_zero_iff_product
    (a₁ b₁ a₂ b₂ : ℝ) (hab₁ : a₁ < b₁) (hab₂ : a₂ < b₂)
    (Ω : ℝ × ℝ → ℝ)
    (hΩ_cont : ContinuousOn Ω (lightRayRect a₁ b₁ a₂ b₂))
    (hΩ_pos : ∀ p ∈ lightRayRect a₁ b₁ a₂ b₂, 0 < Ω p) :
    let ν := conformalRectMeasure a₁ b₁ a₂ b₂ Ω
    IsProbabilityMeasure ν ∧
    (fourEventStat (rankLaw ν) = 0 ↔
      ∃ f g : ℝ → ℝ,
        (∀ u ∈ Set.Icc a₁ b₁, 0 < f u) ∧
        (∀ v ∈ Set.Icc a₂ b₂, 0 < g v) ∧
        ∀ u ∈ Set.Icc a₁ b₁, ∀ v ∈ Set.Icc a₂ b₂, Ω (u, v) = f u * g v) := by
  dsimp only
  let ν := conformalRectMeasure a₁ b₁ a₂ b₂ Ω
  obtain ⟨hprob, hnoX, hnoY⟩ :=
    conformalRectMeasure_prob_and_noAtoms a₁ b₁ a₂ b₂ hab₁ hab₂ Ω hΩ_cont hΩ_pos
  have : IsProbabilityMeasure ν := hprob
  have : NoAtoms (ν.map Prod.fst) := hnoX
  have : NoAtoms (ν.map Prod.snd) := hnoY
  refine ⟨hprob, ?_⟩
  rw [(fourEventStat_atomless_zero_iff_indep ν).2.2.1]
  exact ⟨conformalRect_prod_imp_factor a₁ b₁ a₂ b₂ hab₁ hab₂ Ω hΩ_cont hΩ_pos,
    conformalRect_factor_imp_prod a₁ b₁ a₂ b₂ hab₁ hab₂ Ω hΩ_cont hΩ_pos⟩

theorem fourEventStat_conformal_rect_zero_iff_product_and_flat
    (a₁ b₁ a₂ b₂ : ℝ) (hab₁ : a₁ < b₁) (hab₂ : a₂ < b₂)
    (Ω : ℝ × ℝ → ℝ)
    (hΩ_cont : ContinuousOn Ω (lightRayRect a₁ b₁ a₂ b₂))
    (hΩ_pos : ∀ p ∈ lightRayRect a₁ b₁ a₂ b₂, 0 < Ω p)
    (hΩ_smooth : ContDiffOn ℝ 2 Ω (openLightRayRect a₁ b₁ a₂ b₂)) :
    let ν := conformalRectMeasure a₁ b₁ a₂ b₂ Ω
    (fourEventStat (rankLaw ν) = 0 ↔
      ∃ f g : ℝ → ℝ,
        (∀ u ∈ Set.Icc a₁ b₁, 0 < f u) ∧
        (∀ v ∈ Set.Icc a₂ b₂, 0 < g v) ∧
        ∀ u ∈ Set.Icc a₁ b₁, ∀ v ∈ Set.Icc a₂ b₂, Ω (u, v) = f u * g v) ∧
    (fourEventStat (rankLaw ν) = 0 ↔
      ∀ u ∈ Set.Ioo a₁ b₁, ∀ v ∈ Set.Ioo a₂ b₂, nullLogMixedDeriv Ω (u, v) = 0) := by
  dsimp only
  have hc1 := (fourEventStat_conformal_rect_zero_iff_product a₁ b₁ a₂ b₂ hab₁ hab₂ Ω
    hΩ_cont hΩ_pos).2
  refine ⟨hc1, hc1.trans ?_⟩
  let U := openLightRayRect a₁ b₁ a₂ b₂
  let L := fun r : ℝ × ℝ => Real.log (Ω r)
  let φ := fun q : ℝ × ℝ => fderiv ℝ L q (0, 1)
  have hU_open : IsOpen U := isOpen_Ioo.prod isOpen_Ioo
  have hUR_sub : U ⊆ lightRayRect a₁ b₁ a₂ b₂ :=
    Set.prod_mono Set.Ioo_subset_Icc_self Set.Ioo_subset_Icc_self
  have hL : ContDiffOn ℝ 2 L U :=
    Real.contDiffOn_log.comp hΩ_smooth fun p hp => (hΩ_pos p (hUR_sub hp)).ne'
  have hL_fderiv : ContDiffOn ℝ 1 (fderiv ℝ L) U :=
    hL.fderiv_of_isOpen hU_open (by norm_num)
  have hφ : ContDiffOn ℝ 1 φ U := hL_fderiv.clm_apply contDiffOn_const
  have hderiv_v : ∀ u ∈ Set.Ioo a₁ b₁, ∀ v ∈ Set.Ioo a₂ b₂,
      HasDerivAt (fun y : ℝ => L (u, y)) (φ (u, v)) v := by
    intro u hu v hv
    have hp : (u, v) ∈ U := ⟨hu, hv⟩
    have hdiff : DifferentiableAt ℝ L (u, v) :=
      (hL.differentiableOn (by norm_num)).differentiableAt (hU_open.mem_nhds hp)
    exact hdiff.hasFDerivAt.comp_hasDerivAt v ((hasDerivAt_const v u).prodMk (hasDerivAt_id v))
  have hderiv_u : ∀ u ∈ Set.Ioo a₁ b₁, ∀ v ∈ Set.Ioo a₂ b₂,
      HasDerivAt (fun x : ℝ => φ (x, v)) (nullLogMixedDeriv Ω (u, v)) u := by
    intro u hu v hv
    have hp : (u, v) ∈ U := ⟨hu, hv⟩
    have hdiff : DifferentiableAt ℝ φ (u, v) :=
      (hφ.differentiableOn (by norm_num)).differentiableAt (hU_open.mem_nhds hp)
    exact hdiff.hasFDerivAt.comp_hasDerivAt u ((hasDerivAt_id u).prodMk (hasDerivAt_const u v))
  let u₀ : ℝ := (a₁ + b₁) / 2
  let v₀ : ℝ := (a₂ + b₂) / 2
  have hu₀ : u₀ ∈ Set.Ioo a₁ b₁ := ⟨by dsimp only [u₀]; linarith, by dsimp only [u₀]; linarith⟩
  have hv₀ : v₀ ∈ Set.Ioo a₂ b₂ := ⟨by dsimp only [v₀]; linarith, by dsimp only [v₀]; linarith⟩
  constructor
  · rintro ⟨f, g, hf_pos, hg_pos, hfg⟩ u hu v hv
    have hφ_indep : ∀ x ∈ Set.Ioo a₁ b₁, φ (x, v) = φ (u₀, v) := by
      intro x hx
      have h1 : HasDerivAt (fun y : ℝ => L (x, y)) (φ (x, v)) v := hderiv_v x hx v hv
      have h2 : HasDerivAt (fun y : ℝ => (Real.log (f x) - Real.log (f u₀)) + L (u₀, y))
          (φ (u₀, v)) v :=
        (hderiv_v u₀ hu₀ v hv).const_add (Real.log (f x) - Real.log (f u₀))
      have hev : (fun y : ℝ => L (x, y)) =ᶠ[nhds v]
          fun y : ℝ => (Real.log (f x) - Real.log (f u₀)) + L (u₀, y) := by
        filter_upwards [isOpen_Ioo.mem_nhds hv] with y hy
        have hxI : x ∈ Set.Icc a₁ b₁ := Set.Ioo_subset_Icc_self hx
        have hu₀I : u₀ ∈ Set.Icc a₁ b₁ := Set.Ioo_subset_Icc_self hu₀
        have hyI : y ∈ Set.Icc a₂ b₂ := Set.Ioo_subset_Icc_self hy
        simp only [L, hfg x hxI y hyI, hfg u₀ hu₀I y hyI,
          Real.log_mul (hf_pos x hxI).ne' (hg_pos y hyI).ne',
          Real.log_mul (hf_pos u₀ hu₀I).ne' (hg_pos y hyI).ne']
        ring
      exact (h1.congr_of_eventuallyEq hev.symm).unique h2
    have hdu : HasDerivAt (fun x : ℝ => φ (x, v)) (nullLogMixedDeriv Ω (u, v)) u :=
      hderiv_u u hu v hv
    have hconst : HasDerivAt (fun _ : ℝ => φ (u₀, v)) 0 u := hasDerivAt_const u (φ (u₀, v))
    have hev : (fun x : ℝ => φ (x, v)) =ᶠ[nhds u] fun _ : ℝ => φ (u₀, v) := by
      filter_upwards [isOpen_Ioo.mem_nhds hu] with x hx
      exact hφ_indep x hx
    exact (hdu.congr_of_eventuallyEq hev.symm).unique hconst
  · intro hflat
    have hφ_const : ∀ u ∈ Set.Ioo a₁ b₁, ∀ v ∈ Set.Ioo a₂ b₂, φ (u, v) = φ (u₀, v) := by
      intro u hu v hv
      have hdiff : DifferentiableOn ℝ (fun x : ℝ => φ (x, v)) (Set.Ioo a₁ b₁) :=
        fun x hx => (hderiv_u x hx v hv).differentiableAt.differentiableWithinAt
      have hzero : Set.EqOn (deriv fun x : ℝ => φ (x, v)) 0 (Set.Ioo a₁ b₁) := by
        intro x hx
        rw [(hderiv_u x hx v hv).deriv, hflat x hx v hv]
        rfl
      exact isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo hdiff hzero hu hu₀
    have hL_split : ∀ u ∈ Set.Ioo a₁ b₁, ∀ v ∈ Set.Ioo a₂ b₂,
        L (u, v) - L (u₀, v) = L (u, v₀) - L (u₀, v₀) := by
      intro u hu v hv
      have hdiff : DifferentiableOn ℝ (fun y : ℝ => L (u, y) - L (u₀, y)) (Set.Ioo a₂ b₂) :=
        fun y hy =>
          ((hderiv_v u hu y hy).sub (hderiv_v u₀ hu₀ y hy)).differentiableAt.differentiableWithinAt
      have hzero : Set.EqOn (deriv fun y : ℝ => L (u, y) - L (u₀, y)) 0 (Set.Ioo a₂ b₂) := by
        intro y hy
        have hsub : HasDerivAt (fun y : ℝ => L (u, y) - L (u₀, y)) (φ (u, y) - φ (u₀, y)) y :=
          (hderiv_v u hu y hy).sub (hderiv_v u₀ hu₀ y hy)
        rw [hsub.deriv, hφ_const u hu y hy, sub_self]
        rfl
      exact isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo hdiff hzero hv hv₀
    let f : ℝ → ℝ := fun u => Ω (u, v₀) / Ω (u₀, v₀)
    let g : ℝ → ℝ := fun v => Ω (u₀, v)
    have hu₀I : u₀ ∈ Set.Icc a₁ b₁ := Set.Ioo_subset_Icc_self hu₀
    have hv₀I : v₀ ∈ Set.Icc a₂ b₂ := Set.Ioo_subset_Icc_self hv₀
    have hΩ₀_pos : 0 < Ω (u₀, v₀) := hΩ_pos (u₀, v₀) ⟨hu₀I, hv₀I⟩
    have hf_pos : ∀ u ∈ Set.Icc a₁ b₁, 0 < f u := fun u hu =>
      div_pos (hΩ_pos (u, v₀) ⟨hu, hv₀I⟩) hΩ₀_pos
    have hg_pos : ∀ v ∈ Set.Icc a₂ b₂, 0 < g v := fun v hv =>
      hΩ_pos (u₀, v) ⟨hu₀I, hv⟩
    have hopen_eq : Set.EqOn Ω (fun p => f p.1 * g p.2) (openLightRayRect a₁ b₁ a₂ b₂) := by
      rintro ⟨u, v⟩ ⟨hu, hv⟩
      have hlog := hL_split u hu v hv
      have huI : u ∈ Set.Icc a₁ b₁ := Set.Ioo_subset_Icc_self hu
      have hvI : v ∈ Set.Icc a₂ b₂ := Set.Ioo_subset_Icc_self hv
      have h1 : Real.log (Ω (u, v)) = Real.log (f u * g v) := by
        simp only [L, f, g] at hlog ⊢
        rw [Real.log_mul (div_pos (hΩ_pos (u, v₀) ⟨huI, hv₀I⟩) hΩ₀_pos).ne'
            (hΩ_pos (u₀, v) ⟨hu₀I, hvI⟩).ne',
          Real.log_div (hΩ_pos (u, v₀) ⟨huI, hv₀I⟩).ne' hΩ₀_pos.ne']
        linarith
      exact Real.log_injOn_pos (hΩ_pos (u, v) ⟨huI, hvI⟩)
        (mul_pos (hf_pos u huI) (hg_pos v hvI)) h1
    have hfg_cont : ContinuousOn (fun p : ℝ × ℝ => f p.1 * g p.2) (lightRayRect a₁ b₁ a₂ b₂) := by
      have hf_c : ContinuousOn (fun p : ℝ × ℝ => f p.1) (lightRayRect a₁ b₁ a₂ b₂) :=
        (hΩ_cont.comp (continuousOn_fst.prodMk continuousOn_const)
          fun p (hp : p ∈ lightRayRect a₁ b₁ a₂ b₂) => ⟨hp.1, hv₀I⟩).div_const _
      have hg_c : ContinuousOn (fun p : ℝ × ℝ => g p.2) (lightRayRect a₁ b₁ a₂ b₂) :=
        hΩ_cont.comp (continuousOn_const.prodMk continuousOn_snd)
          fun p (hp : p ∈ lightRayRect a₁ b₁ a₂ b₂) => ⟨hu₀I, hp.2⟩
      exact hf_c.mul hg_c
    have hUR : openLightRayRect a₁ b₁ a₂ b₂ ⊆ lightRayRect a₁ b₁ a₂ b₂ :=
      Set.prod_mono Set.Ioo_subset_Icc_self Set.Ioo_subset_Icc_self
    have hcl : lightRayRect a₁ b₁ a₂ b₂ ⊆ closure (openLightRayRect a₁ b₁ a₂ b₂) := by
      rw [openLightRayRect, closure_prod_eq, closure_Ioo hab₁.ne, closure_Ioo hab₂.ne]
      exact Subset.rfl
    have hclosed_eq := hopen_eq.of_subset_closure hΩ_cont hfg_cont hUR hcl
    exact ⟨f, g, hf_pos, hg_pos, fun u hu v hv => hclosed_eq (x := (u, v)) ⟨hu, hv⟩⟩

private theorem measurePreserving_block {β : Type*} [MeasurableSpace β]
    (μ : Measure β) [IsProbabilityMeasure μ] (m : ℕ) :
    MeasurePreserving
      (fun (s : Fin (4 * m) → β) (k : Fin m) (j : Fin 4) => s ⟨4 * k.val + j.val, by omega⟩)
      (Measure.pi fun _ : Fin (4 * m) => μ)
      (Measure.pi fun _ : Fin m => Measure.pi fun _ : Fin 4 => μ) := by
  let e : (Fin (4 * m) → β) ≃ᵐ (Fin m → Fin 4 → β) :=
    { toFun := fun s k j => s ⟨4 * k.val + j.val, by omega⟩
      invFun := fun g i => g ⟨i.val / 4, by omega⟩ ⟨i.val % 4, by omega⟩
      left_inv := fun s => by
        funext i
        dsimp only
        congr 1
        apply Fin.ext
        dsimp
        omega
      right_inv := fun g => by
        funext k j
        have hk : (4 * k.val + j.val) / 4 = k.val := by omega
        have hj : (4 * k.val + j.val) % 4 = j.val := by omega
        have hk' : (⟨(4 * k.val + j.val) / 4, by omega⟩ : Fin m) = k := Fin.ext hk
        have hj' : (⟨(4 * k.val + j.val) % 4, by omega⟩ : Fin 4) = j := Fin.ext hj
        simp only [hk', hj']
      measurable_toFun :=
        Measurable.of_eval fun k => Measurable.of_eval fun j => measurable_pi_apply _
      measurable_invFun :=
        Measurable.of_eval fun i =>
          (measurable_pi_apply (⟨i.val % 4, by omega⟩ : Fin 4)).comp
            (measurable_pi_apply (⟨i.val / 4, by omega⟩ : Fin m)) }
  let idx : Fin m × Fin 4 ≃ Fin (4 * m) :=
    { toFun := fun kj => ⟨4 * kj.1.val + kj.2.val, by omega⟩
      invFun := fun i => (⟨i.val / 4, by omega⟩, ⟨i.val % 4, by omega⟩)
      left_inv := fun ⟨k, j⟩ => by
        apply Prod.ext <;> apply Fin.ext <;> dsimp <;> omega
      right_inv := fun i => by
        apply Fin.ext; dsimp; omega }
  have hsymm : MeasurePreserving e.symm
      (Measure.pi fun _ : Fin m => Measure.pi fun _ : Fin 4 => μ)
      (Measure.pi fun _ : Fin (4 * m) => μ) := by
    refine ⟨e.symm.measurable, (Measure.pi_eq fun s _ => ?_).symm⟩
    rw [e.symm.map_apply]
    have hpre : e.symm ⁻¹' Set.univ.pi s =
        Set.univ.pi fun k : Fin m => Set.univ.pi fun j : Fin 4 =>
          s ⟨4 * k.val + j.val, by omega⟩ := by
      ext g
      simp only [Set.mem_preimage, Set.mem_univ_pi]
      constructor
      · intro h k j
        have hkj := h (idx (k, j))
        have hk : (4 * k.val + j.val) / 4 = k.val := by omega
        have hj : (4 * k.val + j.val) % 4 = j.val := by omega
        have hk' : (⟨(4 * k.val + j.val) / 4, by omega⟩ : Fin m) = k := Fin.ext hk
        have hj' : (⟨(4 * k.val + j.val) % 4, by omega⟩ : Fin 4) = j := Fin.ext hj
        change g ⟨(4 * k.val + j.val) / 4, _⟩ ⟨(4 * k.val + j.val) % 4, _⟩ ∈
          s ⟨4 * k.val + j.val, _⟩ at hkj
        simpa only [hk', hj'] using hkj
      · intro h i
        have hi := h ⟨i.val / 4, by omega⟩ ⟨i.val % 4, by omega⟩
        have heq : (⟨4 * (i.val / 4) + i.val % 4, by omega⟩ : Fin (4 * m)) = i := by
          apply Fin.ext; dsimp; omega
        change g ⟨i.val / 4, _⟩ ⟨i.val % 4, _⟩ ∈ s i
        simpa only [heq] using hi
    rw [hpre, Measure.pi_pi]
    simp_rw [Measure.pi_pi]
    rw [← Fintype.prod_prod_type']
    exact Fintype.prod_equiv idx (fun kj => μ (s (idx kj))) (fun i => μ (s i)) fun _ => rfl
  exact hsymm.symm e.symm

private theorem measurable_fourEventScore {α : Type*} [Preorder α] [TopologicalSpace α]
    [SecondCountableTopology α] [OrderClosedTopology α] [MeasurableSpace α]
    [OpensMeasurableSpace α] :
    Measurable (fourEventScore (α := α)) := by
  unfold fourEventScore
  have h1 : Measurable ((patternI1 (α := α)).indicator (fun _ => (1 : ℝ))) :=
    measurable_const.indicator measurableSet_patternI1
  have h2 : Measurable ((patternI2 (α := α)).indicator (fun _ => (1 : ℝ))) :=
    measurable_const.indicator measurableSet_patternI2
  have h3 : Measurable ((patternI3 (α := α)).indicator (fun _ => (1 : ℝ))) :=
    measurable_const.indicator measurableSet_patternI3
  exact ((h1.add (measurable_const.mul h3)).sub (measurable_const.mul h2)).sub measurable_const

private theorem fourEventScore_mem_Icc {α : Type*} [LE α] (v : Fin 4 → α × α) :
    fourEventScore v ∈ Set.Icc (-19 / 9 : ℝ) (26 / 9) := by
  classical
  unfold fourEventScore
  simp only [Set.mem_Icc, Set.indicator_apply]
  split_ifs <;> constructor <;> norm_num

private theorem integral_fourEventScore {α : Type*} [Preorder α] [TopologicalSpace α]
    [SecondCountableTopology α] [OrderClosedTopology α] [MeasurableSpace α]
    [OpensMeasurableSpace α] (μ : Measure (α × α)) [IsProbabilityMeasure μ] :
    (∫ v, fourEventScore v ∂(Measure.pi fun _ : Fin 4 => μ)) = fourEventStat μ := by
  let P4 := Measure.pi fun _ : Fin 4 => μ
  have h1 : Integrable (fun v => (patternI1 (α := α)).indicator (fun _ => (1 : ℝ)) v) P4 :=
    (integrable_const (1 : ℝ)).indicator measurableSet_patternI1
  have h2 : Integrable (fun v => (patternI2 (α := α)).indicator (fun _ => (1 : ℝ)) v) P4 :=
    (integrable_const (1 : ℝ)).indicator measurableSet_patternI2
  have h3 : Integrable (fun v => (patternI3 (α := α)).indicator (fun _ => (1 : ℝ)) v) P4 :=
    (integrable_const (1 : ℝ)).indicator measurableSet_patternI3
  have h2m : Integrable (fun v => 2 * (patternI2 (α := α)).indicator (fun _ => (1 : ℝ)) v) P4 :=
    h2.const_mul 2
  have h3m : Integrable (fun v => 2 * (patternI3 (α := α)).indicator (fun _ => (1 : ℝ)) v) P4 :=
    h3.const_mul 2
  have h13 : Integrable (fun v => (patternI1 (α := α)).indicator (fun _ => (1 : ℝ)) v +
      2 * (patternI3 (α := α)).indicator (fun _ => (1 : ℝ)) v) P4 := h1.add h3m
  have h132 : Integrable (fun v => (patternI1 (α := α)).indicator (fun _ => (1 : ℝ)) v +
      2 * (patternI3 (α := α)).indicator (fun _ => (1 : ℝ)) v -
      2 * (patternI2 (α := α)).indicator (fun _ => (1 : ℝ)) v) P4 := h13.sub h2m
  unfold fourEventScore fourEventStat fourEventI1 fourEventI2 fourEventI3
  rw [integral_sub h132 (integrable_const _), integral_sub h13 h2m,
    integral_add h1 h3m, integral_const_mul, integral_const_mul,
    integral_indicator_const _ measurableSet_patternI1,
    integral_indicator_const _ measurableSet_patternI2,
    integral_indicator_const _ measurableSet_patternI3,
    integral_const, probReal_univ]
  simp only [smul_eq_mul, mul_one, one_mul]
  rfl

theorem fourEventEmpirical_hoeffding
    {α : Type*} [Preorder α] [TopologicalSpace α] [SecondCountableTopology α]
    [OrderClosedTopology α] [MeasurableSpace α] [OpensMeasurableSpace α]
    (μ : Measure (α × α)) [IsProbabilityMeasure μ]
    (m : ℕ) (hm : 0 < m) (ε : ℝ) (hε : 0 ≤ ε) :
    (∫ s, fourEventEmpirical m s ∂(Measure.pi fun _ : Fin (4 * m) => μ)) =
      fourEventStat μ ∧
    (Measure.pi fun _ : Fin (4 * m) => μ).real
      {s | ε ≤ |fourEventEmpirical m s - fourEventStat μ|} ≤
      2 * Real.exp (-2 * (m : ℝ) * ε ^ 2 / 25) := by
  let P4 : Measure (Fin 4 → α × α) := Measure.pi fun _ : Fin 4 => μ
  let Pm : Measure (Fin m → Fin 4 → α × α) := Measure.pi fun _ : Fin m => P4
  let P4m : Measure (Fin (4 * m) → α × α) := Measure.pi fun _ : Fin (4 * m) => μ
  let block : (Fin (4 * m) → α × α) → (Fin m → Fin 4 → α × α) :=
    fun s k => groupSlice k s
  have hmp : MeasurePreserving block P4m Pm := measurePreserving_block μ m
  let emp : (Fin m → Fin 4 → α × α) → ℝ :=
    fun g => (∑ k : Fin m, fourEventScore (g k)) / (m : ℝ)
  have hemp_meas : Measurable emp :=
    (Finset.measurable_fun_sum Finset.univ fun k _ =>
      measurable_fourEventScore.comp (measurable_pi_apply k)).div_const _
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.2 hm
  have hm_ne : (m : ℝ) ≠ 0 := hm_pos.ne'
  have hint_score : ∀ k : Fin m, Integrable (fun g : Fin m → Fin 4 → α × α =>
      fourEventScore (g k)) Pm := by
    intro k
    refine Integrable.of_bound
      (measurable_fourEventScore.comp (measurable_pi_apply k)).aestronglyMeasurable 3
      (ae_of_all _ fun g => ?_)
    have hb := fourEventScore_mem_Icc (g k)
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith [hb.1, hb.2]
  have hexp_k : ∀ k : Fin m,
      (∫ g, fourEventScore (g k) ∂Pm) = fourEventStat μ := by
    intro k
    have heval := measurePreserving_eval (fun _ : Fin m => P4) k
    have hmap := integral_map (μ := Pm) (φ := Function.eval k)
      heval.measurable.aemeasurable measurable_fourEventScore.aestronglyMeasurable
    rw [heval.map_eq, integral_fourEventScore μ] at hmap
    exact hmap.symm
  have hexp : (∫ s, fourEventEmpirical m s ∂P4m) = fourEventStat μ := by
    have hmap := integral_map (μ := P4m) (φ := block)
      hmp.measurable.aemeasurable hemp_meas.aestronglyMeasurable
    rw [hmp.map_eq] at hmap
    change (∫ s, emp (block s) ∂P4m) = fourEventStat μ
    rw [← hmap]
    simp only [emp, integral_div, integral_finsetSum _ fun k _ => hint_score k,
      hexp_k, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hm_ne]
  refine ⟨hexp, ?_⟩
  have hmeas_event : MeasurableSet {g : Fin m → Fin 4 → α × α |
      ε ≤ |emp g - fourEventStat μ|} := by
    refine measurableSet_le measurable_const ?_
    simpa only [Real.norm_eq_abs, Pi.sub_apply] using (hemp_meas.sub measurable_const).norm
  have htail_eq : P4m.real {s | ε ≤ |fourEventEmpirical m s - fourEventStat μ|} =
      Pm.real {g | ε ≤ |emp g - fourEventStat μ|} := by
    have hpre : {s | ε ≤ |fourEventEmpirical m s - fourEventStat μ|} =
        block ⁻¹' {g | ε ≤ |emp g - fourEventStat μ|} := rfl
    rw [hpre, measureReal_def, hmp.measure_preimage hmeas_event.nullMeasurableSet,
      ← measureReal_def]
  rw [htail_eq]
  let X : Fin m → (Fin m → Fin 4 → α × α) → ℝ :=
    fun k g => fourEventScore (g k) - fourEventStat μ
  have hX_indep : iIndepFun X Pm :=
    ProbabilityTheory.iIndepFun_pi (μ := fun _ : Fin m => P4)
      (X := fun _ v => fourEventScore v - fourEventStat μ)
      fun _ => (measurable_fourEventScore.sub measurable_const).aemeasurable
  have hnegX_indep : iIndepFun (fun k => -X k) Pm :=
    ProbabilityTheory.iIndepFun_pi (μ := fun _ : Fin m => P4)
      (X := fun _ v => -(fourEventScore v - fourEventStat μ))
      fun _ => (measurable_fourEventScore.sub measurable_const).neg.aemeasurable
  let c : NNReal := (25 : NNReal) / 4
  have hc_eq : ((‖(26 / 9 : ℝ) - (-19 / 9)‖₊ / 2) ^ 2 : NNReal) = c := by
    ext
    simp only [c, NNReal.coe_pow, NNReal.coe_div, NNReal.coe_ofNat, coe_nnNorm, Real.norm_eq_abs]
    norm_num
  have hX_subG : ∀ k : Fin m, HasSubgaussianMGF (X k) c Pm := by
    intro k
    have hsub := ProbabilityTheory.hasSubgaussianMGF_of_mem_Icc
      (μ := Pm) (X := fun g : Fin m → Fin 4 → α × α => fourEventScore (g k))
      (a := (-19 / 9 : ℝ)) (b := (26 / 9 : ℝ))
      (measurable_fourEventScore.comp (measurable_pi_apply k)).aemeasurable
      (ae_of_all _ fun g => fourEventScore_mem_Icc (g k))
    rw [hexp_k k, hc_eq] at hsub
    exact hsub
  have hnegX_subG : ∀ k : Fin m, HasSubgaussianMGF (-X k) c Pm := fun k => (hX_subG k).neg
  have hsum_c : (2 * ((∑ _k : Fin m, c : NNReal) : ℝ)) = 25 * (m : ℝ) / 2 := by
    simp only [c, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_div, NNReal.coe_ofNat]
    ring
  have hupper : Pm.real {g | (m : ℝ) * ε ≤ ∑ k : Fin m, X k g} ≤
      Real.exp (-2 * (m : ℝ) * ε ^ 2 / 25) := by
    have h1 := ProbabilityTheory.HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun
      hX_indep (s := Finset.univ) (c := fun _ => c) (fun k _ => hX_subG k)
      (mul_nonneg hm_pos.le hε)
    refine h1.trans_eq ?_
    congr 1
    rw [hsum_c]
    field_simp [hm_ne]
  have hlower : Pm.real {g | (m : ℝ) * ε ≤ ∑ k : Fin m, (-X k) g} ≤
      Real.exp (-2 * (m : ℝ) * ε ^ 2 / 25) := by
    have h1 := ProbabilityTheory.HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun
      hnegX_indep (s := Finset.univ) (c := fun _ => c) (fun k _ => hnegX_subG k)
      (mul_nonneg hm_pos.le hε)
    refine h1.trans_eq ?_
    congr 1
    rw [hsum_c]
    field_simp [hm_ne]
  have hsub_union : {g | ε ≤ |emp g - fourEventStat μ|} ⊆
      {g | (m : ℝ) * ε ≤ ∑ k : Fin m, X k g} ∪ {g | (m : ℝ) * ε ≤ ∑ k : Fin m, (-X k) g} := by
    intro g hg
    have hsum_eq : (∑ k : Fin m, X k g) = (m : ℝ) * (emp g - fourEventStat μ) := by
      simp only [X, emp, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      field_simp [hm_ne]
    have hneg_sum : (∑ k : Fin m, (-X k) g) = -(∑ k : Fin m, X k g) := by
      simp only [Pi.neg_apply, Finset.sum_neg_distrib]
    have habs : (m : ℝ) * ε ≤ |∑ k : Fin m, X k g| := by
      rw [hsum_eq, abs_mul, abs_of_pos hm_pos]
      exact mul_le_mul_of_nonneg_left hg hm_pos.le
    rcases le_abs.1 habs with hpos | hneg
    · exact Or.inl hpos
    · exact Or.inr (show (m : ℝ) * ε ≤ ∑ k : Fin m, (-X k) g by rw [hneg_sum]; exact hneg)
  calc
    Pm.real {g | ε ≤ |emp g - fourEventStat μ|}
        ≤ Pm.real ({g | (m : ℝ) * ε ≤ ∑ k : Fin m, X k g} ∪
            {g | (m : ℝ) * ε ≤ ∑ k : Fin m, (-X k) g}) := measureReal_mono hsub_union
    _ ≤ Pm.real {g | (m : ℝ) * ε ≤ ∑ k : Fin m, X k g} +
          Pm.real {g | (m : ℝ) * ε ≤ ∑ k : Fin m, (-X k) g} := measureReal_union_le _ _
    _ ≤ Real.exp (-2 * (m : ℝ) * ε ^ 2 / 25) + Real.exp (-2 * (m : ℝ) * ε ^ 2 / 25) :=
          add_le_add hupper hlower
    _ = 2 * Real.exp (-2 * (m : ℝ) * ε ^ 2 / 25) := by ring

theorem fourEventStat_single_sprinkling_hoeffding_test
    (ε δ : ℝ) (hε : 0 < ε) (hδ : 0 < δ) :
    (∃ m₀ : ℕ, 0 < m₀ ∧
      ∀ m : ℕ, m₀ ≤ m → 2 * Real.exp (-2 * (m : ℝ) * ε ^ 2 / 25) ≤ δ) ∧
    (∀ m : ℕ, 0 < m → 2 * Real.exp (-2 * (m : ℝ) * ε ^ 2 / 25) ≤ δ →
      (Measure.pi fun _ : Fin (4 * m) => (volume : Measure (I × I))).real
        {s | ε ≤ fourEventEmpirical m s} ≤ δ ∧
      (∀ (μ : Measure (I × I)) [IsProbabilityMeasure μ],
        2 * ε ≤ fourEventStat μ →
        (∫ s, fourEventEmpirical m s ∂(Measure.pi fun _ : Fin (4 * m) => μ)) =
          fourEventStat μ ∧
        (Measure.pi fun _ : Fin (4 * m) => μ).real
          {s | fourEventEmpirical m s < ε} ≤ δ) ∧
      (∀ (ν : Measure (ℝ × ℝ)) [IsProbabilityMeasure ν]
        [NoAtoms (ν.map Prod.fst)] [NoAtoms (ν.map Prod.snd)],
        ν = (ν.map Prod.fst).prod (ν.map Prod.snd) →
        (Measure.pi fun _ : Fin (4 * m) => ν).real
          {s | ε ≤ fourEventEmpirical m s} ≤ δ) ∧
      (∀ (ν : Measure (ℝ × ℝ)) [IsProbabilityMeasure ν],
        2 * ε ≤ fourEventStat ν →
        (Measure.pi fun _ : Fin (4 * m) => ν).real
          {s | fourEventEmpirical m s < ε} ≤ δ)) := by
  constructor
  · have hc_pos : 0 < 2 * ε ^ 2 / 25 := by positivity
    have hlim : Filter.Tendsto (fun m : ℕ => 2 * Real.exp (-2 * (m : ℝ) * ε ^ 2 / 25))
        Filter.atTop (nhds 0) := by
      have h1 : Filter.Tendsto (fun m : ℕ => Real.exp (-(2 * ε ^ 2 / 25 * (m : ℝ))))
          Filter.atTop (nhds 0) :=
        Real.tendsto_exp_neg_atTop_nhds_zero.comp
          (Filter.Tendsto.const_mul_atTop hc_pos tendsto_natCast_atTop_atTop)
      have h2 : Filter.Tendsto (fun m : ℕ => 2 * Real.exp (-(2 * ε ^ 2 / 25 * (m : ℝ))))
          Filter.atTop (nhds (2 * 0)) := h1.const_mul 2
      rw [mul_zero] at h2
      refine h2.congr fun m => ?_
      congr 2
      ring
    have hev := hlim.eventually (Iic_mem_nhds hδ)
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 hev
    refine ⟨max N 1, by omega, fun m hm => hN m ((le_max_left N 1).trans hm)⟩
  · intro m hm hbound
    refine ⟨?_, ?_, ?_, ?_⟩
    · have hvol_zero : fourEventStat (volume : Measure (I × I)) = 0 := by
        have hX : (volume : Measure (I × I)).map Prod.fst = (volume : Measure I) := by
          rw [Measure.volume_eq_prod]
          exact Measure.fst_prod
        have hY : (volume : Measure (I × I)).map Prod.snd = (volume : Measure I) := by
          rw [Measure.volume_eq_prod]
          exact Measure.snd_prod
        exact (fourEventStat_eq_integral_and_zero_iff_uniform volume hX hY).2.2.2 rfl
      have hsub : {s : Fin (4 * m) → I × I | ε ≤ fourEventEmpirical m s} ⊆
          {s | ε ≤ |fourEventEmpirical m s - fourEventStat (volume : Measure (I × I))|} := by
        intro s hs
        simp only [Set.mem_ofPred_eq] at hs ⊢
        rw [hvol_zero, sub_zero]
        exact hs.trans (le_abs_self _)
      exact (measureReal_mono hsub).trans
        ((fourEventEmpirical_hoeffding (volume : Measure (I × I)) m hm ε hε.le).2.trans hbound)
    · intro μ _ hgap
      have hH := fourEventEmpirical_hoeffding μ m hm ε hε.le
      refine ⟨hH.1, ?_⟩
      have hsub : {s : Fin (4 * m) → I × I | fourEventEmpirical m s < ε} ⊆
          {s | ε ≤ |fourEventEmpirical m s - fourEventStat μ|} := by
        intro s hs
        simp only [Set.mem_ofPred_eq] at hs ⊢
        rw [abs_sub_comm]
        exact (by linarith : ε ≤ fourEventStat μ - fourEventEmpirical m s).trans (le_abs_self _)
      exact (measureReal_mono hsub).trans (hH.2.trans hbound)
    · intro ν _ _ _ hindep
      have hν_zero : fourEventStat ν = 0 :=
        (fourEventStat_atomless_zero_iff_indep ν).2.2.2.2 hindep
      have hsub : {s : Fin (4 * m) → ℝ × ℝ | ε ≤ fourEventEmpirical m s} ⊆
          {s | ε ≤ |fourEventEmpirical m s - fourEventStat ν|} := by
        intro s hs
        simp only [Set.mem_ofPred_eq] at hs ⊢
        rw [hν_zero, sub_zero]
        exact hs.trans (le_abs_self _)
      exact (measureReal_mono hsub).trans
        ((fourEventEmpirical_hoeffding ν m hm ε hε.le).2.trans hbound)
    · intro ν _ hgap
      have hH := fourEventEmpirical_hoeffding ν m hm ε hε.le
      have hsub : {s : Fin (4 * m) → ℝ × ℝ | fourEventEmpirical m s < ε} ⊆
          {s | ε ≤ |fourEventEmpirical m s - fourEventStat ν|} := by
        intro s hs
        simp only [Set.mem_ofPred_eq] at hs ⊢
        rw [abs_sub_comm]
        exact (by linarith : ε ≤ fourEventStat ν - fourEventEmpirical m s).trans (le_abs_self _)
      exact (measureReal_mono hsub).trans (hH.2.trans hbound)

private theorem diagonalCopula_witness :
    diagonalCopula.map Prod.fst = (volume : Measure I) ∧
    diagonalCopula.map Prod.snd = (volume : Measure I) ∧
    fourEventI1 diagonalCopula = 1 / 3 ∧
    fourEventI2 diagonalCopula = 1 / 4 ∧
    fourEventI3 diagonalCopula = 1 / 6 ∧
    fourEventStat diagonalCopula = 1 / 18 := by
  have hdiag_meas : Measurable (fun x : I => (x, x)) := measurable_id.prodMk measurable_id
  have hX : diagonalCopula.map Prod.fst = (volume : Measure I) := by
    rw [diagonalCopula, Measure.map_map measurable_fst hdiag_meas]
    exact Measure.map_id
  have hY : diagonalCopula.map Prod.snd = (volume : Measure I) := by
    rw [diagonalCopula, Measure.map_map measurable_snd hdiag_meas]
    exact Measure.map_id
  have hcdf : ∀ p : I × I, jointCDF diagonalCopula p = min (p.1 : ℝ) (p.2 : ℝ) := by
    intro p
    rw [jointCDF, diagonalCopula,
      map_measureReal_apply hdiag_meas (measurableSet_Iic.prod measurableSet_Iic)]
    have hpre : (fun x : I => (x, x)) ⁻¹' (Set.Iic p.1 ×ˢ Set.Iic p.2) =
        Set.Iic (min p.1 p.2) := by
      ext x
      simp only [Set.mem_preimage, Set.mem_prod, Set.mem_Iic, le_min_iff]
    rw [hpre, measureReal_def, unitInterval.volume_Iic,
      ENNReal.toReal_ofReal (min p.1 p.2).property.1]
    rfl
  have hI1 : fourEventI1 diagonalCopula = 1 / 3 := by
    rw [fourEventI1_eq_integral diagonalCopula hX hY]
    simp_rw [hcdf]
    have hf : Continuous (fun p : I × I => (min (p.1 : ℝ) (p.2 : ℝ)) ^ 2) :=
      ((continuous_subtypeVal.comp continuous_fst).min
        (continuous_subtypeVal.comp continuous_snd)).pow 2
    rw [diagonalCopula, integral_map hdiag_meas.aemeasurable hf.aestronglyMeasurable]
    simp_rw [min_self]
    rw [integral_unitInterval_pow 2]
    norm_num
  have hI2 : fourEventI2 diagonalCopula = 1 / 4 := by
    rw [fourEventI2_eq_integral diagonalCopula hX hY]
    simp_rw [hcdf]
    have hf : Continuous (fun p : I × I =>
        min (p.1 : ℝ) (p.2 : ℝ) * ((p.1 : ℝ) * (p.2 : ℝ))) :=
      ((continuous_subtypeVal.comp continuous_fst).min
        (continuous_subtypeVal.comp continuous_snd)).mul
        ((continuous_subtypeVal.comp continuous_fst).mul
          (continuous_subtypeVal.comp continuous_snd))
    rw [diagonalCopula, integral_map hdiag_meas.aemeasurable hf.aestronglyMeasurable]
    simp_rw [min_self]
    have hpow : (fun x : I => (x : ℝ) * ((x : ℝ) * (x : ℝ))) = fun x : I => (x : ℝ) ^ 3 := by
      funext x; ring
    rw [hpow, integral_unitInterval_pow 3]
    norm_num
  have hI3 : fourEventI3 diagonalCopula = 1 / 6 := by
    rw [fourEventI3_eq_integral diagonalCopula hX hY]
    simp_rw [hcdf]
    have hint : Integrable (fun p : I × I => (min (p.1 : ℝ) (p.2 : ℝ)) ^ 2)
        (volume : Measure (I × I)) :=
      (((continuous_subtypeVal.comp continuous_fst).min
        (continuous_subtypeVal.comp continuous_snd)).pow 2).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    rw [Measure.volume_eq_prod] at hint ⊢
    rw [integral_prod _ hint]
    have hinner : ∀ u : I,
        (∫ v : I, (min (u : ℝ) (v : ℝ)) ^ 2 ∂(volume : Measure I)) =
          (u : ℝ) ^ 2 - (2 / 3 : ℝ) * (u : ℝ) ^ 3 := by
      intro u
      rw [unitInterval.volume_def, integral_subtype_comap measurableSet_Icc
        (fun y : ℝ => (min (u : ℝ) y) ^ 2),
        MeasureTheory.integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le zero_le_one]
      have hcm : Continuous (fun y : ℝ => (min (u : ℝ) y) ^ 2) :=
        (continuous_const.min continuous_id).pow 2
      have hsplit := intervalIntegral.integral_add_adjacent_intervals
        (hcm.intervalIntegrable (μ := volume) (0 : ℝ) (u : ℝ))
        (hcm.intervalIntegrable (μ := volume) (u : ℝ) (1 : ℝ))
      rw [← hsplit]
      have hleft : ∫ y in (0 : ℝ)..(u : ℝ), (min (u : ℝ) y) ^ 2 = (u : ℝ) ^ 3 / 3 := by
        have hcongr : Set.EqOn (fun y : ℝ => (min (u : ℝ) y) ^ 2) (fun y : ℝ => y ^ 2)
            (Set.uIcc 0 (u : ℝ)) := by
          intro y hy
          rw [Set.uIcc_of_le u.property.1] at hy
          dsimp only
          rw [min_eq_right hy.2]
        rw [intervalIntegral.integral_congr hcongr, integral_pow]
        ring
      have hright : ∫ y in (u : ℝ)..(1 : ℝ), (min (u : ℝ) y) ^ 2 =
          (u : ℝ) ^ 2 * (1 - (u : ℝ)) := by
        have hcongr : Set.EqOn (fun y : ℝ => (min (u : ℝ) y) ^ 2) (fun _ => (u : ℝ) ^ 2)
            (Set.uIcc (u : ℝ) 1) := by
          intro y hy
          rw [Set.uIcc_of_le u.property.2] at hy
          dsimp only
          rw [min_eq_left hy.1]
        rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const, smul_eq_mul]
        ring
      rw [hleft, hright]
      ring
    simp_rw [hinner]
    have hi2 : Integrable (fun u : I => (u : ℝ) ^ 2) (volume : Measure I) :=
      (continuous_subtypeVal.pow 2).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hi3 : Integrable (fun u : I => (2 / 3 : ℝ) * (u : ℝ) ^ 3) (volume : Measure I) :=
      (continuous_const.mul (continuous_subtypeVal.pow 3)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    rw [integral_sub hi2 hi3, integral_const_mul, integral_unitInterval_pow 2,
      integral_unitInterval_pow 3]
    norm_num
  have hstat : fourEventStat diagonalCopula = 1 / 18 := by
    rw [fourEventStat, hI1, hI2, hI3]
    norm_num
  exact ⟨hX, hY, hI1, hI2, hI3, hstat⟩

private theorem flatHalfDiamond_witness :
    IsProbabilityMeasure flatHalfDiamondMeasure ∧
    NoAtoms (flatHalfDiamondMeasure.map Prod.fst) ∧
    NoAtoms (flatHalfDiamondMeasure.map Prod.snd) ∧
    0 < fourEventStat (rankLaw flatHalfDiamondMeasure) := by
  have hT_meas : MeasurableSet flatHalfDiamondRegion := by
    have h1 : MeasurableSet {p : ℝ × ℝ | (0 : ℝ) ≤ p.1} :=
      measurableSet_le measurable_const measurable_fst
    have h2 : MeasurableSet {p : ℝ × ℝ | (0 : ℝ) ≤ p.2} :=
      measurableSet_le measurable_const measurable_snd
    have h3 : MeasurableSet {p : ℝ × ℝ | p.1 + p.2 ≤ 1} :=
      measurableSet_le (measurable_fst.add measurable_snd) measurable_const
    exact h1.inter (h2.inter h3)
  have hvolT : (volume : Measure (ℝ × ℝ)) flatHalfDiamondRegion = ENNReal.ofReal (1 / 2) := by
    rw [Measure.volume_eq_prod, Measure.prod_apply hT_meas]
    have hsec : ∀ x : ℝ, (volume : Measure ℝ) (Prod.mk x ⁻¹' flatHalfDiamondRegion) =
        (Set.Icc (0 : ℝ) 1).indicator (fun y => ENNReal.ofReal (1 - y)) x := by
      intro x
      by_cases hx : x ∈ Set.Icc (0 : ℝ) 1
      · have heq : Prod.mk x ⁻¹' flatHalfDiamondRegion = Set.Icc (0 : ℝ) (1 - x) := by
          ext y
          simp only [Set.mem_preimage, Set.mem_ofPred_eq, flatHalfDiamondRegion, Set.mem_Icc]
          constructor
          · rintro ⟨_, hy0, hsum⟩; exact ⟨hy0, by linarith⟩
          · rintro ⟨hy0, hy1⟩; exact ⟨hx.1, hy0, by linarith⟩
        rw [heq, Real.volume_Icc, sub_zero, Set.indicator_of_mem hx]
      · have heq : Prod.mk x ⁻¹' flatHalfDiamondRegion = ∅ := by
          ext y
          simp only [Set.mem_preimage, Set.mem_ofPred_eq, flatHalfDiamondRegion,
            Set.mem_empty_iff_false, iff_false]
          rintro ⟨hx0, hy0, hsum⟩
          exact hx ⟨hx0, by linarith⟩
        rw [heq, measure_empty, Set.indicator_of_notMem hx]
    simp_rw [hsec]
    rw [lintegral_indicator measurableSet_Icc]
    have hint : Integrable (fun y : ℝ => 1 - y)
        ((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1)) :=
      (continuous_const.sub continuous_id).continuousOn.integrableOn_Icc (μ := volume)
    have hnn : 0 ≤ᵐ[(volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1)] fun y : ℝ => 1 - y := by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
      change 0 ≤ 1 - y
      linarith [hy.2]
    have hid_int : IntervalIntegrable (fun x : ℝ => x) volume 0 1 :=
      continuous_id.intervalIntegrable 0 1
    rw [← ofReal_integral_eq_lintegral_ofReal hint hnn,
      MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_sub intervalIntegrable_const hid_int,
      intervalIntegral.integral_const, integral_id]
    norm_num
  have hprob : IsProbabilityMeasure flatHalfDiamondMeasure := by
    refine ⟨?_⟩
    rw [flatHalfDiamondMeasure, smul_apply, Measure.restrict_apply_univ, hvolT,
      smul_eq_mul, show (2 : ℝ≥0∞) = ENNReal.ofReal 2 from by norm_num,
      ← ENNReal.ofReal_mul (by norm_num)]
    norm_num
  have : IsProbabilityMeasure (flatHalfDiamondMeasure.map Prod.fst) :=
    ⟨by rw [Measure.map_apply measurable_fst MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have : IsProbabilityMeasure (flatHalfDiamondMeasure.map Prod.snd) :=
    ⟨by rw [Measure.map_apply measurable_snd MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hX0 : ∀ x : ℝ, (flatHalfDiamondMeasure.map Prod.fst) {x} = 0 := by
    intro x
    rw [Measure.map_apply measurable_fst (measurableSet_singleton x)]
    have hpre : (Prod.fst : ℝ × ℝ → ℝ) ⁻¹' {x} = ({x} : Set ℝ) ×ˢ (Set.univ : Set ℝ) := by
      ext ⟨u, v⟩; simp
    rw [hpre, flatHalfDiamondMeasure, smul_apply, smul_eq_mul]
    have hvol0 : (volume : Measure (ℝ × ℝ)) (({x} : Set ℝ) ×ˢ Set.univ) = 0 := by
      rw [Measure.volume_eq_prod, Measure.prod_prod, measure_singleton, zero_mul]
    have hres0 : ((volume : Measure (ℝ × ℝ)).restrict flatHalfDiamondRegion)
        (({x} : Set ℝ) ×ˢ Set.univ) = 0 :=
      le_antisymm ((Measure.restrict_apply_le _ _).trans hvol0.le) bot_le
    rw [hres0, mul_zero]
  have hY0 : ∀ y : ℝ, (flatHalfDiamondMeasure.map Prod.snd) {y} = 0 := by
    intro y
    rw [Measure.map_apply measurable_snd (measurableSet_singleton y)]
    have hpre : (Prod.snd : ℝ × ℝ → ℝ) ⁻¹' {y} = (Set.univ : Set ℝ) ×ˢ ({y} : Set ℝ) := by
      ext ⟨u, v⟩; simp
    rw [hpre, flatHalfDiamondMeasure, smul_apply, smul_eq_mul]
    have hvol0 : (volume : Measure (ℝ × ℝ)) (Set.univ ×ˢ ({y} : Set ℝ)) = 0 := by
      rw [Measure.volume_eq_prod, Measure.prod_prod, measure_singleton, mul_zero]
    have hres0 : ((volume : Measure (ℝ × ℝ)).restrict flatHalfDiamondRegion)
        (Set.univ ×ˢ ({y} : Set ℝ)) = 0 :=
      le_antisymm ((Measure.restrict_apply_le _ _).trans hvol0.le) bot_le
    rw [hres0, mul_zero]
  have hnoX : NoAtoms (flatHalfDiamondMeasure.map Prod.fst) := noAtoms_of_nullSingleton_real hX0
  have hnoY : NoAtoms (flatHalfDiamondMeasure.map Prod.snd) := noAtoms_of_nullSingleton_real hY0
  have hne_prod : flatHalfDiamondMeasure ≠
      (flatHalfDiamondMeasure.map Prod.fst).prod (flatHalfDiamondMeasure.map Prod.snd) := by
    intro heq
    let Q : Set (ℝ × ℝ) := Set.Ioi (1 / 2 : ℝ) ×ˢ Set.Ioi (1 / 2 : ℝ)
    have hQ_zero : flatHalfDiamondMeasure Q = 0 := by
      rw [flatHalfDiamondMeasure, smul_apply,
        Measure.restrict_apply (measurableSet_Ioi.prod measurableSet_Ioi), smul_eq_mul]
      have hdisj : Q ∩ flatHalfDiamondRegion = ∅ := by
        ext ⟨x, y⟩
        simp only [Q, flatHalfDiamondRegion, Set.mem_inter_iff, Set.mem_prod, Set.mem_Ioi,
          Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨⟨hx, hy⟩, _, _, hsum⟩
        linarith
      rw [hdisj, measure_empty, mul_zero]
    have hboxX : Set.Ioo (1 / 2 : ℝ) (3 / 4) ×ˢ Set.Ioo (0 : ℝ) (1 / 4) ⊆
        (Prod.fst ⁻¹' Set.Ioi (1 / 2 : ℝ)) ∩ flatHalfDiamondRegion := by
      rintro ⟨x, y⟩ ⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩⟩
      exact ⟨hx1, by linarith, hy1.le, by linarith⟩
    have hboxY : Set.Ioo (0 : ℝ) (1 / 4) ×ˢ Set.Ioo (1 / 2 : ℝ) (3 / 4) ⊆
        (Prod.snd ⁻¹' Set.Ioi (1 / 2 : ℝ)) ∩ flatHalfDiamondRegion := by
      rintro ⟨x, y⟩ ⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩⟩
      exact ⟨hy1, hx1.le, by linarith, by linarith⟩
    have hmX_pos : 0 < (flatHalfDiamondMeasure.map Prod.fst) (Set.Ioi (1 / 2 : ℝ)) := by
      rw [Measure.map_apply measurable_fst measurableSet_Ioi, flatHalfDiamondMeasure,
        smul_apply, Measure.restrict_apply (measurable_fst measurableSet_Ioi), smul_eq_mul]
      have hvol_box : 0 < (volume : Measure (ℝ × ℝ))
          (Set.Ioo (1 / 2 : ℝ) (3 / 4) ×ˢ Set.Ioo (0 : ℝ) (1 / 4)) := by
        rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo, Real.volume_Ioo]
        exact ENNReal.mul_pos (ENNReal.ofReal_pos.2 (by norm_num)).ne'
          (ENNReal.ofReal_pos.2 (by norm_num)).ne'
      exact ENNReal.mul_pos (by norm_num) (hvol_box.trans_le (measure_mono hboxX)).ne'
    have hmY_pos : 0 < (flatHalfDiamondMeasure.map Prod.snd) (Set.Ioi (1 / 2 : ℝ)) := by
      rw [Measure.map_apply measurable_snd measurableSet_Ioi, flatHalfDiamondMeasure,
        smul_apply, Measure.restrict_apply (measurable_snd measurableSet_Ioi), smul_eq_mul]
      have hvol_box : 0 < (volume : Measure (ℝ × ℝ))
          (Set.Ioo (0 : ℝ) (1 / 4) ×ˢ Set.Ioo (1 / 2 : ℝ) (3 / 4)) := by
        rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo, Real.volume_Ioo]
        exact ENNReal.mul_pos (ENNReal.ofReal_pos.2 (by norm_num)).ne'
          (ENNReal.ofReal_pos.2 (by norm_num)).ne'
      exact ENNReal.mul_pos (by norm_num) (hvol_box.trans_le (measure_mono hboxY)).ne'
    have hQ_pos : 0 < ((flatHalfDiamondMeasure.map Prod.fst).prod
        (flatHalfDiamondMeasure.map Prod.snd)) Q := by
      rw [Measure.prod_prod]
      exact ENNReal.mul_pos hmX_pos.ne' hmY_pos.ne'
    rw [heq] at hQ_zero
    exact hQ_pos.ne' hQ_zero
  have hB := fourEventStat_atomless_zero_iff_indep flatHalfDiamondMeasure
  have hnonneg : 0 ≤ fourEventStat (rankLaw flatHalfDiamondMeasure) := by
    rw [← hB.1]
    exact hB.2.1
  have hne0 : fourEventStat (rankLaw flatHalfDiamondMeasure) ≠ 0 := fun h0 =>
    hne_prod (hB.2.2.1.1 h0)
  exact ⟨hprob, hnoX, hnoY, lt_of_le_of_ne hnonneg hne0.symm⟩

private theorem curvedConformalFactor_witness :
    ContinuousOn curvedConformalFactor (lightRayRect 0 1 0 1) ∧
    ContDiffOn ℝ 2 curvedConformalFactor (openLightRayRect 0 1 0 1) ∧
    (∀ p ∈ lightRayRect 0 1 0 1, 0 < curvedConformalFactor p) ∧
    (∀ u ∈ Set.Ioo (0 : ℝ) 1, ∀ v ∈ Set.Ioo (0 : ℝ) 1,
      (1 + u * v) ^ 2 * nullLogMixedDeriv curvedConformalFactor (u, v) = 1) ∧
    0 < fourEventStat (rankLaw (conformalRectMeasure 0 1 0 1 curvedConformalFactor)) := by
  have hcont : ContinuousOn curvedConformalFactor (lightRayRect 0 1 0 1) :=
    (continuous_const.add (continuous_fst.mul continuous_snd)).continuousOn
  have hsmooth : ContDiffOn ℝ 2 curvedConformalFactor (openLightRayRect 0 1 0 1) :=
    (contDiff_const.add (contDiff_fst.mul contDiff_snd)).contDiffOn
  have hpos : ∀ p ∈ lightRayRect 0 1 0 1, 0 < curvedConformalFactor p := by
    rintro ⟨u, v⟩ ⟨⟨hu0, _⟩, ⟨hv0, _⟩⟩
    unfold curvedConformalFactor
    nlinarith
  let U := openLightRayRect 0 1 0 1
  let L := fun r : ℝ × ℝ => Real.log (curvedConformalFactor r)
  let φ := fun q : ℝ × ℝ => fderiv ℝ L q (0, 1)
  have hU_open : IsOpen U := isOpen_Ioo.prod isOpen_Ioo
  have hUR_sub : U ⊆ lightRayRect 0 1 0 1 :=
    Set.prod_mono Set.Ioo_subset_Icc_self Set.Ioo_subset_Icc_self
  have hL : ContDiffOn ℝ 2 L U :=
    Real.contDiffOn_log.comp hsmooth fun p hp => (hpos p (hUR_sub hp)).ne'
  have hL_fderiv : ContDiffOn ℝ 1 (fderiv ℝ L) U :=
    hL.fderiv_of_isOpen hU_open (by norm_num)
  have hφ : ContDiffOn ℝ 1 φ U := hL_fderiv.clm_apply contDiffOn_const
  have hderiv_v : ∀ u ∈ Set.Ioo (0 : ℝ) 1, ∀ v ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt (fun y : ℝ => L (u, y)) (φ (u, v)) v := by
    intro u hu v hv
    have hp : (u, v) ∈ U := ⟨hu, hv⟩
    have hdiff : DifferentiableAt ℝ L (u, v) :=
      (hL.differentiableOn (by norm_num)).differentiableAt (hU_open.mem_nhds hp)
    exact hdiff.hasFDerivAt.comp_hasDerivAt v ((hasDerivAt_const v u).prodMk (hasDerivAt_id v))
  have hderiv_u : ∀ u ∈ Set.Ioo (0 : ℝ) 1, ∀ v ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt (fun x : ℝ => φ (x, v)) (nullLogMixedDeriv curvedConformalFactor (u, v)) u := by
    intro u hu v hv
    have hp : (u, v) ∈ U := ⟨hu, hv⟩
    have hdiff : DifferentiableAt ℝ φ (u, v) :=
      (hφ.differentiableOn (by norm_num)).differentiableAt (hU_open.mem_nhds hp)
    exact hdiff.hasFDerivAt.comp_hasDerivAt u ((hasDerivAt_id u).prodMk (hasDerivAt_const u v))
  have hφ_eq : ∀ x ∈ Set.Ioo (0 : ℝ) 1, ∀ y ∈ Set.Ioo (0 : ℝ) 1,
      fderiv ℝ (fun r => Real.log (curvedConformalFactor r)) (x, y) (0, 1) = x / (1 + x * y) := by
    intro x hx y hy
    have h1 := hderiv_v x hx y hy
    have hpos_xy : 0 < 1 + x * y :=
      hpos (x, y) ⟨Set.Ioo_subset_Icc_self hx, Set.Ioo_subset_Icc_self hy⟩
    have h2 : HasDerivAt (fun t : ℝ => Real.log (1 + x * t)) (x / (1 + x * y)) y := by
      have hlin : HasDerivAt (fun t : ℝ => 1 + x * t) x y := by
        have hmul : HasDerivAt (fun t : ℝ => x * t) (x * 1) y := (hasDerivAt_id y).const_mul x
        rw [mul_one] at hmul
        exact hmul.const_add (1 : ℝ)
      exact hlin.log hpos_xy.ne'
    exact h1.unique h2
  have hmix : ∀ u ∈ Set.Ioo (0 : ℝ) 1, ∀ v ∈ Set.Ioo (0 : ℝ) 1,
      (1 + u * v) ^ 2 * nullLogMixedDeriv curvedConformalFactor (u, v) = 1 := by
    intro u hu v hv
    have hdu := hderiv_u u hu v hv
    have hev : (fun x : ℝ =>
          fderiv ℝ (fun r => Real.log (curvedConformalFactor r)) (x, v) (0, 1)) =ᶠ[nhds u]
        fun x : ℝ => x / (1 + x * v) := by
      filter_upwards [isOpen_Ioo.mem_nhds hu] with x hx
      exact hφ_eq x hx v hv
    have hpos_uv : 0 < 1 + u * v :=
      hpos (u, v) ⟨Set.Ioo_subset_Icc_self hu, Set.Ioo_subset_Icc_self hv⟩
    have hq : HasDerivAt (fun x : ℝ => x / (1 + x * v))
        ((1 * (1 + u * v) - u * v) / (1 + u * v) ^ 2) u := by
      have hden : HasDerivAt (fun x : ℝ => 1 + x * v) v u := by
        have hmul : HasDerivAt (fun x : ℝ => x * v) (1 * v) u := (hasDerivAt_id u).mul_const v
        rw [one_mul] at hmul
        exact hmul.const_add (1 : ℝ)
      exact (hasDerivAt_id u).fun_div hden hpos_uv.ne'
    have hval : nullLogMixedDeriv curvedConformalFactor (u, v) =
        (1 * (1 + u * v) - u * v) / (1 + u * v) ^ 2 :=
      (hdu.congr_of_eventuallyEq hev.symm).unique hq
    rw [hval]
    have hne : (1 + u * v) ^ 2 ≠ 0 := pow_ne_zero 2 hpos_uv.ne'
    field_simp [hne]
    ring
  obtain ⟨hprob, hnoX, hnoY⟩ :=
    conformalRectMeasure_prob_and_noAtoms 0 1 0 1 zero_lt_one zero_lt_one
      curvedConformalFactor hcont hpos
  have : IsProbabilityMeasure (conformalRectMeasure 0 1 0 1 curvedConformalFactor) := hprob
  have : NoAtoms ((conformalRectMeasure 0 1 0 1 curvedConformalFactor).map Prod.fst) := hnoX
  have : NoAtoms ((conformalRectMeasure 0 1 0 1 curvedConformalFactor).map Prod.snd) := hnoY
  have hB :=
    fourEventStat_atomless_zero_iff_indep (conformalRectMeasure 0 1 0 1 curvedConformalFactor)
  have hnonneg :
      0 ≤ fourEventStat (rankLaw (conformalRectMeasure 0 1 0 1 curvedConformalFactor)) := by
    rw [← hB.1]
    exact hB.2.1
  have hne0 : fourEventStat (rankLaw (conformalRectMeasure 0 1 0 1 curvedConformalFactor)) ≠ 0 := by
    intro h0
    have hflat := (fourEventStat_conformal_rect_zero_iff_product_and_flat 0 1 0 1
      zero_lt_one zero_lt_one curvedConformalFactor hcont hpos hsmooth).2.1 h0
    have h1 := hmix (1 / 2) ⟨by norm_num, by norm_num⟩ (1 / 2) ⟨by norm_num, by norm_num⟩
    have h2 := hflat (1 / 2) ⟨by norm_num, by norm_num⟩ (1 / 2) ⟨by norm_num, by norm_num⟩
    rw [h2, mul_zero] at h1
    norm_num at h1
  exact ⟨hcont, hsmooth, hpos, hmix, lt_of_le_of_ne hnonneg hne0.symm⟩

private theorem reparametrizedFlatFactor_witness :
    ContinuousOn reparametrizedFlatFactor (lightRayRect 0 1 0 1) ∧
    ContDiffOn ℝ 2 reparametrizedFlatFactor (openLightRayRect 0 1 0 1) ∧
    (∀ p ∈ lightRayRect 0 1 0 1, 0 < reparametrizedFlatFactor p) ∧
    reparametrizedFlatFactor (0, 0) ≠ reparametrizedFlatFactor (1, 1) ∧
    (∀ u ∈ Set.Ioo (0 : ℝ) 1, ∀ v ∈ Set.Ioo (0 : ℝ) 1,
      nullLogMixedDeriv reparametrizedFlatFactor (u, v) = 0) ∧
    fourEventStat (rankLaw (conformalRectMeasure 0 1 0 1 reparametrizedFlatFactor)) = 0 := by
  have hcont : ContinuousOn reparametrizedFlatFactor (lightRayRect 0 1 0 1) :=
    ((continuous_const.add continuous_fst).mul (continuous_const.add continuous_snd)).continuousOn
  have hsmooth : ContDiffOn ℝ 2 reparametrizedFlatFactor (openLightRayRect 0 1 0 1) :=
    ((contDiff_const.add contDiff_fst).mul (contDiff_const.add contDiff_snd)).contDiffOn
  have hpos : ∀ p ∈ lightRayRect 0 1 0 1, 0 < reparametrizedFlatFactor p := by
    rintro ⟨u, v⟩ ⟨⟨hu0, _⟩, ⟨hv0, _⟩⟩
    unfold reparametrizedFlatFactor
    nlinarith
  have hne : reparametrizedFlatFactor (0, 0) ≠ reparametrizedFlatFactor (1, 1) := by
    unfold reparametrizedFlatFactor
    norm_num
  have hc2 := fourEventStat_conformal_rect_zero_iff_product_and_flat 0 1 0 1
    zero_lt_one zero_lt_one reparametrizedFlatFactor hcont hpos hsmooth
  have hzero :
      fourEventStat (rankLaw (conformalRectMeasure 0 1 0 1 reparametrizedFlatFactor)) = 0 :=
    hc2.1.2 ⟨fun u => 1 + u, fun v => 1 + v,
      fun u hu => by linarith [hu.1], fun v hv => by linarith [hv.1], fun _ _ _ _ => rfl⟩
  have hflat : ∀ u ∈ Set.Ioo (0 : ℝ) 1, ∀ v ∈ Set.Ioo (0 : ℝ) 1,
      nullLogMixedDeriv reparametrizedFlatFactor (u, v) = 0 := hc2.2.1 hzero
  exact ⟨hcont, hsmooth, hpos, hne, hflat, hzero⟩

private theorem pi_dirac_fin4 {β : Type*} [MeasurableSpace β] (x : β) :
    (Measure.pi fun _ : Fin 4 => Measure.dirac x) = Measure.dirac (fun _ : Fin 4 => x) := by
  refine Measure.pi_eq fun s hs => ?_
  rw [Measure.dirac_apply' _ (MeasurableSet.univ_pi hs)]
  by_cases hmem : (fun _ : Fin 4 => x) ∈ Set.univ.pi s
  · rw [Set.indicator_of_mem hmem]
    have h1 : ∀ i : Fin 4, Measure.dirac x (s i) = 1 := fun i => by
      rw [Measure.dirac_apply' _ (hs i), Set.indicator_of_mem (hmem i (Set.mem_univ i))]
      rfl
    simp [h1]
  · rw [Set.indicator_of_notMem hmem]
    simp only [Set.mem_univ_pi, not_forall] at hmem
    obtain ⟨i, hi⟩ := hmem
    symm
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    rw [Measure.dirac_apply' _ (hs i), Set.indicator_of_notMem hi]

private theorem atomicProductMeasure_witness :
    IsProbabilityMeasure atomicProductMeasure ∧
    atomicProductMeasure =
      (atomicProductMeasure.map Prod.fst).prod (atomicProductMeasure.map Prod.snd) ∧
    fourEventStat (rankLaw atomicProductMeasure) = 8 / 9 := by
  have hprob : IsProbabilityMeasure atomicProductMeasure := by
    unfold atomicProductMeasure
    infer_instance
  have hfst : atomicProductMeasure.map Prod.fst = Measure.dirac (0 : ℝ) :=
    Measure.fst_prod
  have hsnd : atomicProductMeasure.map Prod.snd = Measure.dirac (0 : ℝ) :=
    Measure.snd_prod
  have hprod : atomicProductMeasure =
      (atomicProductMeasure.map Prod.fst).prod (atomicProductMeasure.map Prod.snd) := by
    rw [hfst, hsnd]
    rfl
  have hdirac_eq : atomicProductMeasure = Measure.dirac ((0 : ℝ), (0 : ℝ)) :=
    Measure.dirac_prod_dirac
  have hcdf0 : ProbabilityTheory.cdf (Measure.dirac (0 : ℝ)) 0 = 1 := by
    rw [ProbabilityTheory.cdf_eq_real, measureReal_def,
      Measure.dirac_apply' _ measurableSet_Iic, Set.indicator_of_mem (Set.mem_Iic.2 le_rfl)]
    simp
  have hrank0 : rankMap atomicProductMeasure (0, 0) = ((1 : I), (1 : I)) := by
    apply Prod.ext <;> apply Subtype.ext <;> simp [rankMap, hfst, hsnd, hcdf0]
  have hrank_meas : Measurable (rankMap atomicProductMeasure) := by
    have h1 : Measurable (fun p : ℝ × ℝ =>
        ProbabilityTheory.cdf (atomicProductMeasure.map Prod.fst) p.1) :=
      (ProbabilityTheory.monotone_cdf _).measurable.comp measurable_fst
    have h2 : Measurable (fun p : ℝ × ℝ =>
        ProbabilityTheory.cdf (atomicProductMeasure.map Prod.snd) p.2) :=
      (ProbabilityTheory.monotone_cdf _).measurable.comp measurable_snd
    exact (h1.subtype_mk).prodMk (h2.subtype_mk)
  have hrankLaw : rankLaw atomicProductMeasure = Measure.dirac ((1 : I), (1 : I)) := by
    classical
    ext s hs
    have hdir : atomicProductMeasure (rankMap atomicProductMeasure ⁻¹' s) =
        Measure.dirac ((0 : ℝ), (0 : ℝ)) (rankMap atomicProductMeasure ⁻¹' s) :=
      congrArg (fun m : Measure (ℝ × ℝ) => m (rankMap atomicProductMeasure ⁻¹' s)) hdirac_eq
    rw [rankLaw, Measure.map_apply hrank_meas hs, hdir,
      Measure.dirac_apply' _ (hrank_meas hs), Measure.dirac_apply' _ hs,
      Set.indicator_apply, Set.indicator_apply, Set.mem_preimage, hrank0]
    rfl
  have hpi_dirac : (Measure.pi fun _ : Fin 4 => Measure.dirac ((1 : I), (1 : I))) =
      Measure.dirac (fun _ : Fin 4 => ((1 : I), (1 : I))) :=
    pi_dirac_fin4 ((1 : I), (1 : I))
  have hI1 : fourEventI1 (rankLaw atomicProductMeasure) = 1 := by
    rw [fourEventI1, hrankLaw, hpi_dirac, measureReal_def,
      Measure.dirac_apply' _ measurableSet_patternI1,
      Set.indicator_of_mem (by simp [patternI1])]
    simp
  have hI2 : fourEventI2 (rankLaw atomicProductMeasure) = 1 := by
    rw [fourEventI2, hrankLaw, hpi_dirac, measureReal_def,
      Measure.dirac_apply' _ measurableSet_patternI2,
      Set.indicator_of_mem (by simp [patternI2])]
    simp
  have hI3 : fourEventI3 (rankLaw atomicProductMeasure) = 1 := by
    rw [fourEventI3, hrankLaw, hpi_dirac, measureReal_def,
      Measure.dirac_apply' _ measurableSet_patternI3,
      Set.indicator_of_mem (by simp [patternI3])]
    simp
  have hstat : fourEventStat (rankLaw atomicProductMeasure) = 8 / 9 := by
    rw [fourEventStat, hI1, hI2, hI3]
    norm_num
  exact ⟨hprob, hprod, hstat⟩

theorem fourEventStat_witnesses_and_controls :
    (diagonalCopula.map Prod.fst = (volume : Measure I) ∧
      diagonalCopula.map Prod.snd = (volume : Measure I) ∧
      fourEventI1 diagonalCopula = 1 / 3 ∧
      fourEventI2 diagonalCopula = 1 / 4 ∧
      fourEventI3 diagonalCopula = 1 / 6 ∧
      fourEventStat diagonalCopula = 1 / 18) ∧
    (IsProbabilityMeasure flatHalfDiamondMeasure ∧
      NoAtoms (flatHalfDiamondMeasure.map Prod.fst) ∧
      NoAtoms (flatHalfDiamondMeasure.map Prod.snd) ∧
      0 < fourEventStat (rankLaw flatHalfDiamondMeasure)) ∧
    (ContinuousOn curvedConformalFactor (lightRayRect 0 1 0 1) ∧
      ContDiffOn ℝ 2 curvedConformalFactor (openLightRayRect 0 1 0 1) ∧
      (∀ p ∈ lightRayRect 0 1 0 1, 0 < curvedConformalFactor p) ∧
      (∀ u ∈ Set.Ioo (0 : ℝ) 1, ∀ v ∈ Set.Ioo (0 : ℝ) 1,
        (1 + u * v) ^ 2 * nullLogMixedDeriv curvedConformalFactor (u, v) = 1) ∧
      0 < fourEventStat (rankLaw (conformalRectMeasure 0 1 0 1 curvedConformalFactor))) ∧
    (ContinuousOn reparametrizedFlatFactor (lightRayRect 0 1 0 1) ∧
      ContDiffOn ℝ 2 reparametrizedFlatFactor (openLightRayRect 0 1 0 1) ∧
      (∀ p ∈ lightRayRect 0 1 0 1, 0 < reparametrizedFlatFactor p) ∧
      reparametrizedFlatFactor (0, 0) ≠ reparametrizedFlatFactor (1, 1) ∧
      (∀ u ∈ Set.Ioo (0 : ℝ) 1, ∀ v ∈ Set.Ioo (0 : ℝ) 1,
        nullLogMixedDeriv reparametrizedFlatFactor (u, v) = 0) ∧
      fourEventStat (rankLaw (conformalRectMeasure 0 1 0 1 reparametrizedFlatFactor)) = 0) ∧
    (IsProbabilityMeasure atomicProductMeasure ∧
      atomicProductMeasure =
        (atomicProductMeasure.map Prod.fst).prod (atomicProductMeasure.map Prod.snd) ∧
      fourEventStat (rankLaw atomicProductMeasure) = 8 / 9) :=
  ⟨diagonalCopula_witness, flatHalfDiamond_witness, curvedConformalFactor_witness,
    reparametrizedFlatFactor_witness, atomicProductMeasure_witness⟩

assert_pure_kernel pattern_iff_precedes
assert_pure_kernel fourEventStat_eq_integral_and_zero_iff_uniform
assert_pure_kernel fourEventStat_atomless_zero_iff_indep
assert_pure_kernel fourEventStat_conformal_rect_zero_iff_product
assert_pure_kernel fourEventStat_conformal_rect_zero_iff_product_and_flat
assert_pure_kernel fourEventEmpirical_hoeffding
assert_pure_kernel fourEventStat_single_sprinkling_hoeffding_test
assert_pure_kernel fourEventStat_witnesses_and_controls

end PhysProof.Pregeometry.FourEventDiamondTest
