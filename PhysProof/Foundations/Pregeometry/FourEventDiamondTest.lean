import PhysProof.Foundations.Pregeometry.MyrheimMeyerTwoDimensional
import Mathlib.Probability.CDF
import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Measure.Typeclasses.NoAtoms

/-! Four-event diamond test in two dimensions — Characterizes the flat diamond law via a four-event statistic that uses left and right light-ray coordinates, with rank, conformal-curvature, and Hoeffding bounds. -/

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
  sorry

theorem fourEventStat_atomless_zero_iff_indep
    (ν : Measure (ℝ × ℝ)) [IsProbabilityMeasure ν]
    [NoAtoms (ν.map Prod.fst)] [NoAtoms (ν.map Prod.snd)] :
    fourEventStat ν = fourEventStat (rankLaw ν) ∧
    0 ≤ fourEventStat ν ∧
    (fourEventStat (rankLaw ν) = 0 ↔ ν = (ν.map Prod.fst).prod (ν.map Prod.snd)) ∧
    (fourEventStat ν = 0 ↔ ν = (ν.map Prod.fst).prod (ν.map Prod.snd)) := by
  sorry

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
  sorry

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
  sorry

theorem fourEventEmpirical_hoeffding
    (μ : Measure (I × I)) [IsProbabilityMeasure μ]
    (m : ℕ) (hm : 0 < m) (ε : ℝ) (hε : 0 ≤ ε) :
    (∫ s, fourEventEmpirical m s ∂(Measure.pi fun _ : Fin (4 * m) => μ)) =
      fourEventStat μ ∧
    (Measure.pi fun _ : Fin (4 * m) => μ).real
      {s | ε ≤ |fourEventEmpirical m s - fourEventStat μ|} ≤
      2 * Real.exp (-2 * (m : ℝ) * ε ^ 2 / 25) := by
  sorry

theorem fourEventEmpirical_hoeffding_real
    (ν : Measure (ℝ × ℝ)) [IsProbabilityMeasure ν]
    (m : ℕ) (hm : 0 < m) (ε : ℝ) (hε : 0 ≤ ε) :
    (∫ s, fourEventEmpirical m s ∂(Measure.pi fun _ : Fin (4 * m) => ν)) =
      fourEventStat ν ∧
    (Measure.pi fun _ : Fin (4 * m) => ν).real
      {s | ε ≤ |fourEventEmpirical m s - fourEventStat ν|} ≤
      2 * Real.exp (-2 * (m : ℝ) * ε ^ 2 / 25) := by
  sorry

theorem fourEventStat_single_sprinkling_hoeffding_test
    (ε δ : ℝ) (hε : 0 < ε) (hδ : 0 < δ) :
    (∃ m₀ : ℕ, 0 < m₀ ∧
      ∀ m : ℕ, m₀ ≤ m → 2 * Real.exp (-2 * (m : ℝ) * ε ^ 2 / 25) ≤ δ) ∧
    (∀ m : ℕ, 2 * Real.exp (-2 * (m : ℝ) * ε ^ 2 / 25) ≤ δ →
      (Measure.pi fun _ : Fin (4 * m) => (volume : Measure (I × I))).real
        {s | ε ≤ fourEventEmpirical m s} ≤ δ ∧
      (∀ (μ : Measure (I × I)) [IsProbabilityMeasure μ],
        2 * ε ≤ fourEventStat μ →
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
  sorry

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
      fourEventStat (rankLaw atomicProductMeasure) = 8 / 9) := by
  sorry

end PhysProof.Pregeometry.FourEventDiamondTest
