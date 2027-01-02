import PhysProof.Foundations.Pregeometry.FourEventDiamondTest

/-! Order-only four-event test in two dimensions — Characterizes uniform copulas and atomless-marginal product laws via undirected comparability sum of squares, six-pattern, conformal-factor, and two-valued Hoeffding bounds. -/

noncomputable section

open MeasureTheory ProbabilityTheory Set PhysProof.Pregeometry.FourEventDiamondTest
open scoped unitInterval ENNReal ContDiff Classical

namespace PhysProof.Pregeometry.FourEventOrderOnlyTest

def unitSquareUniform : Measure (I × I) :=
  (volume : Measure (I × I))

def causalComparable {α : Type*} [LE α] (a b : α × α) : Prop :=
  (a.1 ≤ b.1 ∧ a.2 ≤ b.2) ∨ (b.1 ≤ a.1 ∧ b.2 ≤ a.2)

def compSign {α : Type*} [LE α] (a b : α × α) : ℝ :=
  if causalComparable a b then 1 else -1

def orderCycleScore {α : Type*} [LE α] (v : Fin 4 → α × α) : ℝ :=
  compSign (v 0) (v 1) * compSign (v 1) (v 2) * compSign (v 2) (v 3) * compSign (v 3) (v 0) -
    1 / 9

def orderOnlyFourEventStat {α : Type*} [MeasurableSpace α] [LE α] (μ : Measure (α × α)) : ℝ :=
  ∫ v, orderCycleScore v ∂(Measure.pi fun _ : Fin 4 => μ)

def compDegree {α : Type*} [LE α] (v : Fin 4 → α × α) (i : Fin 4) : ℕ :=
  (Finset.univ.filter fun j : Fin 4 => j ≠ i ∧ causalComparable (v i) (v j)).card

def uniformCompDegreeParity {α : Type*} [LE α] (v : Fin 4 → α × α) : Prop :=
  ∀ i j : Fin 4, compDegree v i % 2 = compDegree v j % 2

def orderOnlyTwoValuedScore {α : Type*} [LE α] (v : Fin 4 → α × α) : ℝ :=
  if uniformCompDegreeParity v then 1 / 18 else -1 / 36

def orderOnlyTwoValuedStat {α : Type*} [MeasurableSpace α] [LE α] (μ : Measure (α × α)) : ℝ :=
  ∫ v, orderOnlyTwoValuedScore v ∂(Measure.pi fun _ : Fin 4 => μ)

def orderOnlyTwoValuedEmpirical {α : Type*} [LE α] (m : ℕ) (s : Fin (4 * m) → α × α) : ℝ :=
  (∑ k : Fin m, orderOnlyTwoValuedScore (groupSlice k s)) / (m : ℝ)

def fourEventSymmScore {α : Type*} [LE α] (v : Fin 4 → α × α) : ℝ :=
  (∑ e : Equiv.Perm (Fin 4), fourEventScore (v ∘ e)) / 24

def fourEventSymmEmpirical {α : Type*} [LE α] (m : ℕ) (s : Fin (4 * m) → α × α) : ℝ :=
  (∑ k : Fin m, fourEventSymmScore (groupSlice k s)) / (m : ℝ)

def copulaDiscrepancy (μ : Measure (I × I)) (p : I × I) : ℝ :=
  jointCDF μ p - (p.1 : ℝ) * (p.2 : ℝ)

def centeredCopulaDiscrepancy (μ : Measure (I × I)) (p : I × I) : ℝ :=
  copulaDiscrepancy μ p -
    (∫ v : I, copulaDiscrepancy μ (p.1, v) ∂(volume : Measure I)) -
    (∫ u : I, copulaDiscrepancy μ (u, p.2) ∂(volume : Measure I)) +
    (∫ q : I × I, copulaDiscrepancy μ q ∂unitSquareUniform)

def kendallTau {α : Type*} [MeasurableSpace α] [LE α] (μ : Measure (α × α)) : ℝ :=
  ∫ p, compSign p.1 p.2 ∂(μ.prod μ)

def patternChain3 {α : Type*} [LE α] : Set (Fin 3 → α × α) :=
  {v | causalComparable (v 0) (v 1) ∧ causalComparable (v 1) (v 2) ∧
    causalComparable (v 0) (v 2)}

def patternAntichain3 {α : Type*} [LE α] : Set (Fin 3 → α × α) :=
  {v | ¬ causalComparable (v 0) (v 1) ∧ ¬ causalComparable (v 1) (v 2) ∧
    ¬ causalComparable (v 0) (v 2)}

def pattern2143 {α : Type*} [LE α] : Set (Fin 4 → α × α) :=
  {v | ∀ i : Fin 4, compDegree v i = 2}

def pattern3412 {α : Type*} [LE α] : Set (Fin 4 → α × α) :=
  {v | ∀ i : Fin 4, compDegree v i = 1}

def patternFence4 {α : Type*} [LE α] : Set (Fin 4 → α × α) :=
  {v | (Finset.univ.filter fun i : Fin 4 => compDegree v i = 1).card = 2 ∧
    (Finset.univ.filter fun i : Fin 4 => compDegree v i = 2).card = 2}

def sixPatternStat {α : Type*} [MeasurableSpace α] [LE α] (μ : Measure (α × α)) : ℝ :=
  (Measure.pi fun _ : Fin 3 => μ).real patternChain3 +
    (Measure.pi fun _ : Fin 3 => μ).real patternAntichain3 +
    (Measure.pi fun _ : Fin 4 => μ).real pattern2143 +
    (Measure.pi fun _ : Fin 4 => μ).real pattern3412 +
    (1 / 2 : ℝ) * (Measure.pi fun _ : Fin 4 => μ).real patternFence4

def conformalGaussCurvature (Ω : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  -(2 / Ω p) * nullLogMixedDeriv Ω p

def uniform01Real : Measure ℝ :=
  (volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1)

def lineAtomicProductMeasure : Measure (ℝ × ℝ) :=
  (Measure.dirac (0 : ℝ)).prod uniform01Real

theorem orderOnly_fourEvent_eq_bernoulli_sos_and_zero_iff_uniform
    (μ : Measure (I × I))
    (hX : μ.map Prod.fst = (volume : Measure I))
    (hY : μ.map Prod.snd = (volume : Measure I)) :
    orderOnlyFourEventStat μ = 16 * orderOnlyTwoValuedStat μ ∧
    orderOnlyFourEventStat μ =
      96 * (∫ p : I × I, centeredCopulaDiscrepancy μ p ^ 2 ∂unitSquareUniform) +
        64 * (∫ p : I × I, centeredCopulaDiscrepancy μ p ^ 2 ∂μ) +
        32 * (∫ p : I × I, centeredCopulaDiscrepancy μ p ∂μ) ^ 2 +
        16 * (∫ pq : (I × I) × (I × I),
          (centeredCopulaDiscrepancy μ (pq.1.1, pq.2.2) +
            centeredCopulaDiscrepancy μ (pq.2.1, pq.1.2)) ^ 2 ∂(μ.prod μ)) ∧
    0 ≤ orderOnlyFourEventStat μ ∧
    (orderOnlyFourEventStat μ = 0 ↔ μ = unitSquareUniform) := by
  sorry

theorem orderOnly_fourEvent_atomless_marginals_zero_iff_indep
    (ν : Measure (ℝ × ℝ)) [IsProbabilityMeasure ν]
    [NoAtoms (ν.map Prod.fst)] [NoAtoms (ν.map Prod.snd)] :
    orderOnlyFourEventStat ν = orderOnlyFourEventStat (rankLaw ν) ∧
    orderOnlyFourEventStat ν = 16 * orderOnlyTwoValuedStat ν ∧
    0 ≤ orderOnlyFourEventStat ν ∧
    (orderOnlyFourEventStat ν = 0 ↔ ν = (ν.map Prod.fst).prod (ν.map Prod.snd)) := by
  sorry

theorem crudele_dukes_noel_six_pattern_corollary
    (μ : Measure (I × I))
    (hX : μ.map Prod.fst = (volume : Measure I))
    (hY : μ.map Prod.snd = (volume : Measure I)) :
    sixPatternStat μ - 11 / 24 =
      (3 / 16 : ℝ) * orderOnlyFourEventStat μ + (3 / 8 : ℝ) * kendallTau μ ^ 2 ∧
    11 / 24 ≤ sixPatternStat μ ∧
    (sixPatternStat μ = 11 / 24 ↔ μ = unitSquareUniform) := by
  sorry

theorem orderOnly_conformal_rect_zero_iff_product_and_zero_gauss_curvature
    (a₁ b₁ a₂ b₂ : ℝ) (hab₁ : a₁ < b₁) (hab₂ : a₂ < b₂)
    (Ω : ℝ × ℝ → ℝ)
    (hΩ_cont : ContinuousOn Ω (lightRayRect a₁ b₁ a₂ b₂))
    (hΩ_pos : ∀ p ∈ lightRayRect a₁ b₁ a₂ b₂, 0 < Ω p)
    (hΩ_smooth : ContDiffOn ℝ 2 Ω (openLightRayRect a₁ b₁ a₂ b₂)) :
    IsProbabilityMeasure (conformalRectMeasure a₁ b₁ a₂ b₂ Ω) ∧
    (orderOnlyFourEventStat (conformalRectMeasure a₁ b₁ a₂ b₂ Ω) = 0 ↔
      ∃ f g : ℝ → ℝ,
        (∀ u ∈ Set.Icc a₁ b₁, 0 < f u) ∧
        (∀ v ∈ Set.Icc a₂ b₂, 0 < g v) ∧
        ∀ u ∈ Set.Icc a₁ b₁, ∀ v ∈ Set.Icc a₂ b₂, Ω (u, v) = f u * g v) ∧
    (orderOnlyFourEventStat (conformalRectMeasure a₁ b₁ a₂ b₂ Ω) = 0 ↔
      ∀ u ∈ Set.Ioo a₁ b₁, ∀ v ∈ Set.Ioo a₂ b₂,
        conformalGaussCurvature Ω (u, v) = 0) := by
  sorry

theorem twoValued_orderOnly_and_bergsmaDassios_explicit_hoeffding
    (ν : Measure (ℝ × ℝ)) [IsProbabilityMeasure ν]
    [NoAtoms (ν.map Prod.fst)] [NoAtoms (ν.map Prod.snd)]
    (m : ℕ) (hm : 0 < m) (ε δ : ℝ) (hε : 0 < ε) (hδ : 0 < δ) :
    ((∫ s, orderOnlyTwoValuedEmpirical m s ∂(Measure.pi fun _ : Fin (4 * m) => ν)) =
        orderOnlyTwoValuedStat ν ∧
      (Measure.pi fun _ : Fin (4 * m) => ν).real
        {s | ε ≤ |orderOnlyTwoValuedEmpirical m s - orderOnlyTwoValuedStat ν|} ≤
        2 * Real.exp (-288 * (m : ℝ) * ε ^ 2) ∧
      (Real.log (2 / δ) / (288 * ε ^ 2) ≤ (m : ℝ) →
        (Measure.pi fun _ : Fin (4 * m) => ν).real
          {s | ε ≤ |orderOnlyTwoValuedEmpirical m s - orderOnlyTwoValuedStat ν|} ≤ δ ∧
        (ν = (ν.map Prod.fst).prod (ν.map Prod.snd) →
          (Measure.pi fun _ : Fin (4 * m) => ν).real
            {s | ε ≤ orderOnlyTwoValuedEmpirical m s} ≤ δ) ∧
        (2 * ε ≤ orderOnlyTwoValuedStat ν →
          (Measure.pi fun _ : Fin (4 * m) => ν).real
            {s | orderOnlyTwoValuedEmpirical m s < ε} ≤ δ))) ∧
    ((∀ᵐ v ∂(Measure.pi fun _ : Fin 4 => ν),
        fourEventSymmScore v = 1 / 18 ∨ fourEventSymmScore v = -1 / 36) ∧
      (∫ s, fourEventSymmEmpirical m s ∂(Measure.pi fun _ : Fin (4 * m) => ν)) =
        fourEventStat ν ∧
      (Measure.pi fun _ : Fin (4 * m) => ν).real
        {s | ε ≤ |fourEventSymmEmpirical m s - fourEventStat ν|} ≤
        2 * Real.exp (-288 * (m : ℝ) * ε ^ 2) ∧
      (Real.log (2 / δ) / (288 * ε ^ 2) ≤ (m : ℝ) →
        (Measure.pi fun _ : Fin (4 * m) => ν).real
          {s | ε ≤ |fourEventSymmEmpirical m s - fourEventStat ν|} ≤ δ ∧
        (ν = (ν.map Prod.fst).prod (ν.map Prod.snd) →
          (Measure.pi fun _ : Fin (4 * m) => ν).real
            {s | ε ≤ fourEventSymmEmpirical m s} ≤ δ) ∧
        (2 * ε ≤ fourEventStat ν →
          (Measure.pi fun _ : Fin (4 * m) => ν).real
            {s | fourEventSymmEmpirical m s < ε} ≤ δ))) ∧
    (25 * Real.log (2 / δ) / (2 * ε ^ 2) ≤ (m : ℝ) →
      (Measure.pi fun _ : Fin (4 * m) => ν).real
        {s | ε ≤ |fourEventEmpirical m s - fourEventStat ν|} ≤ δ) := by
  sorry

theorem orderOnly_witnesses_and_controls :
    (∀ a b : I × I,
      causalComparable a b ↔
        MyrheimMeyerTwoDimensional.Precedes (MyrheimMeyerTwoDimensional.event a)
          (MyrheimMeyerTwoDimensional.event b) ∨
        MyrheimMeyerTwoDimensional.Precedes (MyrheimMeyerTwoDimensional.event b)
          (MyrheimMeyerTwoDimensional.event a)) ∧
    (∀ a b : ℝ × ℝ,
      compSign a.swap b.swap = compSign a b ∧
      compSign (-a.1, -a.2) (-b.1, -b.2) = compSign a b) ∧
    (∀ v : Fin 4 → ℝ × ℝ,
      (orderOnlyTwoValuedScore v = 1 / 18 ∨ orderOnlyTwoValuedScore v = -1 / 36) ∧
      (∑ e : Equiv.Perm (Fin 4), orderCycleScore (v ∘ e)) / 24 =
        16 * orderOnlyTwoValuedScore v) ∧
    (orderOnlyFourEventStat unitSquareUniform = 0 ∧
      orderOnlyTwoValuedStat unitSquareUniform = 0 ∧
      sixPatternStat unitSquareUniform = 11 / 24) ∧
    (orderOnlyFourEventStat diagonalCopula = 8 / 9 ∧
      orderOnlyTwoValuedStat diagonalCopula = 1 / 18 ∧
      kendallTau diagonalCopula = 1 ∧
      sixPatternStat diagonalCopula = 1) ∧
    ((∀ u ∈ Set.Ioo (0 : ℝ) 1, ∀ v ∈ Set.Ioo (0 : ℝ) 1,
        (1 + u * v) ^ 3 * conformalGaussCurvature curvedConformalFactor (u, v) = -2 ∧
        conformalGaussCurvature curvedConformalFactor (u, v) ≠ 0) ∧
      0 < orderOnlyFourEventStat (conformalRectMeasure 0 1 0 1 curvedConformalFactor)) ∧
    ((∀ u ∈ Set.Ioo (0 : ℝ) 1, ∀ v ∈ Set.Ioo (0 : ℝ) 1,
        conformalGaussCurvature reparametrizedFlatFactor (u, v) = 0) ∧
      orderOnlyFourEventStat (conformalRectMeasure 0 1 0 1 reparametrizedFlatFactor) = 0) ∧
    (0 < orderOnlyFourEventStat flatHalfDiamondMeasure) ∧
    (IsProbabilityMeasure lineAtomicProductMeasure ∧
      NoAtoms lineAtomicProductMeasure ∧
      NoAtoms (lineAtomicProductMeasure.map Prod.snd) ∧
      (lineAtomicProductMeasure.map Prod.fst) {0} = 1 ∧
      lineAtomicProductMeasure =
        (lineAtomicProductMeasure.map Prod.fst).prod
          (lineAtomicProductMeasure.map Prod.snd) ∧
      orderOnlyFourEventStat lineAtomicProductMeasure = 8 / 9 ∧
      fourEventStat lineAtomicProductMeasure = 2 / 9) := by
  sorry

end PhysProof.Pregeometry.FourEventOrderOnlyTest
