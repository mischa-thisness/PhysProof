import PhysProof.Foundations.Pregeometry.DeSitterFourDimDiamondActionLimit

/-! 4D de Sitter Ordering Fraction Gap — Exact ordering fraction on 4D flat-slice de Sitter diamonds, strict > 1/10 + 4r/75 gap, full-N U-statistic exponential tails, and finite-N flat-vs-dS4 decision bounds. -/

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped BigOperators ENNReal NNReal
open PhysProof.Pregeometry.BenincasaDowkerFourDimensional
open PhysProof.Pregeometry.DeSitterFourDimensional
open PhysProof.Pregeometry.DeSitterFourDimDiamondActionLimit
open PhysProof.MyrheimMeyer4DSprinkling

namespace PhysProof.Pregeometry.FourDimDeSitterOrderingFractionGap

def comparablePairProb4 (μ : Measure Event4) : ℝ :=
  (μ.prod μ).real {p : Event4 × Event4 | Precedes4 p.1 p.2 ∨ Precedes4 p.2 p.1}

def deSitter4DiamondParam (p q : Event4) : ℝ :=
  deSitter4DiamondInvariant p q / (1 + deSitter4DiamondInvariant p q)

def deSitter4DiamondLaw (H : ℝ) (p q : Event4) : Measure Event4 :=
  (deSitter4Measure H (openInterval p q))⁻¹ • (deSitter4Measure H).restrict (openInterval p q)

def deSitter4UprightLaw (H T : ℝ) : Measure Event4 :=
  deSitter4DiamondLaw H (deSitter4UprightPast H (T / 2)) (deSitter4UprightFuture H (T / 2))

def realDilog (r : ℝ) : ℝ :=
  ∑' n : ℕ, r ^ (n + 1) / ((n : ℝ) + 1) ^ 2

def deSitter4OrderingFraction (r : ℝ) : ℝ :=
  ((-Real.log (1 - r)) ^ 2 + (7 / 3 - 8 / r) * (-Real.log (1 - r)) +
    2 * realDilog r + 8 - r / 3) / (-Real.log (1 - r) - r) ^ 2

def deSitter4FlatMidpoint (r : ℝ) : ℝ :=
  (1 / 10 + deSitter4OrderingFraction r) / 2

def equalVolumeFlatLength (H T : ℝ) : ℝ :=
  ((24 / Real.pi) *
    deSitter4DiamondVolume H
      (deSitter4UprightPast H (T / 2)) (deSitter4UprightFuture H (T / 2))) ^ ((1 : ℝ) / 4)

theorem deSitter4DiamondLaw_exact_orderingFraction
    {H : ℝ} (hH : 0 < H) {p q : Event4} (hq : q.1 < 0) (hpq : p ∈ chronologicalPast q) :
    IsProbabilityMeasure (deSitter4DiamondLaw H p q) ∧
    (∀ x : Event4, deSitter4DiamondLaw H p q {x} = 0) ∧
    0 < deSitter4DiamondParam p q ∧
    deSitter4DiamondParam p q < 1 ∧
    ((deSitter4DiamondLaw H p q).prod (deSitter4DiamondLaw H p q)).real
      {z : Event4 × Event4 | Chronological4 z.1 z.2 ∨ Chronological4 z.2 z.1} =
      deSitter4OrderingFraction (deSitter4DiamondParam p q) ∧
    comparablePairProb4 (deSitter4DiamondLaw H p q) =
      deSitter4OrderingFraction (deSitter4DiamondParam p q) := by
  sorry

theorem deSitter4OrderingFraction_bounds_and_limits :
    (∀ r : ℝ, 0 < r → r < 1 →
      1 / 10 + (4 / 75) * r < deSitter4OrderingFraction r ∧
      deSitter4OrderingFraction r < 1) ∧
    Tendsto deSitter4OrderingFraction (𝓝[>] (0 : ℝ)) (𝓝 (1 / 10)) ∧
    Tendsto (fun r : ℝ => if 0 < r then (deSitter4OrderingFraction r - 1 / 10) / r else 0)
      (𝓝[>] (0 : ℝ)) (𝓝 (4 / 75)) ∧
    Tendsto deSitter4OrderingFraction (𝓝[<] (1 : ℝ)) (𝓝 1) := by
  sorry

theorem causalFraction4_ustat_concentration
    (μ : Measure Event4) [IsProbabilityMeasure μ] (hno : ∀ x : Event4, μ {x} = 0)
    (N : ℕ) {ε : ℝ} (hε : 0 < ε) :
    0 < 2 * comparablePairProb4 μ + 2 * ε / 3 ∧
    (Measure.pi fun _ : Fin N => μ).real
      {ω : Fin N → Event4 | comparablePairProb4 μ + ε ≤ causalFraction4 ω} ≤
      Real.exp (-2 * ((N / 2 : ℕ) : ℝ) * ε ^ 2) ∧
    (Measure.pi fun _ : Fin N => μ).real
      {ω : Fin N → Event4 | causalFraction4 ω ≤ comparablePairProb4 μ - ε} ≤
      Real.exp (-2 * ((N / 2 : ℕ) : ℝ) * ε ^ 2) ∧
    (Measure.pi fun _ : Fin N => μ).real
      {ω : Fin N → Event4 | ε ≤ |causalFraction4 ω - comparablePairProb4 μ|} ≤
      2 * Real.exp (-2 * ((N / 2 : ℕ) : ℝ) * ε ^ 2) ∧
    (Measure.pi fun _ : Fin N => μ).real
      {ω : Fin N → Event4 | comparablePairProb4 μ + ε ≤ causalFraction4 ω} ≤
      Real.exp (-(((N / 2 : ℕ) : ℝ) * ε ^ 2) / (2 * comparablePairProb4 μ + 2 * ε / 3)) ∧
    (Measure.pi fun _ : Fin N => μ).real
      {ω : Fin N → Event4 | causalFraction4 ω ≤ comparablePairProb4 μ - ε} ≤
      Real.exp (-(((N / 2 : ℕ) : ℝ) * ε ^ 2) / (2 * comparablePairProb4 μ + 2 * ε / 3)) := by
  sorry

theorem flat_vs_deSitter4_orderingFraction_decision_rule
    (D : Diamond4) {H : ℝ} (hH : 0 < H) {p q : Event4} (hq : q.1 < 0)
    (hpq : p ∈ chronologicalPast q) {δ : ℝ} (hδ : 0 < δ) {N : ℕ}
    (hN :
      min (2 : ℝ)
        (8 * deSitter4OrderingFraction (deSitter4DiamondParam p q) +
          4 * (deSitter4OrderingFraction (deSitter4DiamondParam p q) - 1 / 10) / 3) *
        Real.log (1 / δ) ≤
      ((N / 2 : ℕ) : ℝ) *
        (deSitter4OrderingFraction (deSitter4DiamondParam p q) - 1 / 10) ^ 2) :
    (D.iidLaw N).real
      {ω : Fin N → Event4 |
        deSitter4FlatMidpoint (deSitter4DiamondParam p q) ≤ causalFraction4 ω} ≤ δ ∧
    (Measure.pi fun _ : Fin N => deSitter4DiamondLaw H p q).real
      {ω : Fin N → Event4 |
        causalFraction4 ω ≤ deSitter4FlatMidpoint (deSitter4DiamondParam p q)} ≤ δ := by
  sorry

theorem upright_deSitter4_curvature_scaling_decision_rule
    (D : Diamond4) {H T : ℝ} (hH : 0 < H) (hT : 0 < T) {δ : ℝ} (hδ : 0 < δ) {N : ℕ}
    (hN :
      2 * Real.log (1 / δ) ≤
        ((N / 2 : ℕ) : ℝ) * ((4 / 75 : ℝ) * Real.tanh (H * T / 2) ^ 2) ^ 2) :
    deSitter4CentralProperDuration H
      (deSitter4UprightPast H (T / 2)).1 (deSitter4UprightFuture H (T / 2)).1 = T ∧
    deSitter4DiamondParam
      (deSitter4UprightPast H (T / 2)) (deSitter4UprightFuture H (T / 2)) =
      Real.tanh (H * T / 2) ^ 2 ∧
    comparablePairProb4 (deSitter4UprightLaw H T) =
      deSitter4OrderingFraction (Real.tanh (H * T / 2) ^ 2) ∧
    (D.iidLaw N).real
      {ω : Fin N → Event4 |
        deSitter4FlatMidpoint (Real.tanh (H * T / 2) ^ 2) ≤ causalFraction4 ω} ≤ δ ∧
    (Measure.pi fun _ : Fin N => deSitter4UprightLaw H T).real
      {ω : Fin N → Event4 |
        causalFraction4 ω ≤ deSitter4FlatMidpoint (Real.tanh (H * T / 2) ^ 2)} ≤ δ := by
  sorry

theorem upright_deSitter4_unit_curvature_explicit_sample_size
    (D : Diamond4) {H T : ℝ} (hH : 0 < H) (hHT : H * T = 1)
    {N : ℕ} (hN : 33200 ≤ N) :
    113 / 1000 < comparablePairProb4 (deSitter4UprightLaw H T) ∧
    comparablePairProb4 (deSitter4UprightLaw H T) < 114 / 1000 ∧
    (D.iidLaw N).real
      {ω : Fin N → Event4 | (213 : ℝ) / 2000 ≤ causalFraction4 ω} ≤ 1 / 20 ∧
    (Measure.pi fun _ : Fin N => deSitter4UprightLaw H T).real
      {ω : Fin N → Event4 | causalFraction4 ω ≤ (213 : ℝ) / 2000} ≤ 1 / 20 ∧
    (D.iidLaw N).real
      {ω : Fin N → Event4 |
        deSitter4FlatMidpoint (Real.tanh (1 / 2) ^ 2) ≤ causalFraction4 ω} ≤ 1 / 20 ∧
    (Measure.pi fun _ : Fin N => deSitter4UprightLaw H T).real
      {ω : Fin N → Event4 |
        causalFraction4 ω ≤ deSitter4FlatMidpoint (Real.tanh (1 / 2) ^ 2)} ≤ 1 / 20 := by
  sorry

theorem orderingFraction_controls_and_witnesses :
    (∀ (D₁ D₂ : Diamond4) (N : ℕ) (θ : ℝ),
      1 ≤ (D₁.iidLaw N).real {ω : Fin N → Event4 | θ ≤ causalFraction4 ω} +
          (D₂.iidLaw N).real {ω : Fin N → Event4 | causalFraction4 ω ≤ θ}) ∧
    (∀ (D : Diamond4) {H T : ℝ}, 0 < H → 0 < T → ∀ {θ : ℝ}, 0 < θ → θ < 1 →
      (D.iidLaw 2).real {ω : Fin 2 → Event4 | θ ≤ causalFraction4 ω} = 1 / 10 ∧
      (Measure.pi fun _ : Fin 2 => deSitter4UprightLaw H T).real
        {ω : Fin 2 → Event4 | causalFraction4 ω ≤ θ} =
        1 - deSitter4OrderingFraction (Real.tanh (H * T / 2) ^ 2)) ∧
    (comparablePairProb4 (Measure.dirac ((0 : ℝ), (0 : Space3))) = 1 ∧
      ∀ N : ℕ, 4 ≤ N →
        (Measure.pi fun _ : Fin N => Measure.dirac ((0 : ℝ), (0 : Space3))).real
          {ω : Fin N → Event4 |
            (1 / 2 : ℝ) ≤
              |causalFraction4 ω - comparablePairProb4 (Measure.dirac ((0 : ℝ), (0 : Space3)))|} =
          1 ∧
        2 * Real.exp (-2 * ((N / 2 : ℕ) : ℝ) * ((1 / 2 : ℝ)) ^ 2) < 1) ∧
    (0 < equalVolumeFlatLength 1 1 ∧
      (volume : Measure Event4).real (diamond4D (equalVolumeFlatLength 1 1)) =
        (deSitter4Measure 1).real
          (openInterval (deSitter4UprightPast 1 (1 / 2)) (deSitter4UprightFuture 1 (1 / 2))) ∧
      comparablePairProb4 (diamond4DLaw (equalVolumeFlatLength 1 1)) = 1 / 10 ∧
      113 / 1000 < comparablePairProb4 (deSitter4UprightLaw 1 1)) ∧
    (0 < ‖witnessTip.2 - witnessTiltedPast.2‖ ∧
      deSitter4DiamondParam witnessTiltedPast witnessTip = 1 / 5 ∧
      1 / 10 + 4 / 375 < comparablePairProb4 (deSitter4DiamondLaw 1 witnessTiltedPast witnessTip)) := by
  sorry

end PhysProof.Pregeometry.FourDimDeSitterOrderingFractionGap
