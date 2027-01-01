import PhysProof.Physics.Quantum.OppenheimDecoherenceTradeoff
import Mathlib.Analysis.Calculus.ContDiff.Basic

/-! Continuous CQ Decoherence-Diffusion Trade-Off — Constant-coeff finite-mode CQ CCP iff block PSD (D2 symm, L indep of I) & assumed-drift 2-mass bound; non-relativistic, no classical-gravity proof or unmeasured exclusion. -/

set_option linter.style.longLine false

noncomputable section

open scoped BigOperators ComplexOrder Matrix Kronecker

namespace PhysProof.Physics.QuantumGravity.ContinuousClassicalQuantumTradeoff

section Generator

def matrixPartial {C m : Type} [Fintype C] [DecidableEq C] (i : C)
    (ρ : (C → ℝ) → Matrix m m ℂ) (z : C → ℝ) : Matrix m m ℂ :=
  Matrix.of fun r c => fderiv ℝ (fun w : C → ℝ => ρ w r c) z (Pi.single i (1 : ℝ))

def liftToAncilla {Q : Type} (k : ℕ) (X : Matrix Q Q ℂ) :
    Matrix (Q × Fin k) (Q × Fin k) ℂ :=
  X ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ)

set_option genInjectivity false in
set_option genSizeOfSpec false in
structure ContinuousCQGenerator (Q C A : Type) where
  H : Matrix Q Q ℂ
  v : C → ℝ
  L : A → Matrix Q Q ℂ
  D0 : Matrix A A ℂ
  D1 : Matrix C A ℂ
  D2 : Matrix C C ℝ

def ContinuousCQGenerator.D2Complex {Q C A : Type}
    (G : ContinuousCQGenerator Q C A) : Matrix C C ℂ :=
  G.D2.map Complex.ofReal

def ContinuousCQGenerator.tradeoffBlock {Q C A : Type}
    (G : ContinuousCQGenerator Q C A) : Matrix (C ⊕ A) (C ⊕ A) ℂ :=
  Matrix.fromBlocks G.D2Complex (((2 : ℂ)⁻¹) • G.D1) (((2 : ℂ)⁻¹) • G.D1)ᴴ G.D0

def ContinuousCQGenerator.quantumGenerator {Q C A : Type} [Fintype Q] [Fintype A]
    (G : ContinuousCQGenerator Q C A) (X : Matrix Q Q ℂ) : Matrix Q Q ℂ :=
  (-Complex.I) • (G.H * X - X * G.H) +
    ∑ α : A, ∑ β : A, G.D0 α β •
      (G.L α * X * (G.L β)ᴴ -
        ((2 : ℂ)⁻¹) • ((G.L β)ᴴ * G.L α * X + X * (G.L β)ᴴ * G.L α))

def ContinuousCQGenerator.applyTensor {Q C A : Type}
    [Fintype Q] [Fintype C] [DecidableEq C] [Fintype A]
    (G : ContinuousCQGenerator Q C A) (k : ℕ)
    (ρ : (C → ℝ) → Matrix (Q × Fin k) (Q × Fin k) ℂ) (z : C → ℝ) :
    Matrix (Q × Fin k) (Q × Fin k) ℂ :=
  let Hk := liftToAncilla k G.H
  let Lk : A → Matrix (Q × Fin k) (Q × Fin k) ℂ := fun α => liftToAncilla k (G.L α)
  (-Complex.I) • (Hk * ρ z - ρ z * Hk) +
    ∑ α : A, ∑ β : A, G.D0 α β •
      (Lk α * ρ z * (Lk β)ᴴ -
        ((2 : ℂ)⁻¹) • ((Lk β)ᴴ * Lk α * ρ z + ρ z * (Lk β)ᴴ * Lk α)) -
    ∑ i : C, ((G.v i : ℝ) : ℂ) • matrixPartial i ρ z -
    ((2 : ℂ)⁻¹) • ∑ i : C, ∑ α : A,
      (star (G.D1 i α) • (Lk α * matrixPartial i ρ z) +
        G.D1 i α • (matrixPartial i ρ z * (Lk α)ᴴ)) +
    ((2 : ℂ)⁻¹) • ∑ i : C, ∑ j : C,
      ((G.D2 i j : ℝ) : ℂ) • matrixPartial i (matrixPartial j ρ) z

def ContinuousCQGenerator.IsConditionallyCompletelyPositive {Q C A : Type}
    [Fintype Q] [Fintype C] [DecidableEq C] [Fintype A]
    (G : ContinuousCQGenerator Q C A) : Prop :=
  ∀ (k : ℕ) (ρ : (C → ℝ) → Matrix (Q × Fin k) (Q × Fin k) ℂ) (z₀ : C → ℝ)
    (ψ : Q × Fin k → ℂ),
    (∀ r c, ContDiff ℝ 2 (fun z => ρ z r c)) →
    (∀ z, (ρ z).PosSemidef) →
    star ψ ⬝ᵥ (ρ z₀) *ᵥ ψ = 0 →
    0 ≤ star ψ ⬝ᵥ (G.applyTensor k ρ z₀) *ᵥ ψ

def ContinuousCQGenerator.CouplingIndepOfIdentity {Q C A : Type}
    [DecidableEq Q] [Fintype A]
    (G : ContinuousCQGenerator Q C A) : Prop :=
  ∀ (c₀ : ℂ) (c : A → ℂ),
    c₀ • (1 : Matrix Q Q ℂ) + ∑ α : A, c α • G.L α = 0 → ∀ α : A, c α = 0

theorem continuousCQ_ccp_iff_block_psd_and_tradeoffs
    {Q C A : Type} [Fintype Q] [DecidableEq Q] [Nonempty Q]
    [Fintype C] [DecidableEq C] [Fintype A] [DecidableEq A]
    (G : ContinuousCQGenerator Q C A)
    (hD2 : G.D2.IsSymm)
    (hIndep : G.CouplingIndepOfIdentity) :
    (G.IsConditionallyCompletelyPositive ↔ G.tradeoffBlock.PosSemidef) ∧
    (G.IsConditionallyCompletelyPositive →
      G.D2Complex.PosSemidef ∧
      G.D0.PosSemidef ∧
      (∀ (i : C) (α : A),
        0 ≤ G.D2 i i ∧
        0 ≤ (G.D0 α α).re ∧
        ‖G.D1 i α‖ ^ 2 / 4 ≤ G.D2 i i * (G.D0 α α).re) ∧
      (∀ (D2inv : Matrix C C ℝ), G.D2 * D2inv = 1 →
        (G.D0 - ((4 : ℂ)⁻¹) • (G.D1ᴴ * D2inv.map Complex.ofReal * G.D1)).PosSemidef) ∧
      (∀ (D0inv : Matrix A A ℂ), G.D0 * D0inv = 1 →
        (G.D2Complex - ((4 : ℂ)⁻¹) • (G.D1 * D0inv * G.D1ᴴ)).PosSemidef)) := by
  sorry

end Generator

section TwoMassWitness

def ContinuousCQGenerator.branchDrift {C A : Type} [Fintype A]
    (G : ContinuousCQGenerator (Fin 2) C A) (i : C) (b : Fin 2) : ℝ :=
  G.v i + (∑ α : A, G.D1 i α * star (G.L α b b)).re

def ContinuousCQGenerator.branchDriftDiff {C A : Type} [Fintype A]
    (G : ContinuousCQGenerator (Fin 2) C A) (i : C) : ℝ :=
  G.branchDrift i 0 - G.branchDrift i 1

def ContinuousCQGenerator.branchDecoherenceRate {C A : Type} [Fintype A]
    (G : ContinuousCQGenerator (Fin 2) C A) : ℝ :=
  -(G.quantumGenerator (Matrix.single 0 1 1) 0 1).re

def newtonianAccelDiff (G_N m₁ r₀ Δx : ℝ) : ℝ :=
  G_N * m₁ / r₀ ^ 2 - G_N * m₁ / (r₀ + Δx) ^ 2

theorem twoMass_newtonian_jitter_decoherence_bound
    {C A : Type} [Fintype C] [DecidableEq C] [Fintype A]
    (G : ContinuousCQGenerator (Fin 2) C A) (pIdx : C)
    (G_N m₁ m₂ r₀ Δx : ℝ)
    (hCP : G.IsConditionallyCompletelyPositive)
    (hH : G.H.IsHermitian)
    (hD0 : G.D0.IsHermitian)
    (hGN : 0 < G_N) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (hr₀ : 0 < r₀) (hΔx : 0 < Δx)
    (hForce : G.branchDriftDiff pIdx = m₂ * newtonianAccelDiff G_N m₁ r₀ Δx) :
    let Δa := newtonianAccelDiff G_N m₁ r₀ Δx
    0 < Δa ∧
    0 < G.branchDriftDiff pIdx ∧
    0 < G.D2 pIdx pIdx ∧
    0 < G.branchDecoherenceRate ∧
    Δa = G_N * m₁ * Δx * (2 * r₀ + Δx) / (r₀ ^ 2 * (r₀ + Δx) ^ 2) ∧
    (m₂ * Δa) ^ 2 / 8 ≤ G.D2 pIdx pIdx * G.branchDecoherenceRate ∧
    Δa ^ 2 / 8 ≤ (G.D2 pIdx pIdx / m₂ ^ 2) * G.branchDecoherenceRate := by
  sorry

end TwoMassWitness

section WitnessesAndNegativeControls

def branchZeroProj : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of ![![(1 : ℂ), 0], ![0, 0]]

def saturatingTwoMassGenerator (D2_val ΔF : ℝ) :
    ContinuousCQGenerator (Fin 2) (Fin 1) (Fin 1) where
  H := 0
  v := 0
  L := fun _ => branchZeroProj
  D0 := Matrix.of ![![(((ΔF ^ 2 / (4 * D2_val)) : ℝ) : ℂ)]]
  D1 := Matrix.of ![![((ΔF : ℝ) : ℂ)]]
  D2 := Matrix.of ![![D2_val]]

def subthresholdTwoMassGenerator (D2_val ΔF : ℝ) :
    ContinuousCQGenerator (Fin 2) (Fin 1) (Fin 1) where
  H := 0
  v := 0
  L := fun _ => branchZeroProj
  D0 := Matrix.of ![![(((ΔF ^ 2 / (8 * D2_val)) : ℝ) : ℂ)]]
  D1 := Matrix.of ![![((ΔF : ℝ) : ℂ)]]
  D2 := Matrix.of ![![D2_val]]

def zeroCouplingTwoMassGenerator :
    ContinuousCQGenerator (Fin 2) (Fin 1) (Fin 1) where
  H := 0
  v := 0
  L := fun _ => branchZeroProj
  D0 := 0
  D1 := 0
  D2 := 0

theorem continuousCQ_witnesses_and_negative_controls
    (D2_val G_N m₁ m₂ r₀ Δx : ℝ)
    (hD2 : 0 < D2_val) (hGN : 0 < G_N) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    (hr₀ : 0 < r₀) (hΔx : 0 < Δx) :
    let Δa := newtonianAccelDiff G_N m₁ r₀ Δx
    let S := saturatingTwoMassGenerator D2_val (m₂ * Δa)
    let N := subthresholdTwoMassGenerator D2_val (m₂ * Δa)
    let Z := zeroCouplingTwoMassGenerator
    (S.IsConditionallyCompletelyPositive ∧
      S.D2.IsSymm ∧ S.H.IsHermitian ∧ S.D0.IsHermitian ∧ S.CouplingIndepOfIdentity ∧
      S.branchDriftDiff 0 = m₂ * Δa ∧
      0 < S.D2 0 0 ∧ 0 < (S.D0 0 0).re ∧ 0 < S.branchDecoherenceRate ∧
      S.D2 0 0 * (S.D0 0 0).re = ‖S.D1 0 0‖ ^ 2 / 4 ∧
      S.D2 0 0 * S.branchDecoherenceRate = (m₂ * Δa) ^ 2 / 8 ∧
      (S.D2 0 0 / m₂ ^ 2) * S.branchDecoherenceRate = Δa ^ 2 / 8) ∧
    (¬ N.IsConditionallyCompletelyPositive ∧
      ¬ N.tradeoffBlock.PosSemidef ∧
      N.D2.IsSymm ∧ N.H.IsHermitian ∧ N.D0.IsHermitian ∧ N.CouplingIndepOfIdentity ∧
      N.branchDriftDiff 0 = m₂ * Δa ∧
      0 < N.D2 0 0 ∧ 0 < (N.D0 0 0).re ∧ 0 < N.branchDecoherenceRate ∧
      N.D2 0 0 * (N.D0 0 0).re < ‖N.D1 0 0‖ ^ 2 / 4 ∧
      N.D2 0 0 * N.branchDecoherenceRate < (m₂ * Δa) ^ 2 / 8) ∧
    (Z.IsConditionallyCompletelyPositive ∧
      Z.D2.IsSymm ∧ Z.H.IsHermitian ∧ Z.D0.IsHermitian ∧ Z.CouplingIndepOfIdentity ∧
      newtonianAccelDiff G_N m₁ r₀ 0 = 0 ∧
      Z.branchDriftDiff 0 = m₂ * newtonianAccelDiff G_N m₁ r₀ 0 ∧
      Z.D2 0 0 = 0 ∧ Z.branchDecoherenceRate = 0) := by
  sorry

end WitnessesAndNegativeControls

end PhysProof.Physics.QuantumGravity.ContinuousClassicalQuantumTradeoff
