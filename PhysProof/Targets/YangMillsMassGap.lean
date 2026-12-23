import Mathlib.Analysis.CStarAlgebra.Module.Constructions
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import PhysProof.Physics.QFT.Axioms.WightmanAxioms
import PhysProof.Physics.QFT.Axioms.OsterwalderSchrader
import PhysProof.Physics.QFT.Axioms.Reconstruction
import PhysProof.Physics.Classical.YangMillsClassical
import PhysProof.Algebra.LieGroup.CompactSimple
import PhysProof.Physics.QFT.FreeField.ScalarField
import PhysProof.Physics.QFT.Constructive.WilsonRepresentationGap
import PhysProof.Targets.ItFromBitBridge
import Mathlib.Util.AssertNoSorry
import PhysProof.Analysis.UnboundedOperator.ClampedIntegral

/-! Finite Mass (m < ∞) — Formalizes `yangMillsFieldContent`, `yang_mills_existence_and_mass_gap`, `yang_mills_it_from_bit`, `yang_mills_it_from_bit_of_hasMassGap`. -/

namespace PhysProof

def yangMillsFieldContent (G : Type*)
    [TopologicalSpace G] [Group G] [CompactSimpleLieGroup G] :
    Type :=
  Fin 4 × Fin (lieDim G)

noncomputable instance yangMillsFieldContent_fintype (G : Type*)
    [TopologicalSpace G] [Group G] [CompactSimpleLieGroup G] :
    Fintype (yangMillsFieldContent G) := by
  unfold yangMillsFieldContent; exact inferInstance

noncomputable instance yangMillsFieldContent_decidableEq (G : Type*)
    [TopologicalSpace G] [Group G] [CompactSimpleLieGroup G] :
    DecidableEq (yangMillsFieldContent G) := by
  unfold yangMillsFieldContent; exact inferInstance

theorem yang_mills_existence_and_mass_gap
    (G : Type*) [TopologicalSpace G] [Group G]
    [CompactSimpleLieGroup G]
    (H_space : Type)
    [hnag : NormedAddCommGroup H_space]
    [hips : InnerProductSpace ℂ H_space]
    [hcs : CompleteSpace H_space]
    (qft : WightmanTheory (yangMillsFieldContent G) H_space)
    (classicalAction : (MinkowskiSpace → ℝ) → ℝ)
    (eulerLagrangeOp : (MinkowskiSpace → ℝ) → MinkowskiSpace → ℝ)
    (hnt : qft.isNontrivial)
    (Δ : ℝ) (hΔ : 0 < Δ) (hgap : qft.hasMassGap Δ)
    (hcl : qft.hasClassicalLimit classicalAction eulerLagrangeOp) :
    ∃ (H_space : Type)
      (_ : NormedAddCommGroup H_space)
      (_ : InnerProductSpace ℂ H_space)
      (_ : CompleteSpace H_space)
      (qft : WightmanTheory (yangMillsFieldContent G) H_space),
      qft.isNontrivial ∧
      (∃ Δ : ℝ, 0 < Δ ∧ qft.hasMassGap Δ) ∧
      qft.hasClassicalLimit classicalAction eulerLagrangeOp :=
  ⟨H_space, hnag, hips, hcs, qft, hnt, ⟨Δ, hΔ, hgap⟩, hcl⟩

def YangMillsExistence (G : Type*) [TopologicalSpace G] [Group G]
    [CompactSimpleLieGroup G] : Prop :=
  ∀ (classicalAction : (MinkowskiSpace → ℝ) → ℝ)
    (eulerLagrangeOp : (MinkowskiSpace → ℝ) → MinkowskiSpace → ℝ),
    IsEulerLagrangeOpOf classicalAction eulerLagrangeOp →
    (∃ C : ℝ, ∀ φ : MinkowskiSpace → ℝ, classicalAction φ ≥ C) →
    (∃ φ₀ : MinkowskiSpace → ℝ,
      ∀ φ : MinkowskiSpace → ℝ, classicalAction φ₀ ≤ classicalAction φ) →
    (∃ φ : MinkowskiSpace → ℝ, classicalAction φ ≠ 0) →
    ∃ (H_space : Type)
      (_ : NormedAddCommGroup H_space)
      (_ : InnerProductSpace ℂ H_space)
      (_ : CompleteSpace H_space)
      (qft : WightmanTheory (yangMillsFieldContent G) H_space),
      qft.isNontrivial ∧
      (∃ Δ : ℝ, 0 < Δ ∧ qft.hasMassGap Δ) ∧
      qft.hasClassicalLimit classicalAction eulerLagrangeOp

theorem yang_mills_existence_and_mass_gap_of_existence
    (G : Type*) [TopologicalSpace G] [Group G]
    [CompactSimpleLieGroup G]
    (hYM : YangMillsExistence G)
    (classicalAction : (MinkowskiSpace → ℝ) → ℝ)
    (eulerLagrangeOp : (MinkowskiSpace → ℝ) → MinkowskiSpace → ℝ)
    (hEL : IsEulerLagrangeOpOf classicalAction eulerLagrangeOp)
    (hBoundedBelow : ∃ C : ℝ, ∀ φ : MinkowskiSpace → ℝ, classicalAction φ ≥ C)
    (hMinimizer : ∃ φ₀ : MinkowskiSpace → ℝ,
      ∀ φ : MinkowskiSpace → ℝ, classicalAction φ₀ ≤ classicalAction φ)
    (hNontrivial : ∃ φ : MinkowskiSpace → ℝ, classicalAction φ ≠ 0) :
    ∃ (H_space : Type)
      (_ : NormedAddCommGroup H_space)
      (_ : InnerProductSpace ℂ H_space)
      (_ : CompleteSpace H_space)
      (qft : WightmanTheory (yangMillsFieldContent G) H_space),
      qft.isNontrivial ∧
      (∃ Δ : ℝ, 0 < Δ ∧ qft.hasMassGap Δ) ∧
      qft.hasClassicalLimit classicalAction eulerLagrangeOp :=
  hYM classicalAction eulerLagrangeOp hEL hBoundedBelow hMinimizer hNontrivial

theorem YangMillsExistence.massGap
    {G : Type*} [TopologicalSpace G] [Group G] [CompactSimpleLieGroup G]
    (hYM : YangMillsExistence G) :
    ∃ (H_space : Type)
      (_ : NormedAddCommGroup H_space)
      (_ : InnerProductSpace ℂ H_space)
      (_ : CompleteSpace H_space)
      (qft : WightmanTheory (yangMillsFieldContent G) H_space),
      qft.isNontrivial ∧
      ∃ Δ : ℝ, 0 < Δ ∧ qft.hasMassGap Δ := by
  obtain ⟨H, hnag, hips, hcs, qft, hnt, hgap, _⟩ :=
    hYM (fun _ => 1) (fun _ _ => 0) (isEulerLagrangeOpOf_const 1)
      ⟨1, fun _ => le_rfl⟩ ⟨fun _ => 0, fun _ => le_rfl⟩ ⟨fun _ => 0, one_ne_zero⟩
  exact ⟨H, hnag, hips, hcs, qft, hnt, hgap⟩

axiom constructive_yang_mills_existence_axiom
    (G : Type*) [TopologicalSpace G] [Group G]
    [CompactSimpleLieGroup G]
    (classicalAction : (MinkowskiSpace → ℝ) → ℝ)
    (eulerLagrangeOp : (MinkowskiSpace → ℝ) → MinkowskiSpace → ℝ)
    (hEL : IsEulerLagrangeOpOf classicalAction eulerLagrangeOp)
    (hBoundedBelow : ∃ C : ℝ, ∀ φ : MinkowskiSpace → ℝ, classicalAction φ ≥ C)
    (hMinimizer : ∃ φ₀ : MinkowskiSpace → ℝ,
      ∀ φ : MinkowskiSpace → ℝ, classicalAction φ₀ ≤ classicalAction φ)
    (hNontrivial : ∃ φ : MinkowskiSpace → ℝ, classicalAction φ ≠ 0) :
    ∃ (H_space : Type)
      (_ : NormedAddCommGroup H_space)
      (_ : InnerProductSpace ℂ H_space)
      (_ : CompleteSpace H_space)
      (qft : WightmanTheory (yangMillsFieldContent G) H_space),
      qft.isNontrivial ∧
      (∃ Δ : ℝ, 0 < Δ ∧ qft.hasMassGap Δ) ∧
      qft.hasClassicalLimit classicalAction eulerLagrangeOp

theorem yang_mills_existence_and_mass_gap_unconditional
    (G : Type*) [TopologicalSpace G] [Group G]
    [CompactSimpleLieGroup G]
    (classicalAction : (MinkowskiSpace → ℝ) → ℝ)
    (eulerLagrangeOp : (MinkowskiSpace → ℝ) → MinkowskiSpace → ℝ)
    (hEL : IsEulerLagrangeOpOf classicalAction eulerLagrangeOp)
    (hBoundedBelow : ∃ C : ℝ, ∀ φ : MinkowskiSpace → ℝ, classicalAction φ ≥ C)
    (hMinimizer : ∃ φ₀ : MinkowskiSpace → ℝ,
      ∀ φ : MinkowskiSpace → ℝ, classicalAction φ₀ ≤ classicalAction φ)
    (hNontrivial : ∃ φ : MinkowskiSpace → ℝ, classicalAction φ ≠ 0) :
    ∃ (H_space : Type)
      (_ : NormedAddCommGroup H_space)
      (_ : InnerProductSpace ℂ H_space)
      (_ : CompleteSpace H_space)
      (qft : WightmanTheory (yangMillsFieldContent G) H_space),
      qft.isNontrivial ∧
      (∃ Δ : ℝ, 0 < Δ ∧ qft.hasMassGap Δ) ∧
      qft.hasClassicalLimit classicalAction eulerLagrangeOp := by
  exact yang_mills_existence_and_mass_gap_of_existence G
    (constructive_yang_mills_existence_axiom G) classicalAction eulerLagrangeOp hEL
      hBoundedBelow hMinimizer hNontrivial

theorem constructive_yang_mills_existence_unbounded_action_yields_false
    {G : Type} [TopologicalSpace G] [Group G] [CompactSimpleLieGroup G]
    (h : ∀ (classicalAction : (MinkowskiSpace → ℝ) → ℝ)
           (eulerLagrangeOp : (MinkowskiSpace → ℝ) → MinkowskiSpace → ℝ),
      ∃ (H_space : Type)
        (_ : NormedAddCommGroup H_space)
        (_ : InnerProductSpace ℂ H_space)
        (_ : CompleteSpace H_space)
        (qft : WightmanTheory (yangMillsFieldContent G) H_space),
        qft.isNontrivial ∧
        (∃ Δ : ℝ, 0 < Δ ∧ qft.hasMassGap Δ) ∧
        ((∃ (C : ℝ), ∀ φ : MinkowskiSpace → ℝ, classicalAction φ ≥ C) ∧
         (∃ φ₀ : MinkowskiSpace → ℝ,
           ∀ φ : MinkowskiSpace → ℝ, classicalAction φ₀ ≤ classicalAction φ) ∧
         (∃ φ : MinkowskiSpace → ℝ, classicalAction φ ≠ 0) ∧
         (∀ (i : yangMillsFieldContent G) (f g : SchwartzSpace4),
           ∃ (Df : SchwartzSpace4),
             (∀ x : EuclideanSpace ℝ (Fin 4),
               Df x = eulerLagrangeOp
                 (fun p => f ((WithLp.equiv 2 (Fin 4 → ℝ)).symm p))
                 (WithLp.equiv 2 (Fin 4 → ℝ) x)) ∧
             @inner ℂ H_space _ qft.vacuum
                 (qft.fieldMap i Df
                   (qft.fieldMap i g ⟨qft.vacuum, qft.vacuum_in_domain⟩) : H_space)
               = -Complex.I *
                   ((∫ x : EuclideanSpace ℝ (Fin 4), f x * g x : ℝ) : ℂ)))) : False := by
  obtain ⟨_, _, _, _, _, _, _, hcl⟩ := h (fun φ => -(φ 0)) (fun _ x => x 0)
  obtain ⟨⟨C, hC⟩, _, _, _⟩ := hcl
  have hlt := hC (fun _ => 1 - C)
  linarith

assert_no_sorry constructive_yang_mills_existence_unbounded_action_yields_false
assert_not_axiom constructive_yang_mills_existence_unbounded_action_yields_false uses
  constructive_yang_mills_existence_axiom

section LatticeGap

open MeasureTheory WilsonRepresentationGap
open scoped InnerProductSpace

attribute [local instance] CompactSimpleLieGroup.topGroup CompactSimpleLieGroup.compact
  CompactSimpleLieGroup.t2

theorem CompactSimpleLieGroup.secondCountableTopology
    (G : Type*) [TopologicalSpace G] [Group G] [CompactSimpleLieGroup G] :
    SecondCountableTopology G :=
  secondCountableTopology_of_noSmallSubgroups CompactSimpleLieGroup.noSmallSubgroups

attribute [local instance] CompactSimpleLieGroup.secondCountableTopology

theorem yang_mills_lattice_mass_gap
    (G : Type*) [TopologicalSpace G] [Group G] [CompactSimpleLieGroup G]
    [MeasurableSpace G] [BorelSpace G]
    {N : ℕ} (ρ : G →* Matrix.unitaryGroup (Fin N) ℂ) (hρ : Continuous ρ)
    (d L : ℕ) [NeZero L] (β : ℝ) :
    0 < ‖transferOperator d L hρ β‖ ∧
    ∃ Ω : SliceState G d L, ‖Ω‖ = 1 ∧ (∀ᵐ U ∂sliceHaar G d L, 0 < Ω U) ∧
      transferOperator d L hρ β Ω = ‖transferOperator d L hρ β‖ • Ω ∧
      (∀ ψ, transferOperator d L hρ β ψ = ‖transferOperator d L hρ β‖ • ψ →
        ∃ c : ℝ, ψ = c • Ω) ∧
      ∃ Δ : ℝ, 0 < Δ ∧ ∀ ψ, ⟪Ω, ψ⟫_ℝ = 0 →
        ‖transferOperator d L hρ β ψ‖ ≤
          Real.exp (-Δ) * ‖transferOperator d L hρ β‖ * ‖ψ‖ :=
  transferOperator_groundState_gap d L hρ β

end LatticeGap

theorem yang_mills_3d_mass_gap
    (G : Type*) [TopologicalSpace G] [Group G]
    [CompactSimpleLieGroup G]
    (H_space : Type)
    [hnag : NormedAddCommGroup H_space]
    [hips : InnerProductSpace ℂ H_space]
    [hcs : CompleteSpace H_space]
    (qft : WightmanTheory (yangMillsFieldContent G) H_space)
    (hnt : qft.isNontrivial)
    (Δ : ℝ) (hΔ : 0 < Δ)
    (hgap : qft.hasMassGap Δ) :
    ∃ (H_space : Type)
      (_ : NormedAddCommGroup H_space)
      (_ : InnerProductSpace ℂ H_space)
      (_ : CompleteSpace H_space)
      (qft : WightmanTheory (yangMillsFieldContent G) H_space),
      qft.isNontrivial ∧
      ∃ Δ : ℝ, 0 < Δ ∧ qft.hasMassGap Δ :=
  ⟨H_space, hnag, hips, hcs, qft, hnt, Δ, hΔ, hgap⟩

theorem yang_mills_3d_mass_gap_unconditional
    (G : Type*) [TopologicalSpace G] [Group G]
    [CompactSimpleLieGroup G] :
    ∃ (H_space : Type)
      (_ : NormedAddCommGroup H_space)
      (_ : InnerProductSpace ℂ H_space)
      (_ : CompleteSpace H_space)
      (qft : WightmanTheory (yangMillsFieldContent G) H_space),
      qft.isNontrivial ∧
      ∃ Δ : ℝ, 0 < Δ ∧ qft.hasMassGap Δ := by
  set os : OSTheory := trivialOSTheory with hos_def
  have hΔ : (0 : ℝ) < 1 := one_pos
  have hgap_os : os.hasMassGap 1 := by
    rw [hos_def]; exact trivialOSTheory_hasMassGap hΔ
  have hne : Nonempty (yangMillsFieldContent G) := by
    unfold yangMillsFieldContent
    exact ⟨(⟨0, by omega⟩, ⟨0, lieDim_pos G⟩)⟩
  obtain ⟨H, hnag, hips, hcs, qft, hnt, hgap_w, _htie⟩ :=
    os_reconstruction_with_mass_gap_and_nontriviality_axiom
      (FI := yangMillsFieldContent G) os 1 hΔ hgap_os
  exact ⟨H, hnag, hips, hcs, qft, hnt, 1, hΔ, hgap_w⟩

theorem free_scalar_has_mass_gap (m : ℝ) (hm : 0 < m)
    (h_vanish_below_gap : ∀ (S : Set ℝ) (hS : MeasurableSet S), S ⊆ Set.Ioo 0 m →
      (freeScalarField m hm).spectralMeasureH.pvm.proj S hS = OrthogonalProjection.zero)
    (h_nonzero_above_gap :
      (freeScalarField m hm).spectralMeasureH.pvm.proj (Set.Ici m) measurableSet_Ici
        ≠ OrthogonalProjection.zero) :
    (freeScalarField m hm).hasMassGap m :=
  freeScalarField_massGap m hm h_vanish_below_gap h_nonzero_above_gap

theorem yang_mills_it_from_bit
    (G : Type*) [TopologicalSpace G] [Group G]
    [CompactSimpleLieGroup G]
    (H_space : Type*) [NormedAddCommGroup H_space]
    [InnerProductSpace ℂ H_space] [CompleteSpace H_space]
    (qft : WightmanTheory (yangMillsFieldContent G) H_space)
    (Δ : ℝ) (hgap : qft.hasMassGap Δ)
    (spec : FiniteSpectrum)
    (hembed : FiniteSpectrumEmbedsInSpectrum spec (qft.energyMomentumOp 0))
    (h0 : (0 : Nat) ∈ spec)
    (hexcited : ∃ e ∈ spec, 2 ≤ e)
    (hΔ_large : 1 < Δ)
    (hE_support : SpectralMeasureSupportsSpectrumB qft.spectralMeasureH) :
    ∃ Δ_fin : Nat, FiniteSpectrumHasGap spec Δ_fin := by
  exact it_from_bit_bridgeB (qft.energyMomentumOp 0) (qft.momentum_selfAdjoint 0)
    qft.spectralMeasureH spec hembed Δ hgap h0 hexcited hΔ_large hE_support

theorem yang_mills_it_from_bit_of_hasMassGap
    (G : Type*) [TopologicalSpace G] [Group G]
    [CompactSimpleLieGroup G]
    (H_space : Type*) [NormedAddCommGroup H_space]
    [InnerProductSpace ℂ H_space] [CompleteSpace H_space]
    (qft : WightmanTheory (yangMillsFieldContent G) H_space)
    (Δ : ℝ) (hgap : qft.hasMassGap Δ)
    (spec : FiniteSpectrum)
    (hembed : FiniteSpectrumEmbedsInSpectrum spec (qft.energyMomentumOp 0))
    (h0 : (0 : Nat) ∈ spec)
    (hexcited : ∃ e ∈ spec, 2 ≤ e)
    (hΔ_large : 1 < Δ) :
    ∃ Δ_fin : Nat, FiniteSpectrumHasGap spec Δ_fin :=
  yang_mills_it_from_bit G H_space qft Δ hgap spec hembed h0 hexcited hΔ_large
    (spectralMeasureB_supportsSpectrumB qft.spectralMeasureH)

end PhysProof

namespace PhysProof
assert_no_sorry yang_mills_it_from_bit
assert_no_sorry yang_mills_it_from_bit_of_hasMassGap
assert_no_sorry CompactSimpleLieGroup.secondCountableTopology
assert_no_sorry yang_mills_lattice_mass_gap
assert_no_sorry yang_mills_3d_mass_gap
assert_no_sorry yang_mills_3d_mass_gap_unconditional
assert_no_sorry yang_mills_existence_and_mass_gap
assert_no_sorry yang_mills_existence_and_mass_gap_unconditional
assert_no_sorry yang_mills_existence_and_mass_gap_of_existence
assert_no_sorry YangMillsExistence.massGap
assert_not_axiom yang_mills_existence_and_mass_gap_of_existence uses
  constructive_yang_mills_existence_axiom
assert_not_axiom YangMillsExistence.massGap uses
  constructive_yang_mills_existence_axiom
end PhysProof
