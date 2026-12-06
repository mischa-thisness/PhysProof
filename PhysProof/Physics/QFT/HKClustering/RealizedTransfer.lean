import PhysProof.Physics.QFT.HKClustering.WightmanConverse
import PhysProof.Physics.QFT.HKClustering.ZeroMomentumTheory
import PhysProof.Physics.QFT.HKClustering.FredenhagenNet
import PhysProof.Physics.QFT.FreeField.TubeDensity.Reduction

/-! The tie, assembled — What the two opaque axioms `borchers_wightman_hk_net` and `borchers_wightman_hk_gap_transfer` were meant to say. -/

noncomputable section

namespace PhysProof.WightmanTie
open Fredenhagen FreeScalarLocalityBoundaryMatching Commutation FreeScalarVacuumAlgebraNet
open FreeScalarLorentzFrameClustering

universe w x

variable {FI : Type*} [Fintype FI] [DecidableEq FI]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem realized_transfer {hk : HKTheory.{w, x}} {qft : WightmanTheory FI H}
    (R : WightmanRealization hk qft) {Δ : ℝ} (hgap : qft.hasMassGap Δ)
    (hnd : ZeroEnergyNondegenerate qft) :
    HasCommutationClustering hk Δ ∧ HKCollarClustering.HasCollarClustering hk Δ ∧
      HasDirectionalCommutationClustering hk Δ ∧
      ∀ (g : PoincareCover) (a b : hk.net.globalAlgebra) (r : ℝ), 0 < r →
        (∀ t : ℝ, |t| < r → Commute (hk.poincareAction (dirElement (frameTime g) t) a) b) →
        ‖hk.vacuum (a * b) - hk.vacuum a * hk.vacuum b‖ ≤
          Real.exp (-Δ * r) * stateLegs hk a b ^ (1 / 4 : ℝ) :=
  ⟨R.hasCommutationClustering hgap hnd, R.hasCollarClustering hgap hnd,
    R.hasDirectionalCommutationClustering hgap hnd,
    fun g _ _ _ hr hc => R.covariance_le_frame hgap hnd g hr hc⟩

def WightmanRealization.toGappedRepresentation {hk : HKTheory.{w, x}} {qft : WightmanTheory FI H}
    (R : WightmanRealization hk qft) {Δ : ℝ} (hgap : qft.hasMassGap Δ)
    (hnd : ZeroEnergyNondegenerate qft) : FredenhagenNet.GappedRepresentation hk H where
  pvm := qft.spectralMeasureH.pvm
  mass := Δ
  vector := qft.vacuum
  gapped := gappedVacuum_of_hasMassGap qft hgap hnd
  rep := R.rep
  state_eq := R.state_eq
  time_covariant := R.rep_time_action

def HasBoundedCyclicRealization (qft : WightmanTheory FI H) : Prop :=
  ∃ (hk : HKTheory.{0, 0}) (R : WightmanRealization hk qft), R.IsBoundedCyclic

theorem free_hasBoundedCyclicRealization (m : ℝ) (hm : 0 < m) :
    HasBoundedCyclicRealization.{0} (freeWightman m hm) :=
  ⟨theory m hm, freeRealization m hm, freeRealization_isBoundedCyclic m hm⟩

theorem twoConst_no_free_realization (m : ℝ) (hm : 0 < m) :
    IsEmpty (WightmanRealization twoConstHK (freeWightman m hm)) :=
  ⟨fun R => twoConst_no_realization _ (freeWightman_hasMassGap m hm)
    (freeWightman_nondegenerate m hm) R⟩

theorem free_transfer_fires (m : ℝ) (hm : 0 < m) {r : ℝ} (hr : 0 < r) :
    ∃ a b : (theory m hm).net.globalAlgebra,
      (∀ t : ℝ, |t| < r → Commute ((theory m hm).poincareAction (timeElement t) a) b) ∧
      (theory m hm).vacuum (a * b) - (theory m hm).vacuum a * (theory m hm).vacuum b ≠ 0 ∧
      ‖(theory m hm).vacuum (a * b) - (theory m hm).vacuum a * (theory m hm).vacuum b‖ ≤
        Real.exp (-(2 * Real.pi * m) * r) * stateLegs (theory m hm) a b ^ (1 / 4 : ℝ) := by
  obtain ⟨a, b, hc, hne⟩ := premise_fires_every_radius m hm hr
  exact ⟨a, b, hc, hne, (freeRealization m hm).covariance_le (freeWightman_hasMassGap m hm)
    (freeWightman_nondegenerate m hm) hr hc⟩

theorem free_realization_not_hasMassGap_of_density (m : ℝ) (hm : 0 < m)
    (hd : TubeDensityReduction.OneParticleTubeDensity m hm) :
    (freeRealization m hm).IsBoundedCyclic ∧
      (freeWightman m hm).hasMassGap (2 * Real.pi * m) ∧
      ZeroEnergyNondegenerate (freeWightman m hm) ∧
      ¬ (theory m hm).hasMassGap (2 * Real.pi * m) :=
  ⟨freeRealization_isBoundedCyclic m hm, freeWightman_hasMassGap m hm,
    freeWightman_nondegenerate m hm, TubeDensityReduction.not_hasMassGap_of_oneParticleTubeDensity m hm hd _⟩

theorem model_no_clustering_realization (Δ : ℝ) (hΔ : 0 < Δ) (hk : HKTheory.{w, x})
    (R : WightmanRealization hk (ZeroMomentumModel.theory Δ hΔ)) (hcyc : R.IsBoundedCyclic) (ρ : ℝ) :
    ¬ HKCollarClustering.HasCollarClustering hk ρ := fun hc =>
  ZeroMomentumModel.theory_not_nondegenerate Δ hΔ (nondegenerate_of_hasCollarClustering R hcyc hc)

theorem intended_gap_transfer_false :
    ¬ ∀ (qft : WightmanTheory Unit ZeroMomentumModel.HH) (Δ : ℝ), qft.hasMassGap Δ →
      ∃ (hk : HKTheory.{w, x}) (R : WightmanRealization hk qft),
        R.IsBoundedCyclic ∧ HKCollarClustering.HasCollarClustering hk Δ := by
  intro h
  obtain ⟨hk, R, hcyc, hc⟩ := h (ZeroMomentumModel.theory 1 one_pos) 1
    (ZeroMomentumModel.theory_hasMassGap 1 one_pos)
  exact model_no_clustering_realization 1 one_pos hk R hcyc 1 hc

theorem intended_gap_transfer_on_free (m : ℝ) (hm : 0 < m) {Δ : ℝ}
    (hgap : (freeWightman m hm).hasMassGap Δ) :
    ∃ (hk : HKTheory.{0, 0}) (R : WightmanRealization hk (freeWightman m hm)),
      R.IsBoundedCyclic ∧ HKCollarClustering.HasCollarClustering hk Δ :=
  ⟨theory m hm, freeRealization m hm, freeRealization_isBoundedCyclic m hm,
    (freeRealization m hm).hasCollarClustering hgap (freeWightman_nondegenerate m hm)⟩

def trivialPVM : BorelPVM4 ℂ := (diracPVM4 (H := ℂ) (0 : Fin 4 → ℝ)).toBorelPVM4

theorem trivial_expOp (μ : Fin 4) (t : ℝ) : (trivialPVM.marginalPVMB μ).expOp t = 1 := by
  apply ContinuousLinearMap.ext
  intro x
  apply expOp_fixed_of_proj_zero
  classical
  change (if (0 : ℝ) ∈ ({0} : Set ℝ) then OrthogonalProjection.id else
    OrthogonalProjection.zero).toClm x = x
  simp only [Set.mem_singleton_iff, ite_true]
  rfl

def trivialTheory : WightmanTheory Unit ℂ where
  separable := inferInstance
  commonDomain := ⊤
  domain_dense := by
    simp only [Submodule.top_coe]
    exact dense_univ
  vacuum := 1
  vacuum_in_domain := trivial
  vacuum_norm := norm_one
  poincareRep := fun _ => 1
  poincareRep_mul := fun _ _ => (one_mul 1).symm
  poincareRep_one := rfl
  poincareRep_unitary := fun _ _ _ => rfl
  vacuum_invariant := fun _ => rfl
  vacuum_unique := fun ψ _ => ⟨ψ, by simp⟩
  energyMomentumOp := fun μ => (trivialPVM.marginalPVMB μ).unitaryGroup.generator
  momentum_selfAdjoint := fun μ => stones_theorem_reverse _
  translations_generated := fun μ =>
    ⟨(trivialPVM.marginalPVMB μ).unitaryGroup, fun t => trivial_expOp μ t, Set.Subset.rfl,
      Set.Subset.rfl⟩
  spectralMeasureH :=
    ⟨trivialPVM.marginalPVMB 0, BorelPVM.representsBW_of_eq_unbOperatorB _ _ _
      (BorelPVM.unitaryGroup_generator _)⟩
  jointSpectralMeasure :=
    ⟨trivialPVM, fun μ => BorelPVM.representsBW_of_eq_unbOperatorB _ _ _
      (BorelPVM.unitaryGroup_generator _)⟩
  spectralCondition := fun S hS hc => by
    classical
    have h0 : (0 : Fin 4 → ℝ) ∉ S := by
      intro h
      exact hc h ⟨le_refl _, by simp [lorentzInner_apply]⟩
    change (if (0 : Fin 4 → ℝ) ∈ S then OrthogonalProjection.id else OrthogonalProjection.zero) = _
    rw [if_neg h0]
  fieldMap := fun _ _ => 0
  spinRep := fun _ _ _ => 1
  poincareRep_domain := fun _ _ => trivial
  covariance := fun g α f x => by simp
  locality := fun _ _ _ _ _ _ => rfl

theorem trivial_onePoint_cyclic :
    (onePointRealization trivialTheory).IsCyclic ∧ (∀ Δ : ℝ, ¬ trivialTheory.hasMassGap Δ) ∧
      ZeroEnergyNondegenerate trivialTheory := by
  have hline : ∀ ψ : ℂ, ∃ c : ℂ, ψ = c • trivialTheory.vacuum := fun ψ => ⟨ψ, by
    change ψ = ψ • (1 : ℂ)
    simp⟩
  exact ⟨(onePoint_isCyclic_iff _).mpr hline, fun Δ h => not_line_of_hasMassGap _ h hline,
    fun ψ _ => hline ψ⟩

theorem free_time_crosscheck (m : ℝ) (hm : 0 < m) (t : ℝ) :
    (freeWightman m hm).spectralMeasureH.pvm.expOp t =
      FockAntiunitary.poincare m hm (timeElement t) := by
  rw [← time_eq_expOp, freeWightman_rep_eq]

end PhysProof.WightmanTie
