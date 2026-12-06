import PhysProof.Physics.QFT.HKClustering.WightmanRealization
import Batteries.Tactic.OpenPrivate
import PhysProof.Physics.QFT.HKClustering.FredenhagenSharp
import PhysProof.Physics.QFT.FreeField.FreeScalarLocality
import PhysProof.Physics.QFT.FreeField.FreeScalarVacuumCyclicity
import PhysProof.Physics.QFT.FreeField.ScalarMassGapConstruction

/-! The actual free net realizes the actual free Wightman theory — The repo has a `WightmanTheory` for the free massive scalar: `freeScalarField`. -/

noncomputable section
open Set Filter
open scoped Topology

namespace PhysProof

open private freeScalarField_separable_axiom freeScalarField_poincareRep_axiom
  freeScalarField_poincareRep_mul_axiom freeScalarField_poincareRep_one_axiom
  freeScalarField_poincareRep_unitary_axiom freeScalarField_vacuum_invariant_axiom
  freeScalarField_vacuum_unique_axiom freeScalarField_energyMomentumOp_axiom
  freeScalarField_momentum_selfAdjoint_axiom freeScalarField_translations_generated_axiom
  freeScalarField_spectralMeasureH_def freeScalarField_jointSpectralMeasure_axiom
  freeScalarField_spectralCondition_axiom segalFieldFn_smul
  freeScalarField_poincareRep_domain_axiom freeScalarField_covariance_axiom
  scalarOneParticlePoincare scalarOneParticlePoincare_restriction
  from PhysProof.Physics.QFT.FreeField.ScalarField

namespace WightmanTie
open Fredenhagen FredenhagenFreeNet BoseFockSpace FreeScalarVacuumAlgebraNet FockAntiunitary
open FreeScalarLocalityBoundaryMatching Commutation

variable (m : ℝ) (hm : 0 < m)

def freeWightman : WightmanTheory Unit (ScalarFockSpace m hm) where
  separable := freeScalarField_separable_axiom m hm
  commonDomain := scalarFPDomain m hm
  domain_dense := BoseFockSpace.finiteParticle_dense (OneParticleSpace m hm)
  vacuum := BoseFockSpace.vacuum (OneParticleSpace m hm)
  vacuum_in_domain := BoseFockSpace.vacuum_mem_finiteParticle (OneParticleSpace m hm)
  vacuum_norm := BoseFockSpace.vacuum_norm (OneParticleSpace m hm)
  poincareRep := freeScalarField_poincareRep_axiom m hm
  poincareRep_mul := freeScalarField_poincareRep_mul_axiom m hm
  poincareRep_one := freeScalarField_poincareRep_one_axiom m hm
  poincareRep_unitary := freeScalarField_poincareRep_unitary_axiom m hm
  vacuum_invariant := freeScalarField_vacuum_invariant_axiom m hm
  vacuum_unique := freeScalarField_vacuum_unique_axiom m hm
  energyMomentumOp := freeScalarField_energyMomentumOp_axiom m hm
  momentum_selfAdjoint := freeScalarField_momentum_selfAdjoint_axiom m hm
  translations_generated := freeScalarField_translations_generated_axiom m hm
  spectralMeasureH := freeScalarField_spectralMeasureH_def m hm
  jointSpectralMeasure := freeScalarField_jointSpectralMeasure_axiom m hm
  spectralCondition := freeScalarField_spectralCondition_axiom m hm
  fieldMap := fun _ f =>
    { toFun := fun x => ⟨segalFieldFn m hm f x.val, segalFieldFn_mem_fp m hm f x.2⟩
      map_add' := fun x y => Subtype.ext (segalFieldFn_map_add m hm f x.2 y.2)
      map_smul' := fun c x => Subtype.ext (segalFieldFn_smul m hm f c x.val) }
  spinRep := fun _ _ _ => 1
  poincareRep_domain := fun g x => freeScalarField_poincareRep_domain_axiom m hm g x.val x.2
  covariance := fun g α f x => freeScalarField_covariance_axiom m hm g α f x.val x.2
  locality := fun α β f g hsep x =>
    Subtype.ext (freeScalarField_locality_constructed m hm α β f g hsep x.val x.2)

theorem freeWightman_eq : freeWightman m hm = freeScalarField m hm := rfl

theorem oneParticle_rep_eq (g : PoincareCover) :
    scalarOneParticlePoincare m hm g = poincareOneParticle m hm g := by
  have he : (scalarOneParticlePoincare m hm g).toContinuousLinearMap =
      (poincareOneParticle m hm g).toContinuousLinearMap := by
    apply massShellRestriction_ext
    intro f
    exact (scalarOneParticlePoincare_restriction m hm g f).trans
      (poincareOneParticle_restriction m hm g f).symm
  exact LinearIsometry.ext (fun u => DFunLike.congr_fun he u)

theorem freeWightman_rep_eq (g : PoincareCover) :
    (freeWightman m hm).poincareRep g = poincare m hm g := by
  change BoseFockSpace.secondQuantization (OneParticleSpace m hm) (scalarOneParticlePoincare m hm g) = _
  rw [oneParticle_rep_eq]
  rfl

theorem freeWightman_pvm_eq : (freeWightman m hm).spectralMeasureH.pvm = energyPVM m hm := by
  have : Nontrivial (ScalarFockSpace m hm) := nontrivial_of (freeWightman m hm)
  have h := spectralMeasureB_subsingleton (freeWightman m hm).spectralMeasureH
    ⟨(freeWightman m hm).jointSpectralMeasure.pvm.marginalPVMB 0,
      (freeWightman m hm).jointSpectralMeasure.represents 0⟩
  exact congrArg SpectralMeasureB.pvm h

theorem freeWightman_nondegenerate : ZeroEnergyNondegenerate (freeWightman m hm) := by
  rw [zeroEnergyNondegenerate_iff_rankOne, freeWightman_pvm_eq]
  exact FreeScalarVacuumSpectralProjection.zero_energy_eq_rankOne m hm

theorem hasGap_of_le' {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (E : BorelPVM H) {d D : ℝ} (hd : 0 < d) (hle : d ≤ D) (hgap : E.HasGap D) : E.HasGap d := by
  refine ⟨hd, ?_, ?_⟩
  · intro S hS hsub
    exact hgap.2.1 S hS (fun x hx => ⟨(hsub hx).1, lt_of_lt_of_le (hsub hx).2 hle⟩)
  · intro hzero
    exact hgap.2.2 (E.proj_subset_zero measurableSet_Ici measurableSet_Ici
      (fun x hx => le_trans hle hx) hzero)

theorem freeWightman_hasMassGap_iff {Δ : ℝ} :
    (freeWightman m hm).hasMassGap Δ ↔ 0 < Δ ∧ Δ ≤ 2 * Real.pi * m := by
  constructor
  · intro h
    have hg := gappedVacuum_of_hasMassGap _ h (freeWightman_nondegenerate m hm)
    rw [freeWightman_pvm_eq] at hg
    exact (FredenhagenSharp.free_gappedVacuum_iff m hm).mp hg
  · rintro ⟨hΔ, hle⟩
    change (freeWightman m hm).spectralMeasureH.pvm.HasGap Δ
    rw [freeWightman_pvm_eq]
    exact hasGap_of_le' _ hΔ hle (FreeScalarTranslationSpectrum.energy_hasGap m hm)

theorem freeWightman_hasMassGap : (freeWightman m hm).hasMassGap (2 * Real.pi * m) :=
  (freeWightman_hasMassGap_iff m hm).mpr ⟨by positivity, le_rfl⟩

theorem freeWightman_isNontrivial : (freeWightman m hm).isNontrivial := by
  obtain ⟨f, hf⟩ := massShellRestriction_nonzero m hm
  refine ⟨(), f, ?_⟩
  change ¬ ∃ (c : ℂ), (freeWightman m hm).fieldMap () f
    ⟨(freeWightman m hm).vacuum, (freeWightman m hm).vacuum_in_domain⟩ =
    ⟨c • (freeWightman m hm).vacuum,
      (freeWightman m hm).commonDomain.smul_mem c (freeWightman m hm).vacuum_in_domain⟩
  intro ⟨c, hc⟩
  have heq : segalFieldFn m hm f (BoseFockSpace.vacuum (OneParticleSpace m hm)) =
      c • (BoseFockSpace.vacuum (OneParticleSpace m hm) : ScalarFockSpace m hm) :=
    Subtype.ext_iff.mp hc
  rw [segalFieldFn_vacuum] at heq
  set vac := BoseFockSpace.vacuum (OneParticleSpace m hm) with hvac_def
  set g := massShellRestriction m hm f with hg_def
  have hc_zero : c = 0 := by
    by_contra hc_ne
    have h0 : (BoseFockSpace.creation (OneParticleSpace m hm) g vac).1 0 = 0 :=
      BoseFockSpace.creation_vacuum_component _ _ 0
    have heq0 : (BoseFockSpace.creation (OneParticleSpace m hm) g vac).1 0 =
        (c • vac : ScalarFockSpace m hm).1 0 := congr_arg (·.1 0) heq
    rw [h0] at heq0
    have hvac0_ne : vac.1 0 ≠ 0 := by
      intro h_zero
      have hvac_zero : vac = 0 := by
        apply Subtype.ext; funext n
        match n with
        | 0 => exact h_zero
        | n + 1 =>
          change (BoseFockSpace.vacuum (OneParticleSpace m hm)).1 (n + 1) = 0
          simp only [BoseFockSpace.vacuum]
          exact lp.single_apply_ne 2 0 _ (by omega)
      have : ‖vac‖ = 0 := by rw [hvac_zero, norm_zero]
      linarith [BoseFockSpace.vacuum_norm (OneParticleSpace m hm)]
    exact hvac0_ne (smul_eq_zero.mp heq0.symm |>.resolve_left hc_ne)
  rw [hc_zero, zero_smul] at heq
  have hccr := BoseFockSpace.ccr_vacuum (OneParticleSpace m hm) g g
  rw [heq, BoseFockSpace.vacuum_annihilation, BoseFockSpace.creation_zero,
      BoseFockSpace.annihilation_zero] at hccr
  simp only [sub_zero] at hccr
  have h_inner_zero : (inner (𝕜 := ℂ) g g : ℂ) = 0 := by
    by_contra h_ne
    have hvac_ne : vac ≠ 0 := by
      intro h; have := congr_arg (‖·‖) h
      simp only [norm_zero] at this
      linarith [BoseFockSpace.vacuum_norm (OneParticleSpace m hm)]
    exact hvac_ne (smul_eq_zero.mp hccr.symm |>.resolve_left h_ne)
  exact hf (inner_self_eq_zero.mp h_inner_zero)

def freeRealization : WightmanRealization (theory m hm) (freeWightman m hm) where
  rep := (globalAlgebra m hm).subtype
  state_eq := fun _ => rfl
  covariant := fun g a => by
    apply ContinuousLinearMap.ext
    intro Ψ
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, freeWightman_rep_eq,
      freeWightman_rep_eq]
    rfl

theorem freeRealization_isCyclic : (freeRealization m hm).IsCyclic :=
  FreeScalarVacuumCyclicity.denseRange_vacuumEvaluation m hm

theorem free_transfer :
    HasCommutationClustering (theory m hm) (2 * Real.pi * m) ∧
    HKCollarClustering.HasCollarClustering (theory m hm) (2 * Real.pi * m) ∧
    HasDirectionalCommutationClustering (theory m hm) (2 * Real.pi * m) :=
  ⟨(freeRealization m hm).hasCommutationClustering (freeWightman_hasMassGap m hm)
      (freeWightman_nondegenerate m hm),
    (freeRealization m hm).hasCollarClustering (freeWightman_hasMassGap m hm)
      (freeWightman_nondegenerate m hm),
    (freeRealization m hm).hasDirectionalCommutationClustering (freeWightman_hasMassGap m hm)
      (freeWightman_nondegenerate m hm)⟩

variable {FI : Type*} [Fintype FI] [DecidableEq FI]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def FredenhagenBoundAt (qft : WightmanTheory FI H) (ρ : ℝ) : Prop :=
  ∀ τ : ℝ, 0 < τ → ∀ A B : H →L[ℂ] H,
    (∀ t : ℝ, |t| < τ →
      Commute ((qft.poincareRep (timeElement t)).comp (A.comp (qft.poincareRep (timeElement (-t))))) B) →
    ‖covariance qft.vacuum A B‖ ≤ Real.exp (-ρ * τ) *
      Real.sqrt (‖A.adjoint qft.vacuum‖ * ‖B qft.vacuum‖ * ‖A qft.vacuum‖ * ‖B.adjoint qft.vacuum‖)

theorem fredenhagenBoundAt_of_hasMassGap (qft : WightmanTheory FI H) {Δ : ℝ}
    (hgap : qft.hasMassGap Δ) (hnd : ZeroEnergyNondegenerate qft) : FredenhagenBoundAt qft Δ :=
  fun _ hτ _ _ hc => fredenhagen_open (gappedVacuum_of_hasMassGap qft hgap hnd) hτ
    (commutesOnCollar_of_rep qft hc)

theorem hasCommutationClustering_of_boundAt {hk : HKTheory} {qft : WightmanTheory FI H}
    (R : WightmanRealization hk qft) {ρ : ℝ} (hρ : 0 < ρ) (hb : FredenhagenBoundAt qft ρ) :
    HasCommutationClustering hk ρ := by
  refine ⟨hρ, 1, one_pos, fun a b r hr hc => ?_⟩
  rw [R.covariance_eq]
  have h := hb r hr (R.rep a) (R.rep b) (fun t ht => by
    have hm := (hc t ht).map R.rep
    rw [R.covariant, timeElement_inv'] at hm
    exact hm)
  refine h.trans ?_
  have h1 := R.norm_rep_le a
  have h2 := R.norm_rep_le b
  have h3 := sqrt_legs_le_norms qft.vacuum_norm (R.rep a) (R.rep b)
  calc _ ≤ Real.exp (-ρ * r) * (‖R.rep a‖ * ‖R.rep b‖) :=
        mul_le_mul_of_nonneg_left h3 (Real.exp_pos _).le
    _ ≤ Real.exp (-ρ * r) * (‖a‖ * ‖b‖) := by gcongr
    _ = 1 * ‖a‖ * ‖b‖ * Real.exp (-ρ * r) := by ring

theorem free_boundAt_iff {ρ : ℝ} (hρ : 0 < ρ) :
    FredenhagenBoundAt (freeWightman m hm) ρ ↔ ρ ≤ 2 * Real.pi * m := by
  constructor
  · intro hb
    exact ((hasCommutationClustering_iff m hm).mp
      (hasCommutationClustering_of_boundAt (freeRealization m hm) hρ hb)).2
  · intro hle
    exact fredenhagenBoundAt_of_hasMassGap _ ((freeWightman_hasMassGap_iff m hm).mpr ⟨hρ, hle⟩)
      (freeWightman_nondegenerate m hm)

theorem free_boundAt_iff_hasMassGap {ρ : ℝ} (hρ : 0 < ρ) :
    FredenhagenBoundAt (freeWightman m hm) ρ ↔ (freeWightman m hm).hasMassGap ρ := by
  rw [free_boundAt_iff m hm hρ, freeWightman_hasMassGap_iff m hm]
  exact ⟨fun h => ⟨hρ, h⟩, fun h => h.2⟩

theorem two_pi_rate_false :
    ¬ FredenhagenBoundAt (freeWightman m hm) (2 * Real.pi * (2 * Real.pi * m)) := by
  have hpos : 0 < 2 * Real.pi * m := by positivity
  have hpi : 1 < 2 * Real.pi := by nlinarith [Real.pi_gt_three]
  intro hb
  have := (free_boundAt_iff m hm (by positivity)).mp hb
  nlinarith

theorem mass_parameter_rate_true : FredenhagenBoundAt (freeWightman m hm) m :=
  (free_boundAt_iff m hm hm).mpr (by nlinarith [Real.pi_gt_three])

def zeroFieldTheory (qft : WightmanTheory FI H) : WightmanTheory FI H where
  separable := qft.separable
  commonDomain := ⊤
  domain_dense := by
    simp only [Submodule.top_coe]
    exact dense_univ
  vacuum := qft.vacuum
  vacuum_in_domain := trivial
  vacuum_norm := qft.vacuum_norm
  poincareRep := qft.poincareRep
  poincareRep_mul := qft.poincareRep_mul
  poincareRep_one := qft.poincareRep_one
  poincareRep_unitary := qft.poincareRep_unitary
  vacuum_invariant := qft.vacuum_invariant
  vacuum_unique := qft.vacuum_unique
  energyMomentumOp := qft.energyMomentumOp
  momentum_selfAdjoint := qft.momentum_selfAdjoint
  translations_generated := qft.translations_generated
  spectralMeasureH := qft.spectralMeasureH
  jointSpectralMeasure := qft.jointSpectralMeasure
  spectralCondition := qft.spectralCondition
  fieldMap := fun _ _ => 0
  spinRep := qft.spinRep
  poincareRep_domain := fun _ _ => trivial
  covariance := fun g α f x => by simp
  locality := fun _ _ _ _ _ _ => rfl

theorem zeroFieldTheory_not_isNontrivial (qft : WightmanTheory FI H) :
    ¬ (zeroFieldTheory qft).isNontrivial := by
  rintro ⟨α, f, h⟩
  apply h
  refine ⟨0, Subtype.ext ?_⟩
  change (0 : H) = (0 : ℂ) • qft.vacuum
  simp

def WightmanRealization.toZeroField {hk : HKTheory} {qft : WightmanTheory FI H}
    (R : WightmanRealization hk qft) : WightmanRealization hk (zeroFieldTheory qft) :=
  ⟨R.rep, R.state_eq, R.covariant⟩

theorem free_net_realizes_zero_field :
    ∃ R : WightmanRealization (theory m hm) (zeroFieldTheory (freeWightman m hm)),
      R.IsCyclic ∧ (zeroFieldTheory (freeWightman m hm)).hasMassGap (2 * Real.pi * m) ∧
      ZeroEnergyNondegenerate (zeroFieldTheory (freeWightman m hm)) ∧
      ¬ (zeroFieldTheory (freeWightman m hm)).isNontrivial :=
  ⟨(freeRealization m hm).toZeroField, freeRealization_isCyclic m hm, freeWightman_hasMassGap m hm,
    freeWightman_nondegenerate m hm, zeroFieldTheory_not_isNontrivial _⟩

end WightmanTie
end PhysProof
