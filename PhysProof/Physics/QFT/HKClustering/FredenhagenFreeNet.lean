import PhysProof.Physics.QFT.HKClustering.Fredenhagen
import PhysProof.Physics.QFT.HKClustering.Relations
import PhysProof.Physics.QFT.FreeField.FreeScalarFiniteTubeCovarianceReduction
import PhysProof.Physics.QFT.FreeField.FreeScalarTimeWidthClustering

/-! Fredenhagen's theorem on the actual free massive scalar net — The energy marginal of the momentum PVM generating the public translations satisfies `GappedVacuum` with mass. -/

noncomputable section
open Set Filter
open scoped Topology

namespace PhysProof.FredenhagenFreeNet
open BoseFockSpace Fredenhagen FockAntiunitary
open FreeScalarVacuumAlgebraNet FreeScalarUniformCovarianceTransfer
open FreeScalarFiniteTubeCovarianceReduction FreeScalarLorentzFrameClustering
open FreeScalarLocalityBoundaryMatching FreeScalarInvariantDistanceClustering
open FreeScalarSubregionClustering FreeScalarTimeWidthClustering
open FreeScalarCompactLocalMode FreeScalarSeparatedCovarianceNonzero
open FreeScalarTubeBoundaryGluing FreeScalarLocalityNeighborhood
open FreeScalarVacuumSpectralProjection

set_option allowUnsafeReducibility true in
attribute [local reducible] BoseFockSpace ScalarFockSpace

variable (m : ℝ) (hm : 0 < m)

abbrev energyPVM : BorelPVM (BoseFockSpace (OneParticleSpace m hm)) :=
  (FreeScalarTranslationSpectrum.momentumPVM m hm).marginalPVMB 0

theorem free_gappedVacuum :
    GappedVacuum (energyPVM m hm) (2 * Real.pi * m) (vacuum (OneParticleSpace m hm)) := by
  have hpos : 0 < 2 * Real.pi * m := by positivity
  refine ⟨hpos, ?_, vacuum_norm _, zero_energy_eq_rankOne m hm⟩
  apply OrthogonalProjection.ext_toClm
  apply ContinuousLinearMap.ext
  intro Ψ
  have hd : Disjoint ({0} : Set ℝ) (Ici (2 * Real.pi * m)) := by
    rw [Set.disjoint_singleton_left]
    exact not_le_of_gt hpos
  rw [BorelPVM.proj_compl (energyPVM m hm)
      ((measurableSet_singleton 0).union measurableSet_Ici) Ψ,
    BorelPVM.proj_pair_add (energyPVM m hm) (measurableSet_singleton 0) measurableSet_Ici hd Ψ,
    zero_energy_eq_rankOne m hm, above_threshold_eq_id_sub_rankOne m hm]
  simp [OrthogonalProjection.zero]

theorem expOp_eq_poincare (t : ℝ) :
    (energyPVM m hm).expOp t = poincare m hm (timeElement t) :=
  FreeScalarTranslationSpectrum.coordinate_expOp_eq_poincare m hm 0 t

theorem commutesOnCollar (O V : Set MinkowskiSpace) (r : ℝ)
    (hcollar : ∀ t : ℝ, |t| < r →
      poincareActOnRegion (timeElement t) V ⊆ causalComplement O)
    (A : regionAlgebra m hm O) (B : regionAlgebra m hm V) :
    CommutesOnCollar (energyPVM m hm) r
      ((embed m hm O A : ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm))
      ((embed m hm V B : ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm)) := by
  intro t ht
  have hc : Commute (embed m hm O A) (action m hm (timeElement (-t)) (embed m hm V B)) := by
    obtain ⟨B', hB'⟩ := action_compatible m hm (timeElement (-t)) V B
    rw [hB']
    exact locality m hm O _ (hcollar (-t) (by rwa [abs_neg])) A B'
  let E := energyPVM m hm
  have hUU : ∀ (s : ℝ) (x : BoseFockSpace (OneParticleSpace m hm)),
      E.expOp s (E.expOp (-s) x) = x := by
    intro s x
    change ((E.expOp s).comp (E.expOp (-s))) x = x
    rw [BorelPVM.expOp_comp, add_neg_cancel, BorelPVM.expOp_zero]
    rfl
  have hval := congrArg (fun X : globalAlgebra m hm =>
    (X : ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm)) hc.eq
  have hop : ∀ Φ : BoseFockSpace (OneParticleSpace m hm),
      (embed m hm O A : ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm)
        (E.expOp (-t) ((embed m hm V B : ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm)
          (E.expOp t Φ))) =
      E.expOp (-t) ((embed m hm V B : ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm)
        (E.expOp t ((embed m hm O A : ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm) Φ))) := by
    intro Φ
    have h1 := congrArg (fun T : ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm => T Φ) hval
    have hinv : (timeElement (-t))⁻¹ = timeElement t := by
      rw [timeElement_neg, inv_inv]
    change (embed m hm O A : ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm)
        (conjugation m hm (timeElement (-t))
          (embed m hm V B : ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm) Φ) =
      conjugation m hm (timeElement (-t))
        (embed m hm V B : ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm)
        ((embed m hm O A : ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm) Φ) at h1
    rw [conjugation_apply, conjugation_apply, hinv] at h1
    simpa only [expOp_eq_poincare, E] using h1
  apply ContinuousLinearMap.ext
  intro Ψ
  change E.expOp t ((embed m hm O A : ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm)
      (E.expOp (-t) ((embed m hm V B : ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm) Ψ))) =
    (embed m hm V B : ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm)
      (E.expOp t ((embed m hm O A : ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm)
        (E.expOp (-t) Ψ)))
  have h2 := hop (E.expOp (-t) Ψ)
  rw [hUU t Ψ] at h2
  rw [h2, hUU t]

theorem free_net_fredenhagen (O V : Set MinkowskiSpace) {r : ℝ} (hr : 0 < r)
    (hcollar : ∀ t : ℝ, |t| < r →
      poincareActOnRegion (timeElement t) V ⊆ causalComplement O)
    (A : regionAlgebra m hm O) (B : regionAlgebra m hm V) :
    let A₁ : ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm := embed m hm O A
    let B₁ : ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm := embed m hm V B
    let Ω : ScalarFockSpace m hm := vacuum (OneParticleSpace m hm)
    ‖vacuumState m hm (embed m hm O A * embed m hm V B) -
        vacuumState m hm (embed m hm O A) * vacuumState m hm (embed m hm V B)‖ ≤
      Real.exp (-(2 * Real.pi * m) * r) *
        Real.sqrt (‖A₁.adjoint Ω‖ * ‖B₁ Ω‖ * ‖A₁ Ω‖ * ‖B₁.adjoint Ω‖) :=
  fredenhagen_open (free_gappedVacuum m hm) hr (commutesOnCollar m hm O V r hcollar A B)

theorem free_net_nonvacuous (r : ℝ) (hr : 0 < r) :
    ∃ A B : BoseFockSpace (OneParticleSpace m hm) →L[ℂ] BoseFockSpace (OneParticleSpace m hm),
      GappedVacuum (energyPVM m hm) (2 * Real.pi * m) (vacuum (OneParticleSpace m hm)) ∧
      CommutesOnCollar (energyPVM m hm) r A B ∧
      covariance (vacuum (OneParticleSpace m hm)) A B ≠ 0 ∧
      0 < ‖covariance (vacuum (OneParticleSpace m hm)) A B‖ ∧
      ‖covariance (vacuum (OneParticleSpace m hm)) A B‖ ≤
        Real.exp (-(2 * Real.pi * m) * r) *
          Real.sqrt (‖A.adjoint (vacuum (OneParticleSpace m hm))‖ *
            ‖B (vacuum (OneParticleSpace m hm))‖ *
            ‖A (vacuum (OneParticleSpace m hm))‖ *
            ‖B.adjoint (vacuum (OneParticleSpace m hm))‖) := by
  obtain ⟨C, _, _, _, hh⟩ := local_observable_nonzero_control m hm
  obtain ⟨x, hx, hne⟩ := hh (Metric.ball (Commutation.far (r + 9 / 2)) (1 / 4)) Metric.isOpen_ball
    ⟨Commutation.far (r + 9 / 2), Metric.mem_ball_self (by norm_num)⟩ (Commutation.far_interior (by linarith))
  have hcollar : ∀ t : ℝ, |t| < r →
      poincareActOnRegion (timeElement t) (poincareActOnRegion (translationElement x) box) ⊆
        causalComplement box := fun t ht => Commutation.far_collar hx t (by linarith)
  let D := transform m hm (translationElement x) box C
  have hc := commutesOnCollar m hm box _ r hcollar (star C) D
  have hcov : covariance (vacuum (OneParticleSpace m hm))
      ((embed m hm box (star C) : ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm))
      ((embed m hm _ D : ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm)) ≠ 0 := by
    have hi := vacuumState_invariant m hm (translationElement x) (embed m hm box C)
    have he : embed m hm _ D = action m hm (translationElement x) (embed m hm box C) :=
      embed_transform m hm _ box C
    have : vacuumState m hm (embed m hm box (star C) * embed m hm _ D) -
        vacuumState m hm (embed m hm box (star C)) * vacuumState m hm (embed m hm _ D) ≠ 0 := by
      rw [he, hi]
      exact hne
    exact this
  exact ⟨_, _, free_gappedVacuum m hm, hc, hcov, norm_pos_iff.mpr hcov,
    fredenhagen_open (free_gappedVacuum m hm) hr hc⟩

end PhysProof.FredenhagenFreeNet
