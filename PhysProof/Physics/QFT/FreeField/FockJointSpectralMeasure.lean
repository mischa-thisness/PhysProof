import PhysProof.Physics.QFT.FreeField.SymmetricL2Realization
import PhysProof.Analysis.UnboundedOperator.MeasurableMapPVMOnL2
import PhysProof.Analysis.UnboundedOperator.BorelPVMInvariantSubspace
import PhysProof.Analysis.SpectralTheory.BorelPVMIsometricCompression
import PhysProof.Analysis.SpectralTheory.BorelPVM4SubspaceInvariance
import PhysProof.Analysis.SpectralTheory.DirectSumBorelCalculus

/-! Joint Momentum Measure On Fock Space — Measurable momenta on a σ-finite one-particle space give the joint spectral measure of their second-quantized phases. -/

noncomputable section
open MeasureTheory

namespace PhysProof.FockJointSpectralMeasure
open SymmetricL2Realization

section total

variable {α : Type*}

def total (k : Fin 4 → α → ℝ) (n : ℕ) (p : Fin n → α) : Fin 4 → ℝ :=
  fun i => totalFrequency n (k i) p

theorem measurable_total [MeasurableSpace α] (k : Fin 4 → α → ℝ) (hk : ∀ i, Measurable (k i))
    (n : ℕ) : Measurable (total k n) :=
  measurable_pi_iff.mpr fun i => measurable_totalFrequency n (k i) (hk i)

end total

variable {α : Type*} [MeasurableSpace α] (ν : Measure α) [SigmaFinite ν]
  (k : Fin 4 → α → ℝ) (hk : ∀ i, Measurable (k i))

def ambientPVM (n : ℕ) : BorelPVM4 (ProductL2 ν n) :=
  MeasurableMapPVMOnL2.borelPVM4 (total k n) (measurable_total k hk n)

omit [SigmaFinite ν] in
theorem ambient_expOp (n : ℕ) (i : Fin 4) (t : ℝ) :
    ((ambientPVM ν k hk n).marginalPVMB i).expOp t =
      UnboundedOperator.phaseL2 (totalFrequency n (k i))
        (measurable_totalFrequency n (k i) (hk i)) t := by
  unfold ambientPVM
  rw [MeasurableMapPVMOnL2.borelPVM4_marginal, MeasurableMapPVMOnL2.expOp_eq_phaseL2]
  rfl

def realizedSector (n : ℕ) : Submodule ℂ (ProductL2 ν n) :=
  (realization ν n).toLinearMap.range

theorem realizedSector_closed (n : ℕ) :
    IsClosed (realizedSector ν n : Set (ProductL2 ν n)) :=
  isClosed_range_realization ν n

theorem marginal_preserves_realizedSector (n : ℕ) (i : Fin 4) (S : Set ℝ)
    (hS : MeasurableSet S) (x : ProductL2 ν n) (hx : x ∈ realizedSector ν n) :
    (((ambientPVM ν k hk n).marginalPVMB i).proj S hS).toClm x ∈ realizedSector ν n := by
  apply BorelPVMInvariantSubspace.projection_mem_of_expOp_invariant
    ((ambientPVM ν k hk n).marginalPVMB i) (realizedSector ν n) (realizedSector_closed ν n)
    (fun t y hy => ?_) S hS x hx
  rw [ambient_expOp]
  exact phase_mem_range_realization ν n (k i) (hk i) t hy

theorem ambient_preserves_realization (n : ℕ) (S : Set (Fin 4 → ℝ)) (hS : MeasurableSet S)
    (x : BosonNParticleSpace (Lp ℂ 2 ν) n) :
    ((ambientPVM ν k hk n).proj S hS).toClm (realizationLinearIsometry ν n x) ∈
      Set.range (realizationLinearIsometry ν n) := by
  exact BorelPVM4SubspaceInvariance.proj_mem_of_marginals
    (ambientPVM ν k hk n) (realizedSector ν n) (realizedSector_closed ν n)
    (marginal_preserves_realizedSector ν k hk n) S hS _ ⟨x, rfl⟩

def sectorPVM (n : ℕ) : BorelPVM4 (BosonNParticleSpace (Lp ℂ 2 ν) n) :=
  BorelPVMIsometricCompression.compress (ambientPVM ν k hk n)
    (realizationLinearIsometry ν n) (ambient_preserves_realization ν k hk n)

theorem sectorPVM_eq_zero (n : ℕ) (S : Set (Fin 4 → ℝ)) (hS : MeasurableSet S)
    (hout : ∀ p : Fin n → α, total k n p ∉ S) :
    (sectorPVM ν k hk n).proj S hS = OrthogonalProjection.zero := by
  apply BorelPVMIsometricCompression.compress_proj_eq_zero
  apply MeasurableMapPVMOnL2.borelPVM4_proj_eq_zero_of_preimage_empty
  exact Set.eq_empty_iff_forall_notMem.mpr hout

theorem sector_expOp (n : ℕ) (i : Fin 4) (t : ℝ) (x : BosonNParticleSpace (Lp ℂ 2 ν) n) :
    ((sectorPVM ν k hk n).marginalPVMB i).expOp t x =
      BoseFockSpace.secondQuantizationSector (Lp ℂ 2 ν)
        (phaseIsometry ν (k i) (hk i) t) n x := by
  apply (realizationLinearIsometry ν n).injective
  have h := BorelPVMIsometricCompression.map_expOp_marginal
    (ambientPVM ν k hk n) (realizationLinearIsometry ν n)
    (ambient_preserves_realization ν k hk n) i t x
  change realization ν n (((sectorPVM ν k hk n).marginalPVMB i).expOp t x) =
    ((ambientPVM ν k hk n).marginalPVMB i).expOp t (realization ν n x) at h
  rw [ambient_expOp] at h
  exact h.trans (realization_secondQuantizationSector_phase ν n (k i) (hk i) t x).symm

def pvm : BorelPVM4 (BoseFockSpace (Lp ℂ 2 ν)) :=
  DirectSumBorelPVM.directSum (sectorPVM ν k hk)

theorem pvm_eq_zero (S : Set (Fin 4 → ℝ)) (hS : MeasurableSet S)
    (hout : ∀ (n : ℕ) (p : Fin n → α), total k n p ∉ S) :
    (pvm ν k hk).proj S hS = OrthogonalProjection.zero :=
  DirectSumBorelPVM.directSum_proj_eq_zero (sectorPVM ν k hk) S hS
    fun n => sectorPVM_eq_zero ν k hk n S hS (hout n)

theorem expOp_eq_secondQuantization (i : Fin 4) (t : ℝ) :
    ((pvm ν k hk).marginalPVMB i).expOp t =
      BoseFockSpace.secondQuantization (Lp ℂ 2 ν) (phaseIsometry ν (k i) (hk i) t) := by
  apply ContinuousLinearMap.ext
  intro x
  apply lp.ext
  funext n
  show (((pvm ν k hk).marginalPVMB i).expOp t x).1 n =
    (BoseFockSpace.secondQuantization (Lp ℂ 2 ν) (phaseIsometry ν (k i) (hk i) t) x).1 n
  rw [BoseFockSpace.secondQuantization_apply]
  exact (DirectSumBorelCalculus.expOp_apply (sectorPVM ν k hk) i t x n).trans
    (sector_expOp ν k hk n i t (x.1 n))

def translationGroup (i : Fin 4) : StronglyContUnitaryGroup (BoseFockSpace (Lp ℂ 2 ν)) :=
  ((pvm ν k hk).marginalPVMB i).unitaryGroup

theorem translationGroup_apply (i : Fin 4) (t : ℝ) :
    ((translationGroup ν k hk i).U t).toClm =
      BoseFockSpace.secondQuantization (Lp ℂ 2 ν) (phaseIsometry ν (k i) (hk i) t) :=
  expOp_eq_secondQuantization ν k hk i t

def momentum (i : Fin 4) : UnboundedOperator (BoseFockSpace (Lp ℂ 2 ν)) :=
  (translationGroup ν k hk i).generator

theorem momentum_selfAdjoint (i : Fin 4) : (momentum ν k hk i).IsSelfAdjoint :=
  stones_theorem_reverse _

def energySpectralMeasure :
    SpectralMeasureB (momentum ν k hk 0) (momentum_selfAdjoint ν k hk 0) :=
  ⟨(pvm ν k hk).marginalPVMB 0, BorelPVM.representsBW_of_eq_unbOperatorB _ _ _
    (BorelPVM.unitaryGroup_generator _)⟩

def jointSpectralMeasure :
    JointSpectralMeasureB (momentum ν k hk) (momentum_selfAdjoint ν k hk) :=
  ⟨pvm ν k hk, fun _ => BorelPVM.representsBW_of_eq_unbOperatorB _ _ _
    (BorelPVM.unitaryGroup_generator _)⟩

assert_pure_kernel measurable_total
assert_pure_kernel ambient_expOp
assert_pure_kernel marginal_preserves_realizedSector
assert_pure_kernel ambient_preserves_realization
assert_pure_kernel sectorPVM_eq_zero
assert_pure_kernel sector_expOp
assert_pure_kernel pvm
assert_pure_kernel pvm_eq_zero
assert_pure_kernel expOp_eq_secondQuantization
assert_pure_kernel translationGroup_apply
assert_pure_kernel momentum_selfAdjoint
assert_pure_kernel energySpectralMeasure
assert_pure_kernel jointSpectralMeasure

end PhysProof.FockJointSpectralMeasure
