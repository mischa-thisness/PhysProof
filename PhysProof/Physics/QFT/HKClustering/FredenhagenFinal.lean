import PhysProof.Physics.QFT.HKClustering.FredenhagenCore
import PhysProof.Physics.QFT.HKClustering.Fredenhagen
import PhysProof.Physics.QFT.HKClustering.FredenhagenOperator
import PhysProof.Physics.QFT.HKClustering.FredenhagenBounded
import PhysProof.Physics.QFT.HKClustering.FredenhagenControls
import PhysProof.Physics.QFT.HKClustering.FredenhagenFreeNet
import PhysProof.Physics.QFT.HKClustering.FredenhagenSharp
import PhysProof.Physics.QFT.HKClustering.FredenhagenNet

/-! Summary file: the free Hamiltonian in Fredenhagen's own wording, the comparison with the older repo — Formalizes `freeHamiltonian`, `freeHamiltonian_isSelfAdjoint`. -/

noncomputable section
open Set

namespace PhysProof.FredenhagenFinal
open BoseFockSpace Fredenhagen FredenhagenFreeNet FredenhagenOperator
open FreeScalarVacuumAlgebraNet FreeScalarLocalityBoundaryMatching
open FreeScalarAnalyticGluing

set_option allowUnsafeReducibility true in
attribute [local reducible] BoseFockSpace ScalarFockSpace

variable (m : ℝ) (hm : 0 < m)

abbrev freeHamiltonian : UnboundedOperator (BoseFockSpace (OneParticleSpace m hm)) :=
  BorelPVM.unbOperatorB (energyPVM m hm) idℂ idℂ_measurable

theorem freeHamiltonian_isSelfAdjoint : (freeHamiltonian m hm).IsSelfAdjoint :=
  BorelPVM.unbOperatorB_isSelfAdjoint _ _ _ BorelPVM.idℂ_real

def freeSpectralMeasure : SpectralMeasureB (freeHamiltonian m hm)
    (freeHamiltonian_isSelfAdjoint m hm) :=
  ⟨energyPVM m hm, BorelPVM.representsBW_unbOperatorB _⟩

theorem freeHamiltonian_premises :
    (∀ r : ℝ, (r : ℂ) ∈ (freeHamiltonian m hm).spectrum → r = 0 ∨ 2 * Real.pi * m ≤ r) ∧
      ‖(vacuum (OneParticleSpace m hm) : BoseFockSpace (OneParticleSpace m hm))‖ = 1 ∧
      (∃ h : vacuum (OneParticleSpace m hm) ∈ (freeHamiltonian m hm).domain,
        (freeHamiltonian m hm).toFun ⟨_, h⟩ = 0) ∧
      ∀ v : (freeHamiltonian m hm).domain, (freeHamiltonian m hm).toFun v = 0 →
        ∃ c : ℂ, (v : BoseFockSpace (OneParticleSpace m hm)) =
          c • vacuum (OneParticleSpace m hm) := by
  obtain ⟨_, h2, h3, h4, h5⟩ :=
    (gappedVacuum_iff (freeSpectralMeasure m hm).represents).mp (free_gappedVacuum m hm)
  exact ⟨h2, h3, h4, h5⟩

theorem fredenhagen_1985_nonvacuous (τ : ℝ) (hτ : 0 < τ) :
    ∃ A B : BoseFockSpace (OneParticleSpace m hm) →L[ℂ] BoseFockSpace (OneParticleSpace m hm),
      (∀ t : ℝ, |t| ≤ τ →
        ((energyPVM m hm).expOp t).comp (A.comp ((energyPVM m hm).expOp (-t))) * B =
          B * ((energyPVM m hm).expOp t).comp (A.comp ((energyPVM m hm).expOp (-t)))) ∧
      inner ℂ (vacuum (OneParticleSpace m hm)) (A (B (vacuum (OneParticleSpace m hm)))) -
        inner ℂ (vacuum (OneParticleSpace m hm)) (A (vacuum (OneParticleSpace m hm))) *
          inner ℂ (vacuum (OneParticleSpace m hm)) (B (vacuum (OneParticleSpace m hm))) ≠ 0 := by
  obtain ⟨A, B, _, hc, hne, _⟩ := free_net_nonvacuous m hm (τ + 1) (by linarith)
  exact ⟨A, B, fun t ht => (hc t (by linarith)).eq, hne⟩

theorem free_net_sharpens_legs (O V : Set MinkowskiSpace) {r : ℝ} (hr : 0 < r)
    (hcollar : ∀ t : ℝ, |t| < r →
      poincareActOnRegion (timeElement t) V ⊆ causalComplement O)
    (A : regionAlgebra m hm O) (B : regionAlgebra m hm V) :
    ‖vacuumState m hm (embed m hm O A * embed m hm V B) -
        vacuumState m hm (embed m hm O A) * vacuumState m hm (embed m hm V B)‖ ≤
      Real.exp (-(2 * Real.pi * m) * r) *
        Real.sqrt (legBound m hm (embed m hm O A) (embed m hm V B) *
          legBound m hm (embed m hm V B) (embed m hm O A)) ∧
    Real.sqrt (legBound m hm (embed m hm O A) (embed m hm V B) *
        legBound m hm (embed m hm V B) (embed m hm O A)) ≤
      max (legBound m hm (embed m hm O A) (embed m hm V B))
        (legBound m hm (embed m hm V B) (embed m hm O A)) :=
  ⟨fredenhagen_centered (free_gappedVacuum m hm) hr (commutesOnCollar m hm O V r hcollar A B),
    sqrt_mul_le_max (legBound_nonneg m hm _ _) (legBound_nonneg m hm _ _)⟩

theorem collar_decay_recovered {F : ℂ → ℂ} {r μ C : ℝ}
    (hr : 0 < r) (hμ : 0 ≤ μ) (hC : 0 ≤ C)
    (hF : AnalyticOnNhd ℂ F (RealAxisGluing.collarDomain r))
    (hbound : ∀ z ∈ RealAxisGluing.collarDomain r, ‖F z‖ ≤ C * Real.exp (-μ * |z.im|)) :
    ‖F 0‖ ≤ C * Real.exp (-μ * r) := by
  have h := FredenhagenCore.collar_decay_geom (Cp := C) (Cm := C) hr hμ hC hC hF
    (fun z hz h0 => by simpa [abs_of_nonneg h0] using hbound z hz)
    (fun z hz h0 => by
      have := hbound z hz
      rwa [abs_of_neg h0, show -μ * -z.im = μ * z.im by ring] at this)
  rw [Real.sqrt_mul_self hC] at h
  linarith

assert_pure_kernel fredenhagen_1985_nonvacuous

end PhysProof.FredenhagenFinal
