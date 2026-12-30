import PhysProof.Physics.Gravity.CoherentEntropyAreaEinsteinEquiv
import PhysProof.Physics.Gravity.LinearizedEinsteinExistence
import PhysProof.Physics.Gravity.LinearizedAreaIdentity
import PhysProof.Physics.Gravity.PlanesToLinearizedEinstein
import PhysProof.Physics.QFT.FreeField.CutWedgeRelativeEntropy
import PhysProof.Physics.QFT.FreeField.ClassicalWaveModularEnergy
import PhysProof.Physics.QFT.FreeField.WedgeRelativeEntropy
import PhysProof.Foundations.Metatheory.StatementCoupling
import PhysProof.Util.AssertPureKernel

/-! Two-Coherent-Wave Relative Entropy — Cut-wedge Araki entropy for coherent pairs and area-balance obstruction; assumes 1/(4G), flat 4D background, admissible linearized h, free massive scalar coherent states. -/

namespace PhysProof.Physics.QFT.FreeField.TwoCoherentWaveRelativeEntropy

open Filter MeasureTheory Matrix Set Topology
open PhysProof.BoseFockSpace PhysProof.FockAntiunitary PhysProof.FreeScalarLocalAlgebras
open PhysProof.FreeScalarVacuumAlgebraNet
open PhysProof.ModularTheory.BoundedRecovery
open PhysProof.Analysis.ModularTheory.ArakiRelativeEntropy
open PhysProof.Physics.QFT.FreeField.BisognanoWichmannFreeScalar
open PhysProof.Physics.QFT.FreeField.WedgeRelativeEntropy
open PhysProof.Physics.QFT.FreeField.CutWedgeRelativeEntropy
open PhysProof.Physics.QFT.Axioms.ModularRelativeEntropy
open PhysProof.CoordinateCurvature
open PhysProof.CurvedNullToTensor
open PhysProof.EinsteinFromClausius
open PhysProof.LinearizedGravitationalWaves
open PhysProof.LinearizedAreaIdentity
open PhysProof.PlanesToLinearizedEinstein
open PhysProof.LinearizedEinsteinExistence
open PhysProof.CoherentEntropyAreaEinsteinEquiv
open scoped BigOperators ContDiff

noncomputable section

universe u

open PauliJordan (Position Momentum)

section GeneralUnitaryCovariance

theorem arakiRelativeEntropy_commutant_unitary_invariant
    {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (S₁ S₂ : RelativeCyclicSeparatingData H)
    (uC vC : H →L[ℂ] H)
    (huC : uC ∈ S₁.M.commutant) (huCL : star uC * uC = 1) (huCR : uC * star uC = 1)
    (hvC : vC ∈ S₁.M.commutant) (hvCL : star vC * vC = 1) (hvCR : vC * star vC = 1)
    (hM : S₂.M = S₁.M) (hphi : S₂.phi = vC S₁.phi) (hpsi : S₂.psi = uC S₁.psi) :
    (∀ F : BoundedContinuousFunction ℝ ℂ, S₂.D.calculus F = uC * S₁.D.calculus F * star uC) ∧
    arakiRelativeEntropy S₂ = arakiRelativeEntropy S₁ := by
  sorry

theorem arakiRelativeEntropy_unitaryNormalizer
    {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (S₁ S₂ : RelativeCyclicSeparatingData H)
    (V : H ≃ₗᵢ[ℂ] H)
    (hV : conjVonNeumannAlgebra V S₁.M = S₁.M)
    (hM : S₂.M = S₁.M) (hphi : S₂.phi = V S₁.phi) (hpsi : S₂.psi = V S₁.psi) :
    arakiRelativeEntropy S₂ = arakiRelativeEntropy S₁ := by
  sorry

theorem arakiRelativeEntropy_unitaryNormalizer_invariant
    {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (S₁ S₂ : RelativeCyclicSeparatingData H)
    (u : H →L[ℂ] H)
    (huL : star u * u = 1) (huR : u * star u = 1)
    (hnorm_fwd : ∀ a : H →L[ℂ] H, a ∈ S₁.M → u * a * star u ∈ S₁.M)
    (hnorm_bwd : ∀ a : H →L[ℂ] H, a ∈ S₁.M → star u * a * u ∈ S₁.M)
    (c₁ c₂ : ℂ) (hc₁ : ‖c₁‖ = 1) (hc₂ : ‖c₂‖ = 1)
    (hM : S₂.M = S₁.M) (hphi : S₂.phi = c₁ • u S₁.phi) (hpsi : S₂.psi = c₂ • u S₁.psi) :
    arakiRelativeEntropy S₂ = arakiRelativeEntropy S₁ := by
  sorry

end GeneralUnitaryCovariance

section TwoCoherentWedgeData

def twoCoherentWedgeData (m : ℝ) (hm : 0 < m)
    (v : MinkowskiSpace) (f₁ f₂ : SchwartzSpace4) :
    RelativeCyclicSeparatingData (ScalarFockSpace m hm) where
  M := shiftedWedgeVN m hm v
  phi := wedgeWeylState m hm f₁
  psi := wedgeWeylState m hm f₂
  norm_phi := wedgeWeylState_norm m hm f₁
  norm_psi := wedgeWeylState_norm m hm f₂
  cyclic_phi :=
    regionBicommutant_wedgeWeylState_cyclic m hm (shiftedRindlerWedge v) f₁
      (shiftedWedgeVN_vacuum_cyclic m hm v)
  separating_phi :=
    regionBicommutant_wedgeWeylState_separating m hm (shiftedRindlerWedge v) f₁
      (shiftedWedgeVN_vacuum_separating m hm v)
  cyclic_psi :=
    regionBicommutant_wedgeWeylState_cyclic m hm (shiftedRindlerWedge v) f₂
      (shiftedWedgeVN_vacuum_cyclic m hm v)
  separating_psi :=
    regionBicommutant_wedgeWeylState_separating m hm (shiftedRindlerWedge v) f₂
      (shiftedWedgeVN_vacuum_separating m hm v)

def twoCoherentLeftWedgeData (m : ℝ) (hm : 0 < m)
    (v : MinkowskiSpace) (f₁ f₂ : SchwartzSpace4) :
    RelativeCyclicSeparatingData (ScalarFockSpace m hm) where
  M := shiftedLeftWedgeVN m hm v
  phi := wedgeWeylState m hm f₁
  psi := wedgeWeylState m hm f₂
  norm_phi := wedgeWeylState_norm m hm f₁
  norm_psi := wedgeWeylState_norm m hm f₂
  cyclic_phi :=
    regionBicommutant_wedgeWeylState_cyclic m hm (shiftedLeftRindlerWedge v) f₁
      (shiftedLeftWedgeVN_vacuum_cyclic m hm v)
  separating_phi :=
    regionBicommutant_wedgeWeylState_separating m hm (shiftedLeftRindlerWedge v) f₁
      (shiftedLeftWedgeVN_vacuum_separating m hm v)
  cyclic_psi :=
    regionBicommutant_wedgeWeylState_cyclic m hm (shiftedLeftRindlerWedge v) f₂
      (shiftedLeftWedgeVN_vacuum_cyclic m hm v)
  separating_psi :=
    regionBicommutant_wedgeWeylState_separating m hm (shiftedLeftRindlerWedge v) f₂
      (shiftedLeftWedgeVN_vacuum_separating m hm v)

def twoCoherentPoincareWedgeData (m : ℝ) (hm : 0 < m)
    (g : PoincareCover) (f₁ f₂ : SchwartzSpace4) :
    RelativeCyclicSeparatingData (ScalarFockSpace m hm) where
  M := poincareWedgeVN m hm g
  phi := wedgeWeylState m hm f₁
  psi := wedgeWeylState m hm f₂
  norm_phi := wedgeWeylState_norm m hm f₁
  norm_psi := wedgeWeylState_norm m hm f₂
  cyclic_phi :=
    regionBicommutant_wedgeWeylState_cyclic m hm (poincareActOnRegion g rightRindlerWedge) f₁
      (poincareWedgeVN_vacuum_cyclic m hm g)
  separating_phi :=
    regionBicommutant_wedgeWeylState_separating m hm (poincareActOnRegion g rightRindlerWedge) f₁
      (poincareWedgeVN_vacuum_separating m hm g)
  cyclic_psi :=
    regionBicommutant_wedgeWeylState_cyclic m hm (poincareActOnRegion g rightRindlerWedge) f₂
      (poincareWedgeVN_vacuum_cyclic m hm g)
  separating_psi :=
    regionBicommutant_wedgeWeylState_separating m hm (poincareActOnRegion g rightRindlerWedge) f₂
      (poincareWedgeVN_vacuum_separating m hm g)

def twoCoherentWedgeArakiEntropy (m : ℝ) (hm : 0 < m) (f₁ f₂ : SchwartzSpace4)
    (g : PoincareCover) (s : ℝ) : ℝ :=
  let ts : PoincareCover := (![s, s, 0, 0], 1)
  (arakiRelativeEntropy
    (twoCoherentPoincareWedgeData m hm (g * ts) f₁ f₂)).toReal

end TwoCoherentWedgeData

section TwoCoherentWedgeEntropy

theorem two_coherent_wedge_arakiRelativeEntropy (m : ℝ) (hm : 0 < m)
    (v : MinkowskiSpace) (f₁ f₂ : SchwartzSpace4) :
    0 ≤ cutWedgeModularEnergy m hm v (f₂ - f₁) ∧
    arakiRelativeEntropy (twoCoherentWedgeData m hm v f₁ f₂) =
      arakiRelativeEntropy (shiftedWedgeCutRelativeData m hm v (f₂ - f₁)) ∧
    arakiRelativeEntropy (twoCoherentWedgeData m hm v f₁ f₂) =
      ENNReal.ofReal (cutWedgeModularEnergy m hm v (f₂ - f₁)) ∧
    arakiRelativeEntropy (twoCoherentWedgeData m hm v f₁ f₂) < ⊤ := by
  sorry

theorem two_coherent_left_wedge_arakiRelativeEntropy (m : ℝ) (hm : 0 < m)
    (v : MinkowskiSpace) (f₁ f₂ : SchwartzSpace4) :
    0 ≤ cutLeftWedgeModularEnergy m hm v (f₂ - f₁) ∧
    arakiRelativeEntropy (twoCoherentLeftWedgeData m hm v f₁ f₂) =
      arakiRelativeEntropy (shiftedLeftWedgeCutRelativeData m hm v (f₂ - f₁)) ∧
    arakiRelativeEntropy (twoCoherentLeftWedgeData m hm v f₁ f₂) =
      ENNReal.ofReal (cutLeftWedgeModularEnergy m hm v (f₂ - f₁)) ∧
    arakiRelativeEntropy (twoCoherentLeftWedgeData m hm v f₁ f₂) < ⊤ := by
  sorry

theorem two_coherent_poincare_wedge_arakiRelativeEntropy (m : ℝ) (hm : 0 < m)
    (g : PoincareCover) (f₁ f₂ : SchwartzSpace4) :
    0 ≤ cutWedgeModularEnergy m hm 0 (poincareActTestFn g⁻¹ (f₂ - f₁)) ∧
    arakiRelativeEntropy (twoCoherentPoincareWedgeData m hm g f₁ f₂) =
      arakiRelativeEntropy (poincareWedgeCutRelativeData m hm g (f₂ - f₁)) ∧
    arakiRelativeEntropy (twoCoherentPoincareWedgeData m hm g f₁ f₂) =
      ENNReal.ofReal (cutWedgeModularEnergy m hm 0 (poincareActTestFn g⁻¹ (f₂ - f₁))) ∧
    arakiRelativeEntropy (twoCoherentPoincareWedgeData m hm g f₁ f₂) < ⊤ := by
  sorry

theorem two_coherent_poincare_null_shifted_wedge_arakiRelativeEntropy (m : ℝ) (hm : 0 < m)
    (g : PoincareCover) (s : ℝ) (f₁ f₂ : SchwartzSpace4) :
    let ts : PoincareCover := (![s, s, 0, 0], 1)
    let gs : PoincareCover := g * ts
    0 ≤ cutWedgeModularEnergy m hm ![s, s, 0, 0] (poincareActTestFn g⁻¹ (f₂ - f₁)) ∧
    arakiRelativeEntropy (twoCoherentPoincareWedgeData m hm gs f₁ f₂) =
      ENNReal.ofReal
        (cutWedgeModularEnergy m hm ![s, s, 0, 0] (poincareActTestFn g⁻¹ (f₂ - f₁))) ∧
    arakiRelativeEntropy (twoCoherentPoincareWedgeData m hm gs f₁ f₂) < ⊤ ∧
    twoCoherentWedgeArakiEntropy m hm f₁ f₂ g s =
      CoherentEntropyAreaEinsteinEquiv.wedgeArakiEntropy m hm (f₂ - f₁) g s := by
  sorry

theorem two_coherent_wedge_arakiRelativeEntropy_symm (m : ℝ) (hm : 0 < m)
    (v : MinkowskiSpace) (g : PoincareCover) (s : ℝ) (f₁ f₂ : SchwartzSpace4) :
    arakiRelativeEntropy (twoCoherentWedgeData m hm v f₁ f₂) =
      arakiRelativeEntropy (twoCoherentWedgeData m hm v f₂ f₁) ∧
    arakiRelativeEntropy (twoCoherentPoincareWedgeData m hm g f₁ f₂) =
      arakiRelativeEntropy (twoCoherentPoincareWedgeData m hm g f₂ f₁) ∧
    twoCoherentWedgeArakiEntropy m hm f₁ f₂ g s =
      twoCoherentWedgeArakiEntropy m hm f₂ f₁ g s := by
  sorry

theorem two_coherent_wedge_arakiRelativeEntropy_self_and_vacuum_controls (m : ℝ) (hm : 0 < m)
    (v : MinkowskiSpace) (g : PoincareCover) (s : ℝ) (f : SchwartzSpace4) :
    arakiRelativeEntropy (twoCoherentWedgeData m hm v f f) = 0 ∧
    arakiRelativeEntropy (twoCoherentPoincareWedgeData m hm g f f) = 0 ∧
    twoCoherentWedgeArakiEntropy m hm f f g s = 0 ∧
    arakiRelativeEntropy (twoCoherentWedgeData m hm v 0 f) =
      arakiRelativeEntropy (shiftedWedgeCutRelativeData m hm v f) ∧
    arakiRelativeEntropy (twoCoherentWedgeData m hm v f 0) =
      arakiRelativeEntropy (shiftedWedgeCutRelativeData m hm v f) ∧
    arakiRelativeEntropy (twoCoherentPoincareWedgeData m hm g 0 f) =
      arakiRelativeEntropy (poincareWedgeCutRelativeData m hm g f) ∧
    twoCoherentWedgeArakiEntropy m hm 0 f g s =
      CoherentEntropyAreaEinsteinEquiv.wedgeArakiEntropy m hm f g s ∧
    twoCoherentWedgeArakiEntropy m hm f 0 g s =
      CoherentEntropyAreaEinsteinEquiv.wedgeArakiEntropy m hm f g s := by
  sorry

theorem two_coherent_wedge_diff_supp_left_eq_zero (m : ℝ) (hm : 0 < m)
    (v : MinkowskiSpace) (f₁ f₂ : SchwartzSpace4)
    (hdiffL : Function.support ((f₂ - f₁ : SchwartzSpace4) : Position → ℝ) ⊆
      WithLp.ofLp ⁻¹' shiftedLeftRindlerWedge v) :
    arakiRelativeEntropy (twoCoherentWedgeData m hm v f₁ f₂) = 0 ∧
    cutWedgeModularEnergy m hm v (f₂ - f₁) = 0 := by
  sorry

theorem two_coherent_wedge_supp_right_recovers_pair (m : ℝ) (hm : 0 < m)
    (f₁ f₂ : SchwartzSpace4)
    (hf₁ : Function.support (f₁ : Position → ℝ) ⊆ WithLp.ofLp ⁻¹' rightRindlerWedge)
    (hf₂ : Function.support (f₂ : Position → ℝ) ⊆ WithLp.ofLp ⁻¹' rightRindlerWedge) :
    arakiRelativeEntropy (twoCoherentWedgeData m hm 0 f₁ f₂) =
      arakiRelativeEntropy (wedgeWeylPairRelativeData m hm f₂ f₁ hf₂ hf₁) ∧
    cutWedgeModularEnergy m hm 0 (f₂ - f₁) =
      wedgeCoherentModularEnergy m hm (f₂ - f₁) := by
  sorry

theorem two_coherent_wedgeArakiEntropy_hasDerivAt_second
    {m : ℝ} (hm : 0 < m) (f₁ f₂ : SchwartzSpace4) (g : PoincareCover) (s : ℝ) :
    Antitone (twoCoherentWedgeArakiEntropy m hm f₁ f₂ g) ∧
    DifferentiableAt ℝ (twoCoherentWedgeArakiEntropy m hm f₁ f₂ g) s ∧
    deriv (twoCoherentWedgeArakiEntropy m hm f₁ f₂ g) s ≤ 0 ∧
    HasDerivAt (deriv (twoCoherentWedgeArakiEntropy m hm f₁ f₂ g))
      (2 * Real.pi * ∫ y : Fin 2 → ℝ,
        quad (ClassicalWaveModularEnergy.classicalWaveStressEnergy m hm (f₂ - f₁)
            (LinearizedAreaIdentity.poincareEdgeParam g s y))
          (LinearizedAreaIdentity.poincareNullDir g)
          (LinearizedAreaIdentity.poincareNullDir g)) s ∧
    deriv (deriv (twoCoherentWedgeArakiEntropy m hm f₁ f₂ g)) s =
      2 * Real.pi * ∫ y : Fin 2 → ℝ,
        quad (ClassicalWaveModularEnergy.classicalWaveStressEnergy m hm (f₂ - f₁)
            (LinearizedAreaIdentity.poincareEdgeParam g s y))
          (LinearizedAreaIdentity.poincareNullDir g)
          (LinearizedAreaIdentity.poincareNullDir g) ∧
    0 ≤ deriv (deriv (twoCoherentWedgeArakiEntropy m hm f₁ f₂ g)) s := by
  sorry

end TwoCoherentWedgeEntropy

section AreaBalanceAndVacuumAnchoringObstruction

theorem two_coherent_entropy_areaAccel_iff_linearized_einstein_diff
    {m G : ℝ} (hm : 0 < m) (hG : 0 < G)
    {h : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ}
    (hh : LinearizedAreaIdentity.AdmissiblePerturbation h)
    (f₁ f₂ : SchwartzSpace4) :
    (∀ (g : PoincareCover) (s : ℝ),
      deriv (deriv (twoCoherentWedgeArakiEntropy m hm f₁ f₂ g)) s +
        LinearizedAreaIdentity.areaAccel h g s / (4 * G) = 0) ↔
    (∀ (x : MinkowskiSpace) (a b : Fin 4),
      linEinstein h a b x =
        8 * Real.pi * G *
          ClassicalWaveModularEnergy.classicalWaveStressEnergy m hm (f₂ - f₁) x a b) := by
  sorry

theorem two_coherent_entropy_convergent_area_iff_linearized_einstein_diff
    {m G : ℝ} (hm : 0 < m) (hG : 0 < G)
    {h : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ}
    (hh : CoherentEntropyAreaEinsteinEquiv.ConvergentAreaPerturbation h)
    (f₁ f₂ : SchwartzSpace4) :
    (∀ (g : PoincareCover) (s : ℝ),
      let ts : PoincareCover := (![s, s, 0, 0], 1)
      arakiRelativeEntropy
          (twoCoherentPoincareWedgeData m hm (g * ts) f₁ f₂) < ⊤ ∧
      HasDerivAt (deriv (twoCoherentWedgeArakiEntropy m hm f₁ f₂ g))
        (-(deriv (deriv (CoherentEntropyAreaEinsteinEquiv.poincareFirstOrderArea h g)) s /
          (4 * G))) s ∧
      HasDerivAt (deriv (CoherentEntropyAreaEinsteinEquiv.poincareFirstOrderArea h g))
        (LinearizedAreaIdentity.areaAccel h g s) s ∧
      deriv (deriv (twoCoherentWedgeArakiEntropy m hm f₁ f₂ g)) s +
        deriv (deriv (CoherentEntropyAreaEinsteinEquiv.poincareFirstOrderArea h g)) s /
          (4 * G) = 0) ↔
    (∀ (x : MinkowskiSpace) (a b : Fin 4),
      linEinstein h a b x =
        8 * Real.pi * G *
          ClassicalWaveModularEnergy.classicalWaveStressEnergy m hm (f₂ - f₁) x a b) := by
  sorry

theorem vacuum_anchored_entropy_diff_areaAccel_iff_linearized_einstein_diff
    {m G : ℝ} (hm : 0 < m) (hG : 0 < G)
    {h : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ}
    (hh : LinearizedAreaIdentity.AdmissiblePerturbation h)
    (f₁ f₂ : SchwartzSpace4) :
    (∀ (g : PoincareCover) (s : ℝ),
      (deriv (deriv (CoherentEntropyAreaEinsteinEquiv.wedgeArakiEntropy m hm f₂ g)) s -
        deriv (deriv (CoherentEntropyAreaEinsteinEquiv.wedgeArakiEntropy m hm f₁ g)) s) +
        LinearizedAreaIdentity.areaAccel h g s / (4 * G) = 0) ↔
    (∀ (x : MinkowskiSpace) (a b : Fin 4),
      linEinstein h a b x =
        8 * Real.pi * G *
          (ClassicalWaveModularEnergy.classicalWaveStressEnergy m hm f₂ x a b -
            ClassicalWaveModularEnergy.classicalWaveStressEnergy m hm f₁ x a b)) := by
  sorry

theorem metric_diff_balanced_by_vacuum_anchored_entropy_diff
    {m G : ℝ} (hm : 0 < m) (hG : 0 < G)
    {h₁ h₂ : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ}
    (hh₁ : LinearizedAreaIdentity.AdmissiblePerturbation h₁)
    (hh₂ : LinearizedAreaIdentity.AdmissiblePerturbation h₂)
    (f₁ f₂ : SchwartzSpace4)
    (hEin₁ : ∀ (x : MinkowskiSpace) (a b : Fin 4),
      linEinstein h₁ a b x =
        8 * Real.pi * G *
          ClassicalWaveModularEnergy.classicalWaveStressEnergy m hm f₁ x a b)
    (hEin₂ : ∀ (x : MinkowskiSpace) (a b : Fin 4),
      linEinstein h₂ a b x =
        8 * Real.pi * G *
          ClassicalWaveModularEnergy.classicalWaveStressEnergy m hm f₂ x a b) :
    LinearizedAreaIdentity.AdmissiblePerturbation (fun x => h₂ x - h₁ x) ∧
    (∀ (g : PoincareCover) (s : ℝ),
      (deriv (deriv (CoherentEntropyAreaEinsteinEquiv.wedgeArakiEntropy m hm f₂ g)) s -
        deriv (deriv (CoherentEntropyAreaEinsteinEquiv.wedgeArakiEntropy m hm f₁ g)) s) +
        LinearizedAreaIdentity.areaAccel (fun x => h₂ x - h₁ x) g s / (4 * G) = 0) ∧
    (∀ (g : PoincareCover) (s : ℝ),
      deriv (deriv (twoCoherentWedgeArakiEntropy m hm f₁ f₂ g)) s +
        LinearizedAreaIdentity.areaAccel (fun x => h₂ x - h₁ x) g s / (4 * G) =
        deriv (deriv (CoherentEntropyAreaEinsteinEquiv.wedgeArakiEntropy m hm (f₂ - f₁) g)) s +
          deriv (deriv (CoherentEntropyAreaEinsteinEquiv.wedgeArakiEntropy m hm f₁ g)) s -
          deriv (deriv (CoherentEntropyAreaEinsteinEquiv.wedgeArakiEntropy m hm f₂ g)) s) := by
  sorry

theorem naive_metric_diff_balance_discrepancy_scaled
    {m G : ℝ} (hm : 0 < m) (hG : 0 < G) (c : ℝ)
    {h₁ h₂ : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ}
    (hh₁ : LinearizedAreaIdentity.AdmissiblePerturbation h₁)
    (hh₂ : LinearizedAreaIdentity.AdmissiblePerturbation h₂)
    (f₁ : SchwartzSpace4)
    (hEin₁ : ∀ (x : MinkowskiSpace) (a b : Fin 4),
      linEinstein h₁ a b x =
        8 * Real.pi * G *
          ClassicalWaveModularEnergy.classicalWaveStressEnergy m hm f₁ x a b)
    (hEin₂ : ∀ (x : MinkowskiSpace) (a b : Fin 4),
      linEinstein h₂ a b x =
        8 * Real.pi * G *
          ClassicalWaveModularEnergy.classicalWaveStressEnergy m hm (c • f₁) x a b) :
    (∀ (g : PoincareCover) (s : ℝ),
      deriv (deriv (twoCoherentWedgeArakiEntropy m hm f₁ (c • f₁) g)) s +
        LinearizedAreaIdentity.areaAccel (fun x => h₂ x - h₁ x) g s / (4 * G) =
        2 * (1 - c) *
          deriv (deriv (CoherentEntropyAreaEinsteinEquiv.wedgeArakiEntropy m hm f₁ g)) s) ∧
    (c ≠ 1 →
      (∃ x₀ : MinkowskiSpace,
        ClassicalWaveModularEnergy.classicalWaveStressEnergy m hm f₁ x₀ ≠ 0) →
      ∃ (g : PoincareCover) (s : ℝ),
        0 < deriv (deriv (CoherentEntropyAreaEinsteinEquiv.wedgeArakiEntropy m hm f₁ g)) s ∧
        deriv (deriv (twoCoherentWedgeArakiEntropy m hm f₁ (c • f₁) g)) s +
          LinearizedAreaIdentity.areaAccel (fun x => h₂ x - h₁ x) g s / (4 * G) =
          2 * (1 - c) *
            deriv (deriv (CoherentEntropyAreaEinsteinEquiv.wedgeArakiEntropy m hm f₁ g)) s ∧
        deriv (deriv (twoCoherentWedgeArakiEntropy m hm f₁ (c • f₁) g)) s +
          LinearizedAreaIdentity.areaAccel (fun x => h₂ x - h₁ x) g s / (4 * G) ≠ 0) := by
  sorry

theorem naive_metric_diff_balance_fails_vacuum_second_unconditional
    {m G : ℝ} (hm : 0 < m) (hG : 0 < G) :
    ∃ (f₁ : SchwartzSpace4)
      (h₁ : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ),
      f₁ ≠ 0 ∧
      (∃ x, ClassicalWaveModularEnergy.classicalWave m hm f₁ x ≠ 0) ∧
      (∃ x, 0 < ClassicalWaveModularEnergy.classicalWaveStressEnergy m hm f₁ x 0 0) ∧
      LinearizedAreaIdentity.AdmissiblePerturbation h₁ ∧
      (∀ (x : MinkowskiSpace) (a b : Fin 4),
        linEinstein h₁ a b x =
          8 * Real.pi * G *
            ClassicalWaveModularEnergy.classicalWaveStressEnergy m hm f₁ x a b) ∧
      (∀ (g : PoincareCover) (s : ℝ),
        (deriv (deriv (CoherentEntropyAreaEinsteinEquiv.wedgeArakiEntropy m hm 0 g)) s -
          deriv (deriv (CoherentEntropyAreaEinsteinEquiv.wedgeArakiEntropy m hm f₁ g)) s) +
          LinearizedAreaIdentity.areaAccel (fun x => -h₁ x) g s / (4 * G) = 0) ∧
      (∃ (g : PoincareCover) (s : ℝ),
        0 < deriv (deriv (CoherentEntropyAreaEinsteinEquiv.wedgeArakiEntropy m hm f₁ g)) s ∧
        0 < LinearizedAreaIdentity.areaAccel (fun x => -h₁ x) g s / (4 * G) ∧
        deriv (deriv (twoCoherentWedgeArakiEntropy m hm f₁ 0 g)) s +
          LinearizedAreaIdentity.areaAccel (fun x => -h₁ x) g s / (4 * G) =
          2 * deriv (deriv (CoherentEntropyAreaEinsteinEquiv.wedgeArakiEntropy m hm f₁ g)) s ∧
        0 < deriv (deriv (twoCoherentWedgeArakiEntropy m hm f₁ 0 g)) s +
          LinearizedAreaIdentity.areaAccel (fun x => -h₁ x) g s / (4 * G)) := by
  sorry

end AreaBalanceAndVacuumAnchoringObstruction

section WitnessesAndControls

theorem two_nonzero_cut_waves_balance_and_obstruction_witness
    {m G : ℝ} (hm : 0 < m) (hG : 0 < G) :
    ∃ (f₁ f₂ : SchwartzSpace4)
      (h₁ h₂ hDiff : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ),
      f₁ ≠ 0 ∧
      f₂ ≠ 0 ∧
      f₁ ≠ f₂ ∧
      (f₂ - f₁) 0 ≠ 0 ∧
      ¬ (Function.support ((f₂ - f₁ : SchwartzSpace4) : Position → ℝ) ⊆
          WithLp.ofLp ⁻¹' rightRindlerWedge) ∧
      ¬ (Function.support ((f₂ - f₁ : SchwartzSpace4) : Position → ℝ) ⊆
          WithLp.ofLp ⁻¹' leftRindlerWedge) ∧
      0 < arakiRelativeEntropy (twoCoherentWedgeData m hm 0 f₁ f₂) ∧
      arakiRelativeEntropy (twoCoherentWedgeData m hm 0 f₁ f₂) < ⊤ ∧
      0 < arakiRelativeEntropy (twoCoherentLeftWedgeData m hm 0 f₁ f₂) ∧
      arakiRelativeEntropy (twoCoherentLeftWedgeData m hm 0 f₁ f₂) < ⊤ ∧
      LinearizedAreaIdentity.AdmissiblePerturbation h₁ ∧
      LinearizedAreaIdentity.AdmissiblePerturbation h₂ ∧
      LinearizedAreaIdentity.AdmissiblePerturbation hDiff ∧
      (∃ x, h₁ x ≠ 0) ∧
      (∃ x, h₂ x ≠ 0) ∧
      (∃ x, hDiff x ≠ 0) ∧
      (∀ (x : MinkowskiSpace) (a b : Fin 4),
        linEinstein h₁ a b x =
          8 * Real.pi * G *
            ClassicalWaveModularEnergy.classicalWaveStressEnergy m hm f₁ x a b) ∧
      (∀ (x : MinkowskiSpace) (a b : Fin 4),
        linEinstein h₂ a b x =
          8 * Real.pi * G *
            ClassicalWaveModularEnergy.classicalWaveStressEnergy m hm f₂ x a b) ∧
      (∀ (x : MinkowskiSpace) (a b : Fin 4),
        linEinstein hDiff a b x =
          8 * Real.pi * G *
            ClassicalWaveModularEnergy.classicalWaveStressEnergy m hm (f₂ - f₁) x a b) ∧
      (∀ (g : PoincareCover) (s : ℝ),
        deriv (deriv (twoCoherentWedgeArakiEntropy m hm f₁ f₂ g)) s +
          LinearizedAreaIdentity.areaAccel hDiff g s / (4 * G) = 0) ∧
      (∀ (g : PoincareCover) (s : ℝ),
        (deriv (deriv (CoherentEntropyAreaEinsteinEquiv.wedgeArakiEntropy m hm f₂ g)) s -
          deriv (deriv (CoherentEntropyAreaEinsteinEquiv.wedgeArakiEntropy m hm f₁ g)) s) +
          LinearizedAreaIdentity.areaAccel (fun x => h₂ x - h₁ x) g s / (4 * G) = 0) ∧
      (∃ (g : PoincareCover) (s : ℝ),
        0 < deriv (deriv (CoherentEntropyAreaEinsteinEquiv.wedgeArakiEntropy m hm f₁ g)) s ∧
        deriv (deriv (twoCoherentWedgeArakiEntropy m hm f₁ f₂ g)) s +
          LinearizedAreaIdentity.areaAccel (fun x => h₂ x - h₁ x) g s / (4 * G) =
          -(2 * deriv (deriv (CoherentEntropyAreaEinsteinEquiv.wedgeArakiEntropy m hm f₁ g)) s) ∧
        deriv (deriv (twoCoherentWedgeArakiEntropy m hm f₁ f₂ g)) s +
          LinearizedAreaIdentity.areaAccel (fun x => h₂ x - h₁ x) g s / (4 * G) < 0) := by
  sorry

theorem two_nonzero_cut_waves_opposite_wedge_diff_witness
    {m : ℝ} (hm : 0 < m) :
    ∃ (f₁ f₂ : SchwartzSpace4),
      f₁ ≠ 0 ∧
      f₂ ≠ 0 ∧
      f₁ ≠ f₂ ∧
      f₁ 0 ≠ 0 ∧
      f₂ 0 ≠ 0 ∧
      massShellRestriction m hm (f₂ - f₁) ≠ 0 ∧
      Function.support ((f₂ - f₁ : SchwartzSpace4) : Position → ℝ) ⊆
        WithLp.ofLp ⁻¹' shiftedLeftRindlerWedge 0 ∧
      arakiRelativeEntropy (twoCoherentWedgeData m hm 0 f₁ f₂) = 0 ∧
      0 < arakiRelativeEntropy (shiftedWedgeCutRelativeData m hm 0 f₁) ∧
      0 < arakiRelativeEntropy (shiftedWedgeCutRelativeData m hm 0 f₂) ∧
      0 < arakiRelativeEntropy (twoCoherentLeftWedgeData m hm 0 f₁ f₂) := by
  sorry

theorem two_coherent_convergentArea_nonzero_pureGauge_witness :
    ∃ (ξ : (Fin 4 → ℝ) → Fin 4 → ℝ) (f : SchwartzSpace4),
      (∀ a : Fin 4, ContDiff ℝ ∞ (fun x => ξ x a)) ∧
      HasCompactSupport ξ ∧
      LinearizedAreaIdentity.pureGauge ξ 0 2 2 ≠ 0 ∧
      f 0 ≠ 0 ∧
      massShellRestriction 1 one_pos f ≠ 0 ∧
      CoherentEntropyAreaEinsteinEquiv.ConvergentAreaPerturbation
        (LinearizedAreaIdentity.pureGauge ξ) ∧
      (∀ (x : MinkowskiSpace) (a b : Fin 4),
        linEinstein (LinearizedAreaIdentity.pureGauge ξ) a b x =
          8 * Real.pi * 1 *
            ClassicalWaveModularEnergy.classicalWaveStressEnergy 1 one_pos (f - f) x a b) ∧
      (∀ (g : PoincareCover) (s : ℝ),
        let ts : PoincareCover := (![s, s, 0, 0], 1)
        arakiRelativeEntropy
            (twoCoherentPoincareWedgeData 1 one_pos (g * ts) f f) < ⊤ ∧
        HasDerivAt (deriv (twoCoherentWedgeArakiEntropy 1 one_pos f f g))
          (-(deriv (deriv (CoherentEntropyAreaEinsteinEquiv.poincareFirstOrderArea
            (LinearizedAreaIdentity.pureGauge ξ) g)) s / (4 * 1))) s ∧
        HasDerivAt (deriv (CoherentEntropyAreaEinsteinEquiv.poincareFirstOrderArea
            (LinearizedAreaIdentity.pureGauge ξ) g))
          (LinearizedAreaIdentity.areaAccel (LinearizedAreaIdentity.pureGauge ξ) g s) s ∧
        deriv (deriv (twoCoherentWedgeArakiEntropy 1 one_pos f f g)) s +
          deriv (deriv (CoherentEntropyAreaEinsteinEquiv.poincareFirstOrderArea
            (LinearizedAreaIdentity.pureGauge ξ) g)) s / (4 * 1) = 0) := by
  sorry

theorem two_coherent_unitaryNormalizer_and_commutant_witness :
    ∃ (S₁ S₂ S₃ : RelativeCyclicSeparatingData (ScalarFockSpace 1 one_pos))
      (u uC vC : ScalarFockSpace 1 one_pos →L[ℂ] ScalarFockSpace 1 one_pos),
      u ≠ 1 ∧
      uC ≠ 1 ∧
      vC ≠ 1 ∧
      star u * u = 1 ∧
      u * star u = 1 ∧
      (∀ a ∈ S₁.M, u * a * star u ∈ S₁.M) ∧
      (∀ a ∈ S₁.M, star u * a * u ∈ S₁.M) ∧
      uC ∈ S₁.M.commutant ∧ star uC * uC = 1 ∧ uC * star uC = 1 ∧
      vC ∈ S₁.M.commutant ∧ star vC * vC = 1 ∧ vC * star vC = 1 ∧
      S₂.M = S₁.M ∧ S₂.phi = vC S₁.phi ∧ S₂.psi = uC S₁.psi ∧
      S₃.M = S₁.M ∧ S₃.phi = u S₁.phi ∧ S₃.psi = Complex.I • u S₁.psi ∧
      0 < arakiRelativeEntropy S₁ ∧
      arakiRelativeEntropy S₁ < ⊤ ∧
      arakiRelativeEntropy S₂ = arakiRelativeEntropy S₁ ∧
      arakiRelativeEntropy S₃ = arakiRelativeEntropy S₁ := by
  sorry

end WitnessesAndControls

assert_pure_kernel twoCoherentWedgeData
assert_pure_kernel twoCoherentLeftWedgeData
assert_pure_kernel twoCoherentPoincareWedgeData
assert_pure_kernel twoCoherentWedgeArakiEntropy

end

end PhysProof.Physics.QFT.FreeField.TwoCoherentWaveRelativeEntropy
