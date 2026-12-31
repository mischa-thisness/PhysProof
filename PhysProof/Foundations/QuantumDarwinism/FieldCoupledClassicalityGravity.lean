import PhysProof.Foundations.QuantumDarwinism.RecordCopiesDecoherence
import PhysProof.Physics.Gravity.CoherentEntropyAreaEinsteinEquiv
import PhysProof.Physics.Gravity.LinearizedEinsteinExistence
import PhysProof.Physics.Quantum.JacobsonDerivation
import PhysProof.Foundations.Metatheory.StatementCoupling
import PhysProof.Util.AssertPureKernel
import Mathlib.Util.AssertNoSorry

/-! Field-Coupled Classicality and Linearized Gravity — One massive free scalar field drives pointer decoherence and linearized Einstein gravity; flat 4D, coherent states, area balance assumed. -/

noncomputable section

open MeasureTheory Set Filter Topology Matrix
open PhysProof.BoseFockSpace
open PhysProof.Physics.QFT.FreeField
open PhysProof.Physics.QFT.FreeField.CoherentStatesWeyl
open PhysProof.Physics.QFT.FreeField.WedgeRelativeEntropy
open PhysProof.Physics.QFT.FreeField.ClassicalWaveModularEnergy
open PhysProof.LinearizedGravitationalWaves
open PhysProof.LinearizedAreaIdentity
open PhysProof.PlanesToLinearizedEinstein
open PhysProof.CoherentEntropyAreaEinsteinEquiv
open PhysProof.EinsteinFromClausius
open PhysProof.Jacobson
open PhysProof.QuantumDarwinism.RecordCopiesDecoherence
open PhysProof.QuantumDarwinism.EnvironmentRecordDecoherence
open PhysProof.QuantumDarwinism.FiniteQuantumPOVMInformation
open scoped BigOperators ContDiff

namespace PhysProof.QuantumDarwinism.FieldCoupledClassicalityGravity

section Definitions

def totalField {N : ℕ} (f : Fin N → SchwartzSpace4) : SchwartzSpace4 :=
  ∑ k : Fin N, f k

def PairwiseOrthogonalModes {N : ℕ} (m : ℝ) (hm : 0 < m)
    (f : Fin N → SchwartzSpace4) : Prop :=
  ∀ i j : Fin N, i ≠ j →
    inner ℂ (massShellRestriction m hm (f i)) (massShellRestriction m hm (f j)) = 0

def coherentOverlap (m : ℝ) (hm : 0 < m) (g : SchwartzSpace4) : ℝ :=
  Real.exp (-(‖massShellRestriction m hm g‖ ^ 2 / 2))

def modeHelstromError (m : ℝ) (hm : 0 < m) (g : SchwartzSpace4) : ℝ :=
  (1 - Real.sqrt (1 - coherentOverlap m hm g ^ 2)) / 2

def modeBroadcastAmplitude {N : ℕ} (m : ℝ) (hm : 0 < m)
    (f : Fin N → SchwartzSpace4) (s : Fin 2) (x : Fin N → Fin 2) : ℝ :=
  ∏ k : Fin N, noisyAmplitude (modeHelstromError m hm (f k)) s (x k)

private theorem coherentOverlap_pos_le_one (m : ℝ) (hm : 0 < m) (g : SchwartzSpace4) :
    0 < coherentOverlap m hm g ∧ coherentOverlap m hm g ≤ 1 := by
  unfold coherentOverlap
  refine ⟨Real.exp_pos _, Real.exp_le_one_iff.mpr ?_⟩
  have hnn : 0 ≤ ‖massShellRestriction m hm g‖ ^ 2 / 2 := by positivity
  linarith

private theorem modeHelstromError_mem_Icc (m : ℝ) (hm : 0 < m) (g : SchwartzSpace4) :
    0 ≤ modeHelstromError m hm g ∧ modeHelstromError m hm g ≤ 1 / 2 := by
  obtain ⟨hpos, hle⟩ := coherentOverlap_pos_le_one m hm g
  have hsq : coherentOverlap m hm g ^ 2 ≤ 1 := by nlinarith
  have hsqrt_le : Real.sqrt (1 - coherentOverlap m hm g ^ 2) ≤ 1 := by
    rw [Real.sqrt_le_one]
    nlinarith
  have hsqrt_nn : 0 ≤ Real.sqrt (1 - coherentOverlap m hm g ^ 2) := Real.sqrt_nonneg _
  unfold modeHelstromError
  constructor <;> linarith

private theorem sum_modeBroadcastAmplitude_sq {N : ℕ} (m : ℝ) (hm : 0 < m)
    (f : Fin N → SchwartzSpace4) (s : Fin 2) :
    ∑ x : Fin N → Fin 2, modeBroadcastAmplitude m hm f s x ^ 2 = 1 := by
  simp_rw [modeBroadcastAmplitude, ← Finset.prod_pow]
  have h := Finset.prod_univ_sum (fun _ : Fin N => (Finset.univ : Finset (Fin 2)))
    (fun k y => noisyAmplitude (modeHelstromError m hm (f k)) s y ^ 2)
  simp only [Fintype.piFinset_univ] at h
  rw [← h]
  refine Finset.prod_eq_one fun k _ => ?_
  have hb := modeHelstromError_mem_Icc m hm (f k)
  exact sum_noisyAmplitude_sq hb.1 (by linarith [hb.2]) s

def fieldBroadcastState {N : ℕ} (m : ℝ) (hm : 0 < m)
    (f : Fin N → SchwartzSpace4) : MState (Fin 2 × (Fin N → Fin 2)) :=
  MState.pure (recordKet (modeBroadcastAmplitude m hm f) (sum_modeBroadcastAmplitude_sq m hm f))

def modeRecordDistribution (m : ℝ) (hm : 0 < m) (g : SchwartzSpace4) (s : Fin 2) :
    ProbDistribution (Fin 2) :=
  let hb := modeHelstromError_mem_Icc m hm g
  noisyDistribution hb.1 (by linarith [hb.2]) s

def classicalWaveTotalEnergy (m : ℝ) (hm : 0 < m) (g : SchwartzSpace4) : ℝ :=
  ∫ x : PauliJordan.Momentum,
    classicalWaveStressEnergy m hm g (spacetimePoint 0 x) 0 0

def CoherentAreaBalance (m : ℝ) (hm : 0 < m) (G : ℝ)
    (h : MinkowskiSpace → Matrix (Fin 4) (Fin 4) ℝ) (g : SchwartzSpace4) : Prop :=
  0 < G ∧
    ∀ (p : PoincareCover) (s : ℝ),
      deriv (deriv (wedgeArakiEntropy m hm g p)) s +
        LinearizedAreaIdentity.areaAccel h p s / (4 * G) = 0

theorem admissibleOfExistence {h : MinkowskiSpace → Matrix (Fin 4) (Fin 4) ℝ}
    (hh : LinearizedEinsteinExistence.AdmissiblePerturbation h) :
    LinearizedAreaIdentity.AdmissiblePerturbation h :=
  ⟨hh.smooth, hh.symm, hh.plane_deriv_decay, hh.ricci_null_hyperplane_integrable⟩

def pointwiseFieldJacobsonData
    (h : MinkowskiSpace → Matrix (Fin 4) (Fin 4) ℝ)
    (hh : LinearizedAreaIdentity.AdmissiblePerturbation h)
    (m : ℝ) (hm : 0 < m) (G : ℝ) (hG : 0 < G)
    (g : SchwartzSpace4) (x : MinkowskiSpace) : JacobsonData where
  ricci := bilinForm (LinearizedAreaIdentity.linRicciMatrix h x)
    (PlanesToLinearizedEinstein.linRicciMatrix_symm isOpen_univ hh.smooth
      (fun y _ => hh.symm y) (mem_univ x))
  stressEnergy := bilinForm (classicalWaveStressEnergy m hm g x)
    (classicalWaveStressEnergy_symm m hm g x)
  G_newton := G
  G_pos := hG

def fieldEnergyCoherenceCost (m : ℝ) (hm : 0 < m) (g : SchwartzSpace4) : ℝ :=
  4 * Real.pi * m * (-Real.log (coherentOverlap m hm g))

def copiesEnergyCost (m : ℝ) (N : ℕ) (ε : ℝ) : ℝ :=
  2 * Real.pi * m * (N : ℝ) * (-Real.log (4 * ε * (1 - ε)))

end Definitions

section FockOverlapAndDecoherence

theorem inner_vacuum_wedgeWeylState (m : ℝ) (hm : 0 < m) (g : SchwartzSpace4) :
    inner ℂ (vacuum (OneParticleSpace m hm)) (wedgeWeylState m hm g) =
      (coherentOverlap m hm g : ℂ) := by
  sorry

theorem norm_inner_vacuum_wedgeWeylState (m : ℝ) (hm : 0 < m) (g : SchwartzSpace4) :
    ‖inner ℂ (vacuum (OneParticleSpace m hm)) (wedgeWeylState m hm g)‖ =
      coherentOverlap m hm g := by
  sorry

theorem coherentOverlap_lt_one_iff (m : ℝ) (hm : 0 < m) (g : SchwartzSpace4) :
    coherentOverlap m hm g < 1 ↔ massShellRestriction m hm g ≠ 0 := by
  sorry

theorem modeHelstromError_bounds (m : ℝ) (hm : 0 < m) (g : SchwartzSpace4) :
    0 ≤ modeHelstromError m hm g ∧
    modeHelstromError m hm g ≤ 1 / 2 ∧
    (modeHelstromError m hm g < 1 / 2 ↔ massShellRestriction m hm g ≠ 0) ∧
    noisyOverlap (modeHelstromError m hm g) = coherentOverlap m hm g := by
  sorry

theorem coherentOverlap_totalField_eq_prod {N : ℕ} (m : ℝ) (hm : 0 < m)
    (f : Fin N → SchwartzSpace4) (horth : PairwiseOrthogonalModes m hm f) :
    coherentOverlap m hm (totalField f) = ∏ k : Fin N, coherentOverlap m hm (f k) := by
  sorry

theorem inner_vacuum_wedgeWeylState_totalField {N : ℕ} (m : ℝ) (hm : 0 < m)
    (f : Fin N → SchwartzSpace4) (horth : PairwiseOrthogonalModes m hm f) :
    inner ℂ (vacuum (OneParticleSpace m hm)) (wedgeWeylState m hm (totalField f)) =
      ∏ k : Fin N, inner ℂ (vacuum (OneParticleSpace m hm)) (wedgeWeylState m hm (f k)) := by
  sorry

theorem fieldBroadcastState_independentRecords {N : ℕ} (m : ℝ) (hm : 0 < m)
    (f : Fin N → SchwartzSpace4) (s : Fin 2) :
    IndependentRecords (fieldBroadcastState m hm f) coordinatePOVM s
      (fun k => modeRecordDistribution m hm (f k) s) ∧
    (∀ k : Fin N,
      (modeRecordDistribution m hm (f k) s s : ℝ) = 1 - modeHelstromError m hm (f k)) := by
  sorry

theorem fieldBroadcastState_coherence_eq_prod {N : ℕ} (m : ℝ) (hm : 0 < m)
    (f : Fin N → SchwartzSpace4) :
    ‖(fieldBroadcastState m hm f).traceRight.m 0 1‖ =
      (1 / 2 : ℝ) * ∏ k : Fin N, coherentOverlap m hm (f k) := by
  sorry

theorem fieldBroadcastState_coherence_eq_fock_overlap {N : ℕ} (m : ℝ) (hm : 0 < m)
    (f : Fin N → SchwartzSpace4) (horth : PairwiseOrthogonalModes m hm f) :
    ‖(fieldBroadcastState m hm f).traceRight.m 0 1‖ =
      (1 / 2 : ℝ) *
        ‖inner ℂ (vacuum (OneParticleSpace m hm)) (wedgeWeylState m hm (totalField f))‖ := by
  sorry

end FockOverlapAndDecoherence

section EnergyCostAndGravityBridge

theorem massShell_norm_sq_le_totalEnergy (m : ℝ) (hm : 0 < m) (g : SchwartzSpace4) :
    2 * Real.pi * m * ‖massShellRestriction m hm g‖ ^ 2 ≤
      classicalWaveTotalEnergy m hm g := by
  sorry

theorem decoherence_energy_floor (m : ℝ) (hm : 0 < m) (g : SchwartzSpace4) :
    fieldEnergyCoherenceCost m hm g ≤ classicalWaveTotalEnergy m hm g ∧
    Real.exp (-(classicalWaveTotalEnergy m hm g / (4 * Real.pi * m))) ≤
      coherentOverlap m hm g := by
  sorry

theorem broadcast_copies_energy_floor {N : ℕ} (m : ℝ) (hm : 0 < m)
    (f : Fin N → SchwartzSpace4) (horth : PairwiseOrthogonalModes m hm f)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2)
    (hmodes : ∀ k : Fin N, modeHelstromError m hm (f k) ≤ ε) :
    copiesEnergyCost m N ε ≤ classicalWaveTotalEnergy m hm (totalField f) ∧
    ‖(fieldBroadcastState m hm f).traceRight.m 0 1‖ ≤ (1 / 2 : ℝ) * noisyOverlap ε ^ N := by
  sorry

theorem pointwiseFieldJacobson_clausius_of_linEinstein
    {m G : ℝ} (hm : 0 < m) (hG : 0 < G)
    {h : MinkowskiSpace → Matrix (Fin 4) (Fin 4) ℝ}
    (hh : LinearizedAreaIdentity.AdmissiblePerturbation h)
    (g : SchwartzSpace4)
    (hEin : ∀ (x : MinkowskiSpace) (a b : Fin 4),
      linEinstein h a b x = 8 * Real.pi * G * classicalWaveStressEnergy m hm g x a b)
    (x : MinkowskiSpace) :
    ClausiusOnAllHorizons (pointwiseFieldJacobsonData h hh m hm G hG g x) := by
  sorry

theorem nonvacuum_null_contraction_of_nonzero_field
    {m G : ℝ} (hm : 0 < m) (hG : 0 < G)
    {h : MinkowskiSpace → Matrix (Fin 4) (Fin 4) ℝ}
    (hh : LinearizedAreaIdentity.AdmissiblePerturbation h)
    (g : SchwartzSpace4)
    (hg : massShellRestriction m hm g ≠ 0)
    (hEin : ∀ (x : MinkowskiSpace) (a b : Fin 4),
      linEinstein h a b x = 8 * Real.pi * G * classicalWaveStressEnergy m hm g x a b) :
    0 < classicalWaveTotalEnergy m hm g ∧
    (∃ x : MinkowskiSpace,
      0 < classicalWaveStressEnergy m hm g x 0 0 ∧ 0 < linEinstein h 0 0 x) ∧
    (∃ (x : MinkowskiSpace) (k : Fin 4 → ℝ),
      isNull k ∧
      (pointwiseFieldJacobsonData h hh m hm G hG g x).stressEnergy.eval k ≠ 0 ∧
      (pointwiseFieldJacobsonData h hh m hm G hG g x).ricci.eval k ≠ 0) := by
  sorry

theorem field_coupled_classicality_and_linearized_gravity
    {N : ℕ} {m G : ℝ} (hm : 0 < m) (hG : 0 < G)
    (f : Fin N → SchwartzSpace4) (horth : PairwiseOrthogonalModes m hm f)
    {h : MinkowskiSpace → Matrix (Fin 4) (Fin 4) ℝ}
    (hh : LinearizedAreaIdentity.AdmissiblePerturbation h)
    (hbal : CoherentAreaBalance m hm G h (totalField f)) :
    (‖(fieldBroadcastState m hm f).traceRight.m 0 1‖ =
      (1 / 2 : ℝ) *
        ‖inner ℂ (vacuum (OneParticleSpace m hm)) (wedgeWeylState m hm (totalField f))‖) ∧
    (fieldEnergyCoherenceCost m hm (totalField f) ≤
      classicalWaveTotalEnergy m hm (totalField f)) ∧
    (∀ (x : MinkowskiSpace) (a b : Fin 4),
      linEinstein h a b x =
        8 * Real.pi * G * classicalWaveStressEnergy m hm (totalField f) x a b) ∧
    (∀ x : MinkowskiSpace,
      ClausiusOnAllHorizons (pointwiseFieldJacobsonData h hh m hm G hG (totalField f) x)) ∧
    (‖(fieldBroadcastState m hm f).traceRight.m 0 1‖ < 1 / 2 →
      0 < classicalWaveTotalEnergy m hm (totalField f) ∧
      (∃ x : MinkowskiSpace,
        0 < classicalWaveStressEnergy m hm (totalField f) x 0 0 ∧
        0 < linEinstein h 0 0 x) ∧
      (∃ (x : MinkowskiSpace) (k : Fin 4 → ℝ),
        isNull k ∧
        (pointwiseFieldJacobsonData h hh m hm G hG (totalField f) x).stressEnergy.eval k ≠ 0 ∧
        (pointwiseFieldJacobsonData h hh m hm G hG (totalField f) x).ricci.eval k ≠ 0)) := by
  sorry

end EnergyCostAndGravityBridge

section WitnessesAndControls

theorem nonzero_two_mode_field_coupled_witness :
    ∃ f : Fin 2 → SchwartzSpace4,
      let h := LinearizedEinsteinExistence.gravitySolution 1 one_pos 1 (totalField f)
      let hh := admissibleOfExistence
        (LinearizedEinsteinExistence.gravitySolution_admissible 1 one_pos 1 (totalField f))
      PairwiseOrthogonalModes 1 one_pos f ∧
      (∀ k : Fin 2, massShellRestriction 1 one_pos (f k) ≠ 0) ∧
      (∀ k : Fin 2, modeHelstromError 1 one_pos (f k) < 1 / 2) ∧
      ‖(fieldBroadcastState 1 one_pos f).traceRight.m 0 1‖ < 1 / 2 ∧
      0 < classicalWaveTotalEnergy 1 one_pos (totalField f) ∧
      CoherentAreaBalance 1 one_pos 1 h (totalField f) ∧
      (∀ (x : MinkowskiSpace) (a b : Fin 4),
        linEinstein h a b x =
          8 * Real.pi * 1 * classicalWaveStressEnergy 1 one_pos (totalField f) x a b) ∧
      (∀ x : MinkowskiSpace,
        ClausiusOnAllHorizons
          (pointwiseFieldJacobsonData h hh 1 one_pos 1 one_pos (totalField f) x)) ∧
      (∃ (x : MinkowskiSpace) (k : Fin 4 → ℝ),
        isNull k ∧
        (pointwiseFieldJacobsonData h hh 1 one_pos 1 one_pos
          (totalField f) x).stressEnergy.eval k ≠ 0 ∧
        (pointwiseFieldJacobsonData h hh 1 one_pos 1 one_pos
          (totalField f) x).ricci.eval k ≠ 0) := by
  sorry

theorem decoherence_alone_does_not_force_einstein :
    ∃ f : Fin 2 → SchwartzSpace4,
      PairwiseOrthogonalModes 1 one_pos f ∧
      ‖(fieldBroadcastState 1 one_pos f).traceRight.m 0 1‖ < 1 / 2 ∧
      0 < classicalWaveTotalEnergy 1 one_pos (totalField f) ∧
      LinearizedAreaIdentity.AdmissiblePerturbation
        (0 : MinkowskiSpace → Matrix (Fin 4) (Fin 4) ℝ) ∧
      ¬ CoherentAreaBalance 1 one_pos 1
          (0 : MinkowskiSpace → Matrix (Fin 4) (Fin 4) ℝ) (totalField f) ∧
      ¬ (∀ (x : MinkowskiSpace) (a b : Fin 4),
          linEinstein (0 : MinkowskiSpace → Matrix (Fin 4) (Fin 4) ℝ) a b x =
            8 * Real.pi * 1 * classicalWaveStressEnergy 1 one_pos (totalField f) x a b) := by
  sorry

end WitnessesAndControls

assert_pure_kernel totalField
assert_pure_kernel coherentOverlap
assert_pure_kernel modeHelstromError
assert_pure_kernel modeBroadcastAmplitude
assert_pure_kernel fieldBroadcastState
assert_pure_kernel modeRecordDistribution
assert_pure_kernel classicalWaveTotalEnergy
assert_pure_kernel admissibleOfExistence
assert_pure_kernel pointwiseFieldJacobsonData
assert_pure_kernel fieldEnergyCoherenceCost
assert_pure_kernel copiesEnergyCost

end PhysProof.QuantumDarwinism.FieldCoupledClassicalityGravity
