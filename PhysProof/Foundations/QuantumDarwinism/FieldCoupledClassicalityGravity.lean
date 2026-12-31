import PhysProof.Foundations.QuantumDarwinism.RecordCopiesDecoherence
import PhysProof.Physics.Gravity.CoherentEntropyAreaEinsteinEquiv
import PhysProof.Physics.Gravity.LinearizedEinsteinExistence
import PhysProof.Physics.Quantum.JacobsonDerivation
import PhysProof.Foundations.Metatheory.StatementCoupling
import PhysProof.Util.AssertPureKernel
import Mathlib.Util.AssertNoSorry

/-! Field-Coupled Classicality and Linearized Gravity — Orthogonal coherent modes of one massive free scalar drive a finite-dim Helstrom record model and linearized Einstein gravity; flat 4D, area balance assumed. -/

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

private theorem massShellRestriction_sum_finset {ι : Type*} (s : Finset ι) (m : ℝ) (hm : 0 < m)
    (f : ι → SchwartzSpace4) :
    massShellRestriction m hm (∑ k ∈ s, f k) = ∑ k ∈ s, massShellRestriction m hm (f k) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp [massShellRestriction_zero]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, massShellRestriction_add, ih]

private theorem norm_sq_sum_orthogonal {ι E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (s : Finset ι) (v : ι → E)
    (horth : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → inner ℂ (v i) (v j) = 0) :
    ‖∑ i ∈ s, v i‖ ^ 2 = ∑ i ∈ s, ‖v i‖ ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have hinner : inner ℂ (v a) (∑ b ∈ s, v b) = 0 := by
      rw [inner_sum]
      refine Finset.sum_eq_zero fun b hb => ?_
      exact horth a (Finset.mem_insert_self a s) b (Finset.mem_insert_of_mem hb)
        (fun h => ha (h ▸ hb))
    have hadd : ‖v a + ∑ b ∈ s, v b‖ ^ 2 =
        ‖v a‖ ^ 2 + 2 * (inner ℂ (v a) (∑ b ∈ s, v b)).re + ‖∑ b ∈ s, v b‖ ^ 2 := by
      simpa only [RCLike.re_to_complex] using norm_add_sq (𝕜 := ℂ) (v a) (∑ b ∈ s, v b)
    rw [hadd, hinner, Complex.zero_re, mul_zero, add_zero,
      ih (fun i hi j hj hij => horth i (Finset.mem_insert_of_mem hi)
        j (Finset.mem_insert_of_mem hj) hij)]

theorem inner_vacuum_wedgeWeylState (m : ℝ) (hm : 0 < m) (g : SchwartzSpace4) :
    inner ℂ (vacuum (OneParticleSpace m hm)) (wedgeWeylState m hm g) =
      (coherentOverlap m hm g : ℂ) := by
  rw [wedgeWeylState_eq_expVec, ← expVec_zero, inner_smul_right, inner_expVec, inner_zero_left,
    Complex.exp_zero, mul_one]
  unfold coherentOverlap
  exact (Complex.ofReal_exp _).symm

theorem norm_inner_vacuum_wedgeWeylState (m : ℝ) (hm : 0 < m) (g : SchwartzSpace4) :
    ‖inner ℂ (vacuum (OneParticleSpace m hm)) (wedgeWeylState m hm g)‖ =
      coherentOverlap m hm g := by
  rw [inner_vacuum_wedgeWeylState, Complex.norm_real,
    Real.norm_of_nonneg (le_of_lt (coherentOverlap_pos_le_one m hm g).1)]

theorem coherentOverlap_lt_one_iff (m : ℝ) (hm : 0 < m) (g : SchwartzSpace4) :
    coherentOverlap m hm g < 1 ↔ massShellRestriction m hm g ≠ 0 := by
  unfold coherentOverlap
  rw [Real.exp_lt_one_iff]
  constructor
  · intro hlt hzero
    rw [hzero, norm_zero] at hlt
    linarith
  · intro hne
    have hpos : 0 < ‖massShellRestriction m hm g‖ := norm_pos_iff.mpr hne
    have hsq : 0 < ‖massShellRestriction m hm g‖ ^ 2 := sq_pos_of_pos hpos
    linarith

theorem modeHelstromError_bounds (m : ℝ) (hm : 0 < m) (g : SchwartzSpace4) :
    0 ≤ modeHelstromError m hm g ∧
    modeHelstromError m hm g ≤ 1 / 2 ∧
    (modeHelstromError m hm g < 1 / 2 ↔ massShellRestriction m hm g ≠ 0) ∧
    noisyOverlap (modeHelstromError m hm g) = coherentOverlap m hm g := by
  obtain ⟨h0, hhalf⟩ := modeHelstromError_mem_Icc m hm g
  obtain ⟨hcpos, hcle⟩ := coherentOverlap_pos_le_one m hm g
  refine ⟨h0, hhalf, ?_, ?_⟩
  · rw [← coherentOverlap_lt_one_iff m hm g]
    unfold modeHelstromError
    constructor
    · intro hlt
      have hsqpos : 0 < Real.sqrt (1 - coherentOverlap m hm g ^ 2) := by linarith
      have h1 : 0 < 1 - coherentOverlap m hm g ^ 2 := Real.sqrt_pos.mp hsqpos
      nlinarith
    · intro hclt
      have h1 : 0 < 1 - coherentOverlap m hm g ^ 2 := by nlinarith
      have hsqpos : 0 < Real.sqrt (1 - coherentOverlap m hm g ^ 2) := Real.sqrt_pos.mpr h1
      linarith
  · unfold noisyOverlap modeHelstromError
    have h1 : 0 ≤ 1 - coherentOverlap m hm g ^ 2 := by nlinarith
    have hprod :
        (1 - Real.sqrt (1 - coherentOverlap m hm g ^ 2)) / 2 *
          (1 - (1 - Real.sqrt (1 - coherentOverlap m hm g ^ 2)) / 2) =
        (coherentOverlap m hm g / 2) ^ 2 := by
      have hsq : Real.sqrt (1 - coherentOverlap m hm g ^ 2) ^ 2 =
          1 - coherentOverlap m hm g ^ 2 := Real.sq_sqrt h1
      nlinarith
    rw [hprod, Real.sqrt_sq (by linarith)]
    ring

theorem coherentOverlap_totalField_eq_prod {N : ℕ} (m : ℝ) (hm : 0 < m)
    (f : Fin N → SchwartzSpace4) (horth : PairwiseOrthogonalModes m hm f) :
    coherentOverlap m hm (totalField f) = ∏ k : Fin N, coherentOverlap m hm (f k) := by
  unfold coherentOverlap totalField
  rw [massShellRestriction_sum_finset,
    norm_sq_sum_orthogonal Finset.univ (fun k => massShellRestriction m hm (f k))
      (fun i _ j _ hij => horth i j hij),
    Finset.sum_div, ← Finset.sum_neg_distrib, Real.exp_sum]

theorem inner_vacuum_wedgeWeylState_totalField {N : ℕ} (m : ℝ) (hm : 0 < m)
    (f : Fin N → SchwartzSpace4) (horth : PairwiseOrthogonalModes m hm f) :
    inner ℂ (vacuum (OneParticleSpace m hm)) (wedgeWeylState m hm (totalField f)) =
      ∏ k : Fin N, inner ℂ (vacuum (OneParticleSpace m hm)) (wedgeWeylState m hm (f k)) := by
  simp_rw [inner_vacuum_wedgeWeylState]
  rw [coherentOverlap_totalField_eq_prod m hm f horth, Complex.ofReal_prod]

theorem fieldBroadcastState_independentRecords {N : ℕ} (m : ℝ) (hm : 0 < m)
    (f : Fin N → SchwartzSpace4) (s : Fin 2) :
    IndependentRecords (fieldBroadcastState m hm f) coordinatePOVM s
      (fun k => modeRecordDistribution m hm (f k) s) ∧
    (∀ k : Fin N,
      (modeRecordDistribution m hm (f k) s s : ℝ) = 1 - modeHelstromError m hm (f k)) := by
  refine ⟨?_, ?_⟩
  · intro x
    rw [fieldBroadcastState, recordState_measure, modeBroadcastAmplitude, ← Finset.prod_pow]
    rfl
  · intro k
    have hb := modeHelstromError_mem_Icc m hm (f k)
    change noisyAmplitude (modeHelstromError m hm (f k)) s s ^ 2 = _
    simp [noisyAmplitude_sq hb.1 (by linarith [hb.2])]

theorem fieldBroadcastState_coherence_eq_prod {N : ℕ} (m : ℝ) (hm : 0 < m)
    (f : Fin N → SchwartzSpace4) :
    ‖(fieldBroadcastState m hm f).traceRight.m 0 1‖ =
      (1 / 2 : ℝ) * ∏ k : Fin N, coherentOverlap m hm (f k) := by
  have hprod :
      ∑ x : Fin N → Fin 2,
          modeBroadcastAmplitude m hm f 0 x * modeBroadcastAmplitude m hm f 1 x =
        ∏ k : Fin N, coherentOverlap m hm (f k) := by
    simp_rw [modeBroadcastAmplitude, ← Finset.prod_mul_distrib]
    have h := Finset.prod_univ_sum (fun _ : Fin N => (Finset.univ : Finset (Fin 2)))
      (fun k y =>
        noisyAmplitude (modeHelstromError m hm (f k)) 0 y *
          noisyAmplitude (modeHelstromError m hm (f k)) 1 y)
    simp only [Fintype.piFinset_univ] at h
    rw [← h]
    refine Finset.prod_congr rfl fun k _ => ?_
    have hb := modeHelstromError_bounds m hm (f k)
    rw [sum_noisyAmplitude_mul hb.1, hb.2.2.2]
  rw [fieldBroadcastState, recordState_reduced, hprod, Complex.norm_real,
    Real.norm_of_nonneg (mul_nonneg (by norm_num)
      (Finset.prod_nonneg fun k _ => le_of_lt (coherentOverlap_pos_le_one m hm (f k)).1))]

theorem fieldBroadcastState_coherence_eq_fock_overlap {N : ℕ} (m : ℝ) (hm : 0 < m)
    (f : Fin N → SchwartzSpace4) (horth : PairwiseOrthogonalModes m hm f) :
    ‖(fieldBroadcastState m hm f).traceRight.m 0 1‖ =
      (1 / 2 : ℝ) *
        ‖inner ℂ (vacuum (OneParticleSpace m hm)) (wedgeWeylState m hm (totalField f))‖ := by
  rw [fieldBroadcastState_coherence_eq_prod, ← coherentOverlap_totalField_eq_prod m hm f horth,
    ← norm_inner_vacuum_wedgeWeylState]

end FockOverlapAndDecoherence

section EnergyCostAndGravityBridge

private noncomputable def massShellDensityFn (m : ℝ) (hm : 0 < m)
    (p : PauliJordan.Momentum) : ℝ :=
  1 / (2 * onShellEnergy m hm p)

private theorem integral_massShell_real_eq (m : ℝ) (hm : 0 < m)
    (φ : PauliJordan.Momentum → ℝ) :
    (∫ p : PauliJordan.Momentum, φ p ∂(massShellMeasure m hm)) =
      ∫ p : PauliJordan.Momentum, massShellDensityFn m hm p * φ p := by
  unfold massShellMeasure massShellDensityFn
  have hm_meas : Measurable (fun p : PauliJordan.Momentum =>
      ENNReal.ofReal (1 / (2 * onShellEnergy m hm p))) :=
    Measurable.ennreal_ofReal (measurable_const.div
      (measurable_const.mul (onShellEnergy_contDiff m hm).continuous.measurable))
  rw [integral_withDensity_eq_integral_toReal_smul hm_meas
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  congr 1
  ext p
  rw [ENNReal.toReal_ofReal (massShellDensity_pos m hm p).le, smul_eq_mul]

private theorem norm_sq_massShellRestriction_eq_integral (m : ℝ) (hm : 0 < m)
    (g : SchwartzSpace4) :
    ‖massShellRestriction m hm g‖ ^ 2 =
      ∫ p : PauliJordan.Momentum,
        massShellDensityFn m hm p * ‖massShellRestrictionFn m hm g p‖ ^ 2 := by
  let u : MeasureTheory.Lp ℂ 2 (massShellMeasure m hm) := massShellRestriction m hm g
  have hinner : (inner ℂ u u).re = ‖massShellRestriction m hm g‖ ^ 2 := by
    rw [inner_self_eq_norm_sq_to_K]
    change (((‖u‖ : ℝ) : ℂ) ^ 2).re = ‖u‖ ^ 2
    rw [← Complex.ofReal_pow, Complex.ofReal_re]
  rw [← hinner, MeasureTheory.L2.inner_def]
  have hae : (u : PauliJordan.Momentum → ℂ) =ᵐ[massShellMeasure m hm]
      massShellRestrictionFn m hm g :=
    MeasureTheory.MemLp.coeFn_toLp (massShellRestrictionFn_memLp m hm g)
  have hint_c : Integrable (fun p : PauliJordan.Momentum =>
      inner ℂ (massShellRestrictionFn m hm g p) (massShellRestrictionFn m hm g p))
      (massShellMeasure m hm) :=
    (MeasureTheory.L2.integrable_inner u u).congr (hae.mono fun p hp => by simp [hp])
  have hcongr :
      (∫ p : PauliJordan.Momentum, inner ℂ (u p) (u p) ∂(massShellMeasure m hm)) =
      ∫ p : PauliJordan.Momentum,
        inner ℂ (massShellRestrictionFn m hm g p) (massShellRestrictionFn m hm g p)
        ∂(massShellMeasure m hm) :=
    integral_congr_ae (hae.mono fun p hp => by simp [hp])
  rw [hcongr]
  have hre_int :
      (∫ p : PauliJordan.Momentum,
        inner ℂ (massShellRestrictionFn m hm g p) (massShellRestrictionFn m hm g p)
        ∂(massShellMeasure m hm)).re =
      ∫ p : PauliJordan.Momentum,
        (inner ℂ (massShellRestrictionFn m hm g p) (massShellRestrictionFn m hm g p)).re
        ∂(massShellMeasure m hm) :=
    (Complex.reCLM.integral_comp_comm hint_c).symm
  rw [hre_int]
  have hre : (fun p : PauliJordan.Momentum =>
      (inner ℂ (massShellRestrictionFn m hm g p) (massShellRestrictionFn m hm g p)).re) =
      fun p => ‖massShellRestrictionFn m hm g p‖ ^ 2 := by
    funext p
    rw [inner_self_eq_norm_sq_to_K]
    change (((‖massShellRestrictionFn m hm g p‖ : ℝ) : ℂ) ^ 2).re =
      ‖massShellRestrictionFn m hm g p‖ ^ 2
    rw [← Complex.ofReal_pow, Complex.ofReal_re]
  rw [hre, integral_massShell_real_eq]

private theorem integrable_massShellRestrictionFn_norm_sq (m : ℝ) (hm : 0 < m)
    (g : SchwartzSpace4) :
    Integrable (fun p : PauliJordan.Momentum => ‖massShellRestrictionFn m hm g p‖ ^ 2) := by
  have hmem := (massShellRestrictionSchwartz m hm g).memLp 2 (by norm_num) volume
  have h1 := (memLp_two_iff_integrable_sq_norm hmem.aestronglyMeasurable).mp hmem
  exact h1.congr (Filter.Eventually.of_forall fun p => by
    dsimp only
    rw [massShellRestrictionSchwartz_eq])

theorem massShell_norm_sq_le_totalEnergy (m : ℝ) (hm : 0 < m) (g : SchwartzSpace4) :
    2 * Real.pi * m * ‖massShellRestriction m hm g‖ ^ 2 ≤
      classicalWaveTotalEnergy m hm g := by
  rw [norm_sq_massShellRestriction_eq_integral, classicalWaveTotalEnergy,
    classicalWave_totalEnergy_eq_massShell]
  unfold massShellDensityFn
  have hintF := integrable_massShellRestrictionFn_norm_sq m hm g
  have hintL : Integrable (fun p : PauliJordan.Momentum =>
      (1 / (2 * onShellEnergy m hm p)) * ‖massShellRestrictionFn m hm g p‖ ^ 2) := by
    refine hintF.bdd_mul (c := 1 / (2 * m)) ?_ (Filter.Eventually.of_forall fun p => ?_)
    · exact (continuous_const.div
        (continuous_const.mul (onShellEnergy_contDiff m hm).continuous)
        fun p => ne_of_gt (mul_pos two_pos (onShellEnergy_pos m hm p))).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_of_pos (massShellDensity_pos m hm p)]
      exact massShellDensity_le m hm p
  have hle :
      (∫ p : PauliJordan.Momentum,
        (1 / (2 * onShellEnergy m hm p)) * ‖massShellRestrictionFn m hm g p‖ ^ 2) ≤
      ∫ p : PauliJordan.Momentum,
        (1 / (2 * m)) * ‖massShellRestrictionFn m hm g p‖ ^ 2 := by
    refine integral_mono hintL (hintF.const_mul (1 / (2 * m))) fun p => ?_
    exact mul_le_mul_of_nonneg_right (massShellDensity_le m hm p) (sq_nonneg _)
  rw [integral_const_mul] at hle
  have hmul := mul_le_mul_of_nonneg_left hle (by positivity : 0 ≤ 2 * Real.pi * m)
  have hmne : m ≠ 0 := hm.ne'
  calc
    2 * Real.pi * m *
        ∫ p : PauliJordan.Momentum,
          (1 / (2 * onShellEnergy m hm p)) * ‖massShellRestrictionFn m hm g p‖ ^ 2
      ≤ 2 * Real.pi * m * ((1 / (2 * m)) *
          ∫ p : PauliJordan.Momentum, ‖massShellRestrictionFn m hm g p‖ ^ 2) := hmul
    _ = Real.pi * ∫ p : PauliJordan.Momentum, ‖massShellRestrictionFn m hm g p‖ ^ 2 := by
        field_simp [hmne]

theorem decoherence_energy_floor (m : ℝ) (hm : 0 < m) (g : SchwartzSpace4) :
    fieldEnergyCoherenceCost m hm g ≤ classicalWaveTotalEnergy m hm g ∧
    Real.exp (-(classicalWaveTotalEnergy m hm g / (4 * Real.pi * m))) ≤
      coherentOverlap m hm g := by
  have hnorm := massShell_norm_sq_le_totalEnergy m hm g
  have hcost : fieldEnergyCoherenceCost m hm g =
      2 * Real.pi * m * ‖massShellRestriction m hm g‖ ^ 2 := by
    unfold fieldEnergyCoherenceCost coherentOverlap
    rw [Real.log_exp]
    ring
  refine ⟨by rw [hcost]; exact hnorm, ?_⟩
  unfold coherentOverlap
  apply Real.exp_le_exp.mpr
  have h4 : 0 < 4 * Real.pi * m := by positivity
  rw [neg_le_neg_iff, le_div_iff₀ h4]
  linarith

theorem broadcast_copies_energy_floor {N : ℕ} (m : ℝ) (hm : 0 < m)
    (f : Fin N → SchwartzSpace4) (horth : PairwiseOrthogonalModes m hm f)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2)
    (hmodes : ∀ k : Fin N, modeHelstromError m hm (f k) ≤ ε) :
    copiesEnergyCost m N ε ≤ classicalWaveTotalEnergy m hm (totalField f) ∧
    ‖(fieldBroadcastState m hm f).traceRight.m 0 1‖ ≤ (1 / 2 : ℝ) * noisyOverlap ε ^ N := by
  have hmode_le : ∀ k : Fin N, coherentOverlap m hm (f k) ≤ noisyOverlap ε := by
    intro k
    have hb := modeHelstromError_bounds m hm (f k)
    have hεk := hmodes k
    rw [← hb.2.2.2]
    unfold noisyOverlap
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply Real.sqrt_le_sqrt
    nlinarith [hb.1, hb.2.1]
  have h4ε : 0 < 4 * ε * (1 - ε) := by nlinarith
  have hlog_le : ∀ k : Fin N,
      -Real.log (4 * ε * (1 - ε)) ≤ 2 * (-Real.log (coherentOverlap m hm (f k))) := by
    intro k
    have hcpos := (coherentOverlap_pos_le_one m hm (f k)).1
    have hsq : coherentOverlap m hm (f k) ^ 2 ≤ 4 * ε * (1 - ε) := by
      have h1 := hmode_le k
      have h2 : noisyOverlap ε ^ 2 = 4 * ε * (1 - ε) := by
        unfold noisyOverlap
        rw [mul_pow, Real.sq_sqrt (by nlinarith)]
        ring
      have h3 : coherentOverlap m hm (f k) ^ 2 ≤ noisyOverlap ε ^ 2 :=
        sq_le_sq' (by linarith [noisyOverlap_nonneg ε]) h1
      linarith
    have hlog := Real.log_le_log (sq_pos_of_pos hcpos) hsq
    rw [Real.log_pow] at hlog
    push_cast at hlog
    linarith
  refine ⟨?_, ?_⟩
  · have hsum :
        copiesEnergyCost m N ε ≤ fieldEnergyCoherenceCost m hm (totalField f) := by
      unfold copiesEnergyCost fieldEnergyCoherenceCost
      rw [coherentOverlap_totalField_eq_prod m hm f horth,
        Real.log_prod (fun k _ => (coherentOverlap_pos_le_one m hm (f k)).1.ne'),
        ← Finset.sum_neg_distrib, Finset.mul_sum]
      calc
        2 * Real.pi * m * (N : ℝ) * (-Real.log (4 * ε * (1 - ε)))
          = ∑ _k : Fin N, (2 * Real.pi * m * (-Real.log (4 * ε * (1 - ε)))) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
              ring
        _ ≤ ∑ k : Fin N, (4 * Real.pi * m * (-Real.log (coherentOverlap m hm (f k)))) := by
              refine Finset.sum_le_sum fun k _ => ?_
              have hk := hlog_le k
              have hpm : 0 ≤ 2 * Real.pi * m := by positivity
              nlinarith
    exact hsum.trans (decoherence_energy_floor m hm (totalField f)).1
  · rw [fieldBroadcastState_coherence_eq_prod]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    calc
      ∏ k : Fin N, coherentOverlap m hm (f k)
        ≤ ∏ _k : Fin N, noisyOverlap ε := by
          have hgen : ∀ s : Finset (Fin N),
              ∏ k ∈ s, coherentOverlap m hm (f k) ≤ ∏ _k ∈ s, noisyOverlap ε := by
            intro s
            induction s using Finset.induction_on with
            | empty => simp
            | @insert a s ha ih =>
              rw [Finset.prod_insert ha, Finset.prod_insert ha]
              exact mul_le_mul (hmode_le a) ih
                (Finset.prod_nonneg fun k _ => (coherentOverlap_pos_le_one m hm (f k)).1.le)
                (noisyOverlap_nonneg ε)
          exact hgen Finset.univ
      _ = noisyOverlap ε ^ N := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

private theorem minkowskiMat_eq_eta :
    CurvedNullToTensor.minkowskiMat (d := 4) = eta := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [CurvedNullToTensor.minkowskiMat, CurvedNullToTensor.minkowskiDiag, eta]

private theorem isNull_iff_quad_minkowskiMat (k : Fin 4 → ℝ) :
    isNull k ↔ quad (CurvedNullToTensor.minkowskiMat (d := 4)) k k = 0 := by
  rw [minkowskiMat_eq_eta, quad_eta]
  rfl

theorem pointwiseFieldJacobson_clausius_of_linEinstein
    {m G : ℝ} (hm : 0 < m) (hG : 0 < G)
    {h : MinkowskiSpace → Matrix (Fin 4) (Fin 4) ℝ}
    (hh : LinearizedAreaIdentity.AdmissiblePerturbation h)
    (g : SchwartzSpace4)
    (hEin : ∀ (x : MinkowskiSpace) (a b : Fin 4),
      linEinstein h a b x = 8 * Real.pi * G * classicalWaveStressEnergy m hm g x a b)
    (x : MinkowskiSpace) :
    ClausiusOnAllHorizons (pointwiseFieldJacobsonData h hh m hm G hG g x) := by
  intro k hk
  have hk_quad : quad (CurvedNullToTensor.minkowskiMat (d := 4)) k k = 0 :=
    (isNull_iff_quad_minkowskiMat k).mp hk
  change quad (LinearizedAreaIdentity.linRicciMatrix h x) k k =
    8 * Real.pi * G * quad (classicalWaveStressEnergy m hm g x) k k
  have hR_eq : ∀ a b : Fin 4,
      linRicci h a b x =
        8 * Real.pi * G * classicalWaveStressEnergy m hm g x a b +
          (linScalarCurvature h x / 2) * CurvedNullToTensor.minkowskiMat (d := 4) a b := by
    intro a b
    have he := hEin x a b
    unfold linEinstein at he
    linarith
  have h1 :
      quad (LinearizedAreaIdentity.linRicciMatrix h x) k k =
        8 * Real.pi * G * quad (classicalWaveStressEnergy m hm g x) k k +
          (linScalarCurvature h x / 2) *
            quad (CurvedNullToTensor.minkowskiMat (d := 4)) k k := by
    simp only [quad, dotProduct, Matrix.mulVec, LinearizedAreaIdentity.linRicciMatrix,
      Matrix.of_apply, Finset.mul_sum, hR_eq]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    ring
  rw [h1, hk_quad, mul_zero, add_zero]

private theorem isNull_vec4 (a b c d : ℝ) (h : -a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 0) :
    isNull ![a, b, c, d] := by
  rw [isNull_iff_quad_minkowskiMat, minkowskiMat_eq_eta]
  simp only [quad, eta, dotProduct, Matrix.mulVec_diagonal, Fin.sum_univ_four,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  linarith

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
  have hE_pos : 0 < classicalWaveTotalEnergy m hm g := by
    have hnorm_pos : 0 < ‖massShellRestriction m hm g‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hg)
    have hfloor := massShell_norm_sq_le_totalEnergy m hm g
    have hpm : 0 < 2 * Real.pi * m := by positivity
    nlinarith
  have hx_pos : ∃ x : MinkowskiSpace, 0 < classicalWaveStressEnergy m hm g x 0 0 := by
    by_contra hno
    push Not at hno
    have hzero : ∀ x : PauliJordan.Momentum,
        classicalWaveStressEnergy m hm g (spacetimePoint 0 x) 0 0 = 0 := fun x =>
      le_antisymm (hno (spacetimePoint 0 x))
        (classicalWaveStressEnergy_zero_zero_nonneg m hm g (spacetimePoint 0 x))
    have hE0 : classicalWaveTotalEnergy m hm g = 0 := by
      unfold classicalWaveTotalEnergy
      simp_rw [hzero]
      exact integral_zero _ _
    linarith
  obtain ⟨x₀, hx₀⟩ := hx_pos
  have hx_both : ∃ x : MinkowskiSpace,
      0 < classicalWaveStressEnergy m hm g x 0 0 ∧ 0 < linEinstein h 0 0 x := by
    refine ⟨x₀, hx₀, ?_⟩
    rw [hEin x₀ 0 0]
    have h8 : 0 < 8 * Real.pi * G := by positivity
    exact mul_pos h8 hx₀
  have hnull_exists : ∃ (x : MinkowskiSpace) (k : Fin 4 → ℝ),
      isNull k ∧
      (pointwiseFieldJacobsonData h hh m hm G hG g x).stressEnergy.eval k ≠ 0 := by
    by_contra hno
    push Not at hno
    have hpd_zero : ∀ (x : MinkowskiSpace) (a : Fin 4),
        CoordinateCurvature.pd a (classicalWave m hm g) x = 0 := by
      intro x
      have hlin : ∀ k : Fin 4 → ℝ, isNull k →
          ∑ a : Fin 4, k a * CoordinateCurvature.pd a (classicalWave m hm g) x = 0 := by
        intro k hk
        have hTk : quad (classicalWaveStressEnergy m hm g x) k k = 0 := hno x k hk
        have hk_m : k ⬝ᵥ (CurvedNullToTensor.minkowskiMat (d := 4) *ᵥ k) = 0 :=
          (isNull_iff_quad_minkowskiMat k).mp hk
        rw [quad, classicalWaveStressEnergy_null_contraction m hm g x k hk_m] at hTk
        exact sq_eq_zero_iff.mp hTk
      have hp01p := hlin ![1, 1, 0, 0] (isNull_vec4 1 1 0 0 (by norm_num))
      have hp01m := hlin ![1, -1, 0, 0] (isNull_vec4 1 (-1) 0 0 (by norm_num))
      have hp02p := hlin ![1, 0, 1, 0] (isNull_vec4 1 0 1 0 (by norm_num))
      have hp03p := hlin ![1, 0, 0, 1] (isNull_vec4 1 0 0 1 (by norm_num))
      simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        one_mul, zero_mul, neg_one_mul, add_zero] at hp01p hp01m hp02p hp03p
      intro a
      fin_cases a
      · change CoordinateCurvature.pd 0 (classicalWave m hm g) x = 0; linarith
      · change CoordinateCurvature.pd 1 (classicalWave m hm g) x = 0; linarith
      · change CoordinateCurvature.pd 2 (classicalWave m hm g) x = 0; linarith
      · change CoordinateCurvature.pd 3 (classicalWave m hm g) x = 0; linarith
    have hpd2_zero : ∀ (a : Fin 4) (x : MinkowskiSpace),
        CoordinateCurvature.pd a (CoordinateCurvature.pd a (classicalWave m hm g)) x = 0 := by
      intro a x
      have hfn : CoordinateCurvature.pd a (classicalWave m hm g) = fun _ => 0 :=
        funext fun y => hpd_zero y a
      rw [hfn, CoordinateCurvature.pd_const]
    have hwave_zero : classicalWave m hm g x₀ = 0 := by
      have hkg := classicalWave_kleinGordon m hm g x₀
      simp_rw [hpd2_zero] at hkg
      simp only [Finset.sum_const_zero, sub_self, zero_add] at hkg
      have hmp : (2 * Real.pi * m) ^ 2 ≠ 0 := by positivity
      exact (mul_eq_zero.mp hkg).resolve_left hmp
    have hT0 : classicalWaveStressEnergy m hm g x₀ 0 0 = 0 := by
      rw [classicalWaveStressEnergy_zero_zero, hwave_zero]
      simp [hpd_zero]
    linarith
  obtain ⟨xn, kn, hkn, hTne⟩ := hnull_exists
  have hCl := pointwiseFieldJacobson_clausius_of_linEinstein hm hG hh g hEin xn kn hkn
  have hRne : (pointwiseFieldJacobsonData h hh m hm G hG g xn).ricci.eval kn ≠ 0 := by
    rw [hCl]
    have h8 : (8 * Real.pi * G : ℝ) ≠ 0 := by positivity
    exact mul_ne_zero h8 hTne
  exact ⟨hE_pos, hx_both, ⟨xn, kn, hkn, hTne, hRne⟩⟩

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
  have hEin : ∀ (x : MinkowskiSpace) (a b : Fin 4),
      linEinstein h a b x =
        8 * Real.pi * G * classicalWaveStressEnergy m hm (totalField f) x a b :=
    (coherent_araki_entropy_areaAccel_secondDeriv_iff_linearized_einstein
      hm hG hh (totalField f)).mp hbal.2
  refine ⟨fieldBroadcastState_coherence_eq_fock_overlap m hm f horth,
    (decoherence_energy_floor m hm (totalField f)).1,
    hEin,
    fun x => pointwiseFieldJacobson_clausius_of_linEinstein hm hG hh (totalField f) hEin x,
    fun hcoh => ?_⟩
  have hlt : coherentOverlap m hm (totalField f) < 1 := by
    rw [fieldBroadcastState_coherence_eq_fock_overlap m hm f horth,
      norm_inner_vacuum_wedgeWeylState] at hcoh
    linarith
  have hne : massShellRestriction m hm (totalField f) ≠ 0 :=
    (coherentOverlap_lt_one_iff m hm (totalField f)).mp hlt
  exact nonvacuum_null_contraction_of_nonzero_field hm hG hh (totalField f) hne hEin

end EnergyCostAndGravityBridge

section WitnessesAndControls

private theorem fourier_eq_ofReal_re_of_even_real
    (H : SchwartzMap (EuclideanSpace ℝ (Fin 4)) ℂ)
    (hH : ∀ k : EuclideanSpace ℝ (Fin 4), H (-k) = starRingEnd ℂ (H k))
    (x : EuclideanSpace ℝ (Fin 4)) :
    ((FourierTransform.fourier H x).re : ℂ) = FourierTransform.fourier H x := by
  have hconj : starRingEnd ℂ (FourierTransform.fourier H x) = FourierTransform.fourier H x := by
    rw [SchwartzMap.fourier_coe, Real.fourier_eq']
    simp_rw [smul_eq_mul]
    rw [← integral_conj]
    calc
      ∫ k : EuclideanSpace ℝ (Fin 4),
          starRingEnd ℂ (Complex.exp ((-2 * Real.pi * inner ℝ k x : ℝ) * Complex.I) * H k)
        = ∫ k : EuclideanSpace ℝ (Fin 4),
            Complex.exp ((-2 * Real.pi * inner ℝ (-k) x : ℝ) * Complex.I) * H (-k) := by
          refine integral_congr_ae (Filter.Eventually.of_forall fun k => ?_)
          dsimp only
          simp only [map_mul, ← Complex.exp_conj, Complex.conj_ofReal, Complex.conj_I,
            hH k, inner_neg_left]
          congr 2
          push_cast
          ring
      _ = ∫ k : EuclideanSpace ℝ (Fin 4),
            Complex.exp ((-2 * Real.pi * inner ℝ k x : ℝ) * Complex.I) * H k :=
          integral_neg_eq_self
            (fun k : EuclideanSpace ℝ (Fin 4) =>
              Complex.exp ((-2 * Real.pi * inner ℝ k x : ℝ) * Complex.I) * H k)
            volume
  have him : (FourierTransform.fourier H x).im = 0 := by
    have h := congrArg Complex.im hconj
    simp only [Complex.conj_im] at h
    linarith
  exact Complex.ext rfl him.symm

private theorem exists_localized_mode (p₀ : EuclideanSpace ℝ (Fin 3)) :
    ∃ f : SchwartzSpace4,
      massShellRestrictionFn 1 one_pos f p₀ = 1 ∧
      ∀ p : EuclideanSpace ℝ (Fin 3),
        massShellEmbed 1 one_pos p ∉ Metric.ball (massShellEmbed 1 one_pos p₀) (1 / 2) →
          massShellRestrictionFn 1 one_pos f p = 0 := by
  let x₀ := massShellEmbed 1 one_pos p₀
  obtain ⟨g, hg_supp, hg_compact, hg_smooth, _, hg_one⟩ :=
    exists_contDiff_tsupport_subset (s := Metric.ball x₀ (1 / 2)) (x := x₀) (n := ⊤)
      (Metric.ball_mem_nhds x₀ (by norm_num))
  let gS : SchwartzMap (EuclideanSpace ℝ (Fin 4)) ℝ := hg_compact.toSchwartzMap hg_smooth
  let negCLE : EuclideanSpace ℝ (Fin 4) ≃L[ℝ] EuclideanSpace ℝ (Fin 4) :=
    ContinuousLinearEquiv.neg ℝ
  let gNeg : SchwartzMap (EuclideanSpace ℝ (Fin 4)) ℝ :=
    SchwartzMap.compCLMOfContinuousLinearEquiv ℝ negCLE gS
  let H : SchwartzMap (EuclideanSpace ℝ (Fin 4)) ℂ :=
    (gS + gNeg).postcompCLM Complex.ofRealCLM
  have hH_apply : ∀ k : EuclideanSpace ℝ (Fin 4), H k = ((g k + g (-k) : ℝ) : ℂ) := fun k => rfl
  have hH_herm : ∀ k : EuclideanSpace ℝ (Fin 4), H (-k) = starRingEnd ℂ (H k) := by
    intro k
    rw [hH_apply, hH_apply, neg_neg, add_comm, Complex.conj_ofReal]
  let f : SchwartzSpace4 := SchwartzMap.postcompCLM Complex.reCLM (FourierTransform.fourier H)
  have hf_complex : toComplexSchwartz f = FourierTransform.fourier H := by
    ext x
    change ((FourierTransform.fourier H x).re : ℂ) = FourierTransform.fourier H x
    exact fourier_eq_ofReal_re_of_even_real H hH_herm x
  have hf_inv : ∀ k : EuclideanSpace ℝ (Fin 4),
      FourierTransform.fourierInv (toComplexSchwartz f) k = H k := by
    intro k
    rw [hf_complex, FourierTransform.fourierInv_fourier_eq]
  have hneg_zero : ∀ p : EuclideanSpace ℝ (Fin 3), g (-(massShellEmbed 1 one_pos p)) = 0 := by
    intro p
    by_contra hne
    have hmem : -(massShellEmbed 1 one_pos p) ∈ Metric.ball x₀ (1 / 2) :=
      hg_supp (subset_tsupport g hne)
    rw [Metric.mem_ball, dist_eq_norm] at hmem
    have hcoord : |(-(massShellEmbed 1 one_pos p) - x₀) 0| ≤
        ‖-(massShellEmbed 1 one_pos p) - x₀‖ := by
      simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (-(massShellEmbed 1 one_pos p) - x₀) 0
    have hω1 : (1 : ℝ) ≤ onShellEnergy 1 one_pos p := by
      unfold onShellEnergy
      calc
        (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
        _ ≤ Real.sqrt (‖p‖ ^ 2 + 1 ^ 2) := Real.sqrt_le_sqrt (by linarith [sq_nonneg ‖p‖])
    have hω0 : (1 : ℝ) ≤ onShellEnergy 1 one_pos p₀ := by
      unfold onShellEnergy
      calc
        (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
        _ ≤ Real.sqrt (‖p₀‖ ^ 2 + 1 ^ 2) := Real.sqrt_le_sqrt (by linarith [sq_nonneg ‖p₀‖])
    have h0 : (-(massShellEmbed 1 one_pos p) - x₀) 0 =
        -(onShellEnergy 1 one_pos p) - onShellEnergy 1 one_pos p₀ := rfl
    rw [h0, abs_of_nonpos (by linarith)] at hcoord
    linarith
  refine ⟨f, ?_, ?_⟩
  · change FourierTransform.fourierInv (toComplexSchwartz f) x₀ = 1
    rw [hf_inv, hH_apply, hg_one, hneg_zero p₀, add_zero, Complex.ofReal_one]
  · intro p hp
    change FourierTransform.fourierInv (toComplexSchwartz f) (massShellEmbed 1 one_pos p) = 0
    rw [hf_inv, hH_apply, hneg_zero p, add_zero]
    have hg0 : g (massShellEmbed 1 one_pos p) = 0 := by
      by_contra hne
      exact hp (hg_supp (subset_tsupport g hne))
    rw [hg0, Complex.ofReal_zero]

private theorem massShellRestriction_ne_zero_at_pt (m : ℝ) (hm : 0 < m) (f : SchwartzSpace4)
    (p₀ : EuclideanSpace ℝ (Fin 3)) (hp₀ : massShellRestrictionFn m hm f p₀ ≠ 0) :
    massShellRestriction m hm f ≠ 0 := by
  intro heq
  apply hp₀
  have hcont := massShellRestrictionFn_continuous m hm f
  have hae : massShellRestrictionFn m hm f =ᵐ[massShellMeasure m hm] 0 := by
    have h1 := MeasureTheory.MemLp.coeFn_toLp (massShellRestrictionFn_memLp m hm f)
    have h2 : (massShellRestriction m hm f :
        MeasureTheory.Lp ℂ 2 (massShellMeasure m hm)) = 0 := heq
    change (MeasureTheory.MemLp.toLp _ _) = 0 at h2
    rw [h2] at h1
    exact h1.symm.trans (MeasureTheory.Lp.coeFn_zero _ _ _)
  exact congr_fun
    ((Continuous.ae_eq_iff_eq (massShellMeasure m hm) hcont continuous_const).mp hae) p₀

private theorem exists_two_orthogonal_nonzero_modes :
    ∃ f : Fin 2 → SchwartzSpace4,
      PairwiseOrthogonalModes 1 one_pos f ∧
      (∀ k : Fin 2, massShellRestriction 1 one_pos (f k) ≠ 0) := by
  let p₀ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 (1 : ℝ)
  let p₁ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 (-1 : ℝ)
  obtain ⟨f₀, hf₀_one, hf₀_supp⟩ := exists_localized_mode p₀
  obtain ⟨f₁, hf₁_one, hf₁_supp⟩ := exists_localized_mode p₁
  let f : Fin 2 → SchwartzSpace4 := ![f₀, f₁]
  have hdisj : ∀ p : EuclideanSpace ℝ (Fin 3),
      massShellRestrictionFn 1 one_pos f₀ p = 0 ∨ massShellRestrictionFn 1 one_pos f₁ p = 0 := by
    intro p
    by_cases h0 : massShellEmbed 1 one_pos p ∈ Metric.ball (massShellEmbed 1 one_pos p₀) (1 / 2)
    · right
      apply hf₁_supp p
      intro h1
      rw [Metric.mem_ball, dist_eq_norm] at h0 h1
      have htri : ‖massShellEmbed 1 one_pos p₀ - massShellEmbed 1 one_pos p₁‖ ≤
          ‖massShellEmbed 1 one_pos p - massShellEmbed 1 one_pos p₀‖ +
            ‖massShellEmbed 1 one_pos p - massShellEmbed 1 one_pos p₁‖ := by
        calc
          ‖massShellEmbed 1 one_pos p₀ - massShellEmbed 1 one_pos p₁‖
            = ‖(massShellEmbed 1 one_pos p₀ - massShellEmbed 1 one_pos p) +
                (massShellEmbed 1 one_pos p - massShellEmbed 1 one_pos p₁)‖ := by
                congr 1; abel
          _ ≤ ‖massShellEmbed 1 one_pos p₀ - massShellEmbed 1 one_pos p‖ +
                ‖massShellEmbed 1 one_pos p - massShellEmbed 1 one_pos p₁‖ := norm_add_le _ _
          _ = ‖massShellEmbed 1 one_pos p - massShellEmbed 1 one_pos p₀‖ +
                ‖massShellEmbed 1 one_pos p - massShellEmbed 1 one_pos p₁‖ := by
                rw [norm_sub_rev]
      have hcoord : |(massShellEmbed 1 one_pos p₀ - massShellEmbed 1 one_pos p₁) 1| ≤
          ‖massShellEmbed 1 one_pos p₀ - massShellEmbed 1 one_pos p₁‖ := by
        simpa only [Real.norm_eq_abs] using
          PiLp.norm_apply_le (massShellEmbed 1 one_pos p₀ - massShellEmbed 1 one_pos p₁) 1
      have hval : (massShellEmbed 1 one_pos p₀ - massShellEmbed 1 one_pos p₁) 1 = 2 := by
        change p₀ 0 - p₁ 0 = 2
        simp [p₀, p₁]
        norm_num
      rw [hval] at hcoord
      norm_num at hcoord
      linarith
    · exact Or.inl (hf₀_supp p h0)
  have horth01 :
      inner ℂ (massShellRestriction 1 one_pos f₀) (massShellRestriction 1 one_pos f₁) = 0 := by
    let u₀ : MeasureTheory.Lp ℂ 2 (massShellMeasure 1 one_pos) := massShellRestriction 1 one_pos f₀
    let u₁ : MeasureTheory.Lp ℂ 2 (massShellMeasure 1 one_pos) := massShellRestriction 1 one_pos f₁
    change inner ℂ u₀ u₁ = 0
    rw [MeasureTheory.L2.inner_def]
    have hae0 : (u₀ : EuclideanSpace ℝ (Fin 3) → ℂ) =ᵐ[massShellMeasure 1 one_pos]
        massShellRestrictionFn 1 one_pos f₀ :=
      MeasureTheory.MemLp.coeFn_toLp (massShellRestrictionFn_memLp 1 one_pos f₀)
    have hae1 : (u₁ : EuclideanSpace ℝ (Fin 3) → ℂ) =ᵐ[massShellMeasure 1 one_pos]
        massShellRestrictionFn 1 one_pos f₁ :=
      MeasureTheory.MemLp.coeFn_toLp (massShellRestrictionFn_memLp 1 one_pos f₁)
    have hzero : (fun p : EuclideanSpace ℝ (Fin 3) => inner ℂ (u₀ p) (u₁ p))
        =ᵐ[massShellMeasure 1 one_pos] fun _ => (0 : ℂ) := by
      filter_upwards [hae0, hae1] with p hp0 hp1
      rw [hp0, hp1]
      rcases hdisj p with h0 | h1
      · simp [h0]
      · simp [h1]
    rw [integral_congr_ae hzero]
    exact integral_zero _ _
  refine ⟨f, ?_, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · exact horth01
    · change inner ℂ (massShellRestriction 1 one_pos f₁) (massShellRestriction 1 one_pos f₀) = 0
      rw [← inner_conj_symm, horth01, map_zero]
    · exact (hij rfl).elim
  · intro k
    fin_cases k
    · exact massShellRestriction_ne_zero_at_pt 1 one_pos f₀ p₀ (by rw [hf₀_one]; exact one_ne_zero)
    · exact massShellRestriction_ne_zero_at_pt 1 one_pos f₁ p₁ (by rw [hf₁_one]; exact one_ne_zero)

private theorem linRicci_zero_perturbation (a b : Fin 4) (x : MinkowskiSpace) :
    linRicci (0 : MinkowskiSpace → Matrix (Fin 4) (Fin 4) ℝ) a b x = 0 := by
  have hmc : ∀ e u v y,
      metricDerivComb (0 : MinkowskiSpace → Matrix (Fin 4) (Fin 4) ℝ) e u v y = 0 := by
    intro e u v y
    unfold metricDerivComb
    simp [CoordinateCurvature.pd_const]
  have hlc : ∀ u v w,
      linChristoffel (0 : MinkowskiSpace → Matrix (Fin 4) (Fin 4) ℝ) u v w = fun _ => 0 := by
    intro u v w
    funext y
    unfold linChristoffel
    simp [hmc]
  have hlr : ∀ u v c d,
      linRiemann (0 : MinkowskiSpace → Matrix (Fin 4) (Fin 4) ℝ) u v c d x = 0 := by
    intro u v c d
    unfold linRiemann
    rw [hlc u d v, hlc u c v, CoordinateCurvature.pd_const, CoordinateCurvature.pd_const, sub_self]
  unfold linRicci
  simp [hlr]

private theorem linEinstein_zero_perturbation (a b : Fin 4) (x : MinkowskiSpace) :
    linEinstein (0 : MinkowskiSpace → Matrix (Fin 4) (Fin 4) ℝ) a b x = 0 := by
  unfold linEinstein linScalarCurvature
  simp [linRicci_zero_perturbation]

private theorem admissible_zero_perturbation :
    LinearizedAreaIdentity.AdmissiblePerturbation
      (0 : MinkowskiSpace → Matrix (Fin 4) (Fin 4) ℝ) where
  smooth := fun _ _ => contDiffOn_const
  symm := fun _ => by simp
  plane_deriv_decay := fun _ _ => ⟨0, fun y _ _ c d => by
    have h1 : CoordinateCurvature.pd c (fun _ : Fin 4 → ℝ => (0 : ℝ)) = fun _ => 0 :=
      funext fun _ => CoordinateCurvature.pd_const (0 : ℝ) _
    refine ⟨?_, ?_⟩
    · change |CoordinateCurvature.pd c (fun _ : Fin 4 → ℝ => (0 : ℝ)) _| ≤ _
      rw [h1]
      simp
    · change |CoordinateCurvature.pd c
          (CoordinateCurvature.pd d (fun _ : Fin 4 → ℝ => (0 : ℝ))) _| ≤ _
      have h2 : CoordinateCurvature.pd d (fun _ : Fin 4 → ℝ => (0 : ℝ)) = fun _ => 0 :=
        funext fun _ => CoordinateCurvature.pd_const (0 : ℝ) _
      rw [h2, h1]
      simp⟩
  ricci_null_hyperplane_integrable := fun g => by
    have hzero : (fun z : ℝ × (Fin 2 → ℝ) =>
        quad (LinearizedAreaIdentity.linRicciMatrix
            (0 : MinkowskiSpace → Matrix (Fin 4) (Fin 4) ℝ)
            (LinearizedAreaIdentity.poincareEdgeParam g z.1 z.2))
          (LinearizedAreaIdentity.poincareNullDir g)
          (LinearizedAreaIdentity.poincareNullDir g)) = fun _ => 0 := by
      funext z
      simp [quad, dotProduct, Matrix.mulVec, LinearizedAreaIdentity.linRicciMatrix,
        linRicci_zero_perturbation]
    rw [hzero]
    exact integrable_zero _ _ _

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
  obtain ⟨f, horth, hne⟩ := exists_two_orthogonal_nonzero_modes
  let h := LinearizedEinsteinExistence.gravitySolution 1 one_pos 1 (totalField f)
  let hh := admissibleOfExistence
    (LinearizedEinsteinExistence.gravitySolution_admissible 1 one_pos 1 (totalField f))
  have hEin : ∀ (x : MinkowskiSpace) (a b : Fin 4),
      linEinstein h a b x =
        8 * Real.pi * 1 * classicalWaveStressEnergy 1 one_pos (totalField f) x a b :=
    LinearizedEinsteinExistence.gravitySolution_linearized_einstein 1 one_pos 1 (totalField f)
  have hbal : CoherentAreaBalance 1 one_pos 1 h (totalField f) :=
    ⟨one_pos, (coherent_araki_entropy_areaAccel_secondDeriv_iff_linearized_einstein
      one_pos one_pos hh (totalField f)).mpr hEin⟩
  have herr : ∀ k : Fin 2, modeHelstromError 1 one_pos (f k) < 1 / 2 := fun k =>
    (modeHelstromError_bounds 1 one_pos (f k)).2.2.1.mpr (hne k)
  have hcoh_lt : ‖(fieldBroadcastState 1 one_pos f).traceRight.m 0 1‖ < 1 / 2 := by
    rw [fieldBroadcastState_coherence_eq_prod, Fin.prod_univ_two]
    have h0lt : coherentOverlap 1 one_pos (f 0) < 1 :=
      (coherentOverlap_lt_one_iff 1 one_pos (f 0)).mpr (hne 0)
    have h1le : coherentOverlap 1 one_pos (f 1) ≤ 1 :=
      (coherentOverlap_pos_le_one 1 one_pos (f 1)).2
    have h0pos : 0 < coherentOverlap 1 one_pos (f 0) :=
      (coherentOverlap_pos_le_one 1 one_pos (f 0)).1
    have h1pos : 0 < coherentOverlap 1 one_pos (f 1) :=
      (coherentOverlap_pos_le_one 1 one_pos (f 1)).1
    nlinarith
  obtain ⟨_, _, _, hCl, hnonvac⟩ :=
    field_coupled_classicality_and_linearized_gravity one_pos one_pos f horth hh hbal
  obtain ⟨hEpos, _, hnull⟩ := hnonvac hcoh_lt
  exact ⟨f, horth, hne, herr, hcoh_lt, hEpos, hbal, hEin, hCl, hnull⟩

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
  obtain ⟨f, horth, _, _, hcoh_lt, hEpos, _, _, _, _⟩ := nonzero_two_mode_field_coupled_witness
  have hadm := admissible_zero_perturbation
  have hnotEin : ¬ (∀ (x : MinkowskiSpace) (a b : Fin 4),
      linEinstein (0 : MinkowskiSpace → Matrix (Fin 4) (Fin 4) ℝ) a b x =
        8 * Real.pi * 1 * classicalWaveStressEnergy 1 one_pos (totalField f) x a b) := by
    intro hEin
    have hT0 : ∀ x : PauliJordan.Momentum,
        classicalWaveStressEnergy 1 one_pos (totalField f) (spacetimePoint 0 x) 0 0 = 0 := by
      intro x
      have hx := hEin (spacetimePoint 0 x) 0 0
      rw [linEinstein_zero_perturbation] at hx
      have h8 : (8 * Real.pi * 1 : ℝ) ≠ 0 := by positivity
      exact (mul_eq_zero.mp hx.symm).resolve_left h8
    have hE0 : classicalWaveTotalEnergy 1 one_pos (totalField f) = 0 := by
      unfold classicalWaveTotalEnergy
      simp_rw [hT0]
      exact integral_zero _ _
    linarith
  have hnotBal : ¬ CoherentAreaBalance 1 one_pos 1
      (0 : MinkowskiSpace → Matrix (Fin 4) (Fin 4) ℝ) (totalField f) := fun hbal =>
    hnotEin ((coherent_araki_entropy_areaAccel_secondDeriv_iff_linearized_einstein
      one_pos one_pos hadm (totalField f)).mp hbal.2)
  exact ⟨f, horth, hcoh_lt, hEpos, hadm, hnotBal, hnotEin⟩

end WitnessesAndControls

assert_no_sorry admissibleOfExistence
assert_no_sorry inner_vacuum_wedgeWeylState
assert_no_sorry norm_inner_vacuum_wedgeWeylState
assert_no_sorry coherentOverlap_lt_one_iff
assert_no_sorry modeHelstromError_bounds
assert_no_sorry coherentOverlap_totalField_eq_prod
assert_no_sorry inner_vacuum_wedgeWeylState_totalField
assert_no_sorry fieldBroadcastState_independentRecords
assert_no_sorry fieldBroadcastState_coherence_eq_prod
assert_no_sorry fieldBroadcastState_coherence_eq_fock_overlap
assert_no_sorry massShell_norm_sq_le_totalEnergy
assert_no_sorry decoherence_energy_floor
assert_no_sorry broadcast_copies_energy_floor
assert_no_sorry pointwiseFieldJacobson_clausius_of_linEinstein
assert_no_sorry nonvacuum_null_contraction_of_nonzero_field
assert_no_sorry field_coupled_classicality_and_linearized_gravity
assert_no_sorry nonzero_two_mode_field_coupled_witness
assert_no_sorry decoherence_alone_does_not_force_einstein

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
assert_pure_kernel inner_vacuum_wedgeWeylState
assert_pure_kernel norm_inner_vacuum_wedgeWeylState
assert_pure_kernel coherentOverlap_lt_one_iff
assert_pure_kernel modeHelstromError_bounds
assert_pure_kernel coherentOverlap_totalField_eq_prod
assert_pure_kernel inner_vacuum_wedgeWeylState_totalField
assert_pure_kernel fieldBroadcastState_independentRecords
assert_pure_kernel fieldBroadcastState_coherence_eq_prod
assert_pure_kernel fieldBroadcastState_coherence_eq_fock_overlap
assert_pure_kernel massShell_norm_sq_le_totalEnergy
assert_pure_kernel decoherence_energy_floor
assert_pure_kernel broadcast_copies_energy_floor
assert_pure_kernel pointwiseFieldJacobson_clausius_of_linEinstein
assert_pure_kernel nonvacuum_null_contraction_of_nonzero_field
assert_pure_kernel field_coupled_classicality_and_linearized_gravity
assert_pure_kernel nonzero_two_mode_field_coupled_witness
assert_pure_kernel decoherence_alone_does_not_force_einstein

assert_statement_coupled inner_vacuum_wedgeWeylState
  [vacuum, wedgeWeylState, coherentOverlap]
assert_statement_coupled norm_inner_vacuum_wedgeWeylState
  [vacuum, wedgeWeylState, coherentOverlap]
assert_statement_coupled coherentOverlap_lt_one_iff
  [coherentOverlap, massShellRestriction]
assert_statement_coupled modeHelstromError_bounds
  [modeHelstromError, massShellRestriction, noisyOverlap, coherentOverlap]
assert_statement_coupled coherentOverlap_totalField_eq_prod
  [PairwiseOrthogonalModes, coherentOverlap, totalField]
assert_statement_coupled inner_vacuum_wedgeWeylState_totalField
  [PairwiseOrthogonalModes, vacuum, wedgeWeylState, totalField]
assert_statement_coupled fieldBroadcastState_independentRecords
  [IndependentRecords, fieldBroadcastState, coordinatePOVM, modeRecordDistribution,
    modeHelstromError]
assert_statement_coupled fieldBroadcastState_coherence_eq_prod
  [fieldBroadcastState, coherentOverlap]
assert_statement_coupled fieldBroadcastState_coherence_eq_fock_overlap
  [PairwiseOrthogonalModes, fieldBroadcastState, vacuum, wedgeWeylState, totalField]
assert_statement_coupled massShell_norm_sq_le_totalEnergy
  [massShellRestriction, classicalWaveTotalEnergy]
assert_statement_coupled decoherence_energy_floor
  [fieldEnergyCoherenceCost, classicalWaveTotalEnergy, coherentOverlap]
assert_statement_coupled broadcast_copies_energy_floor
  [PairwiseOrthogonalModes, modeHelstromError, copiesEnergyCost, classicalWaveTotalEnergy,
    totalField, fieldBroadcastState, noisyOverlap]
assert_statement_coupled pointwiseFieldJacobson_clausius_of_linEinstein
  [LinearizedAreaIdentity.AdmissiblePerturbation, linEinstein, classicalWaveStressEnergy,
    ClausiusOnAllHorizons, pointwiseFieldJacobsonData]
assert_statement_coupled nonvacuum_null_contraction_of_nonzero_field
  [LinearizedAreaIdentity.AdmissiblePerturbation, massShellRestriction, linEinstein,
    classicalWaveStressEnergy, classicalWaveTotalEnergy, isNull, pointwiseFieldJacobsonData]
assert_statement_coupled field_coupled_classicality_and_linearized_gravity
  [PairwiseOrthogonalModes, LinearizedAreaIdentity.AdmissiblePerturbation, CoherentAreaBalance,
    totalField, fieldBroadcastState, vacuum, wedgeWeylState, fieldEnergyCoherenceCost,
    classicalWaveTotalEnergy, linEinstein, classicalWaveStressEnergy, ClausiusOnAllHorizons,
    pointwiseFieldJacobsonData, isNull]
assert_statement_coupled nonzero_two_mode_field_coupled_witness
  [LinearizedEinsteinExistence.gravitySolution, admissibleOfExistence, PairwiseOrthogonalModes,
    massShellRestriction, modeHelstromError, fieldBroadcastState, classicalWaveTotalEnergy,
    totalField, CoherentAreaBalance, linEinstein, classicalWaveStressEnergy,
    ClausiusOnAllHorizons, pointwiseFieldJacobsonData, isNull]
assert_statement_coupled decoherence_alone_does_not_force_einstein
  [PairwiseOrthogonalModes, fieldBroadcastState, classicalWaveTotalEnergy, totalField,
    LinearizedAreaIdentity.AdmissiblePerturbation, CoherentAreaBalance, linEinstein,
    classicalWaveStressEnergy]

end PhysProof.QuantumDarwinism.FieldCoupledClassicalityGravity
