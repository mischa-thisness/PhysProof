import PhysProof.Foundations.Pregeometry.CountingNoise
import PhysProof.Foundations.Pregeometry.CountingNoisePersistence
import PhysProof.Physics.QFT.FreeField.PoissonMinkowskiLorentzLaw
import PhysProof.Physics.QuantumGravity.QuadraticQCALIV
import PhysProof.Validation.QuantumGravity.LorentzViolationGRBTest
import PhysProof.Validation.TestablePrediction
import PhysProof.Foundations.Metatheory.StatementCoupling
import PhysProof.Util.AssertPureKernel
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Probability.Distributions.Gaussian.CharFun
import Mathlib.Util.AssertNoSorry

/-! Causal-Set Grain Tension — Two added grain-scale identifications clash under small α (not refuting causal sets); Planck BCC QCA clashes with LHAASO; everpresent-Λ scaling and Model-2 FLRW kinematics only, no data fits. -/

namespace PhysProof.Foundations.Pregeometry.CausalSetGrainTension

open MeasureTheory ProbabilityTheory Filter Set
open PhysProof.Pregeometry.PoissonSpatial
open PhysProof.Pregeometry.CountingNoisePersistence
open PhysProof.PoissonMinkowskiLorentzLaw
open PhysProof.PoissonMinkowskiLocallyFinite
open PhysProof.PoincareFourierAction
open PhysProof.Physics.QuantumGravity.QuadraticQCALIV
open scoped NNReal ENNReal BigOperators

noncomputable section

section GrainScaleTension

def horizonMoleculeEntropy (c_mol A ℓ_cs : ℝ) : ℝ :=
  c_mol * A / ℓ_cs ^ 2

def bekensteinHawkingEntropy (A ℓ_P : ℝ) : ℝ :=
  A / (4 * ℓ_P ^ 2)

def HorizonMoleculeMatchesBH (c_mol ℓ_cs ℓ_P : ℝ) : Prop :=
  0 < ℓ_cs ∧ 0 < ℓ_P ∧
    ∀ A : ℝ, 0 < A →
      horizonMoleculeEntropy c_mol A ℓ_cs = bekensteinHawkingEntropy A ℓ_P

def NoiseStrengthGrainReading (α ℓ_cs ℓ_P : ℝ) : Prop :=
  0 < ℓ_cs ∧ 0 < ℓ_P ∧ α = (ℓ_P / ℓ_cs) ^ 2 / 2

def barton4DMoleculeCoeff : ℝ :=
  Real.sqrt 3 / 10

def homsakVeroniMoleculeCoeff : ℝ :=
  91 / 1000

def GrainAlphaConsistent (m : Measurement) (c_mol : ℝ) : Prop :=
  @TestablePrediction.isConsistent Unit ⟨{x : ℝ | 1 ≤ 8 * c_mol * x}, m⟩

def grainAlphaWitnessMeasurement : Measurement where
  experimentName := "Positive-uncertainty non-vacuity witness for GrainAlphaConsistent"
  source := "synthetic arithmetic witness"
  doi := ""
  year := 2026
  value := 2
  uncertainty := 1 / 2
  uncertainty_nonneg := by norm_num
  dimension := Dimension.dimensionless

theorem horizonMoleculeMatchesBH_iff {c_mol ℓ_cs ℓ_P : ℝ}
    (hc : 0 < c_mol) (hcs : 0 < ℓ_cs) (hP : 0 < ℓ_P) :
    HorizonMoleculeMatchesBH c_mol ℓ_cs ℓ_P ↔ ℓ_cs = 2 * Real.sqrt c_mol * ℓ_P := by
  have hsq : Real.sqrt c_mol ^ 2 = c_mol := Real.sq_sqrt hc.le
  constructor
  · intro hMol
    have h1 := hMol.2.2 1 one_pos
    unfold horizonMoleculeEntropy bekensteinHawkingEntropy at h1
    have hcs2 : ℓ_cs ^ 2 ≠ 0 := (pow_pos hcs 2).ne'
    have hP2 : 4 * ℓ_P ^ 2 ≠ 0 := by positivity
    rw [div_eq_div_iff hcs2 hP2] at h1
    have hrhs_pos : 0 < 2 * Real.sqrt c_mol * ℓ_P := by positivity
    have heq_sq : ℓ_cs ^ 2 = (2 * Real.sqrt c_mol * ℓ_P) ^ 2 := by
      nlinarith
    nlinarith
  · intro heq
    refine ⟨hcs, hP, fun A _ => ?_⟩
    unfold horizonMoleculeEntropy bekensteinHawkingEntropy
    have hcs2 : ℓ_cs ^ 2 ≠ 0 := (pow_pos hcs 2).ne'
    have hP2 : 4 * ℓ_P ^ 2 ≠ 0 := by positivity
    rw [div_eq_div_iff hcs2 hP2, heq]
    calc c_mol * A * (4 * ℓ_P ^ 2)
        = A * (4 * Real.sqrt c_mol ^ 2 * ℓ_P ^ 2) := by rw [hsq]; ring
      _ = A * (2 * Real.sqrt c_mol * ℓ_P) ^ 2 := by ring

theorem added_grain_identifications_lock_product {c_mol ℓ_cs ℓ_P α : ℝ}
    (hMol : HorizonMoleculeMatchesBH c_mol ℓ_cs ℓ_P)
    (hNoise : NoiseStrengthGrainReading α ℓ_cs ℓ_P) :
    0 < c_mol ∧ 0 < α ∧ 0 < ℓ_P ∧ 8 * c_mol * α = 1 ∧
    ℓ_cs / ℓ_P = 2 * Real.sqrt c_mol := by
  obtain ⟨hcs, hP, hA⟩ := hMol
  obtain ⟨_, _, hαeq⟩ := hNoise
  have h1 := hA 1 one_pos
  unfold horizonMoleculeEntropy bekensteinHawkingEntropy at h1
  have hcs2 : ℓ_cs ^ 2 ≠ 0 := (pow_pos hcs 2).ne'
  have hP2 : 4 * ℓ_P ^ 2 ≠ 0 := by positivity
  rw [div_eq_div_iff hcs2 hP2] at h1
  have hsq_eq : ℓ_cs ^ 2 = 4 * c_mol * ℓ_P ^ 2 := by linarith
  have hc : 0 < c_mol := by
    have hcs_sq : 0 < ℓ_cs ^ 2 := sq_pos_of_pos hcs
    have hP_sq : 0 < ℓ_P ^ 2 := sq_pos_of_pos hP
    nlinarith
  have hα : 0 < α := by
    rw [hαeq]
    positivity
  have hlock : 8 * c_mol * α = 1 := by
    rw [hαeq]
    field_simp [hcs.ne']
    linarith
  have hlen : ℓ_cs = 2 * Real.sqrt c_mol * ℓ_P :=
    (horizonMoleculeMatchesBH_iff hc hcs hP).mp ⟨hcs, hP, hA⟩
  have hratio : ℓ_cs / ℓ_P = 2 * Real.sqrt c_mol := by
    rw [hlen]
    field_simp [hP.ne']
  exact ⟨hc, hα, hP, hlock, hratio⟩

theorem added_grain_identifications_contradict_small_alpha
    {c_mol ℓ_cs ℓ_P α α_max : ℝ}
    (hMol : HorizonMoleculeMatchesBH c_mol ℓ_cs ℓ_P)
    (hNoise : NoiseStrengthGrainReading α ℓ_cs ℓ_P)
    (hBound : α ≤ α_max) (hGap : 8 * c_mol * α_max < 1) : False := by
  obtain ⟨hc, _, _, hlock, _⟩ := added_grain_identifications_lock_product hMol hNoise
  have hle : 8 * c_mol * α ≤ 8 * c_mol * α_max :=
    mul_le_mul_of_nonneg_left hBound (by positivity)
  linarith

theorem added_grain_scale_windows_disjoint {c_mol ℓ_P r_min : ℝ}
    (hc : 0 < c_mol) (hP : 0 < ℓ_P) (hr : 0 ≤ r_min)
    (hGap : 4 * c_mol < r_min ^ 2) :
    ({ℓ : ℝ | HorizonMoleculeMatchesBH c_mol ℓ ℓ_P}).Nonempty ∧
    ({ℓ : ℝ | 0 < ℓ ∧ r_min * ℓ_P ≤ ℓ}).Nonempty ∧
    {ℓ : ℝ | HorizonMoleculeMatchesBH c_mol ℓ ℓ_P} ∩
      {ℓ : ℝ | 0 < ℓ ∧ r_min * ℓ_P ≤ ℓ} = ∅ := by
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨2 * Real.sqrt c_mol * ℓ_P, ?_⟩
    exact (horizonMoleculeMatchesBH_iff hc (by positivity) hP).mpr rfl
  · refine ⟨(r_min + 1) * ℓ_P, ?_, ?_⟩
    · positivity
    · nlinarith
  · ext ℓ
    simp only [mem_inter_iff, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
    intro hMol hℓ hle
    have hlen : ℓ = 2 * Real.sqrt c_mol * ℓ_P :=
      (horizonMoleculeMatchesBH_iff hc hℓ hP).mp hMol
    have hle' : r_min ≤ 2 * Real.sqrt c_mol := by
      have : r_min * ℓ_P ≤ 2 * Real.sqrt c_mol * ℓ_P := hlen ▸ hle
      nlinarith
    have hsq : r_min ^ 2 ≤ (2 * Real.sqrt c_mol) ^ 2 := by
      nlinarith
    have hsqc : (2 * Real.sqrt c_mol) ^ 2 = 4 * c_mol := by
      calc (2 * Real.sqrt c_mol) ^ 2 = 4 * Real.sqrt c_mol ^ 2 := by ring
        _ = 4 * c_mol := by rw [Real.sq_sqrt hc.le]
    linarith

theorem added_grain_identifications_falsified_of_upper_bound
    (m : Measurement) {c_mol α_max : ℝ} {T : Prop}
    (hc : 0 < c_mol)
    (hCons : m.consistentWith (Set.Iic α_max))
    (hGap : 8 * c_mol * α_max < 1)
    (hTheory : T → GrainAlphaConsistent m c_mol) :
    ¬ T := by
  refine @TestablePrediction.falsify Unit ⟨{x : ℝ | 1 ≤ 8 * c_mol * x}, m⟩ T hTheory ?_
  intro hIn
  have hval := Measurement.value_mem_interval m
  have hge : 1 ≤ 8 * c_mol * (m.value : ℝ) := hIn hval
  have hle : (m.value : ℝ) ≤ α_max := hCons hval
  have hmul : 8 * c_mol * (m.value : ℝ) ≤ 8 * c_mol * α_max :=
    mul_le_mul_of_nonneg_left hle (by positivity)
  linarith

theorem barton_grain_tension_bounds {ℓ_cs ℓ_P α : ℝ}
    (hMol : HorizonMoleculeMatchesBH barton4DMoleculeCoeff ℓ_cs ℓ_P)
    (hNoise : NoiseStrengthGrainReading α ℓ_cs ℓ_P) :
    0 < ℓ_P ∧
    (83 / 100 : ℝ) < ℓ_cs / ℓ_P ∧ ℓ_cs / ℓ_P < (84 / 100 : ℝ) ∧
    (72 / 100 : ℝ) < α ∧ α < (73 / 100 : ℝ) := by
  obtain ⟨hc, hαpos, hP, hlock, hratio⟩ := added_grain_identifications_lock_product hMol hNoise
  have hs3_pos : 0 < Real.sqrt 3 := by positivity
  have hs3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hcoeff_sq : (2 * Real.sqrt barton4DMoleculeCoeff) ^ 2 = 2 * Real.sqrt 3 / 5 := by
    calc (2 * Real.sqrt barton4DMoleculeCoeff) ^ 2
        = 4 * Real.sqrt barton4DMoleculeCoeff ^ 2 := by ring
      _ = 4 * barton4DMoleculeCoeff := by rw [Real.sq_sqrt hc.le]
      _ = 2 * Real.sqrt 3 / 5 := by unfold barton4DMoleculeCoeff; ring
  have hratio_pos : 0 < ℓ_cs / ℓ_P := by rw [hratio]; positivity
  have hratio_sq : (ℓ_cs / ℓ_P) ^ 2 = 2 * Real.sqrt 3 / 5 := by
    rw [hratio, hcoeff_sq]
  have hr_lo : (83 / 100 : ℝ) < ℓ_cs / ℓ_P := by
    have hsq1 : ((83 / 100 : ℝ) ^ 2) ^ 2 < (2 * Real.sqrt 3 / 5) ^ 2 := by
      have : (2 * Real.sqrt 3 / 5) ^ 2 = 12 / 25 := by
        calc (2 * Real.sqrt 3 / 5) ^ 2 = 4 * Real.sqrt 3 ^ 2 / 25 := by ring
          _ = 12 / 25 := by rw [hs3_sq]; norm_num
      rw [this]
      norm_num
    have hsq2 : (83 / 100 : ℝ) ^ 2 < (ℓ_cs / ℓ_P) ^ 2 := by
      rw [hratio_sq]
      nlinarith
    nlinarith
  have hr_hi : ℓ_cs / ℓ_P < (84 / 100 : ℝ) := by
    have hsq1 : (2 * Real.sqrt 3 / 5) ^ 2 < ((84 / 100 : ℝ) ^ 2) ^ 2 := by
      have : (2 * Real.sqrt 3 / 5) ^ 2 = 12 / 25 := by
        calc (2 * Real.sqrt 3 / 5) ^ 2 = 4 * Real.sqrt 3 ^ 2 / 25 := by ring
          _ = 12 / 25 := by rw [hs3_sq]; norm_num
      rw [this]
      norm_num
    have hsq2 : (ℓ_cs / ℓ_P) ^ 2 < (84 / 100 : ℝ) ^ 2 := by
      rw [hratio_sq]
      nlinarith
    nlinarith
  have h4α : 4 * Real.sqrt 3 * α = 5 := by
    unfold barton4DMoleculeCoeff at hlock
    linarith
  have hα_sq : 48 * α ^ 2 = 25 := by
    have h1 : (4 * Real.sqrt 3 * α) ^ 2 = 25 := by rw [h4α]; norm_num
    calc 48 * α ^ 2 = 16 * Real.sqrt 3 ^ 2 * α ^ 2 := by rw [hs3_sq]; ring
      _ = (4 * Real.sqrt 3 * α) ^ 2 := by ring
      _ = 25 := h1
  have hα_lo : (72 / 100 : ℝ) < α := by nlinarith
  have hα_hi : α < (73 / 100 : ℝ) := by nlinarith
  exact ⟨hP, hr_lo, hr_hi, hα_lo, hα_hi⟩

theorem homsak_veroni_grain_tension_bounds {c_mol ℓ_cs ℓ_P α : ℝ}
    (hlo : (89 / 1000 : ℝ) ≤ c_mol) (hhi : c_mol ≤ (93 / 1000 : ℝ))
    (hMol : HorizonMoleculeMatchesBH c_mol ℓ_cs ℓ_P)
    (hNoise : NoiseStrengthGrainReading α ℓ_cs ℓ_P) :
    0 < ℓ_P ∧
    (59 / 100 : ℝ) < ℓ_cs / ℓ_P ∧ ℓ_cs / ℓ_P < (62 / 100 : ℝ) ∧
    (4 / 3 : ℝ) < α ∧ α < (3 / 2 : ℝ) := by
  obtain ⟨hc, hαpos, hP, hlock, hratio⟩ := added_grain_identifications_lock_product hMol hNoise
  have hratio_pos : 0 < ℓ_cs / ℓ_P := by rw [hratio]; positivity
  have hratio_sq : (ℓ_cs / ℓ_P) ^ 2 = 4 * c_mol := by
    rw [hratio]
    calc (2 * Real.sqrt c_mol) ^ 2 = 4 * Real.sqrt c_mol ^ 2 := by ring
      _ = 4 * c_mol := by rw [Real.sq_sqrt hc.le]
  have hr_lo : (59 / 100 : ℝ) < ℓ_cs / ℓ_P := by nlinarith
  have hr_hi : ℓ_cs / ℓ_P < (62 / 100 : ℝ) := by nlinarith
  have hα_lo : (4 / 3 : ℝ) < α := by nlinarith
  have hα_hi : α < (3 / 2 : ℝ) := by nlinarith
  exact ⟨hP, hr_lo, hr_hi, hα_lo, hα_hi⟩

theorem homsak_veroni_central_grain_bounds {ℓ_cs ℓ_P α : ℝ}
    (hMol : HorizonMoleculeMatchesBH homsakVeroniMoleculeCoeff ℓ_cs ℓ_P)
    (hNoise : NoiseStrengthGrainReading α ℓ_cs ℓ_P) :
    0 < ℓ_P ∧
    (603 / 1000 : ℝ) < ℓ_cs / ℓ_P ∧ ℓ_cs / ℓ_P < (604 / 1000 : ℝ) ∧
    α = (125 / 91 : ℝ) := by
  obtain ⟨hc, _, hP, hlock, hratio⟩ := added_grain_identifications_lock_product hMol hNoise
  have hratio_pos : 0 < ℓ_cs / ℓ_P := by rw [hratio]; positivity
  have hratio_sq : (ℓ_cs / ℓ_P) ^ 2 = 4 * (91 / 1000 : ℝ) := by
    rw [hratio]
    calc (2 * Real.sqrt homsakVeroniMoleculeCoeff) ^ 2
        = 4 * Real.sqrt homsakVeroniMoleculeCoeff ^ 2 := by ring
      _ = 4 * homsakVeroniMoleculeCoeff := by rw [Real.sq_sqrt hc.le]
      _ = 4 * (91 / 1000 : ℝ) := by unfold homsakVeroniMoleculeCoeff; ring
  have hr_lo : (603 / 1000 : ℝ) < ℓ_cs / ℓ_P := by nlinarith
  have hr_hi : ℓ_cs / ℓ_P < (604 / 1000 : ℝ) := by nlinarith
  have hα_eq : α = (125 / 91 : ℝ) := by
    unfold homsakVeroniMoleculeCoeff at hlock
    linarith
  exact ⟨hP, hr_lo, hr_hi, hα_eq⟩

theorem relaxing_either_added_assumption_restores_consistency
    {c_mol ℓ_P α_max : ℝ}
    (hc : 0 < c_mol) (hP : 0 < ℓ_P) (hα : 0 < α_max) :
    (∃ ℓ_cs α : ℝ, HorizonMoleculeMatchesBH c_mol ℓ_cs ℓ_P ∧ 0 < α ∧ α ≤ α_max) ∧
    (∃ ℓ_cs α : ℝ, NoiseStrengthGrainReading α ℓ_cs ℓ_P ∧ 0 < α ∧ α ≤ α_max) ∧
    (∃ k ℓ_cs : ℝ, 0 < k ∧ NoiseStrengthGrainReading α_max ℓ_cs ℓ_P ∧
      ∀ A : ℝ, 0 < A →
        k * horizonMoleculeEntropy c_mol A ℓ_cs = bekensteinHawkingEntropy A ℓ_P) := by
  have hsqrt_pos : 0 < Real.sqrt (2 * α_max) := by positivity
  have hsqrt_sq : Real.sqrt (2 * α_max) ^ 2 = 2 * α_max := Real.sq_sqrt (by positivity)
  have hnoise_wit : NoiseStrengthGrainReading α_max (ℓ_P / Real.sqrt (2 * α_max)) ℓ_P := by
    refine ⟨by positivity, hP, ?_⟩
    have hdiv : ℓ_P / (ℓ_P / Real.sqrt (2 * α_max)) = Real.sqrt (2 * α_max) := by
      field_simp [hP.ne', hsqrt_pos.ne']
    rw [hdiv, hsqrt_sq]
    ring
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨2 * Real.sqrt c_mol * ℓ_P, α_max, ?_, hα, le_rfl⟩
    exact (horizonMoleculeMatchesBH_iff hc (by positivity) hP).mpr rfl
  · exact ⟨ℓ_P / Real.sqrt (2 * α_max), α_max, hnoise_wit, hα, le_rfl⟩
  · refine ⟨1 / (8 * c_mol * α_max), ℓ_P / Real.sqrt (2 * α_max), by positivity, hnoise_wit, ?_⟩
    intro A _
    unfold horizonMoleculeEntropy bekensteinHawkingEntropy
    have hℓ_sq : (ℓ_P / Real.sqrt (2 * α_max)) ^ 2 = ℓ_P ^ 2 / (2 * α_max) := by
      rw [div_pow, hsqrt_sq]
    rw [hℓ_sq]
    field_simp [hc.ne', hα.ne', hP.ne']
    ring

theorem added_grain_identifications_sharpness_witness :
    0 < Real.sqrt 2 ∧
    HorizonMoleculeMatchesBH (1 / 8) (1 / Real.sqrt 2) 1 ∧
    NoiseStrengthGrainReading 1 (1 / Real.sqrt 2) 1 ∧
    8 * ((1 / 8 : ℝ)) * (1 : ℝ) = 1 ∧
    (0 : ℚ) < grainAlphaWitnessMeasurement.uncertainty ∧
    GrainAlphaConsistent grainAlphaWitnessMeasurement (1 / 8) := by
  have hs2_pos : 0 < Real.sqrt 2 := by positivity
  have hs2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  refine ⟨hs2_pos, ?_, ?_, by norm_num, ?_, ?_⟩
  · refine ⟨by positivity, one_pos, fun A _ => ?_⟩
    unfold horizonMoleculeEntropy bekensteinHawkingEntropy
    rw [div_pow, one_pow, hs2_sq]
    ring
  · refine ⟨by positivity, one_pos, ?_⟩
    rw [one_div_one_div, hs2_sq]
    norm_num
  · norm_num [grainAlphaWitnessMeasurement]
  · intro x hx
    rw [Measurement.interval, Set.mem_Icc] at hx
    simp only [grainAlphaWitnessMeasurement] at hx
    norm_num at hx
    change 1 ≤ 8 * (1 / 8 : ℝ) * x
    linarith

end GrainScaleTension

section LorentzInvariantCausalSetAndQCA

def BCCPhotonPairLinearLIVConsistent : Prop :=
  @TestablePrediction.isConsistent Unit
    ⟨Set.Iic (bccPhotonPairDiagonalEqg1GeV / 10 ^ 18), eqg_lower_bound_linear⟩

def grainSprinklingDensity (ℓ_cs : ℝ) : ℝ≥0 :=
  Real.toNNReal (ℓ_cs ^ (-4 : ℤ))

theorem bccPhotonPair_diagonal_scale_lt_lhaaso_and_refuted :
    lhaasoEqg1GeV = (eqg_lower_bound_linear.value : ℝ) * 10 ^ 18 ∧
    (3 / 2 : ℝ) * bccPhotonPairDiagonalEqg1GeV <
      (eqg_lower_bound_linear.value : ℝ) * 10 ^ 18 ∧
    ¬ BCCPhotonPairLinearLIVConsistent ∧
    (∀ T : Prop, (T → BCCPhotonPairLinearLIVConsistent) → ¬ T) ∧
    (∀ E H₀ : ℝ, 0 < E → 0 < H₀ →
      (3 / 2 : ℝ) * livCosmologicalLag 1 E lhaasoEqg1GeV H₀ grb221009aRedshift <
        livCosmologicalLag 1 E bccPhotonPairDiagonalEqg1GeV H₀ grb221009aRedshift) := by
  have hlh : lhaasoEqg1GeV = (eqg_lower_bound_linear.value : ℝ) * 10 ^ 18 := by
    unfold lhaasoEqg1GeV eqg_lower_bound_linear
    norm_num
  have hbcc_pos : 0 < bccPhotonPairDiagonalEqg1GeV := by
    unfold bccPhotonPairDiagonalEqg1GeV planckEnergyGeV
    positivity
  have hbcc_sq : bccPhotonPairDiagonalEqg1GeV ^ 2 = 27 * planckEnergyGeV ^ 2 := by
    unfold bccPhotonPairDiagonalEqg1GeV
    calc (3 * Real.sqrt 3 * planckEnergyGeV) ^ 2
        = 9 * Real.sqrt 3 ^ 2 * planckEnergyGeV ^ 2 := by ring
      _ = 27 * planckEnergyGeV ^ 2 := by rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; ring
  have hlt : (3 / 2 : ℝ) * bccPhotonPairDiagonalEqg1GeV <
      (eqg_lower_bound_linear.value : ℝ) * 10 ^ 18 := by
    have hsq : ((3 / 2 : ℝ) * bccPhotonPairDiagonalEqg1GeV) ^ 2 <
        ((eqg_lower_bound_linear.value : ℝ) * 10 ^ 18) ^ 2 := by
      rw [mul_pow, hbcc_sq]
      unfold planckEnergyGeV eqg_lower_bound_linear
      norm_num
    have hrhs_pos : 0 < (eqg_lower_bound_linear.value : ℝ) * 10 ^ 18 := by
      unfold eqg_lower_bound_linear
      norm_num
    nlinarith
  have hnot : ¬ BCCPhotonPairLinearLIVConsistent := by
    intro hcons
    have h100 : (eqg_lower_bound_linear.value : ℝ) ≤ bccPhotonPairDiagonalEqg1GeV / 10 ^ 18 :=
      hcons (Measurement.value_mem_interval eqg_lower_bound_linear)
    have h100' : (eqg_lower_bound_linear.value : ℝ) * 10 ^ 18 ≤ bccPhotonPairDiagonalEqg1GeV := by
      have hp : (0 : ℝ) < 10 ^ 18 := by positivity
      rwa [le_div_iff₀ hp] at h100
    linarith
  refine ⟨hlh, hlt, hnot, ?_, ?_⟩
  · intro T hT
    exact @TestablePrediction.falsify Unit
      ⟨Set.Iic (bccPhotonPairDiagonalEqg1GeV / 10 ^ 18), eqg_lower_bound_linear⟩ T hT hnot
  · intro E H₀ hE hH₀
    exact linear_lag_photon_pair_diagonal_gt_lhaaso_limit E H₀ hE hH₀

theorem parity_symmetric_quadratic_qca_survives_lhaaso {E H₀ : ℝ}
    (hE : 0 < E) (hH₀ : 0 < H₀) :
    (53080000 : ℝ) ^ 2 *
        livCosmologicalLag 2 E productCosDiagonalDerivedEqg2GeV H₀ grb221009aRedshift <
      livCosmologicalLag 2 E lhaasoEqg2GeV H₀ grb221009aRedshift ∧
    (5 * 10 ^ 14 : ℝ) *
        livCosmologicalLag 2 13000 productCosDiagonalDerivedEqg2GeV H₀ grb221009aRedshift <
      livCosmologicalLag 1 13000 bccPhotonPairDiagonalEqg1GeV H₀ grb221009aRedshift := by
  have h := photon_pair_and_product_cos_diagonal_lags E H₀ hE hH₀
  exact ⟨h.2.1, h.2.2⟩

theorem lorentz_invariant_poisson_causal_set_evades_grain_tension {ℓ_cs : ℝ}
    (hℓ : 0 < ℓ_cs) :
    (grainSprinklingDensity ℓ_cs : ℝ) = 1 / ℓ_cs ^ 4 ∧
    0 < grainSprinklingDensity ℓ_cs ∧
    countingMeasureLaw (grainSprinklingDensity ℓ_cs) ≠
      Measure.dirac (0 : Measure Spacetime) ∧
    ∀ Λ : RestrictedLorentzGroup,
      (countingMeasureLaw (grainSprinklingDensity ℓ_cs)).map
          (fun ν : Measure Spacetime => ν.map (lorentzEuclidean Λ)) =
        countingMeasureLaw (grainSprinklingDensity ℓ_cs) := by
  have hcoe : (grainSprinklingDensity ℓ_cs : ℝ) = 1 / ℓ_cs ^ 4 := by
    unfold grainSprinklingDensity
    rw [Real.coe_toNNReal _ (by positivity), zpow_neg, zpow_ofNat, one_div]
  have hρpos : 0 < grainSprinklingDensity ℓ_cs := by
    rw [← NNReal.coe_pos, hcoe]
    positivity
  exact ⟨hcoe, hρpos, countingMeasureLaw_ne_dirac_zero _ hρpos,
    fun Λ => countingMeasureLaw_lorentz _ Λ⟩

theorem poisson_counting_noise_at_any_grain_scale {X : Type*} [MeasurableSpace X]
    {ℓ_cs : ℝ} (hℓ : 0 < ℓ_cs) (volume : Measure X)
    [IsFiniteMeasure volume] [NeZero volume]
    {A : Set X} (hA : MeasurableSet A) (hpos : 0 < volume.real A) :
    Var[noisePerVolume (grainSprinklingDensity ℓ_cs) volume A;
        finiteVolumeLaw (grainSprinklingDensity ℓ_cs) volume] =
      1 / (ℓ_cs ^ 4 * volume.real A) := by
  have hcoe := (lorentz_invariant_poisson_causal_set_evades_grain_tension hℓ).1
  rw [variance_noisePerVolume _ volume hA hpos.ne', hcoe, div_div]

theorem concrete_subplanck_and_superplanck_sprinkling_witnesses :
    (countingMeasureLaw (grainSprinklingDensity (603 / 1000)) ≠
      Measure.dirac (0 : Measure Spacetime) ∧
    ∀ Λ : RestrictedLorentzGroup,
      (countingMeasureLaw (grainSprinklingDensity (603 / 1000))).map
          (fun ν : Measure Spacetime => ν.map (lorentzEuclidean Λ)) =
        countingMeasureLaw (grainSprinklingDensity (603 / 1000))) ∧
    (countingMeasureLaw (grainSprinklingDensity 15) ≠
      Measure.dirac (0 : Measure Spacetime) ∧
    ∀ Λ : RestrictedLorentzGroup,
      (countingMeasureLaw (grainSprinklingDensity 15)).map
          (fun ν : Measure Spacetime => ν.map (lorentzEuclidean Λ)) =
        countingMeasureLaw (grainSprinklingDensity 15)) := by
  have h1 := lorentz_invariant_poisson_causal_set_evades_grain_tension
    (show (0 : ℝ) < 603 / 1000 by norm_num)
  have h2 := lorentz_invariant_poisson_causal_set_evades_grain_tension
    (show (0 : ℝ) < 15 by norm_num)
  exact ⟨⟨h1.2.2.1, h1.2.2.2⟩, ⟨h2.2.2.1, h2.2.2.2⟩⟩

end LorentzInvariantCausalSetAndQCA

section EverpresentLambdaScalingKinematics

def everpresentLambdaScale (α V : ℝ) : ℝ :=
  8 * Real.pi * α / Real.sqrt V

def everpresentDiscreteScale (α ℓ_cs N : ℝ) : ℝ :=
  (8 * Real.pi * α / ℓ_cs ^ 2) / Real.sqrt N

def poissonLambdaNoise {X : Type*} [MeasurableSpace X] (α : ℝ) (ρ : ℝ≥0)
    (volume : Measure X) (A : Set X) (ω : ℕ × (ℕ → X)) : ℝ :=
  (8 * Real.pi * α / Real.sqrt (ρ : ℝ)) * noisePerVolume ρ volume A ω

def powerLawHubble (p t : ℝ) : ℝ :=
  p / t

def pastFourVolume (c_V t : ℝ) : ℝ :=
  c_V * t ^ 4

theorem everpresentDiscreteScale_grain_cancellation (α : ℝ) {ℓ_cs V : ℝ}
    (hℓ : 0 < ℓ_cs) (hV : 0 < V) :
    everpresentDiscreteScale α ℓ_cs (V / ℓ_cs ^ 4) = everpresentLambdaScale α V := by
  unfold everpresentDiscreteScale everpresentLambdaScale
  rw [Real.sqrt_div hV.le, show ℓ_cs ^ 4 = (ℓ_cs ^ 2) ^ 2 by ring,
    Real.sqrt_sq (sq_nonneg ℓ_cs)]
  have h2 : ℓ_cs ^ 2 ≠ 0 := (pow_pos hℓ 2).ne'
  have hsV : Real.sqrt V ≠ 0 := (Real.sqrt_pos.2 hV).ne'
  field_simp [h2, hsV]

theorem poissonLambdaNoise_mean_var_cov {X : Type*} [MeasurableSpace X]
    (α : ℝ) {ρ : ℝ≥0} (hρ : 0 < ρ) (volume : Measure X)
    [IsFiniteMeasure volume] [NeZero volume]
    {A B : Set X} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hAB : A ⊆ B) (hpos : 0 < volume.real A) :
    0 < volume.real B ∧
    (∫ ω, poissonLambdaNoise α ρ volume A ω ∂finiteVolumeLaw ρ volume = 0) ∧
    Var[poissonLambdaNoise α ρ volume A; finiteVolumeLaw ρ volume] =
      everpresentLambdaScale α (volume.real A) ^ 2 ∧
    cov[poissonLambdaNoise α ρ volume A, poissonLambdaNoise α ρ volume B;
        finiteVolumeLaw ρ volume] =
      (8 * Real.pi * α) ^ 2 / volume.real B := by
  have hBpos : 0 < volume.real B := lt_of_lt_of_le hpos (measureReal_mono hAB)
  have hρr : (0 : ℝ) < (ρ : ℝ) := NNReal.coe_pos.2 hρ
  have hsρ_sq : Real.sqrt (ρ : ℝ) ^ 2 = (ρ : ℝ) := Real.sq_sqrt hρr.le
  have hsA_sq : Real.sqrt (volume.real A) ^ 2 = volume.real A := Real.sq_sqrt hpos.le
  refine ⟨hBpos, ?_, ?_, ?_⟩
  · unfold poissonLambdaNoise
    rw [integral_const_mul, integral_noisePerVolume ρ volume hA, mul_zero]
  · unfold poissonLambdaNoise everpresentLambdaScale
    rw [variance_const_mul, variance_noisePerVolume ρ volume hA hpos.ne',
      div_pow, div_pow, hsρ_sq, hsA_sq]
    field_simp [hρr.ne', hpos.ne']
  · unfold poissonLambdaNoise
    rw [covariance_const_mul_left, covariance_const_mul_right,
      covariance_noisePerVolume_of_subset ρ volume hA hB hAB hpos.ne']
    have hsq : (8 * Real.pi * α / Real.sqrt (ρ : ℝ)) *
        (8 * Real.pi * α / Real.sqrt (ρ : ℝ)) = (8 * Real.pi * α) ^ 2 / (ρ : ℝ) := by
      rw [← sq, div_pow, hsρ_sq]
    rw [← mul_assoc, hsq]
    field_simp [hρr.ne', hBpos.ne']

theorem everpresent_gaussian_persistence_independent_of_alpha
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {L₁ L₂ : Ω → ℝ} {α V₁ V₂ ε : ℝ}
    (hα : α ≠ 0) (hV₁ : 0 < V₁) (hV : V₁ < V₂) (hε : 0 ≤ ε)
    (hG : HasGaussianLaw (fun ω => (L₁ ω, L₂ ω)) P)
    (m₁ : ∫ ω, L₁ ω ∂P = 0) (m₂ : ∫ ω, L₂ ω ∂P = 0)
    (hvar₁ : Var[L₁; P] = everpresentLambdaScale α V₁ ^ 2)
    (hvar₂ : Var[L₂; P] = everpresentLambdaScale α V₂ ^ 2)
    (hcov : cov[L₁, L₂; P] = (8 * Real.pi * α) ^ 2 / V₂) :
    0 < V₂ / V₁ - 1 ∧
    0 < Real.sqrt (V₂ / V₁ - 1) ∧
    P {ω | |L₁ ω - L₂ ω| ≤ ε * |L₂ ω|} =
      ENNReal.ofReal (2 / Real.pi * Real.arctan (ε / Real.sqrt (V₂ / V₁ - 1))) := by
  have hV₂ : 0 < V₂ := hV₁.trans hV
  have hsub : 0 < V₂ / V₁ - 1 := sub_pos.2 ((one_lt_div hV₁).2 hV)
  have hsqrt : 0 < Real.sqrt (V₂ / V₁ - 1) := Real.sqrt_pos.2 hsub
  have hc : 0 < (8 * Real.pi * α) ^ 2 := by
    have hpi : 0 < Real.pi := Real.pi_pos
    have hne : 8 * Real.pi * α ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) hpi.ne') hα
    exact sq_pos_of_ne_zero hne
  have hv1 : Var[L₁; P] = (8 * Real.pi * α) ^ 2 / V₁ := by
    rw [hvar₁, everpresentLambdaScale, div_pow, Real.sq_sqrt hV₁.le]
  have hv2 : Var[L₂; P] = (8 * Real.pi * α) ^ 2 / V₂ := by
    rw [hvar₂, everpresentLambdaScale, div_pow, Real.sq_sqrt hV₂.le]
  exact ⟨hsub, hsqrt, noise_persistence hc hV₁ hV hε hG m₁ m₂ hv1 hv2 hcov⟩

theorem everpresent_tracking_ratio_time_invariant (α : ℝ) {c_V p t : ℝ}
    (hcV : 0 < c_V) (hp : p ≠ 0) (ht : 0 < t) :
    powerLawHubble p t ≠ 0 ∧
    0 < Real.sqrt c_V ∧
    everpresentLambdaScale α (pastFourVolume c_V t) / powerLawHubble p t ^ 2 =
      8 * Real.pi * α / (p ^ 2 * Real.sqrt c_V) := by
  have hH : powerLawHubble p t ≠ 0 := div_ne_zero hp ht.ne'
  have hsV : 0 < Real.sqrt c_V := Real.sqrt_pos.2 hcV
  refine ⟨hH, hsV, ?_⟩
  unfold everpresentLambdaScale pastFourVolume powerLawHubble
  rw [Real.sqrt_mul hcV.le, show t ^ 4 = (t ^ 2) ^ 2 by ring, Real.sqrt_sq (sq_nonneg t)]
  field_simp [hp, ht.ne', hsV.ne']

theorem everpresentLambdaScale_strictAnti_and_tendsto_zero {α : ℝ} (hα : 0 < α) :
    (∀ {V₁ V₂ : ℝ}, 0 < V₁ → V₁ < V₂ →
      everpresentLambdaScale α V₂ < everpresentLambdaScale α V₁) ∧
    Tendsto (everpresentLambdaScale α) atTop (nhds 0) := by
  have hnum : 0 < 8 * Real.pi * α := by
    have hpi : 0 < Real.pi := Real.pi_pos
    positivity
  constructor
  · intro V₁ V₂ hV₁ hlt
    unfold everpresentLambdaScale
    exact div_lt_div_of_pos_left hnum (Real.sqrt_pos.2 hV₁) (Real.sqrt_lt_sqrt hV₁.le hlt)
  · unfold everpresentLambdaScale
    have hsqrt_top : Tendsto Real.sqrt atTop atTop := by
      rw [tendsto_atTop_atTop]
      intro b
      refine ⟨max b 0 ^ 2, fun x hx => ?_⟩
      calc b ≤ max b 0 := le_max_left b 0
        _ = Real.sqrt (max b 0 ^ 2) := (Real.sqrt_sq (le_max_right b 0)).symm
        _ ≤ Real.sqrt x := Real.sqrt_le_sqrt hx
    exact tendsto_const_nhds.div_atTop hsqrt_top

end EverpresentLambdaScalingKinematics

section EverpresentLambdaModel2Kinematics

def model2OmegaDE (ωHat : ℝ → ℝ) (a : ℝ) : ℝ :=
  Real.tanh (ωHat (Real.log a))

def model2EmSq (a_eq : ℝ) (ωHat : ℝ → ℝ) (a : ℝ) : ℝ :=
  (a ^ (-3 : ℤ) + a_eq * a ^ (-4 : ℤ)) / (1 - model2OmegaDE ωHat a)

def model2HubbleSqRatio (a_eq : ℝ) (ωHat : ℝ → ℝ) (a : ℝ) : ℝ :=
  model2EmSq a_eq ωHat a / model2EmSq a_eq ωHat 1

def model2PresentMatterFraction (a_eq : ℝ) (ωHat : ℝ → ℝ) : ℝ :=
  (1 - Real.tanh (ωHat 0)) / (1 + a_eq)

def flatLCDMHubbleSqRatio (a_eq Ωm0 a : ℝ) : ℝ :=
  Ωm0 * (a ^ (-3 : ℤ) + a_eq * a ^ (-4 : ℤ)) + (1 - Ωm0 * (1 + a_eq))

def model2LogEmSq (a_eq : ℝ) (ωHat : ℝ → ℝ) (v : ℝ) : ℝ :=
  Real.log (model2EmSq a_eq ωHat (Real.exp v))

def model2Deceleration (a_eq : ℝ) (ωHat : ℝ → ℝ) (u dω : ℝ) : ℝ :=
  1 / 2 + a_eq / (2 * (Real.exp u + a_eq)) - (1 + Real.tanh (ωHat u)) * dω / 2

def model2CovKernel (α μ u₁ u₂ : ℝ) : ℝ :=
  α ^ 2 * Real.exp (-(μ * (u₁ - u₂) ^ 2) / 2)

private lemma tanh_bounds (x : ℝ) : -1 < Real.tanh x ∧ Real.tanh x < 1 := by
  rw [Real.tanh_eq_sinh_div_cosh]
  have hc : 0 < Real.cosh x := Real.cosh_pos x
  have h1 : Real.sinh x < Real.cosh x := by
    rw [Real.sinh_eq, Real.cosh_eq]
    linarith [Real.exp_pos (-x)]
  have h2 : -Real.cosh x < Real.sinh x := by
    rw [Real.sinh_eq, Real.cosh_eq]
    linarith [Real.exp_pos x]
  exact ⟨(lt_div_iff₀ hc).2 (by linarith), (div_lt_iff₀ hc).2 (by linarith)⟩

private lemma hasDerivAt_tanh_real (x : ℝ) :
    HasDerivAt Real.tanh (1 / Real.cosh x ^ 2) x := by
  have h : HasDerivAt (fun y => Real.sinh y / Real.cosh y)
      ((Real.cosh x * Real.cosh x - Real.sinh x * Real.sinh x) / Real.cosh x ^ 2) x :=
    (Real.hasDerivAt_sinh x).div (Real.hasDerivAt_cosh x) (Real.cosh_pos x).ne'
  have heq : (fun y => Real.sinh y / Real.cosh y) = Real.tanh := by
    funext y
    exact (Real.tanh_eq_sinh_div_cosh y).symm
  rw [heq] at h
  have hnum : Real.cosh x * Real.cosh x - Real.sinh x * Real.sinh x = 1 := by
    simpa [sq] using Real.cosh_sq_sub_sinh_sq x
  rwa [hnum] at h

private lemma one_div_cosh_sq_eq_one_sub_tanh_sq (x : ℝ) :
    1 / Real.cosh x ^ 2 = (1 - Real.tanh x) * (1 + Real.tanh x) := by
  rw [Real.tanh_eq_sinh_div_cosh]
  have hc : Real.cosh x ≠ 0 := (Real.cosh_pos x).ne'
  have hcs : Real.cosh x ^ 2 - Real.sinh x ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq x
  field_simp [hc]
  linarith

theorem model2_strictly_pos_and_matter_fraction_bounds {a_eq a : ℝ}
    (haeq : 0 ≤ a_eq) (ha : 0 < a) (ωHat : ℝ → ℝ) :
    (-1 < model2OmegaDE ωHat a ∧ model2OmegaDE ωHat a < 1) ∧
    0 < model2EmSq a_eq ωHat a ∧
    (0 < model2PresentMatterFraction a_eq ωHat ∧
      model2PresentMatterFraction a_eq ωHat < 2 / (1 + a_eq)) ∧
    model2PresentMatterFraction a_eq ωHat * (1 + a_eq) + model2OmegaDE ωHat 1 = 1 := by
  have ht := tanh_bounds (ωHat (Real.log a))
  have ht0 := tanh_bounds (ωHat 0)
  have h1a : 0 < 1 + a_eq := by linarith
  refine ⟨ht, ?_, ⟨?_, ?_⟩, ?_⟩
  · unfold model2EmSq model2OmegaDE
    have hnum : 0 < a ^ (-3 : ℤ) + a_eq * a ^ (-4 : ℤ) := by positivity
    have hden : 0 < 1 - Real.tanh (ωHat (Real.log a)) := by linarith [ht.2]
    exact div_pos hnum hden
  · unfold model2PresentMatterFraction
    exact div_pos (by linarith [ht0.2]) h1a
  · unfold model2PresentMatterFraction
    exact div_lt_div_of_pos_right (by linarith [ht0.1]) h1a
  · unfold model2PresentMatterFraction model2OmegaDE
    rw [Real.log_one]
    field_simp [h1a.ne']
    ring

theorem model2_matter_fraction_exceeds_one_witness :
    1 < model2PresentMatterFraction 0 (fun _ => -1) ∧
    model2PresentMatterFraction 0 (fun _ => -1) < 2 := by
  unfold model2PresentMatterFraction
  rw [add_zero, div_one]
  have ht := tanh_bounds (-1)
  have hneg : Real.tanh (-1) < 0 := by
    rw [Real.tanh_eq_sinh_div_cosh]
    have hc : 0 < Real.cosh (-1) := Real.cosh_pos (-1)
    have hs : Real.sinh (-1) < 0 := by
      rw [Real.sinh_eq]
      have h1 : Real.exp (-1) < Real.exp 1 := Real.exp_lt_exp.2 (by norm_num)
      linarith
    exact div_neg_of_neg_of_pos hs hc
  exact ⟨by linarith, by linarith [ht.1]⟩

theorem model2_constant_realization_eq_eds_gt_lcdm {a_eq c a Ωm0 : ℝ}
    (haeq : 0 ≤ a_eq) (ha0 : 0 < a) (ha1 : a < 1)
    (hΩΛ : Ωm0 * (1 + a_eq) < 1) :
    model2HubbleSqRatio a_eq (fun _ => c) a =
      (a ^ (-3 : ℤ) + a_eq * a ^ (-4 : ℤ)) / (1 + a_eq) ∧
    flatLCDMHubbleSqRatio a_eq Ωm0 a < model2HubbleSqRatio a_eq (fun _ => c) a ∧
    model2HubbleSqRatio a_eq (fun _ => c) a ≠ flatLCDMHubbleSqRatio a_eq Ωm0 a := by
  have ht := tanh_bounds c
  have hden : 1 - Real.tanh c ≠ 0 := by linarith [ht.2]
  have h1a : 0 < 1 + a_eq := by linarith
  have heds : model2HubbleSqRatio a_eq (fun _ => c) a =
      (a ^ (-3 : ℤ) + a_eq * a ^ (-4 : ℤ)) / (1 + a_eq) := by
    unfold model2HubbleSqRatio model2EmSq model2OmegaDE
    simp only [one_zpow, mul_one]
    field_simp [hden, h1a.ne']
  have ha3 : 1 < a ^ (-3 : ℤ) := by
    rw [zpow_neg, zpow_ofNat, one_lt_inv₀ (pow_pos ha0 3)]
    nlinarith [sq_pos_of_pos ha0]
  have ha4 : 1 < a ^ (-4 : ℤ) := by
    rw [zpow_neg, zpow_ofNat, one_lt_inv₀ (pow_pos ha0 4)]
    have ha3' : a ^ 3 < 1 := by nlinarith [sq_pos_of_pos ha0]
    nlinarith [pow_pos ha0 3]
  have hf_gt_one : 1 < (a ^ (-3 : ℤ) + a_eq * a ^ (-4 : ℤ)) / (1 + a_eq) := by
    rw [one_lt_div h1a]
    nlinarith
  have hgt : flatLCDMHubbleSqRatio a_eq Ωm0 a < model2HubbleSqRatio a_eq (fun _ => c) a := by
    rw [heds]
    unfold flatLCDMHubbleSqRatio
    set f := (a ^ (-3 : ℤ) + a_eq * a ^ (-4 : ℤ)) / (1 + a_eq)
    have hmul : a ^ (-3 : ℤ) + a_eq * a ^ (-4 : ℤ) = (1 + a_eq) * f := by
      dsimp [f]
      field_simp [h1a.ne']
    rw [hmul]
    nlinarith
  exact ⟨heds, hgt, ne_of_gt hgt⟩

theorem model2_log_emSq_deriv_and_deceleration {a_eq : ℝ} (haeq : 0 ≤ a_eq)
    {ωHat : ℝ → ℝ} {u dω : ℝ} (hd : HasDerivAt ωHat dω u) :
    (∀ v : ℝ, 0 < model2EmSq a_eq ωHat (Real.exp v)) ∧
    HasDerivAt (model2LogEmSq a_eq ωHat)
      (-3 - a_eq / (Real.exp u + a_eq) + (1 + Real.tanh (ωHat u)) * dω) u ∧
    -1 - (-3 - a_eq / (Real.exp u + a_eq) + (1 + Real.tanh (ωHat u)) * dω) / 2 =
      model2Deceleration a_eq ωHat u dω ∧
    (model2Deceleration a_eq ωHat u dω < 0 ↔
      1 + a_eq / (Real.exp u + a_eq) < (1 + Real.tanh (ωHat u)) * dω) ∧
    (model2Deceleration a_eq ωHat u dω < 0 → (1 / 2 : ℝ) < dω) := by
  have hpos_all : ∀ v : ℝ, 0 < model2EmSq a_eq ωHat (Real.exp v) := fun v =>
    (model2_strictly_pos_and_matter_fraction_bounds haeq (Real.exp_pos v) ωHat).2.1
  have hlog_eq : model2LogEmSq a_eq ωHat =
      fun v => Real.log (Real.exp v + a_eq) + (-4 * v) - Real.log (1 - Real.tanh (ωHat v)) := by
    funext v
    unfold model2LogEmSq model2EmSq model2OmegaDE
    rw [Real.log_exp]
    have hnum_eq : Real.exp v ^ (-3 : ℤ) + a_eq * Real.exp v ^ (-4 : ℤ) =
        (Real.exp v + a_eq) * Real.exp (-4 * v) := by
      have he3 : Real.exp v ^ (-3 : ℤ) = Real.exp (-3 * v) := by
        rw [zpow_neg, zpow_ofNat, ← Real.exp_natCast_mul, ← Real.exp_neg]
        congr 1; push_cast; ring
      have he4 : Real.exp v ^ (-4 : ℤ) = Real.exp (-4 * v) := by
        rw [zpow_neg, zpow_ofNat, ← Real.exp_natCast_mul, ← Real.exp_neg]
        congr 1; push_cast; ring
      rw [he3, he4, add_mul, ← Real.exp_add]
      congr 1
      congr 1
      ring
    have h1 : Real.exp v + a_eq ≠ 0 := (add_pos_of_pos_of_nonneg (Real.exp_pos v) haeq).ne'
    have h2 : Real.exp (-4 * v) ≠ 0 := (Real.exp_pos _).ne'
    have h3 : 1 - Real.tanh (ωHat v) ≠ 0 := by linarith [(tanh_bounds (ωHat v)).2]
    rw [hnum_eq, Real.log_div (mul_ne_zero h1 h2) h3, Real.log_mul h1 h2, Real.log_exp]
  have hd1 : HasDerivAt (fun v => Real.log (Real.exp v + a_eq))
      (Real.exp u / (Real.exp u + a_eq)) u :=
    ((Real.hasDerivAt_exp u).add_const a_eq).log
      (add_pos_of_pos_of_nonneg (Real.exp_pos u) haeq).ne'
  have hd2 : HasDerivAt (fun v : ℝ => -4 * v) (-4) u := by
    simpa using (hasDerivAt_id u).const_mul (-4 : ℝ)
  have hden_ne : 1 - Real.tanh (ωHat u) ≠ 0 := by linarith [(tanh_bounds (ωHat u)).2]
  have hd3 : HasDerivAt (fun v => Real.log (1 - Real.tanh (ωHat v)))
      (-(1 / Real.cosh (ωHat u) ^ 2 * dω) / (1 - Real.tanh (ωHat u))) u := by
    have hth : HasDerivAt (fun v => Real.tanh (ωHat v))
        (1 / Real.cosh (ωHat u) ^ 2 * dω) u :=
      (hasDerivAt_tanh_real (ωHat u)).comp u hd
    have hsub : HasDerivAt (fun v => 1 - Real.tanh (ωHat v))
        (-(1 / Real.cosh (ωHat u) ^ 2 * dω)) u := by
      have h0 := (hasDerivAt_const u (1 : ℝ)).sub hth
      rwa [zero_sub] at h0
    exact hsub.log hden_ne
  have hderiv : HasDerivAt (model2LogEmSq a_eq ωHat)
      (-3 - a_eq / (Real.exp u + a_eq) + (1 + Real.tanh (ωHat u)) * dω) u := by
    rw [hlog_eq]
    have hsum := (hd1.add hd2).sub hd3
    have hval : Real.exp u / (Real.exp u + a_eq) + -4 -
        -(1 / Real.cosh (ωHat u) ^ 2 * dω) / (1 - Real.tanh (ωHat u)) =
        -3 - a_eq / (Real.exp u + a_eq) + (1 + Real.tanh (ωHat u)) * dω := by
      rw [one_div_cosh_sq_eq_one_sub_tanh_sq]
      have hpa : Real.exp u + a_eq ≠ 0 :=
        (add_pos_of_pos_of_nonneg (Real.exp_pos u) haeq).ne'
      field_simp [hpa, hden_ne]
      ring
    rwa [hval] at hsum
  have hhalf : a_eq / (2 * (Real.exp u + a_eq)) = (a_eq / (Real.exp u + a_eq)) / 2 := by
    rw [div_div, mul_comm]
  have hdec_eq : -1 - (-3 - a_eq / (Real.exp u + a_eq) + (1 + Real.tanh (ωHat u)) * dω) / 2 =
      model2Deceleration a_eq ωHat u dω := by
    unfold model2Deceleration
    rw [hhalf]
    ring
  have hiff : model2Deceleration a_eq ωHat u dω < 0 ↔
      1 + a_eq / (Real.exp u + a_eq) < (1 + Real.tanh (ωHat u)) * dω := by
    unfold model2Deceleration
    rw [hhalf]
    constructor <;> intro h <;> linarith
  have hslope : model2Deceleration a_eq ωHat u dω < 0 → (1 / 2 : ℝ) < dω := by
    intro hq
    have h1 := hiff.mp hq
    have hrad : 0 ≤ a_eq / (Real.exp u + a_eq) :=
      div_nonneg haeq (add_pos_of_pos_of_nonneg (Real.exp_pos u) haeq).le
    have h2 : 1 < (1 + Real.tanh (ωHat u)) * dω := by linarith
    have ht := tanh_bounds (ωHat u)
    nlinarith
  exact ⟨hpos_all, hderiv, hdec_eq, hiff, hslope⟩

theorem model2_late_time_deceleration_iff {ωHat : ℝ → ℝ} {u dω : ℝ}
    (hd : HasDerivAt ωHat dω u) :
    (∀ v : ℝ, 0 < model2EmSq 0 ωHat (Real.exp v)) ∧
    HasDerivAt (model2LogEmSq 0 ωHat)
      (-3 + (1 + Real.tanh (ωHat u)) * dω) u ∧
    model2Deceleration 0 ωHat u dω = 1 / 2 - (1 + Real.tanh (ωHat u)) * dω / 2 ∧
    (model2Deceleration 0 ωHat u dω < 0 ↔ 1 < (1 + Real.tanh (ωHat u)) * dω) ∧
    (1 < (1 + Real.tanh (ωHat u)) * dω → (1 / 2 : ℝ) < dω) := by
  obtain ⟨hpos, hderiv, _, hiff, hslope⟩ := model2_log_emSq_deriv_and_deceleration (le_refl 0) hd
  simp only [zero_div, sub_zero, add_zero] at hderiv hiff
  have hdec : model2Deceleration 0 ωHat u dω = 1 / 2 - (1 + Real.tanh (ωHat u)) * dω / 2 := by
    unfold model2Deceleration
    simp only [zero_div, add_zero]
  exact ⟨hpos, hderiv, hdec, hiff, fun h => hslope (hiff.mpr h)⟩

theorem model2_accel_and_decel_witnesses :
    (HasDerivAt (fun u : ℝ => 2 * u) 2 0 ∧
      model2Deceleration 0 (fun u : ℝ => 2 * u) 0 2 = -(1 / 2) ∧
      model2Deceleration 0 (fun u : ℝ => 2 * u) 0 2 < 0) ∧
    model2Deceleration 0 (fun u : ℝ => u) 0 1 = 0 ∧
    model2Deceleration 0 (fun _ : ℝ => (1 : ℝ)) 0 0 = 1 / 2 := by
  have hd : HasDerivAt (fun u : ℝ => 2 * u) 2 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_mul (2 : ℝ)
  refine ⟨⟨hd, ?_, ?_⟩, ?_, ?_⟩
  · unfold model2Deceleration
    simp only [mul_zero, Real.tanh_zero, zero_div, add_zero]
    norm_num
  · unfold model2Deceleration
    simp only [mul_zero, Real.tanh_zero, zero_div, add_zero]
    norm_num
  · unfold model2Deceleration
    simp only [Real.tanh_zero, zero_div, add_zero]
    norm_num
  · unfold model2Deceleration
    simp only [zero_div, add_zero, mul_zero, sub_zero]

theorem model2CovKernel_properties {α μ : ℝ} (hα : α ≠ 0) (hμ : 0 < μ) :
    (∀ u₁ u₂ δ : ℝ, model2CovKernel α μ (u₁ + δ) (u₂ + δ) = model2CovKernel α μ u₁ u₂) ∧
    (∀ u₁ u₂ : ℝ, model2CovKernel α μ u₁ u₂ = model2CovKernel α μ u₂ u₁) ∧
    (∀ u : ℝ, model2CovKernel α μ u u = α ^ 2) ∧
    (∀ u₁ u₂ : ℝ, 0 < model2CovKernel α μ u₁ u₂ ∧ model2CovKernel α μ u₁ u₂ ≤ α ^ 2) ∧
    (∀ u₁ u₂ : ℝ, u₁ ≠ u₂ →
      0 < model2CovKernel α μ u₁ u₁ * model2CovKernel α μ u₂ u₂ -
        model2CovKernel α μ u₁ u₂ ^ 2) ∧
    Tendsto (fun Δ : ℝ => model2CovKernel α μ 0 Δ) atTop (nhds 0) := by
  have hα2 : 0 < α ^ 2 := sq_pos_of_ne_zero hα
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro u₁ u₂ δ
    unfold model2CovKernel
    congr 2
    ring
  · intro u₁ u₂
    unfold model2CovKernel
    congr 2
    ring
  · intro u
    unfold model2CovKernel
    simp
  · intro u₁ u₂
    unfold model2CovKernel
    refine ⟨mul_pos hα2 (Real.exp_pos _), ?_⟩
    have hexp : Real.exp (-(μ * (u₁ - u₂) ^ 2) / 2) ≤ 1 :=
      Real.exp_le_one_iff.2 (by nlinarith [sq_nonneg (u₁ - u₂)])
    nlinarith
  · intro u₁ u₂ hne
    unfold model2CovKernel
    simp only [sub_self, zero_pow (by decide : 2 ≠ 0), mul_zero, neg_zero, zero_div,
      Real.exp_zero, mul_one]
    have hpos : 0 < μ * (u₁ - u₂) ^ 2 / 2 := by
      have hsq : 0 < (u₁ - u₂) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.2 hne)
      positivity
    have hexp_lt : Real.exp (-(μ * (u₁ - u₂) ^ 2) / 2) < 1 :=
      Real.exp_lt_one_iff.2 (by linarith)
    have hexp_pos : 0 < Real.exp (-(μ * (u₁ - u₂) ^ 2) / 2) := Real.exp_pos _
    have hsq_lt : Real.exp (-(μ * (u₁ - u₂) ^ 2) / 2) ^ 2 < 1 := by nlinarith
    have hfact : α ^ 2 * α ^ 2 - (α ^ 2 * Real.exp (-(μ * (u₁ - u₂) ^ 2) / 2)) ^ 2 =
        α ^ 2 * α ^ 2 * (1 - Real.exp (-(μ * (u₁ - u₂) ^ 2) / 2) ^ 2) := by ring
    rw [hfact]
    exact mul_pos (mul_pos hα2 hα2) (sub_pos.2 hsq_lt)
  · unfold model2CovKernel
    have harg : Tendsto (fun Δ : ℝ => -(μ * (0 - Δ) ^ 2) / 2) atTop atBot := by
      rw [tendsto_atTop_atBot]
      intro b
      refine ⟨max 1 (2 * max (-b) 0 / μ + 1), fun Δ hΔ => ?_⟩
      have hΔ1 : 1 ≤ Δ := le_trans (le_max_left _ _) hΔ
      have hΔ2 : 2 * max (-b) 0 / μ + 1 ≤ Δ := le_trans (le_max_right _ _) hΔ
      have hΔsq : Δ ≤ Δ ^ 2 := by nlinarith
      have hμΔ : 2 * max (-b) 0 ≤ μ * Δ := by
        have h := mul_le_mul_of_nonneg_left hΔ2 hμ.le
        have hcancel : μ * (2 * max (-b) 0 / μ + 1) = 2 * max (-b) 0 + μ := by
          field_simp [hμ.ne']
        linarith
      have hmb : -b ≤ max (-b) 0 := le_max_left (-b) 0
      have h0sq : (0 - Δ) ^ 2 = Δ ^ 2 := by ring
      have hμsq : μ * Δ ≤ μ * Δ ^ 2 := mul_le_mul_of_nonneg_left hΔsq hμ.le
      rw [h0sq]
      linarith
    have hexp0 : Tendsto (fun Δ : ℝ => Real.exp (-(μ * (0 - Δ) ^ 2) / 2)) atTop (nhds 0) :=
      Real.tendsto_exp_atBot.comp harg
    simpa [mul_zero] using hexp0.const_mul (α ^ 2)

private lemma integrable_finset_sum_real {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (ν : Measure ℝ) (hf : ∀ i ∈ s, Integrable (f i) ν) :
    Integrable (fun t : ℝ => ∑ i ∈ s, f i t) ν := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp
  | @insert a s ha ih =>
    have hfa : Integrable (f a) ν := hf a (Finset.mem_insert_self a s)
    have hfs : ∀ i ∈ s, Integrable (f i) ν :=
      fun i hi => hf i (Finset.mem_insert_of_mem hi)
    exact (hfa.add (ih hfs)).congr (Eventually.of_forall fun t => by simp [Finset.sum_insert ha])

private lemma integral_finset_sum_real {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (ν : Measure ℝ) (hf : ∀ i ∈ s, Integrable (f i) ν) :
    ∫ t : ℝ, ∑ i ∈ s, f i t ∂ν = ∑ i ∈ s, ∫ t : ℝ, f i t ∂ν := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp
  | @insert a s ha ih =>
    have hfa : Integrable (f a) ν := hf a (Finset.mem_insert_self a s)
    have hfs : ∀ i ∈ s, Integrable (f i) ν :=
      fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hsum_int : Integrable (fun t => ∑ i ∈ s, f i t) ν :=
      integrable_finset_sum_real s f ν hfs
    simp_rw [Finset.sum_insert ha]
    rw [integral_add hfa hsum_int, ih hfs]

private lemma gaussian_cos_integral_eq_exp {μ : ℝ} (hμ : 0 ≤ μ) (x : ℝ) :
    ∫ t : ℝ, Real.cos (x * t) ∂gaussianReal 0 ⟨μ, hμ⟩ =
      Real.exp (-(μ * x ^ 2) / 2) := by
  let v : ℝ≥0 := ⟨μ, hμ⟩
  have : IsFiniteMeasure (gaussianReal 0 v) :=
    ⟨by rw [(instIsProbabilityMeasureGaussianReal 0 v).measure_univ]; exact ENNReal.one_lt_top⟩
  have hcf := congrArg Complex.re (charFun_gaussianReal (μ := 0) (v := v) x)
  rw [charFun_apply_real] at hcf
  have hint : Integrable (fun t : ℝ => Complex.exp ((x : ℂ) * (t : ℂ) * Complex.I))
      (gaussianReal 0 v) := by
    refine (integrable_const (1 : ℝ)).mono' ?_ (Eventually.of_forall fun t => ?_)
    · exact (Complex.continuous_exp.comp
        ((continuous_const.mul Complex.continuous_ofReal).mul
          continuous_const)).aestronglyMeasurable
    · rw [← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I]
  have hre : (∫ t : ℝ, Complex.exp ((x : ℂ) * (t : ℂ) * Complex.I) ∂gaussianReal 0 v).re =
      ∫ t : ℝ, Real.cos (x * t) ∂gaussianReal 0 v := by
    have hc := (Complex.reCLM.integral_comp_comm hint).symm
    rw [Complex.reCLM_apply] at hc
    rw [hc]
    congr 1
    funext t
    rw [Complex.reCLM_apply, ← Complex.ofReal_mul, Complex.exp_ofReal_mul_I_re]
  rw [hre] at hcf
  have hv : (v : ℝ) = μ := rfl
  have hrhs : (x : ℂ) * ((0 : ℝ) : ℂ) * Complex.I -
      (((v : ℝ) : ℂ) * (x : ℂ) ^ 2 / 2) =
      ((-(μ * x ^ 2) / 2 : ℝ) : ℂ) := by
    rw [hv]
    push_cast
    ring
  rw [hrhs, ← Complex.ofReal_exp, Complex.ofReal_re] at hcf
  exact hcf

theorem model2CovKernel_positive_semidefinite (α : ℝ) {μ : ℝ} (hμ : 0 ≤ μ)
    (n : ℕ) (us c : Fin n → ℝ) :
    0 ≤ ∑ i : Fin n, ∑ j : Fin n, c i * c j * model2CovKernel α μ (us i) (us j) := by
  let v : ℝ≥0 := ⟨μ, hμ⟩
  have : IsFiniteMeasure (gaussianReal 0 v) :=
    ⟨by rw [(instIsProbabilityMeasureGaussianReal 0 v).measure_univ]; exact ENNReal.one_lt_top⟩
  have hterm : ∀ i j : Fin n,
      c i * c j * Real.exp (-(μ * (us i - us j) ^ 2) / 2) =
        ∫ t : ℝ, c i * c j * Real.cos ((us i - us j) * t) ∂gaussianReal 0 v := by
    intro i j
    rw [integral_const_mul, gaussian_cos_integral_eq_exp hμ (us i - us j)]
  have hint_ij : ∀ i j : Fin n,
      Integrable (fun t : ℝ => c i * c j * Real.cos ((us i - us j) * t))
        (gaussianReal 0 v) := by
    intro i j
    refine (integrable_const |c i * c j|).mono' ?_ (Eventually.of_forall fun t => ?_)
    · exact (continuous_const.mul
        (Real.continuous_cos.comp (continuous_const.mul continuous_id))).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_mul]
      calc |c i * c j| * |Real.cos ((us i - us j) * t)|
          ≤ |c i * c j| * 1 :=
            mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (abs_nonneg _)
        _ = |c i * c j| := mul_one _
  have hfactor : ∑ i : Fin n, ∑ j : Fin n, c i * c j * model2CovKernel α μ (us i) (us j) =
      α ^ 2 * ∑ i : Fin n, ∑ j : Fin n,
        c i * c j * Real.exp (-(μ * (us i - us j) ^ 2) / 2) := by
    unfold model2CovKernel
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [hfactor]
  refine mul_nonneg (sq_nonneg α) ?_
  simp_rw [hterm]
  have hsum_int :
      ∑ i : Fin n, ∑ j : Fin n,
        ∫ t : ℝ, c i * c j * Real.cos ((us i - us j) * t) ∂gaussianReal 0 v =
      ∫ t : ℝ, ∑ i : Fin n, ∑ j : Fin n,
        c i * c j * Real.cos ((us i - us j) * t) ∂gaussianReal 0 v := by
    have hinner : ∀ i : Fin n,
        ∑ j : Fin n,
          ∫ t : ℝ, c i * c j * Real.cos ((us i - us j) * t) ∂gaussianReal 0 v =
        ∫ t : ℝ, ∑ j : Fin n,
          c i * c j * Real.cos ((us i - us j) * t) ∂gaussianReal 0 v :=
      fun i => (integral_finset_sum_real Finset.univ _ _ fun j _ => hint_ij i j).symm
    simp_rw [hinner]
    exact (integral_finset_sum_real Finset.univ _ _ fun i _ =>
      integrable_finset_sum_real Finset.univ _ _ fun j _ => hint_ij i j).symm
  rw [hsum_int]
  refine integral_nonneg fun t => ?_
  have hsq : ∑ i : Fin n, ∑ j : Fin n, c i * c j * Real.cos ((us i - us j) * t) =
      (∑ i : Fin n, c i * Real.cos (us i * t)) ^ 2 +
      (∑ i : Fin n, c i * Real.sin (us i * t)) ^ 2 := by
    have hcs : ∀ i j : Fin n,
        c i * c j * Real.cos ((us i - us j) * t) =
          (c i * Real.cos (us i * t)) * (c j * Real.cos (us j * t)) +
          (c i * Real.sin (us i * t)) * (c j * Real.sin (us j * t)) := by
      intro i j
      rw [sub_mul, Real.cos_sub]
      ring
    simp_rw [hcs, Finset.sum_add_distrib, sq, Finset.sum_mul_sum]
  rw [hsq]
  positivity

end EverpresentLambdaModel2Kinematics

assert_no_sorry horizonMoleculeMatchesBH_iff
assert_no_sorry added_grain_identifications_lock_product
assert_no_sorry added_grain_identifications_contradict_small_alpha
assert_no_sorry added_grain_scale_windows_disjoint
assert_no_sorry added_grain_identifications_falsified_of_upper_bound
assert_no_sorry barton_grain_tension_bounds
assert_no_sorry homsak_veroni_grain_tension_bounds
assert_no_sorry homsak_veroni_central_grain_bounds
assert_no_sorry relaxing_either_added_assumption_restores_consistency
assert_no_sorry added_grain_identifications_sharpness_witness
assert_no_sorry bccPhotonPair_diagonal_scale_lt_lhaaso_and_refuted
assert_no_sorry parity_symmetric_quadratic_qca_survives_lhaaso
assert_no_sorry lorentz_invariant_poisson_causal_set_evades_grain_tension
assert_no_sorry poisson_counting_noise_at_any_grain_scale
assert_no_sorry concrete_subplanck_and_superplanck_sprinkling_witnesses
assert_no_sorry everpresentDiscreteScale_grain_cancellation
assert_no_sorry poissonLambdaNoise_mean_var_cov
assert_no_sorry everpresent_gaussian_persistence_independent_of_alpha
assert_no_sorry everpresent_tracking_ratio_time_invariant
assert_no_sorry everpresentLambdaScale_strictAnti_and_tendsto_zero
assert_no_sorry model2_strictly_pos_and_matter_fraction_bounds
assert_no_sorry model2_matter_fraction_exceeds_one_witness
assert_no_sorry model2_constant_realization_eq_eds_gt_lcdm
assert_no_sorry model2_log_emSq_deriv_and_deceleration
assert_no_sorry model2_late_time_deceleration_iff
assert_no_sorry model2_accel_and_decel_witnesses
assert_no_sorry model2CovKernel_properties
assert_no_sorry model2CovKernel_positive_semidefinite

assert_pure_kernel horizonMoleculeEntropy
assert_pure_kernel bekensteinHawkingEntropy
assert_pure_kernel HorizonMoleculeMatchesBH
assert_pure_kernel NoiseStrengthGrainReading
assert_pure_kernel barton4DMoleculeCoeff
assert_pure_kernel homsakVeroniMoleculeCoeff
assert_pure_kernel GrainAlphaConsistent
assert_pure_kernel grainAlphaWitnessMeasurement
assert_pure_kernel BCCPhotonPairLinearLIVConsistent
assert_pure_kernel grainSprinklingDensity
assert_pure_kernel everpresentLambdaScale
assert_pure_kernel everpresentDiscreteScale
assert_pure_kernel poissonLambdaNoise
assert_pure_kernel powerLawHubble
assert_pure_kernel pastFourVolume
assert_pure_kernel model2OmegaDE
assert_pure_kernel model2EmSq
assert_pure_kernel model2HubbleSqRatio
assert_pure_kernel model2PresentMatterFraction
assert_pure_kernel flatLCDMHubbleSqRatio
assert_pure_kernel model2LogEmSq
assert_pure_kernel model2Deceleration
assert_pure_kernel model2CovKernel

assert_pure_kernel horizonMoleculeMatchesBH_iff
assert_pure_kernel added_grain_identifications_lock_product
assert_pure_kernel added_grain_identifications_contradict_small_alpha
assert_pure_kernel added_grain_scale_windows_disjoint
assert_pure_kernel added_grain_identifications_falsified_of_upper_bound
assert_pure_kernel barton_grain_tension_bounds
assert_pure_kernel homsak_veroni_grain_tension_bounds
assert_pure_kernel homsak_veroni_central_grain_bounds
assert_pure_kernel relaxing_either_added_assumption_restores_consistency
assert_pure_kernel added_grain_identifications_sharpness_witness
assert_pure_kernel bccPhotonPair_diagonal_scale_lt_lhaaso_and_refuted
assert_pure_kernel parity_symmetric_quadratic_qca_survives_lhaaso
assert_pure_kernel lorentz_invariant_poisson_causal_set_evades_grain_tension
assert_pure_kernel poisson_counting_noise_at_any_grain_scale
assert_pure_kernel concrete_subplanck_and_superplanck_sprinkling_witnesses
assert_pure_kernel everpresentDiscreteScale_grain_cancellation
assert_pure_kernel poissonLambdaNoise_mean_var_cov
assert_pure_kernel everpresent_gaussian_persistence_independent_of_alpha
assert_pure_kernel everpresent_tracking_ratio_time_invariant
assert_pure_kernel everpresentLambdaScale_strictAnti_and_tendsto_zero
assert_pure_kernel model2_strictly_pos_and_matter_fraction_bounds
assert_pure_kernel model2_matter_fraction_exceeds_one_witness
assert_pure_kernel model2_constant_realization_eq_eds_gt_lcdm
assert_pure_kernel model2_log_emSq_deriv_and_deceleration
assert_pure_kernel model2_late_time_deceleration_iff
assert_pure_kernel model2_accel_and_decel_witnesses
assert_pure_kernel model2CovKernel_properties
assert_pure_kernel model2CovKernel_positive_semidefinite

assert_statement_coupled horizonMoleculeMatchesBH_iff
  [HorizonMoleculeMatchesBH]
assert_statement_coupled added_grain_identifications_lock_product
  [HorizonMoleculeMatchesBH, NoiseStrengthGrainReading]
assert_statement_coupled added_grain_identifications_contradict_small_alpha
  [HorizonMoleculeMatchesBH, NoiseStrengthGrainReading]
assert_statement_coupled added_grain_scale_windows_disjoint
  [HorizonMoleculeMatchesBH]
assert_statement_coupled added_grain_identifications_falsified_of_upper_bound
  [Measurement.consistentWith, GrainAlphaConsistent]
assert_statement_coupled barton_grain_tension_bounds
  [HorizonMoleculeMatchesBH, NoiseStrengthGrainReading, barton4DMoleculeCoeff]
assert_statement_coupled homsak_veroni_grain_tension_bounds
  [HorizonMoleculeMatchesBH, NoiseStrengthGrainReading]
assert_statement_coupled homsak_veroni_central_grain_bounds
  [HorizonMoleculeMatchesBH, NoiseStrengthGrainReading, homsakVeroniMoleculeCoeff]
assert_statement_coupled relaxing_either_added_assumption_restores_consistency
  [HorizonMoleculeMatchesBH, NoiseStrengthGrainReading,
    horizonMoleculeEntropy, bekensteinHawkingEntropy]
assert_statement_coupled added_grain_identifications_sharpness_witness
  [HorizonMoleculeMatchesBH, NoiseStrengthGrainReading,
    GrainAlphaConsistent, grainAlphaWitnessMeasurement]
assert_statement_coupled bccPhotonPair_diagonal_scale_lt_lhaaso_and_refuted
  [lhaasoEqg1GeV, eqg_lower_bound_linear, bccPhotonPairDiagonalEqg1GeV,
    BCCPhotonPairLinearLIVConsistent, livCosmologicalLag]
assert_statement_coupled parity_symmetric_quadratic_qca_survives_lhaaso
  [livCosmologicalLag, productCosDiagonalDerivedEqg2GeV,
    lhaasoEqg2GeV, bccPhotonPairDiagonalEqg1GeV]
assert_statement_coupled lorentz_invariant_poisson_causal_set_evades_grain_tension
  [grainSprinklingDensity, PoissonMinkowskiLocallyFinite.countingMeasureLaw, lorentzEuclidean]
assert_statement_coupled poisson_counting_noise_at_any_grain_scale
  [grainSprinklingDensity, noisePerVolume, finiteVolumeLaw]
assert_statement_coupled concrete_subplanck_and_superplanck_sprinkling_witnesses
  [grainSprinklingDensity, PoissonMinkowskiLocallyFinite.countingMeasureLaw, lorentzEuclidean]
assert_statement_coupled everpresentDiscreteScale_grain_cancellation
  [everpresentDiscreteScale, everpresentLambdaScale]
assert_statement_coupled poissonLambdaNoise_mean_var_cov
  [poissonLambdaNoise, finiteVolumeLaw, everpresentLambdaScale]
assert_statement_coupled everpresent_gaussian_persistence_independent_of_alpha
  [HasGaussianLaw, everpresentLambdaScale]
assert_statement_coupled everpresent_tracking_ratio_time_invariant
  [everpresentLambdaScale, pastFourVolume, powerLawHubble]
assert_statement_coupled everpresentLambdaScale_strictAnti_and_tendsto_zero
  [everpresentLambdaScale]
assert_statement_coupled model2_strictly_pos_and_matter_fraction_bounds
  [model2OmegaDE, model2EmSq, model2PresentMatterFraction]
assert_statement_coupled model2_matter_fraction_exceeds_one_witness
  [model2PresentMatterFraction]
assert_statement_coupled model2_constant_realization_eq_eds_gt_lcdm
  [model2HubbleSqRatio, flatLCDMHubbleSqRatio]
assert_statement_coupled model2_log_emSq_deriv_and_deceleration
  [model2EmSq, model2LogEmSq, model2Deceleration]
assert_statement_coupled model2_late_time_deceleration_iff
  [model2EmSq, model2LogEmSq, model2Deceleration]
assert_statement_coupled model2_accel_and_decel_witnesses
  [model2Deceleration]
assert_statement_coupled model2CovKernel_properties
  [model2CovKernel]
assert_statement_coupled model2CovKernel_positive_semidefinite
  [model2CovKernel]

end

end PhysProof.Foundations.Pregeometry.CausalSetGrainTension
