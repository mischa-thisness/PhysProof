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
  sorry

theorem added_grain_identifications_lock_product {c_mol ℓ_cs ℓ_P α : ℝ}
    (hMol : HorizonMoleculeMatchesBH c_mol ℓ_cs ℓ_P)
    (hNoise : NoiseStrengthGrainReading α ℓ_cs ℓ_P) :
    0 < c_mol ∧ 0 < α ∧ 0 < ℓ_P ∧ 8 * c_mol * α = 1 ∧
    ℓ_cs / ℓ_P = 2 * Real.sqrt c_mol := by
  sorry

theorem added_grain_identifications_contradict_small_alpha
    {c_mol ℓ_cs ℓ_P α α_max : ℝ}
    (hMol : HorizonMoleculeMatchesBH c_mol ℓ_cs ℓ_P)
    (hNoise : NoiseStrengthGrainReading α ℓ_cs ℓ_P)
    (hBound : α ≤ α_max) (hGap : 8 * c_mol * α_max < 1) : False := by
  sorry

theorem added_grain_scale_windows_disjoint {c_mol ℓ_P r_min : ℝ}
    (hc : 0 < c_mol) (hP : 0 < ℓ_P) (hr : 0 ≤ r_min)
    (hGap : 4 * c_mol < r_min ^ 2) :
    ({ℓ : ℝ | HorizonMoleculeMatchesBH c_mol ℓ ℓ_P}).Nonempty ∧
    ({ℓ : ℝ | 0 < ℓ ∧ r_min * ℓ_P ≤ ℓ}).Nonempty ∧
    {ℓ : ℝ | HorizonMoleculeMatchesBH c_mol ℓ ℓ_P} ∩
      {ℓ : ℝ | 0 < ℓ ∧ r_min * ℓ_P ≤ ℓ} = ∅ := by
  sorry

theorem added_grain_identifications_falsified_of_upper_bound
    (m : Measurement) {c_mol α_max : ℝ} {T : Prop}
    (hc : 0 < c_mol)
    (hCons : m.consistentWith (Set.Iic α_max))
    (hGap : 8 * c_mol * α_max < 1)
    (hTheory : T → GrainAlphaConsistent m c_mol) :
    ¬ T := by
  sorry

theorem barton_grain_tension_bounds {ℓ_cs ℓ_P α : ℝ}
    (hMol : HorizonMoleculeMatchesBH barton4DMoleculeCoeff ℓ_cs ℓ_P)
    (hNoise : NoiseStrengthGrainReading α ℓ_cs ℓ_P) :
    0 < ℓ_P ∧
    (83 / 100 : ℝ) < ℓ_cs / ℓ_P ∧ ℓ_cs / ℓ_P < (84 / 100 : ℝ) ∧
    (72 / 100 : ℝ) < α ∧ α < (73 / 100 : ℝ) := by
  sorry

theorem homsak_veroni_grain_tension_bounds {c_mol ℓ_cs ℓ_P α : ℝ}
    (hlo : (89 / 1000 : ℝ) ≤ c_mol) (hhi : c_mol ≤ (93 / 1000 : ℝ))
    (hMol : HorizonMoleculeMatchesBH c_mol ℓ_cs ℓ_P)
    (hNoise : NoiseStrengthGrainReading α ℓ_cs ℓ_P) :
    0 < ℓ_P ∧
    (59 / 100 : ℝ) < ℓ_cs / ℓ_P ∧ ℓ_cs / ℓ_P < (62 / 100 : ℝ) ∧
    (4 / 3 : ℝ) < α ∧ α < (3 / 2 : ℝ) := by
  sorry

theorem homsak_veroni_central_grain_bounds {ℓ_cs ℓ_P α : ℝ}
    (hMol : HorizonMoleculeMatchesBH homsakVeroniMoleculeCoeff ℓ_cs ℓ_P)
    (hNoise : NoiseStrengthGrainReading α ℓ_cs ℓ_P) :
    0 < ℓ_P ∧
    (603 / 1000 : ℝ) < ℓ_cs / ℓ_P ∧ ℓ_cs / ℓ_P < (604 / 1000 : ℝ) ∧
    α = (125 / 91 : ℝ) := by
  sorry

theorem relaxing_either_added_assumption_restores_consistency
    {c_mol ℓ_P α_max : ℝ}
    (hc : 0 < c_mol) (hP : 0 < ℓ_P) (hα : 0 < α_max) :
    (∃ ℓ_cs α : ℝ, HorizonMoleculeMatchesBH c_mol ℓ_cs ℓ_P ∧ 0 < α ∧ α ≤ α_max) ∧
    (∃ ℓ_cs α : ℝ, NoiseStrengthGrainReading α ℓ_cs ℓ_P ∧ 0 < α ∧ α ≤ α_max) ∧
    (∃ k ℓ_cs : ℝ, 0 < k ∧ NoiseStrengthGrainReading α_max ℓ_cs ℓ_P ∧
      ∀ A : ℝ, 0 < A →
        k * horizonMoleculeEntropy c_mol A ℓ_cs = bekensteinHawkingEntropy A ℓ_P) := by
  sorry

theorem added_grain_identifications_sharpness_witness :
    0 < Real.sqrt 2 ∧
    HorizonMoleculeMatchesBH (1 / 8) (1 / Real.sqrt 2) 1 ∧
    NoiseStrengthGrainReading 1 (1 / Real.sqrt 2) 1 ∧
    8 * ((1 / 8 : ℝ)) * (1 : ℝ) = 1 ∧
    (0 : ℚ) < grainAlphaWitnessMeasurement.uncertainty ∧
    GrainAlphaConsistent grainAlphaWitnessMeasurement (1 / 8) := by
  sorry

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
  sorry

theorem parity_symmetric_quadratic_qca_survives_lhaaso {E H₀ : ℝ}
    (hE : 0 < E) (hH₀ : 0 < H₀) :
    (53080000 : ℝ) ^ 2 *
        livCosmologicalLag 2 E productCosDiagonalDerivedEqg2GeV H₀ grb221009aRedshift <
      livCosmologicalLag 2 E lhaasoEqg2GeV H₀ grb221009aRedshift ∧
    (5 * 10 ^ 14 : ℝ) *
        livCosmologicalLag 2 13000 productCosDiagonalDerivedEqg2GeV H₀ grb221009aRedshift <
      livCosmologicalLag 1 13000 bccPhotonPairDiagonalEqg1GeV H₀ grb221009aRedshift := by
  sorry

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
  sorry

theorem poisson_counting_noise_at_any_grain_scale {X : Type*} [MeasurableSpace X]
    {ℓ_cs : ℝ} (hℓ : 0 < ℓ_cs) (volume : Measure X)
    [IsFiniteMeasure volume] [NeZero volume]
    {A : Set X} (hA : MeasurableSet A) (hpos : 0 < volume.real A) :
    Var[noisePerVolume (grainSprinklingDensity ℓ_cs) volume A;
        finiteVolumeLaw (grainSprinklingDensity ℓ_cs) volume] =
      1 / (ℓ_cs ^ 4 * volume.real A) := by
  sorry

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
  sorry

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
  sorry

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
  sorry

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
  sorry

theorem everpresent_tracking_ratio_time_invariant (α : ℝ) {c_V p t : ℝ}
    (hcV : 0 < c_V) (hp : p ≠ 0) (ht : 0 < t) :
    powerLawHubble p t ≠ 0 ∧
    0 < Real.sqrt c_V ∧
    everpresentLambdaScale α (pastFourVolume c_V t) / powerLawHubble p t ^ 2 =
      8 * Real.pi * α / (p ^ 2 * Real.sqrt c_V) := by
  sorry

theorem everpresentLambdaScale_strictAnti_and_tendsto_zero {α : ℝ} (hα : 0 < α) :
    (∀ {V₁ V₂ : ℝ}, 0 < V₁ → V₁ < V₂ →
      everpresentLambdaScale α V₂ < everpresentLambdaScale α V₁) ∧
    Tendsto (everpresentLambdaScale α) atTop (nhds 0) := by
  sorry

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

theorem model2_strictly_pos_and_matter_fraction_bounds {a_eq a : ℝ}
    (haeq : 0 ≤ a_eq) (ha : 0 < a) (ωHat : ℝ → ℝ) :
    (-1 < model2OmegaDE ωHat a ∧ model2OmegaDE ωHat a < 1) ∧
    0 < model2EmSq a_eq ωHat a ∧
    (0 < model2PresentMatterFraction a_eq ωHat ∧
      model2PresentMatterFraction a_eq ωHat < 2 / (1 + a_eq)) ∧
    model2PresentMatterFraction a_eq ωHat * (1 + a_eq) + model2OmegaDE ωHat 1 = 1 := by
  sorry

theorem model2_matter_fraction_exceeds_one_witness :
    1 < model2PresentMatterFraction 0 (fun _ => -1) ∧
    model2PresentMatterFraction 0 (fun _ => -1) < 2 := by
  sorry

theorem model2_constant_realization_eq_eds_gt_lcdm {a_eq c a Ωm0 : ℝ}
    (haeq : 0 ≤ a_eq) (ha0 : 0 < a) (ha1 : a < 1)
    (hΩΛ : Ωm0 * (1 + a_eq) < 1) :
    model2HubbleSqRatio a_eq (fun _ => c) a =
      (a ^ (-3 : ℤ) + a_eq * a ^ (-4 : ℤ)) / (1 + a_eq) ∧
    flatLCDMHubbleSqRatio a_eq Ωm0 a < model2HubbleSqRatio a_eq (fun _ => c) a ∧
    model2HubbleSqRatio a_eq (fun _ => c) a ≠ flatLCDMHubbleSqRatio a_eq Ωm0 a := by
  sorry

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
  sorry

theorem model2_late_time_deceleration_iff {ωHat : ℝ → ℝ} {u dω : ℝ}
    (hd : HasDerivAt ωHat dω u) :
    (∀ v : ℝ, 0 < model2EmSq 0 ωHat (Real.exp v)) ∧
    HasDerivAt (model2LogEmSq 0 ωHat)
      (-3 + (1 + Real.tanh (ωHat u)) * dω) u ∧
    model2Deceleration 0 ωHat u dω = 1 / 2 - (1 + Real.tanh (ωHat u)) * dω / 2 ∧
    (model2Deceleration 0 ωHat u dω < 0 ↔ 1 < (1 + Real.tanh (ωHat u)) * dω) ∧
    (1 < (1 + Real.tanh (ωHat u)) * dω → (1 / 2 : ℝ) < dω) := by
  sorry

theorem model2_accel_and_decel_witnesses :
    (HasDerivAt (fun u : ℝ => 2 * u) 2 0 ∧
      model2Deceleration 0 (fun u : ℝ => 2 * u) 0 2 = -(1 / 2) ∧
      model2Deceleration 0 (fun u : ℝ => 2 * u) 0 2 < 0) ∧
    model2Deceleration 0 (fun u : ℝ => u) 0 1 = 0 ∧
    model2Deceleration 0 (fun _ : ℝ => (1 : ℝ)) 0 0 = 1 / 2 := by
  sorry

theorem model2CovKernel_properties {α μ : ℝ} (hα : α ≠ 0) (hμ : 0 < μ) :
    (∀ u₁ u₂ δ : ℝ, model2CovKernel α μ (u₁ + δ) (u₂ + δ) = model2CovKernel α μ u₁ u₂) ∧
    (∀ u₁ u₂ : ℝ, model2CovKernel α μ u₁ u₂ = model2CovKernel α μ u₂ u₁) ∧
    (∀ u : ℝ, model2CovKernel α μ u u = α ^ 2) ∧
    (∀ u₁ u₂ : ℝ, 0 < model2CovKernel α μ u₁ u₂ ∧ model2CovKernel α μ u₁ u₂ ≤ α ^ 2) ∧
    (∀ u₁ u₂ : ℝ, u₁ ≠ u₂ →
      0 < model2CovKernel α μ u₁ u₁ * model2CovKernel α μ u₂ u₂ -
        model2CovKernel α μ u₁ u₂ ^ 2) ∧
    Tendsto (fun Δ : ℝ => model2CovKernel α μ 0 Δ) atTop (nhds 0) := by
  sorry

theorem model2CovKernel_positive_semidefinite (α : ℝ) {μ : ℝ} (hμ : 0 ≤ μ)
    (n : ℕ) (us c : Fin n → ℝ) :
    0 ≤ ∑ i : Fin n, ∑ j : Fin n, c i * c j * model2CovKernel α μ (us i) (us j) := by
  sorry

end EverpresentLambdaModel2Kinematics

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

end

end PhysProof.Foundations.Pregeometry.CausalSetGrainTension
