import PhysProof.Validation.Omnibus
import PhysProof.Validation.QuantumInfo.CHSHCorpusTest
import PhysProof.Validation.QuantumInfo.CHSHPrediction
import PhysProof.Validation.QuantumInfo.MerminCorpusTest
import PhysProof.Validation.QuantumInfo.AntibunchingSourceTest
import PhysProof.Validation.QuantumInfo.SuperdenseCapacityTest
import PhysProof.Validation.ParticlePhysics.HydrogenRecoilTest
import PhysProof.Validation.QuantumInfo.TeleportationTest
import PhysProof.Validation.QuantumInfo.SuperDenseCodingTest
import PhysProof.Validation.QuantumInfo.HOMDipTest
import PhysProof.Physics.Quantum.HOMMeasurementBridge
import PhysProof.Physics.Quantum.CloningOptimality
import PhysProof.Validation.QuantumCloningTest
import PhysProof.Validation.QuantumSpeedLimitTest
import PhysProof.Physics.GUT.ElectroweakHiggs
import PhysProof.Physics.Quantum.CasimirModeSum
import PhysProof.Validation.CondensedMatter.CasimirQHETest
import PhysProof.Physics.Gravity.PhotonSphere
import PhysProof.Validation.CosmologyGravity.BlackHoleShadowTest
import PhysProof.Physics.Quantum.PhotonNumberBridge

/-! A single, explicitly scoped validation theorem — The first three conjuncts collect the generated registries. -/

namespace PhysProof

set_option linter.style.longLine false

open scoped Matrix.Norms.L2Operator in
def UnifiedValidation : Prop :=
  (∀ v ∈ validationRegistry, @TestablePrediction.isConsistent v.Experiment v.inst) ∧
  (∀ r ∈ refutationRegistry, ¬ r.datum.consistentWith r.rivalBand) ∧
  (∀ b ∈ bandRegistry, b.datum.consistentWith b.band) ∧
  (∀ model : LocalHiddenVariableModel,
    model.correlation 0 0 + model.correlation 0 1 +
    model.correlation 1 0 - model.correlation 1 1 ≤ 2) ∧
  ‖Quantum.PauliCHSH.chshOp‖ = 2 * Real.sqrt 2 ∧
  ∀ m ∈ chshCorpus,
    m.consistentWith (Set.Ioc 2 ‖Quantum.PauliCHSH.chshOp‖)

theorem unified_validation : UnifiedValidation :=
  ⟨validation_omnibus, refutation_omnibus, band_omnibus,
    chshCorpus_window_matches_derived⟩

open scoped Matrix.Norms.L2Operator in
example : ansmann2009_chsh.consistentWith
    (Set.Ioc 2 ‖Quantum.PauliCHSH.chshOp‖) :=
  unified_validation.2.2.2.2.2 _ (by simp [chshCorpus])

assert_no_sorry unified_validation
assert_pure_kernel unified_validation

theorem unified_validation_with_predictions :
    UnifiedValidation ∧ CHSHPredictionCertificate :=
  ⟨unified_validation, chsh_prediction_certificate⟩

example : UnifiedValidation := unified_validation_with_predictions.1

assert_no_sorry unified_validation_with_predictions
assert_pure_kernel unified_validation_with_predictions

theorem unified_validation_expanded :
    (UnifiedValidation ∧ CHSHPredictionCertificate) ∧
    MerminExpansionCertificate ∧ AntibunchingSourceCertificate ∧
    SuperdenseCapacityCertificate ∧ Hydrogen2026Certificate :=
  ⟨unified_validation_with_predictions, mermin_expansion_certificate,
    antibunching_source_certificate, superdense_capacity_certificate,
    hydrogen2026_certificate⟩

example : Hydrogen2026Certificate := unified_validation_expanded.2.2.2.2

assert_no_sorry unified_validation_expanded
assert_pure_kernel unified_validation_expanded

theorem unified_validation_with_hydrogen_corrections :
    ((UnifiedValidation ∧ CHSHPredictionCertificate) ∧
      MerminExpansionCertificate ∧ AntibunchingSourceCertificate ∧
      SuperdenseCapacityCertificate ∧ Hydrogen2026Certificate) ∧
    HydrogenCorrectionCertificate :=
  ⟨unified_validation_expanded, hydrogen_correction_certificate⟩

example : HydrogenCorrectionCertificate := unified_validation_with_hydrogen_corrections.2
assert_no_sorry unified_validation_with_hydrogen_corrections
assert_pure_kernel unified_validation_with_hydrogen_corrections
theorem unified_validation_with_finite_mass :
    (((UnifiedValidation ∧ CHSHPredictionCertificate) ∧
      MerminExpansionCertificate ∧ AntibunchingSourceCertificate ∧
      SuperdenseCapacityCertificate ∧ Hydrogen2026Certificate) ∧
      HydrogenCorrectionCertificate) ∧ HydrogenFiniteMassCertificate :=
  ⟨unified_validation_with_hydrogen_corrections, hydrogen_finite_mass_certificate⟩

example : HydrogenFiniteMassCertificate := unified_validation_with_finite_mass.2
assert_no_sorry unified_validation_with_finite_mass
assert_pure_kernel unified_validation_with_finite_mass

def TeleportationChannelCertificate : Prop :=
  ((∀ (ι : Type) [Fintype ι] (C : Quantum.ClassicalTeleportation.Channel ι),
      Quantum.ClassicalTeleportation.sixStateFidelity C ≤ 2 / 3) ∧
    (∀ P : Quantum.UniversalCloning.QMatrix, Quantum.UniversalCloning.IsPureInput P →
      Quantum.ClassicalTeleportation.fidelity Quantum.ClassicalTeleportation.pauliChannel P = 2 / 3)) ∧
  (∀ (ι : Type) [Fintype ι] (C : Quantum.ClassicalTeleportation.Channel ι),
    Quantum.ClassicalTeleportation.sixStateFidelity C <
      (teleportation_fidelity.value : ℝ) - teleportation_fidelity.uncertainty)

theorem teleportation_channel_certificate : TeleportationChannelCertificate :=
  ⟨teleportation_classical_ceiling_matches_derived,
    fun _ _ C => teleportation_interval_above_classical_channel C⟩

open scoped BigOperators ComplexOrder in
def SuperdenseOperationalCertificate : Prop :=
  ((sdc_quantum_theoretical_maximum.value : ℝ) =
      Real.logb 2 (Quantum.SuperdenseCoding.bellCode.messages : ℝ) ∧
    (∀ a, (Quantum.SuperdenseCoding.bellCode.decoding a *
      Quantum.SuperdenseCoding.bellCode.encoding a).trace.re = 1) ∧
    (∀ (B : Type) [Fintype B] [DecidableEq B] (C : Quantum.SuperdenseCoding.Code B),
      (∀ a, (C.decoding a * C.encoding a).trace.re = 1) → C.messages ≤ 4)) ∧
  (∀ (A B : Type) [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (ρ : Matrix (A × B) (A × B) ℂ), Quantum.IdentityChannel.IsState ρ →
    ∀ (messages : ℕ) (encoders : Fin messages → CPTPMap A (Fin 2))
      (decoder : Fin messages → Matrix (Fin 2 × B) (Fin 2 × B) ℂ),
      (∀ a, (decoder a).PosSemidef) → (∑ a, decoder a = 1) →
      (∀ a, (decoder a *
        ((encoders a).prod (CPTPMap.id (dIn := B))).map ρ).trace.re = 1) →
      messages ≤ 4)

theorem superdense_operational_certificate : SuperdenseOperationalCertificate :=
  ⟨sdc_quantum_max_operational_matches_derived,
    fun _ _ _ _ _ _ ρ hρ messages encoders decoder hpos hsum hperfect =>
      Quantum.SuperdenseCoding.local_channels_perfect_bound ρ hρ messages encoders decoder
        hpos hsum hperfect⟩

open Quantum.HongOuMandel in
def HOMInterferenceCertificate : Prop :=
  (∀ (t r s : ℝ), t ^ 2 = 1 / 2 → r ^ 2 = 1 / 2 → 2 * s ^ 2 = 1 →
    coincidence (evolve t r (bosonInput s)) = 0 ∧
    coincidence (evolve t r distinguishableInput) = 1 / 2) ∧
  (∀ (t r s : ℝ) (a b : ℂ), t ^ 2 = 1 / 2 → r ^ 2 = 1 / 2 →
    2 * s ^ 2 = 1 → Complex.normSq a + Complex.normSq b = 1 →
    1 - polarizedCoincidence (evolvePolarized t r (polarizedInput s a b)) /
      coincidence (evolve t r distinguishableInput) = Complex.normSq a)

theorem hom_interference_certificate : HOMInterferenceCertificate :=
  ⟨Quantum.HongOuMandel.balanced_coincidence, Quantum.HongOuMandel.polarized_visibility⟩

open Quantum.HongOuMandel Quantum.HOMMeasurementBridge in
def HOMMeasurementCertificate : Prop :=
  (∀ (t r : ℝ) (h : t ^ 2 + r ^ 2 = 1) (ψ : State) (hψ : totalProbability ψ = 1),
    (coincidenceMeasurement.measure (splitterChannel t r h (density ψ hψ)) true : ℝ) =
      coincidence (evolve t r ψ)) ∧
  (∀ (t r : ℝ) (h : t ^ 2 + r ^ 2 = 1) (ψ : PolarizedState)
      (hψ : polarizedTotalProbability ψ = 1),
    (coincidenceMeasurement.measure
      (polarizedChannel t r h (polarizedJointDensity ψ hψ)).traceLeft true : ℝ) =
      polarizedCoincidence (evolvePolarized t r ψ)) ∧
  (∀ (t r s : ℝ) (a b : ℂ) (ht : t ^ 2 = 1 / 2) (hr : r ^ 2 = 1 / 2)
      (hs : 2 * s ^ 2 = 1) (hab : Complex.normSq a + Complex.normSq b = 1),
    1 - (coincidenceMeasurement.measure
      (polarizedChannel t r (by linarith) (polarizedJointDensity (polarizedInput s a b)
        (polarizedInput_normalized s a b hs hab))).traceLeft true : ℝ) /
      (coincidenceMeasurement.measure (splitterChannel t r (by linarith)
        (density distinguishableInput distinguishableInput_normalized)) true : ℝ) =
      Complex.normSq a) ∧
  ((coincidenceMeasurement.measure balancedBosonOutput true : ℝ) = 0 ∧
    (coincidenceMeasurement.measure balancedDistinguishableOutput true : ℝ) = 1 / 2 ∧
    (coincidenceMeasurement.measure balancedBosonOutput false : ℝ) = 1)

open Quantum.HOMMeasurementBridge in
theorem hom_measurement_certificate : HOMMeasurementCertificate :=
  ⟨coincidence_after_channel, polarized_coincidence_after_channel,
    operational_visibility, balanced_detector_outputs⟩

theorem unified_validation_with_quantum_protocols :
    ((((UnifiedValidation ∧ CHSHPredictionCertificate) ∧
      MerminExpansionCertificate ∧ AntibunchingSourceCertificate ∧
      SuperdenseCapacityCertificate ∧ Hydrogen2026Certificate) ∧
      HydrogenCorrectionCertificate) ∧ HydrogenFiniteMassCertificate) ∧
    TeleportationChannelCertificate ∧ SuperdenseOperationalCertificate ∧
    HOMInterferenceCertificate ∧ HOMMeasurementCertificate :=
  ⟨unified_validation_with_finite_mass, teleportation_channel_certificate,
    superdense_operational_certificate, hom_interference_certificate, hom_measurement_certificate⟩

example : HydrogenFiniteMassCertificate := unified_validation_with_quantum_protocols.1.2
example : HOMMeasurementCertificate := unified_validation_with_quantum_protocols.2.2.2.2

assert_pure_kernel teleportation_channel_certificate
assert_pure_kernel superdense_operational_certificate
assert_pure_kernel hom_interference_certificate
assert_pure_kernel hom_measurement_certificate
assert_no_sorry unified_validation_with_quantum_protocols
assert_pure_kernel unified_validation_with_quantum_protocols

def qubitSymmetricSubspaceDim (N : ℕ) : ℚ :=
  (N : ℚ) + 1

theorem werner_symmetric_subspace_dimension_and_universal_step_matches_derived :
    Quantum.CloningOptimality.symProj.trace = (qubitSymmetricSubspaceDim 2 : ℂ) ∧
    Quantum.CloningOptimality.antiProj.trace = 1 ∧
    (∀ N : ℕ, N ≠ 0 →
      wernerUniversalFidelity N = 1 / 2 + (qubitSymmetricSubspaceDim N + 1) / (6 * N)) ∧
    (∀ N k : ℕ, N ≠ 0 →
      wernerUniversalFidelity N - wernerUniversalFidelity (N + k) =
        (k : ℚ) / (3 * N * (N + k)) ∧
      phaseCovariantFidelityOdd N - phaseCovariantFidelityOdd (N + k) =
        (k : ℚ) / (4 * N * (N + k))) ∧
    buzek_hillery_universal_1to2_ceiling.interval ⊆ Set.Icc (83 / 100 : ℝ) (84 / 100) ∧
    TestablePrediction.isConsistent (alpha := CumminsNMRCloningTest) := by
  refine ⟨by rw [Quantum.CloningOptimality.symProj_trace]; unfold qubitSymmetricSubspaceDim; norm_num,
    Quantum.CloningOptimality.antiProj_trace,
    fun N hN => ?_,
    fun N k hN => ?_,
    buzek_hillery_universal_1to2_ceiling_band,
    cumminsNMRCloningTest_consistent⟩
  · have hNq : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hN
    unfold wernerUniversalFidelity qubitSymmetricSubspaceDim
    field_simp [hNq]
    ring
  · have hNq : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hN
    have hNk : (N + k : ℕ) ≠ 0 := Nat.add_pos_left (Nat.pos_of_ne_zero hN) k |>.ne'
    have hNkq : ((N + k : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hNk
    unfold wernerUniversalFidelity phaseCovariantFidelityOdd
    push_cast at hNkq ⊢
    constructor
    · field_simp [hNq, hNkq]
      ring
    · field_simp [hNq, hNkq]
      ring

def UniversalCloningCertificate : Prop :=
  ((∀ C : Quantum.UniversalCloning.Channel,
      Quantum.UniversalCloning.sixStateFidelity C ≤ ((wernerUniversalFidelity 2 : ℚ) : ℝ)) ∧
    Quantum.UniversalCloning.sixStateFidelity Quantum.UniversalCloning.bhChannel =
      ((wernerUniversalFidelity 2 : ℚ) : ℝ) ∧
    ((wernerUniversalFidelity 2 : ℚ) : ℝ) ∈
      buzek_hillery_universal_1to2_ceiling.interval ∧
    ((wernerUniversalFidelity 2 : ℚ) : ℝ) ∈
      cummins_nmr_cloning_fidelity.interval ∧
    (lamas_linares_photon_cloning_fidelity.value : ℝ) +
      lamas_linares_photon_cloning_fidelity.uncertainty <
      Quantum.UniversalCloning.sixStateFidelity Quantum.UniversalCloning.bhChannel) ∧
  (Quantum.CloningOptimality.symProj.trace = (qubitSymmetricSubspaceDim 2 : ℂ) ∧
    Quantum.CloningOptimality.antiProj.trace = 1 ∧
    (∀ N : ℕ, N ≠ 0 →
      wernerUniversalFidelity N = 1 / 2 + (qubitSymmetricSubspaceDim N + 1) / (6 * N)) ∧
    (∀ N k : ℕ, N ≠ 0 →
      wernerUniversalFidelity N - wernerUniversalFidelity (N + k) =
        (k : ℚ) / (3 * N * (N + k)) ∧
      phaseCovariantFidelityOdd N - phaseCovariantFidelityOdd (N + k) =
        (k : ℚ) / (4 * N * (N + k))) ∧
    buzek_hillery_universal_1to2_ceiling.interval ⊆ Set.Icc (83 / 100 : ℝ) (84 / 100) ∧
    TestablePrediction.isConsistent (alpha := CumminsNMRCloningTest))

theorem universal_cloning_certificate : UniversalCloningCertificate :=
  ⟨cloning_cptp_six_state_and_experiments_matches_derived,
    werner_symmetric_subspace_dimension_and_universal_step_matches_derived⟩

theorem mandelstam_tamm_cosine_orthogonality_and_universal_power_reciprocity_matches_derived :
    Real.cos mtSaturationCoefficient = 0 ∧
    (∀ x : ℝ, 0 ≤ x → x ≤ mtSaturationCoefficient → Real.cos x ≤ 0 →
      x = mtSaturationCoefficient) ∧
    (∀ n : ℕ,
      mtSaturationCoefficient ^ n * lloydCeilingCoefficient ^ n = 1 ∧
      mtSaturationCoefficient ^ (n + 2) + lloydCeilingCoefficient ^ (n + 2) =
        (mtSaturationCoefficient + lloydCeilingCoefficient) *
          (mtSaturationCoefficient ^ (n + 1) + lloydCeilingCoefficient ^ (n + 1)) -
        (mtSaturationCoefficient ^ n + lloydCeilingCoefficient ^ n)) ∧
    TestablePrediction.isConsistent (alpha := MandelstamTammCoefficientTest) ∧
    TestablePrediction.isConsistent (alpha := MargolusLevitinCoefficientTest) ∧
    TestablePrediction.isConsistent (alpha := LloydComputationCoefficientTest) := by
  refine ⟨by unfold mtSaturationCoefficient; exact Real.cos_pi_div_two,
    fun x _ hle hcos => ?_,
    fun n => ?_,
    mandelstamTammCoefficientTest_consistent,
    margolusLevitinCoefficientTest_consistent,
    lloydComputationCoefficientTest_consistent⟩
  · by_contra hne
    have hlt : x < mtSaturationCoefficient := lt_of_le_of_ne hle hne
    have hpi : -(Real.pi / 2) < x := by
      have hp : 0 < Real.pi / 2 := div_pos Real.pi_pos (by norm_num)
      linarith
    have hlt' : x < Real.pi / 2 := by
      simpa [mtSaturationCoefficient] using hlt
    have hpos : 0 < Real.cos x := Real.cos_pos_of_mem_Ioo ⟨hpi, hlt'⟩
    linarith
  · have hprod := mt_lloyd_product_eq_one
    have hpow : mtSaturationCoefficient ^ n * lloydCeilingCoefficient ^ n = 1 := by
      rw [← mul_pow, hprod, one_pow]
    refine ⟨hpow, ?_⟩
    calc
      mtSaturationCoefficient ^ (n + 2) + lloydCeilingCoefficient ^ (n + 2)
        = (mtSaturationCoefficient + lloydCeilingCoefficient) *
            (mtSaturationCoefficient ^ (n + 1) + lloydCeilingCoefficient ^ (n + 1)) -
          (mtSaturationCoefficient * lloydCeilingCoefficient) *
            (mtSaturationCoefficient ^ n + lloydCeilingCoefficient ^ n) := by ring
      _ = (mtSaturationCoefficient + lloydCeilingCoefficient) *
            (mtSaturationCoefficient ^ (n + 1) + lloydCeilingCoefficient ^ (n + 1)) -
          (mtSaturationCoefficient ^ n + lloydCeilingCoefficient ^ n) := by
            rw [hprod, one_mul]

def QuantumSpeedLimitCertificate : Prop :=
  (‖Quantum.MargolusLevitinFinite.balancedState‖ = 1 ∧
    inner ℂ Quantum.MargolusLevitinFinite.balancedState
      (Quantum.MargolusLevitinFinite.evolve (fun i : Fin 2 => (i.val : ℝ)) 1 Real.pi
        Quantum.MargolusLevitinFinite.balancedState) = 0 ∧
    Quantum.MargolusLevitinFinite.meanEnergy
      (Quantum.MargolusLevitinFinite.populations Quantum.MargolusLevitinFinite.balancedState)
      (fun i : Fin 2 => (i.val : ℝ)) * Real.pi = mtSaturationCoefficient ∧
    mtSaturationCoefficient ∈ mandelstam_tamm_saturation_coefficient.interval ∧
    mtSaturationCoefficient ∈ margolus_levitin_saturation_coefficient.interval ∧
    TestablePrediction.isConsistent (alpha := MandelstamTammCoefficientTest) ∧
    TestablePrediction.isConsistent (alpha := MargolusLevitinCoefficientTest)) ∧
  (Real.cos mtSaturationCoefficient = 0 ∧
    (∀ x : ℝ, 0 ≤ x → x ≤ mtSaturationCoefficient → Real.cos x ≤ 0 →
      x = mtSaturationCoefficient) ∧
    (∀ n : ℕ,
      mtSaturationCoefficient ^ n * lloydCeilingCoefficient ^ n = 1 ∧
      mtSaturationCoefficient ^ (n + 2) + lloydCeilingCoefficient ^ (n + 2) =
        (mtSaturationCoefficient + lloydCeilingCoefficient) *
          (mtSaturationCoefficient ^ (n + 1) + lloydCeilingCoefficient ^ (n + 1)) -
        (mtSaturationCoefficient ^ n + lloydCeilingCoefficient ^ n)) ∧
    TestablePrediction.isConsistent (alpha := MandelstamTammCoefficientTest) ∧
    TestablePrediction.isConsistent (alpha := MargolusLevitinCoefficientTest) ∧
    TestablePrediction.isConsistent (alpha := LloydComputationCoefficientTest))

theorem quantum_speed_limit_certificate : QuantumSpeedLimitCertificate :=
  ⟨qsl_balanced_qubit_saturation_matches_derived,
    mandelstam_tamm_cosine_orthogonality_and_universal_power_reciprocity_matches_derived⟩

open ElectroweakHiggs in
def ElectroweakHiggsCertificate : Prop :=
  electricChargeGen.mulVec (unitaryGaugeVEV (higgs_vev.value : ℝ)) = 0 ∧
  (weinbergRotation empiricalWeakCoupling_g empiricalHyperchargeCoupling_g').transpose *
    gaugeMassSqMatrix empiricalWeakCoupling_g empiricalHyperchargeCoupling_g'
      (higgs_vev.value : ℝ) *
    weinbergRotation empiricalWeakCoupling_g empiricalHyperchargeCoupling_g' =
      physicalGaugeMassSqMatrix empiricalWeakCoupling_g empiricalHyperchargeCoupling_g'
        (higgs_vev.value : ℝ) ∧
  rhoParameter empiricalWeakCoupling_g empiricalHyperchargeCoupling_g'
    (higgs_vev.value : ℝ) = 1 ∧
  sinWeinberg empiricalWeakCoupling_g empiricalHyperchargeCoupling_g' ^ 2 ∈
    Set.Icc (22337 / 100000 : ℝ) (22339 / 100000) ∧
  empiricalWeakCoupling_g ∈ Set.Icc (652 / 1000 : ℝ) (653 / 1000) ∧
  empiricalHyperchargeCoupling_g' ∈ Set.Icc (350 / 1000 : ℝ) (351 / 1000) ∧
  empiricalQuarticCoupling_lambda ∈ Set.Icc (129 / 1000 : ℝ) (130 / 1000) ∧
  TestablePrediction.isConsistent (alpha := WBosonMassTest) ∧
  TestablePrediction.isConsistent (alpha := ZBosonMassTest) ∧
  TestablePrediction.isConsistent (alpha := HiggsMassTest) ∧
  TestablePrediction.isConsistent (alpha := HiggsVEVTest)

theorem electroweak_higgs_certificate : ElectroweakHiggsCertificate :=
  ElectroweakHiggs.electroweak_keystone_master_bridge

theorem casimir_qft_universal_dilation_and_areal_work (ℏ c d k : ℝ) (hd : d ≠ 0) (hk : k ≠ 0) :
    cas_qhe_w5_casimirEnergyPerAreaQFT ℏ c (k * d) =
      cas_qhe_w5_casimirEnergyPerAreaQFT ℏ c d / k ^ 3 ∧
    casimirPressureQFT ℏ c (k * d) = casimirPressureQFT ℏ c d / k ^ 4 ∧
    cas_qhe_w5_casimirEnergyPerAreaQFT ℏ c (k * d) -
      cas_qhe_w5_casimirEnergyPerAreaQFT ℏ c d =
      ((k ^ 3 - 1) / (3 * k ^ 3)) * d * casimirPressureQFT ℏ c d := by
  have hd3 : d ^ 3 ≠ 0 := pow_ne_zero 3 hd
  have hd4 : d ^ 4 ≠ 0 := pow_ne_zero 4 hd
  have hk3 : k ^ 3 ≠ 0 := pow_ne_zero 3 hk
  have hk4 : k ^ 4 ≠ 0 := pow_ne_zero 4 hk
  refine ⟨?_, ?_, ?_⟩
  · unfold cas_qhe_w5_casimirEnergyPerAreaQFT
    field_simp [hd3, hk3]
  · unfold casimirPressureQFT
    field_simp [hd4, hk4]
  · unfold cas_qhe_w5_casimirEnergyPerAreaQFT casimirPressureQFT
    field_simp [hd, hd3, hd4, hk3]
    ring

theorem casimir_zeta_mode_sum_and_universal_dilation_matches_derived :
    (riemannZeta (-3 : ℂ)).re = 1 / 120 ∧
    (riemannZeta (-1 : ℂ)).re = -1 / 12 ∧
    (∀ d : ℝ, d ≠ 0 → ∀ n : ℕ,
      Physics.Quantum.CasimirModeSum.dirichletStandingWave d n d = 0 ∧
      Physics.Quantum.CasimirModeSum.dirichletModeWavenumber d (n + 1) -
        Physics.Quantum.CasimirModeSum.dirichletModeWavenumber d n = Real.pi / d) ∧
    (∀ ℏ c d : ℝ,
      Physics.Quantum.CasimirModeSum.casimirEnergyPerAreaFromZeta ℏ c d =
        cas_qhe_w5_casimirEnergyPerAreaQFT ℏ c d ∧
      Physics.Quantum.CasimirModeSum.casimirAttractivePressureMagnitude ℏ c d =
        casimirPressureQFT ℏ c d) ∧
    (∀ ℏ c d : ℝ, d ≠ 0 →
      HasDerivAt (cas_qhe_w5_casimirEnergyPerAreaQFT ℏ c) (casimirPressureQFT ℏ c d) d) ∧
    (∀ ℏ c d k : ℝ, d ≠ 0 → k ≠ 0 →
      cas_qhe_w5_casimirEnergyPerAreaQFT ℏ c (k * d) =
        cas_qhe_w5_casimirEnergyPerAreaQFT ℏ c d / k ^ 3 ∧
      casimirPressureQFT ℏ c (k * d) = casimirPressureQFT ℏ c d / k ^ 4 ∧
      cas_qhe_w5_casimirEnergyPerAreaQFT ℏ c (k * d) -
        cas_qhe_w5_casimirEnergyPerAreaQFT ℏ c d =
        ((k ^ 3 - 1) / (3 * k ^ 3)) * d * casimirPressureQFT ℏ c d) ∧
    TestablePrediction.isConsistent (alpha := CasimirEffectTest) ∧
    TestablePrediction.isConsistent (alpha := CasimirLamoreauxTest) := by
  refine ⟨Physics.Quantum.CasimirModeSum.riemannZeta_neg_three_re,
    Physics.Quantum.CasimirModeSum.riemannZeta_neg_one_re,
    fun d hd n =>
      ⟨Physics.Quantum.CasimirModeSum.dirichletStandingWave_zero_right d hd n,
       Physics.Quantum.CasimirModeSum.dirichletModeWavenumber_spacing d n⟩,
    fun ℏ c d => ?_,
    fun ℏ c d hd => ?_,
    casimir_qft_universal_dilation_and_areal_work,
    casimirEffectTest_consistent,
    casimirLamoreauxTest_consistent⟩
  · constructor
    · rw [Physics.Quantum.CasimirModeSum.casimirEnergyPerAreaFromZeta_eq]
      unfold cas_qhe_w5_casimirEnergyPerAreaQFT
      ring
    · rw [Physics.Quantum.CasimirModeSum.casimirAttractivePressureMagnitude_eq]
      rfl
  · have hfun : cas_qhe_w5_casimirEnergyPerAreaQFT ℏ c =
        Physics.Quantum.CasimirModeSum.casimirEnergyPerAreaFromZeta ℏ c := by
      ext x
      rw [Physics.Quantum.CasimirModeSum.casimirEnergyPerAreaFromZeta_eq]
      unfold cas_qhe_w5_casimirEnergyPerAreaQFT
      ring
    have hval : casimirPressureQFT ℏ c d =
        -Physics.Quantum.CasimirModeSum.casimirPressureFromZeta ℏ c d := by
      unfold casimirPressureQFT Physics.Quantum.CasimirModeSum.casimirPressureFromZeta
      ring
    rw [hfun, hval]
    exact Physics.Quantum.CasimirModeSum.hasDerivAt_casimirEnergyPerAreaFromZeta ℏ c d hd

def CasimirModeSumCertificate : Prop :=
  (riemannZeta (-3 : ℂ)).re = 1 / 120 ∧
  (riemannZeta (-1 : ℂ)).re = -1 / 12 ∧
  (∀ d : ℝ, d ≠ 0 → ∀ n : ℕ,
    Physics.Quantum.CasimirModeSum.dirichletStandingWave d n d = 0 ∧
    Physics.Quantum.CasimirModeSum.dirichletModeWavenumber d (n + 1) -
      Physics.Quantum.CasimirModeSum.dirichletModeWavenumber d n = Real.pi / d) ∧
  (∀ ℏ c d : ℝ,
    Physics.Quantum.CasimirModeSum.casimirEnergyPerAreaFromZeta ℏ c d =
      cas_qhe_w5_casimirEnergyPerAreaQFT ℏ c d ∧
    Physics.Quantum.CasimirModeSum.casimirAttractivePressureMagnitude ℏ c d =
      casimirPressureQFT ℏ c d) ∧
  (∀ ℏ c d : ℝ, d ≠ 0 →
    HasDerivAt (cas_qhe_w5_casimirEnergyPerAreaQFT ℏ c) (casimirPressureQFT ℏ c d) d) ∧
  (∀ ℏ c d k : ℝ, d ≠ 0 → k ≠ 0 →
    cas_qhe_w5_casimirEnergyPerAreaQFT ℏ c (k * d) =
      cas_qhe_w5_casimirEnergyPerAreaQFT ℏ c d / k ^ 3 ∧
    casimirPressureQFT ℏ c (k * d) = casimirPressureQFT ℏ c d / k ^ 4 ∧
    cas_qhe_w5_casimirEnergyPerAreaQFT ℏ c (k * d) -
      cas_qhe_w5_casimirEnergyPerAreaQFT ℏ c d =
      ((k ^ 3 - 1) / (3 * k ^ 3)) * d * casimirPressureQFT ℏ c d) ∧
  TestablePrediction.isConsistent (alpha := CasimirEffectTest) ∧
  TestablePrediction.isConsistent (alpha := CasimirLamoreauxTest)

theorem casimir_mode_sum_certificate : CasimirModeSumCertificate :=
  casimir_zeta_mode_sum_and_universal_dilation_matches_derived

theorem schwarzschild_geodesic_photon_sphere_extremum_matches_derived :
    (∀ M r : ℝ, r ≠ 0 →
      HasDerivAt (Physics.Gravity.PhotonSphere.schwarzschildNullPotential M)
        (Physics.Gravity.PhotonSphere.schwarzschildNullPotentialDeriv M r) r ∧
      (Physics.Gravity.PhotonSphere.schwarzschildNullPotentialDeriv M r = 0 ↔
        r = Physics.Gravity.PhotonSphere.photonSphereRadius M)) ∧
    (∀ M r : ℝ, 0 < M → 0 < r →
      Physics.Gravity.PhotonSphere.schwarzschildNullPotential M r ≤
        Physics.Gravity.PhotonSphere.schwarzschildNullPotential M
          (Physics.Gravity.PhotonSphere.photonSphereRadius M) ∧
      Physics.Gravity.PhotonSphere.schwarzschildNullPotential M
        (Physics.Gravity.PhotonSphere.photonSphereRadius M) = 1 / (27 * M ^ 2) ∧
      (Physics.Gravity.PhotonSphere.criticalImpactParameter M) ^ 2 =
        Physics.Gravity.PhotonSphere.criticalImpactParameterSq M) ∧
    Physics.Gravity.PhotonSphere.criticalImpactParameter 1 = 3 * Real.sqrt 3 ∧
    Physics.Gravity.PhotonSphere.criticalImpactParameter 1 ∈
      kerr_shadow_radius_coefficient.interval ∧
    (∀ M D α β : ℝ, β ≠ 0 →
      Physics.Gravity.PhotonSphere.shadowAngularDiameter (α * M) (β * D) =
        (α / β) * Physics.Gravity.PhotonSphere.shadowAngularDiameter M D) ∧
    TestablePrediction.isConsistent (alpha := EHTM872019Test) ∧
    TestablePrediction.isConsistent (alpha := EHTSgrA2022Test) ∧
    kerr_shadow_radius_coefficient.interval ⊆ Set.Icc (518 / 100 : ℝ) (521 / 100) := by
  refine ⟨fun M r hr =>
      ⟨Physics.Gravity.PhotonSphere.hasDerivAt_schwarzschildNullPotential M r hr,
       Physics.Gravity.PhotonSphere.schwarzschildNullPotentialDeriv_eq_zero_iff M r hr⟩,
    fun M r hM hr =>
      ⟨Physics.Gravity.PhotonSphere.schwarzschildNullPotential_le_peak M r hM hr,
       Physics.Gravity.PhotonSphere.schwarzschildNullPotential_at_photonSphere M (ne_of_gt hM),
       Physics.Gravity.PhotonSphere.criticalImpactParameter_sq_eq M (ne_of_gt hM)⟩,
    by simpa using Physics.Gravity.PhotonSphere.criticalImpactParameter_eq_three_sqrt_three 1,
    ?_,
    fun M D α β hβ =>
      (Physics.Gravity.PhotonSphere.shadowAngularDiameter_universal_scaling M D α β hβ).1,
    ehtM872019Test_consistent,
    ehtSgrA2022Test_consistent,
    kerr_shadow_radius_coefficient_band⟩
  have h1 : Physics.Gravity.PhotonSphere.criticalImpactParameter 1 = Real.sqrt 27 := by
    unfold Physics.Gravity.PhotonSphere.criticalImpactParameter
    ring
  rw [h1]
  have hband := kerr_shadow_coefficient_in_measured_sigma_band
  rw [Set.mem_Icc] at hband
  unfold TheoryValue.interval kerr_shadow_radius_coefficient
  rw [Set.mem_Icc]
  push_cast
  constructor <;> linarith [hband.1, hband.2]

def PhotonSphereShadowCertificate : Prop :=
  (∀ M r : ℝ, r ≠ 0 →
    HasDerivAt (Physics.Gravity.PhotonSphere.schwarzschildNullPotential M)
      (Physics.Gravity.PhotonSphere.schwarzschildNullPotentialDeriv M r) r ∧
    (Physics.Gravity.PhotonSphere.schwarzschildNullPotentialDeriv M r = 0 ↔
      r = Physics.Gravity.PhotonSphere.photonSphereRadius M)) ∧
  (∀ M r : ℝ, 0 < M → 0 < r →
    Physics.Gravity.PhotonSphere.schwarzschildNullPotential M r ≤
      Physics.Gravity.PhotonSphere.schwarzschildNullPotential M
        (Physics.Gravity.PhotonSphere.photonSphereRadius M) ∧
    Physics.Gravity.PhotonSphere.schwarzschildNullPotential M
      (Physics.Gravity.PhotonSphere.photonSphereRadius M) = 1 / (27 * M ^ 2) ∧
    (Physics.Gravity.PhotonSphere.criticalImpactParameter M) ^ 2 =
      Physics.Gravity.PhotonSphere.criticalImpactParameterSq M) ∧
  Physics.Gravity.PhotonSphere.criticalImpactParameter 1 = 3 * Real.sqrt 3 ∧
  Physics.Gravity.PhotonSphere.criticalImpactParameter 1 ∈
    kerr_shadow_radius_coefficient.interval ∧
  (∀ M D α β : ℝ, β ≠ 0 →
    Physics.Gravity.PhotonSphere.shadowAngularDiameter (α * M) (β * D) =
      (α / β) * Physics.Gravity.PhotonSphere.shadowAngularDiameter M D) ∧
  TestablePrediction.isConsistent (alpha := EHTM872019Test) ∧
  TestablePrediction.isConsistent (alpha := EHTSgrA2022Test) ∧
  kerr_shadow_radius_coefficient.interval ⊆ Set.Icc (518 / 100 : ℝ) (521 / 100)

theorem photon_sphere_shadow_certificate : PhotonSphereShadowCertificate :=
  schwarzschild_geodesic_photon_sphere_extremum_matches_derived

def suNAdjointCasimir (Nc : ℝ) : ℝ := Nc

noncomputable def suNFundamentalDynkinIndex : ℝ := 1 / 2

noncomputable def qcdOneLoopBeta0 (Nc Nf : ℝ) : ℝ :=
  (11 / 3) * suNAdjointCasimir Nc - (4 / 3) * suNFundamentalDynkinIndex * Nf

noncomputable def oneLoopAlphaInv (α0_inv Nc Nf μ0 μ : ℝ) : ℝ :=
  α0_inv + (qcdOneLoopBeta0 Nc Nf / (2 * Real.pi)) * Real.log (μ / μ0)

theorem qcd_one_loop_rg_calculus_and_flavor_threshold_matches_derived :
    (∀ Nc Nf : ℝ,
      qcdOneLoopBeta0 Nc Nf = (11 * Nc - 2 * Nf) / 3 ∧
      (0 < qcdOneLoopBeta0 Nc Nf ↔ 2 * Nf < 11 * Nc)) ∧
    (∀ N : ℕ,
      qcdOneLoopBeta0 (N : ℝ) 0 / (16 * Real.pi ^ 2) =
        Constructive.betaCoefficient_SUN N) ∧
    qcdOneLoopBeta0 3 0 = 11 ∧
    qcdOneLoopBeta0 3 5 = 23 / 3 ∧
    qcdOneLoopBeta0 3 6 = 7 ∧
    (∀ α0_inv Nc Nf μ0 μ : ℝ, 0 < μ0 → 0 < μ →
      HasDerivAt (oneLoopAlphaInv α0_inv Nc Nf μ0)
        (qcdOneLoopBeta0 Nc Nf / (2 * Real.pi * μ)) μ) ∧
    (∀ α0_inv Nc Nf μ1 μ2 μ3 : ℝ, 0 < μ1 → 0 < μ2 → 0 < μ3 →
      oneLoopAlphaInv (oneLoopAlphaInv α0_inv Nc Nf μ1 μ2) Nc Nf μ2 μ3 =
        oneLoopAlphaInv α0_inv Nc Nf μ1 μ3) ∧
    oneLoopAlphaInv 0 3 5 9119 100000 ∈ Set.Icc (27 / 10 : ℝ) (63 / 20) ∧
    ((alpha_s_1tev.value : ℝ)⁻¹ - (alpha_s_mz.value : ℝ)⁻¹) ∈
      Set.Icc (27 / 10 : ℝ) (63 / 20) ∧
    TestablePrediction.isConsistent (alpha := AsymptoticFreedomTest) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    alpha_s_one_loop_slope_lock.1, asymptoticFreedomTest_consistent⟩
  · intro Nc Nf
    have hEq : qcdOneLoopBeta0 Nc Nf = (11 * Nc - 2 * Nf) / 3 := by
      unfold qcdOneLoopBeta0 suNAdjointCasimir suNFundamentalDynkinIndex
      ring
    refine ⟨hEq, ?_⟩
    rw [hEq]
    constructor <;> intro h <;> linarith
  · intro N
    unfold qcdOneLoopBeta0 suNAdjointCasimir suNFundamentalDynkinIndex
      Constructive.betaCoefficient_SUN
    ring
  · unfold qcdOneLoopBeta0 suNAdjointCasimir suNFundamentalDynkinIndex; norm_num
  · unfold qcdOneLoopBeta0 suNAdjointCasimir suNFundamentalDynkinIndex; norm_num
  · unfold qcdOneLoopBeta0 suNAdjointCasimir suNFundamentalDynkinIndex; norm_num
  · intro α0_inv Nc Nf μ0 μ hμ0 hμ
    have hμ0_ne : μ0 ≠ 0 := ne_of_gt hμ0
    have hμ_ne : μ ≠ 0 := ne_of_gt hμ
    have hdiv : HasDerivAt (fun x : ℝ => x / μ0) (1 / μ0) μ := by
      simpa using (hasDerivAt_id μ).div_const μ0
    have hlog : HasDerivAt (fun x : ℝ => Real.log (x / μ0)) ((μ / μ0)⁻¹ * (1 / μ0)) μ := by
      simpa [Function.comp_def] using
        (Real.hasDerivAt_log (div_ne_zero hμ_ne hμ0_ne)).comp μ hdiv
    have hmul : HasDerivAt (oneLoopAlphaInv α0_inv Nc Nf μ0)
        ((qcdOneLoopBeta0 Nc Nf / (2 * Real.pi)) * ((μ / μ0)⁻¹ * (1 / μ0))) μ := by
      unfold oneLoopAlphaInv
      simpa using (hlog.const_mul (qcdOneLoopBeta0 Nc Nf / (2 * Real.pi))).const_add α0_inv
    convert hmul using 1
    field_simp
  · intro α0_inv Nc Nf μ1 μ2 μ3 hμ1 hμ2 hμ3
    have hμ1_ne : μ1 ≠ 0 := ne_of_gt hμ1
    have hμ2_ne : μ2 ≠ 0 := ne_of_gt hμ2
    have hμ3_ne : μ3 ≠ 0 := ne_of_gt hμ3
    unfold oneLoopAlphaInv
    have hprod : (μ2 / μ1) * (μ3 / μ2) = μ3 / μ1 := by
      field_simp
    have hlog : Real.log (μ2 / μ1) + Real.log (μ3 / μ2) = Real.log (μ3 / μ1) := by
      rw [← Real.log_mul (div_ne_zero hμ2_ne hμ1_ne) (div_ne_zero hμ3_ne hμ2_ne), hprod]
    calc α0_inv + qcdOneLoopBeta0 Nc Nf / (2 * Real.pi) * Real.log (μ2 / μ1) +
          qcdOneLoopBeta0 Nc Nf / (2 * Real.pi) * Real.log (μ3 / μ2)
        = α0_inv + qcdOneLoopBeta0 Nc Nf / (2 * Real.pi) *
            (Real.log (μ2 / μ1) + Real.log (μ3 / μ2)) := by ring
      _ = α0_inv + qcdOneLoopBeta0 Nc Nf / (2 * Real.pi) * Real.log (μ3 / μ1) := by
          rw [hlog]
  · have hb : qcdOneLoopBeta0 3 5 / (2 * Real.pi) = 23 / (6 * Real.pi) := by
      unfold qcdOneLoopBeta0 suNAdjointCasimir suNFundamentalDynkinIndex
      ring
    unfold oneLoopAlphaInv
    rw [zero_add, hb]
    exact alpha_s_one_loop_slope_lock.2

def QCDAsymptoticFreedomCertificate : Prop :=
  (∀ Nc Nf : ℝ,
    qcdOneLoopBeta0 Nc Nf = (11 * Nc - 2 * Nf) / 3 ∧
    (0 < qcdOneLoopBeta0 Nc Nf ↔ 2 * Nf < 11 * Nc)) ∧
  (∀ N : ℕ,
    qcdOneLoopBeta0 (N : ℝ) 0 / (16 * Real.pi ^ 2) =
      Constructive.betaCoefficient_SUN N) ∧
  qcdOneLoopBeta0 3 0 = 11 ∧
  qcdOneLoopBeta0 3 5 = 23 / 3 ∧
  qcdOneLoopBeta0 3 6 = 7 ∧
  (∀ α0_inv Nc Nf μ0 μ : ℝ, 0 < μ0 → 0 < μ →
    HasDerivAt (oneLoopAlphaInv α0_inv Nc Nf μ0)
      (qcdOneLoopBeta0 Nc Nf / (2 * Real.pi * μ)) μ) ∧
  (∀ α0_inv Nc Nf μ1 μ2 μ3 : ℝ, 0 < μ1 → 0 < μ2 → 0 < μ3 →
    oneLoopAlphaInv (oneLoopAlphaInv α0_inv Nc Nf μ1 μ2) Nc Nf μ2 μ3 =
      oneLoopAlphaInv α0_inv Nc Nf μ1 μ3) ∧
  oneLoopAlphaInv 0 3 5 9119 100000 ∈ Set.Icc (27 / 10 : ℝ) (63 / 20) ∧
  ((alpha_s_1tev.value : ℝ)⁻¹ - (alpha_s_mz.value : ℝ)⁻¹) ∈
    Set.Icc (27 / 10 : ℝ) (63 / 20) ∧
  TestablePrediction.isConsistent (alpha := AsymptoticFreedomTest)

theorem qcd_asymptotic_freedom_certificate : QCDAsymptoticFreedomCertificate :=
  qcd_one_loop_rg_calculus_and_flavor_threshold_matches_derived

noncomputable def schwarzschildSurfaceGravity (M : ℝ) : ℝ :=
  1 / (4 * M)

noncomputable def hawkingTemperature (M : ℝ) : ℝ :=
  schwarzschildSurfaceGravity M / (2 * Real.pi)

theorem bekenstein_hawking_first_law_and_universal_scaling_matches_derived :
    (∀ M : ℝ,
      HasDerivAt bekensteinHawkingEntropy (8 * Real.pi * M) M ∧
      bekensteinHawkingEntropy M = schwarzschildHorizonArea M / 4) ∧
    (∀ M : ℝ, M ≠ 0 →
      8 * Real.pi * M = 1 / hawkingTemperature M ∧
      2 * hawkingTemperature M * bekensteinHawkingEntropy M = M) ∧
    (∀ k M : ℝ,
      bekensteinHawkingEntropy (k * M) = k ^ 2 * bekensteinHawkingEntropy M ∧
      schwarzschildHorizonArea (k * M) = k ^ 2 * schwarzschildHorizonArea M) ∧
    (∀ m₁ m₂ : ℝ,
      Holography.hawk_rad_s987_minRemnantMass m₁ m₂ +
        Holography.radiatedEnergyBound m₁ m₂ = m₁ + m₂ ∧
      schwarzschildHorizonArea (Holography.hawk_rad_s987_minRemnantMass m₁ m₂) =
        schwarzschildHorizonArea m₁ + schwarzschildHorizonArea m₂) ∧
    TestablePrediction.isConsistent (alpha := SgrABekensteinTest) ∧
    TestablePrediction.isConsistent (alpha := M87BekensteinTest) ∧
    TestablePrediction.isConsistent (alpha := Holography.HawkingRadiatedEnergyTest) := by
  refine ⟨?_, ?_, ?_,
    Holography.hawk_rad_s987_min_remnant_mass_and_horizon_area_matches_derived.1,
    sgrABekensteinTest_consistent,
    m87BekensteinTest_consistent,
    Holography.hawkingRadiatedEnergyTest_consistent⟩
  · intro M
    refine ⟨?_, bekensteinHawking_eq_area_div_four M⟩
    unfold bekensteinHawkingEntropy
    have hsq : HasDerivAt (fun x : ℝ => x ^ 2) (2 * M) M := by
      simpa using hasDerivAt_pow 2 M
    have hmul := hsq.const_mul (4 * Real.pi)
    convert hmul using 1
    ring
  · intro M hM
    have hpi : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
    unfold hawkingTemperature schwarzschildSurfaceGravity bekensteinHawkingEntropy
    constructor
    · field_simp; ring
    · field_simp
  · intro k M
    unfold bekensteinHawkingEntropy schwarzschildHorizonArea schwarzschildRadius
    constructor <;> ring

def BlackHoleThermodynamicsCertificate : Prop :=
  (∀ M : ℝ,
    HasDerivAt bekensteinHawkingEntropy (8 * Real.pi * M) M ∧
    bekensteinHawkingEntropy M = schwarzschildHorizonArea M / 4) ∧
  (∀ M : ℝ, M ≠ 0 →
    8 * Real.pi * M = 1 / hawkingTemperature M ∧
    2 * hawkingTemperature M * bekensteinHawkingEntropy M = M) ∧
  (∀ k M : ℝ,
    bekensteinHawkingEntropy (k * M) = k ^ 2 * bekensteinHawkingEntropy M ∧
    schwarzschildHorizonArea (k * M) = k ^ 2 * schwarzschildHorizonArea M) ∧
  (∀ m₁ m₂ : ℝ,
    Holography.hawk_rad_s987_minRemnantMass m₁ m₂ +
      Holography.radiatedEnergyBound m₁ m₂ = m₁ + m₂ ∧
    schwarzschildHorizonArea (Holography.hawk_rad_s987_minRemnantMass m₁ m₂) =
      schwarzschildHorizonArea m₁ + schwarzschildHorizonArea m₂) ∧
  TestablePrediction.isConsistent (alpha := SgrABekensteinTest) ∧
  TestablePrediction.isConsistent (alpha := M87BekensteinTest) ∧
  TestablePrediction.isConsistent (alpha := Holography.HawkingRadiatedEnergyTest)

theorem black_hole_thermodynamics_certificate : BlackHoleThermodynamicsCertificate :=
  bekenstein_hawking_first_law_and_universal_scaling_matches_derived

noncomputable def binaryShannonEntropy (p : ℝ) : ℝ :=
  -p * Real.log p - (1 - p) * Real.log (1 - p)

theorem landauer_shannon_entropy_max_and_universal_scaling_matches_derived :
    (∀ p : ℝ, 0 < p → p < 1 →
      HasDerivAt binaryShannonEntropy (Real.log (1 - p) - Real.log p) p ∧
      binaryShannonEntropy p ≤ Real.log 2) ∧
    binaryShannonEntropy (1 / 2) = Real.log 2 ∧
    Real.log (1 - (1 / 2 : ℝ)) - Real.log (1 / 2 : ℝ) = 0 ∧
    (∀ kB T c : ℝ,
      kB * T * binaryShannonEntropy (1 / 2) = landauer_w5_jouleFloor kB T ∧
      landauer_w5_jouleFloor kB (c * T) = c * landauer_w5_jouleFloor kB T) ∧
    landauerCompatible landauer_erasure_jun.value ∧
    ¬ sub_landauer_mutant.consistentWith
        (TestablePrediction.theoreticalBound (alpha := LandauerTest)) ∧
    TestablePrediction.isConsistent (alpha := LandauerTest) ∧
    TestablePrediction.isConsistent (alpha := LandauerBerutTest) := by
  have hhalf : binaryShannonEntropy (1 / 2) = Real.log 2 := by
    unfold binaryShannonEntropy
    have h1 : (1 - (1 / 2 : ℝ)) = (2 : ℝ)⁻¹ := by norm_num
    have h2 : (1 / 2 : ℝ) = (2 : ℝ)⁻¹ := by norm_num
    rw [h1, h2, Real.log_inv]
    ring
  refine ⟨?_, hhalf, by norm_num, ?_,
    jun_is_landauer_compatible,
    sub_landauer_claim_falsified,
    landauerTest_consistent,
    landauerBerutTest_consistent⟩
  · intro p hp0 hp1
    have h1p : 0 < 1 - p := sub_pos.mpr hp1
    have hp_ne : p ≠ 0 := ne_of_gt hp0
    have h1p_ne : 1 - p ≠ 0 := ne_of_gt h1p
    refine ⟨?_, ?_⟩
    · have hd1 : HasDerivAt (fun x : ℝ => -x * Real.log x)
          ((-1) * Real.log p + (-p) * p⁻¹) p :=
        (hasDerivAt_id p).neg.mul (Real.hasDerivAt_log hp_ne)
      have hsub : HasDerivAt (fun x : ℝ => 1 - x) (-1) p := by
        have h := (hasDerivAt_const p (1 : ℝ)).sub (hasDerivAt_id p)
        norm_num at h
        exact h
      have hd2 : HasDerivAt (fun x : ℝ => (1 - x) * Real.log (1 - x))
          ((-1) * Real.log (1 - p) + (1 - p) * ((1 - p)⁻¹ * (-1))) p :=
        hsub.mul ((Real.hasDerivAt_log h1p_ne).comp p hsub)
      have htot : HasDerivAt binaryShannonEntropy
          ((-1) * Real.log p + (-p) * p⁻¹ -
            ((-1) * Real.log (1 - p) + (1 - p) * ((1 - p)⁻¹ * (-1)))) p :=
        hd1.sub hd2
      refine htot.congr_deriv ?_
      have hcancel1 : (-p) * p⁻¹ = -1 := by
        rw [neg_mul, mul_inv_cancel₀ hp_ne]
      have hcancel2 : (1 - p) * ((1 - p)⁻¹ * (-1)) = -1 := by
        rw [← mul_assoc, mul_inv_cancel₀ h1p_ne, one_mul]
      rw [hcancel1, hcancel2]
      ring
    · have h2p_pos : 0 < 1 / (2 * p) := by positivity
      have h21p_pos : 0 < 1 / (2 * (1 - p)) := by positivity
      have hlog1 := Real.log_le_sub_one_of_pos h2p_pos
      have hlog2 := Real.log_le_sub_one_of_pos h21p_pos
      have hrew1 : Real.log (1 / (2 * p)) = -Real.log 2 - Real.log p := by
        rw [one_div, Real.log_inv, Real.log_mul (by norm_num) hp_ne]
        ring
      have hrew2 : Real.log (1 / (2 * (1 - p))) = -Real.log 2 - Real.log (1 - p) := by
        rw [one_div, Real.log_inv, Real.log_mul (by norm_num) h1p_ne]
        ring
      rw [hrew1] at hlog1
      rw [hrew2] at hlog2
      have hm1 : p * (-Real.log 2 - Real.log p) ≤ p * (1 / (2 * p) - 1) :=
        mul_le_mul_of_nonneg_left hlog1 (le_of_lt hp0)
      have hm2 : (1 - p) * (-Real.log 2 - Real.log (1 - p)) ≤
          (1 - p) * (1 / (2 * (1 - p)) - 1) :=
        mul_le_mul_of_nonneg_left hlog2 (le_of_lt h1p)
      have hr1 : p * (1 / (2 * p) - 1) = 1 / 2 - p := by
        field_simp
      have hr2 : (1 - p) * (1 / (2 * (1 - p)) - 1) = 1 / 2 - (1 - p) := by
        field_simp
      rw [hr1] at hm1
      rw [hr2] at hm2
      unfold binaryShannonEntropy
      linarith
  · intro kB T c
    rw [hhalf]
    unfold landauer_w5_jouleFloor
    constructor <;> ring

def LandauerThermodynamicsCertificate : Prop :=
  (∀ p : ℝ, 0 < p → p < 1 →
    HasDerivAt binaryShannonEntropy (Real.log (1 - p) - Real.log p) p ∧
    binaryShannonEntropy p ≤ Real.log 2) ∧
  binaryShannonEntropy (1 / 2) = Real.log 2 ∧
  Real.log (1 - (1 / 2 : ℝ)) - Real.log (1 / 2 : ℝ) = 0 ∧
  (∀ kB T c : ℝ,
    kB * T * binaryShannonEntropy (1 / 2) = landauer_w5_jouleFloor kB T ∧
    landauer_w5_jouleFloor kB (c * T) = c * landauer_w5_jouleFloor kB T) ∧
  landauerCompatible landauer_erasure_jun.value ∧
  ¬ sub_landauer_mutant.consistentWith
      (TestablePrediction.theoreticalBound (alpha := LandauerTest)) ∧
  TestablePrediction.isConsistent (alpha := LandauerTest) ∧
  TestablePrediction.isConsistent (alpha := LandauerBerutTest)

theorem landauer_thermodynamics_certificate : LandauerThermodynamicsCertificate :=
  landauer_shannon_entropy_max_and_universal_scaling_matches_derived

theorem josephson_winding_and_metrology_triangle_matches_derived :
    (∀ qOverHbar Φ : ℝ,
      Complex.exp (Complex.I * ((qOverHbar * Φ : ℝ) : ℂ)) = 1 ↔
        ∃ n : ℤ, qOverHbar * Φ = 2 * Real.pi * (n : ℝ)) ∧
    (∀ φ₀ twoEoverHbar V t : ℝ,
      HasDerivAt (josephsonPhase φ₀ twoEoverHbar V) (twoEoverHbar * V) t) ∧
    (∀ φ₀ twoEoverHbar V c t : ℝ,
      josephsonPhase φ₀ twoEoverHbar (c * V) t - φ₀ =
        c * (josephsonPhase φ₀ twoEoverHbar V t - φ₀)) ∧
    josephsonConstantGHzPerVolt * fluxQuantumFemtoWeber = 10 ^ 6 ∧
    josephsonConstantGHzPerVolt ^ 2 * vonKlitzingConstantOhm =
      4 * 10 ^ 24 / 662607015 ∧
    vonKlitzingConstantOhm =
      (4 * 10 ^ 24 / 662607015) / josephsonConstantGHzPerVolt ^ 2 ∧
    TestablePrediction.isConsistent (alpha := JosephsonCgpmTest) ∧
    TestablePrediction.isConsistent (alpha := JosephsonSi2019Test) ∧
    TestablePrediction.isConsistent (alpha := FluxQuantumDeaverFairbankTest) ∧
    TestablePrediction.isConsistent (alpha := ShapiroStep10GHzTest) := by
  refine ⟨condensate_singlevalued_iff,
    josephsonPhase_hasDerivAt,
    fun φ₀ twoEoverHbar V c t => by unfold josephsonPhase; ring,
    josephsonConstant_mul_fluxQuantum,
    josephsonConstant_sq_mul_vonKlitzing,
    vonKlitzing_determined_by_josephson,
    josephsonCgpmTest_consistent,
    josephsonSi2019Test_consistent,
    fluxQuantumDeaverFairbankTest_consistent,
    shapiroStep10GHzTest_consistent⟩

def JosephsonMetrologyCertificate : Prop :=
  (∀ qOverHbar Φ : ℝ,
    Complex.exp (Complex.I * ((qOverHbar * Φ : ℝ) : ℂ)) = 1 ↔
      ∃ n : ℤ, qOverHbar * Φ = 2 * Real.pi * (n : ℝ)) ∧
  (∀ φ₀ twoEoverHbar V t : ℝ,
    HasDerivAt (josephsonPhase φ₀ twoEoverHbar V) (twoEoverHbar * V) t) ∧
  (∀ φ₀ twoEoverHbar V c t : ℝ,
    josephsonPhase φ₀ twoEoverHbar (c * V) t - φ₀ =
      c * (josephsonPhase φ₀ twoEoverHbar V t - φ₀)) ∧
  josephsonConstantGHzPerVolt * fluxQuantumFemtoWeber = 10 ^ 6 ∧
  josephsonConstantGHzPerVolt ^ 2 * vonKlitzingConstantOhm =
    4 * 10 ^ 24 / 662607015 ∧
  vonKlitzingConstantOhm =
    (4 * 10 ^ 24 / 662607015) / josephsonConstantGHzPerVolt ^ 2 ∧
  TestablePrediction.isConsistent (alpha := JosephsonCgpmTest) ∧
  TestablePrediction.isConsistent (alpha := JosephsonSi2019Test) ∧
  TestablePrediction.isConsistent (alpha := FluxQuantumDeaverFairbankTest) ∧
  TestablePrediction.isConsistent (alpha := ShapiroStep10GHzTest)

theorem josephson_metrology_certificate : JosephsonMetrologyCertificate :=
  josephson_winding_and_metrology_triangle_matches_derived

theorem page_wootters_relational_time_calculus_and_stationarity_matches_derived :
    (∀ θ_R θ_C : ℝ,
      HasDerivAt (fun x : ℝ => pw_time_malusProb θ_R x)
        (Real.sin (θ_R - θ_C) / 2) θ_C ∧
      pw_time_malusProb θ_C θ_C - pw_time_malusProb (θ_C + Real.pi) θ_C =
        (page_wootters_qm_ceiling.value : ℝ)) ∧
    (∀ θ_R θ_C : ℝ,
      (pw_time_malusProb θ_R θ_C + pw_time_malusProb θ_R (θ_C + Real.pi)) / 2 = 1 / 2 ∧
      HasDerivAt (fun x : ℝ =>
        (pw_time_malusProb θ_R x + pw_time_malusProb θ_R (x + Real.pi)) / 2) 0 θ_C) ∧
    ¬ moreva_2014_external_visibility.consistentWith (Set.Iic (2 / 10 : ℝ)) ∧
    TestablePrediction.isConsistent (alpha := Moreva2014ExternalVisibilityTest) ∧
    TestablePrediction.isConsistent (alpha := Moreva2014InternalStationarityTest) ∧
    TestablePrediction.isConsistent (alpha := PageWoottersQMCeilingTest) := by
  refine ⟨?_, ?_,
    sub_coherence_visibility_falsified,
    moreva2014ExternalVisibilityTest_consistent,
    moreva2014InternalStationarityTest_consistent,
    pageWoottersQMCeilingTest_consistent⟩
  · intro θ_R θ_C
    refine ⟨?_, pw_time_malus_visibility_matches_derived.1 θ_C⟩
    unfold pw_time_malusProb quantumCorrelation_singlet
    have hsub : HasDerivAt (fun x : ℝ => θ_R - x) (-1) θ_C := by
      have h := (hasDerivAt_const θ_C θ_R).sub (hasDerivAt_id θ_C)
      norm_num at h
      exact h
    have hcos : HasDerivAt (fun x : ℝ => Real.cos (θ_R - x))
        (-Real.sin (θ_R - θ_C) * (-1)) θ_C := by
      simpa [Function.comp_def] using (Real.hasDerivAt_cos (θ_R - θ_C)).comp θ_C hsub
    have hprob : HasDerivAt (fun x : ℝ => (1 - -Real.cos (θ_R - x)) / 2)
        ((0 - -(-Real.sin (θ_R - θ_C) * (-1))) / 2) θ_C :=
      ((hasDerivAt_const θ_C (1 : ℝ)).sub hcos.neg).div_const 2
    exact hprob.congr_deriv (by ring)
  · intro θ_R θ_C
    have hstat := pw_time_internal_stationarity_matches_derived.1 θ_R
    refine ⟨hstat θ_C, ?_⟩
    have hfun : (fun x : ℝ =>
        (pw_time_malusProb θ_R x + pw_time_malusProb θ_R (x + Real.pi)) / 2) =
        fun _ : ℝ => (1 / 2 : ℝ) := by
      ext x
      exact hstat x
    rw [hfun]
    exact hasDerivAt_const θ_C (1 / 2 : ℝ)

def PageWoottersRelationalTimeCertificate : Prop :=
  (∀ θ_R θ_C : ℝ,
    HasDerivAt (fun x : ℝ => pw_time_malusProb θ_R x)
      (Real.sin (θ_R - θ_C) / 2) θ_C ∧
    pw_time_malusProb θ_C θ_C - pw_time_malusProb (θ_C + Real.pi) θ_C =
      (page_wootters_qm_ceiling.value : ℝ)) ∧
  (∀ θ_R θ_C : ℝ,
    (pw_time_malusProb θ_R θ_C + pw_time_malusProb θ_R (θ_C + Real.pi)) / 2 = 1 / 2 ∧
    HasDerivAt (fun x : ℝ =>
      (pw_time_malusProb θ_R x + pw_time_malusProb θ_R (x + Real.pi)) / 2) 0 θ_C) ∧
  ¬ moreva_2014_external_visibility.consistentWith (Set.Iic (2 / 10 : ℝ)) ∧
  TestablePrediction.isConsistent (alpha := Moreva2014ExternalVisibilityTest) ∧
  TestablePrediction.isConsistent (alpha := Moreva2014InternalStationarityTest) ∧
  TestablePrediction.isConsistent (alpha := PageWoottersQMCeilingTest)

theorem page_wootters_relational_time_certificate : PageWoottersRelationalTimeCertificate :=
  page_wootters_relational_time_calculus_and_stationarity_matches_derived

noncomputable def abInterferenceCosine (e ℏ Φ : ℝ) : ℝ :=
  Real.cos ((e / ℏ) * Φ)

theorem aharonov_bohm_gauge_holonomy_and_fluxon_parity_matches_derived :
    (∀ e ℏ Φ : ℝ,
      HasDerivAt (abInterferenceCosine e ℏ)
        (-Real.sin ((e / ℏ) * Φ) * (e / ℏ)) Φ) ∧
    (∀ (n : ℤ) (e ℏ : ℝ), e ≠ 0 → ℏ ≠ 0 →
      HasDerivAt (abInterferenceCosine e ℏ) 0
        ((n : ℝ) * fluxQuantumNatural (2 * e) ℏ) ∧
      (Even n →
        abInterferenceCosine e ℏ ((n : ℝ) * fluxQuantumNatural (2 * e) ℏ) = 1) ∧
      (Odd n →
        abInterferenceCosine e ℏ ((n : ℝ) * fluxQuantumNatural (2 * e) ℏ) = -1)) ∧
    (∀ e ℏ : ℝ, e ≠ 0 → ℏ ≠ 0 →
      ((e / ℏ) * fluxQuantumNatural (2 * e) ℏ) / Real.pi =
        (aharonov_bohm_phase_ratio.value : ℝ)) ∧
    ¬ aharonov_bohm_phase_ratio.consistentWith (Set.Icc (0 : ℝ) (1 / 2)) ∧
    TestablePrediction.isConsistent (alpha := AharonovBohmTest) := by
  have hderiv : ∀ e ℏ Φ : ℝ,
      HasDerivAt (abInterferenceCosine e ℏ)
        (-Real.sin ((e / ℏ) * Φ) * (e / ℏ)) Φ := by
    intro e ℏ Φ
    unfold abInterferenceCosine
    have hmul : HasDerivAt (fun x : ℝ => (e / ℏ) * x) (e / ℏ) Φ := by
      simpa using (hasDerivAt_id Φ).const_mul (e / ℏ)
    simpa [Function.comp_def] using
      (Real.hasDerivAt_cos ((e / ℏ) * Φ)).comp Φ hmul
  refine ⟨hderiv, ?_,
    fun e ℏ he hℏ => (ab_one_fluxon_phase_ratio_matches_derived e ℏ he hℏ).1,
    aharonov_bohm_no_effect_falsified,
    aharonovBohmTest_consistent⟩
  intro n e ℏ he hℏ
  have hnflux := ab_phase_n_fluxons n e ℏ he hℏ
  refine ⟨?_, ?_, ?_⟩
  · have hd := hderiv e ℏ ((n : ℝ) * fluxQuantumNatural (2 * e) ℏ)
    rw [hnflux, Real.sin_int_mul_pi n, neg_zero, zero_mul] at hd
    exact hd
  · intro heven
    unfold abInterferenceCosine
    rw [hnflux]
    obtain ⟨k, hk⟩ := ab_phase_even_fluxons_trivial n heven
    rw [hk]
    exact Real.cos_int_mul_two_pi k
  · intro hodd
    unfold abInterferenceCosine
    rw [hnflux]
    obtain ⟨k, hk⟩ := ab_phase_odd_fluxons_pi n hodd
    rw [hk, Real.cos_add_pi, Real.cos_int_mul_two_pi k]

def AharonovBohmGaugeHolonomyCertificate : Prop :=
  (∀ e ℏ Φ : ℝ,
    HasDerivAt (abInterferenceCosine e ℏ)
      (-Real.sin ((e / ℏ) * Φ) * (e / ℏ)) Φ) ∧
  (∀ (n : ℤ) (e ℏ : ℝ), e ≠ 0 → ℏ ≠ 0 →
    HasDerivAt (abInterferenceCosine e ℏ) 0
      ((n : ℝ) * fluxQuantumNatural (2 * e) ℏ) ∧
    (Even n →
      abInterferenceCosine e ℏ ((n : ℝ) * fluxQuantumNatural (2 * e) ℏ) = 1) ∧
    (Odd n →
      abInterferenceCosine e ℏ ((n : ℝ) * fluxQuantumNatural (2 * e) ℏ) = -1)) ∧
  (∀ e ℏ : ℝ, e ≠ 0 → ℏ ≠ 0 →
    ((e / ℏ) * fluxQuantumNatural (2 * e) ℏ) / Real.pi =
      (aharonov_bohm_phase_ratio.value : ℝ)) ∧
  ¬ aharonov_bohm_phase_ratio.consistentWith (Set.Icc (0 : ℝ) (1 / 2)) ∧
  TestablePrediction.isConsistent (alpha := AharonovBohmTest)

theorem aharonov_bohm_gauge_holonomy_certificate : AharonovBohmGaugeHolonomyCertificate :=
  aharonov_bohm_gauge_holonomy_and_fluxon_parity_matches_derived

theorem unified_validation_with_derived_physics :
    (((((UnifiedValidation ∧ CHSHPredictionCertificate) ∧
      MerminExpansionCertificate ∧ AntibunchingSourceCertificate ∧
      SuperdenseCapacityCertificate ∧ Hydrogen2026Certificate) ∧
      HydrogenCorrectionCertificate) ∧ HydrogenFiniteMassCertificate) ∧
      TeleportationChannelCertificate ∧ SuperdenseOperationalCertificate ∧
      HOMInterferenceCertificate ∧ HOMMeasurementCertificate) ∧
    UniversalCloningCertificate ∧ QuantumSpeedLimitCertificate ∧
    ElectroweakHiggsCertificate ∧ CasimirModeSumCertificate ∧
    PhotonSphereShadowCertificate ∧ QCDAsymptoticFreedomCertificate ∧
    BlackHoleThermodynamicsCertificate ∧ LandauerThermodynamicsCertificate ∧
    JosephsonMetrologyCertificate ∧ PageWoottersRelationalTimeCertificate ∧
    AharonovBohmGaugeHolonomyCertificate :=
  ⟨unified_validation_with_quantum_protocols, universal_cloning_certificate,
    quantum_speed_limit_certificate, electroweak_higgs_certificate,
    casimir_mode_sum_certificate, photon_sphere_shadow_certificate,
    qcd_asymptotic_freedom_certificate, black_hole_thermodynamics_certificate,
    landauer_thermodynamics_certificate, josephson_metrology_certificate,
    page_wootters_relational_time_certificate,
    aharonov_bohm_gauge_holonomy_certificate⟩

example : AharonovBohmGaugeHolonomyCertificate :=
  unified_validation_with_derived_physics.2.2.2.2.2.2.2.2.2.2.2

assert_pure_kernel werner_symmetric_subspace_dimension_and_universal_step_matches_derived
set_option linter.style.longLine false in
assert_pure_kernel mandelstam_tamm_cosine_orthogonality_and_universal_power_reciprocity_matches_derived
assert_pure_kernel casimir_zeta_mode_sum_and_universal_dilation_matches_derived
assert_pure_kernel schwarzschild_geodesic_photon_sphere_extremum_matches_derived
assert_pure_kernel qcd_one_loop_rg_calculus_and_flavor_threshold_matches_derived
assert_pure_kernel bekenstein_hawking_first_law_and_universal_scaling_matches_derived
assert_pure_kernel landauer_shannon_entropy_max_and_universal_scaling_matches_derived
assert_pure_kernel josephson_winding_and_metrology_triangle_matches_derived
assert_pure_kernel page_wootters_relational_time_calculus_and_stationarity_matches_derived
assert_pure_kernel aharonov_bohm_gauge_holonomy_and_fluxon_parity_matches_derived
assert_pure_kernel universal_cloning_certificate
assert_pure_kernel quantum_speed_limit_certificate
assert_pure_kernel electroweak_higgs_certificate
assert_pure_kernel casimir_mode_sum_certificate
assert_pure_kernel photon_sphere_shadow_certificate
assert_pure_kernel qcd_asymptotic_freedom_certificate
assert_pure_kernel black_hole_thermodynamics_certificate
assert_pure_kernel landauer_thermodynamics_certificate
assert_pure_kernel josephson_metrology_certificate
assert_pure_kernel page_wootters_relational_time_certificate
assert_pure_kernel aharonov_bohm_gauge_holonomy_certificate
assert_no_sorry unified_validation_with_derived_physics
assert_pure_kernel unified_validation_with_derived_physics

def HOMPhotonNumberUnifiedCertificate : Prop :=
  HOMInterferenceCertificate ∧
  HOMMeasurementCertificate ∧
  (∀ (n : ℕ), 1 ≤ n → ∀ (ρA ρB ρC : OAI.EntropyPhotonNumber.State n),
    OAI.EntropyPhotonNumber.FiniteEnergy ρA →
    OAI.EntropyPhotonNumber.FiniteEnergy ρB →
    OAI.EntropyPhotonNumber.IsBeamSplitterOutput (1 / 2) ρA ρB ρC →
    (OAI.EntropyPhotonNumber.gInv (OAI.EntropyPhotonNumber.entropy ρA / n) +
      OAI.EntropyPhotonNumber.gInv (OAI.EntropyPhotonNumber.entropy ρB / n)) / 2 ≤
      OAI.EntropyPhotonNumber.gInv (OAI.EntropyPhotonNumber.entropy ρC / n)) ∧
  (∀ (n : ℕ), 1 ≤ n → ∀ (ρA ρB : OAI.EntropyPhotonNumber.State n),
    OAI.EntropyPhotonNumber.FiniteEnergy ρA →
    OAI.EntropyPhotonNumber.FiniteEnergy ρB →
    ∀ (hη : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1),
      OAI.EntropyPhotonNumber.g
        ((OAI.EntropyPhotonNumber.gInv (OAI.EntropyPhotonNumber.entropy ρA / n) +
          OAI.EntropyPhotonNumber.gInv (OAI.EntropyPhotonNumber.entropy ρB / n)) / 2) ≤
        OAI.EntropyPhotonNumber.entropy
          (OAI.EntropyPhotonNumber.beamOutput (1 / 2) hη ρA ρB) / n) ∧
  (∀ (t r s : ℝ) (h : t ^ 2 + r ^ 2 = 1) (hs : 2 * s ^ 2 = 1),
    (Quantum.HOMMeasurementBridge.coincidenceMeasurement.measure
      (Quantum.HOMMeasurementBridge.splitterChannel t r h
        (Quantum.HOMMeasurementBridge.density (Quantum.HongOuMandel.bosonInput s)
          (Quantum.HongOuMandel.bosonInput_normalized s hs))) true : ℝ) =
      (r ^ 2 - t ^ 2) ^ 2 ∧
    (Quantum.HOMMeasurementBridge.coincidenceMeasurement.measure
      (Quantum.HOMMeasurementBridge.splitterChannel t r h
        (Quantum.HOMMeasurementBridge.density Quantum.HongOuMandel.distinguishableInput
          Quantum.HongOuMandel.distinguishableInput_normalized)) true : ℝ) =
      t ^ 4 + r ^ 4 ∧
    (∀ (n : ℕ), 1 ≤ n → ∀ (ρA ρB ρC : OAI.EntropyPhotonNumber.State n),
      OAI.EntropyPhotonNumber.FiniteEnergy ρA →
      OAI.EntropyPhotonNumber.FiniteEnergy ρB →
      OAI.EntropyPhotonNumber.IsBeamSplitterOutput (t ^ 2) ρA ρB ρC →
      t ^ 2 * OAI.EntropyPhotonNumber.gInv (OAI.EntropyPhotonNumber.entropy ρA / n) +
        r ^ 2 * OAI.EntropyPhotonNumber.gInv (OAI.EntropyPhotonNumber.entropy ρB / n) ≤
        OAI.EntropyPhotonNumber.gInv (OAI.EntropyPhotonNumber.entropy ρC / n)))

theorem hom_photon_number_unified_certificate : HOMPhotonNumberUnifiedCertificate := by
  refine ⟨hom_interference_certificate, hom_measurement_certificate, ?_, ?_, ?_⟩
  · intro n hn ρA ρB ρC hA hB hC
    have h := PhysProof.Quantum.PhotonNumber.entropy_photon_number_inequality
      n hn ρA ρB ρC hA hB (1 / 2) ⟨by norm_num, by norm_num⟩ hC
    linarith
  · intro n hn ρA ρB hA hB hη
    have h := PhysProof.Quantum.PhotonNumber.epni_entropy_closed hn hη hA hB
    have harg :
        (1 / 2 : ℝ) * OAI.EntropyPhotonNumber.gInv (OAI.EntropyPhotonNumber.entropy ρA / n) +
          (1 - (1 / 2 : ℝ)) *
            OAI.EntropyPhotonNumber.gInv (OAI.EntropyPhotonNumber.entropy ρB / n) =
        (OAI.EntropyPhotonNumber.gInv (OAI.EntropyPhotonNumber.entropy ρA / n) +
          OAI.EntropyPhotonNumber.gInv (OAI.EntropyPhotonNumber.entropy ρB / n)) / 2 := by
      ring
    rwa [harg] at h
  · intro t r s h hs
    refine ⟨Quantum.HOMMeasurementBridge.boson_probability t r s h hs,
      Quantum.HOMMeasurementBridge.distinguishable_probability t r h, ?_⟩
    intro n hn ρA ρB ρC hA hB hC
    have ht_mem : t ^ 2 ∈ Set.Icc (0 : ℝ) 1 := ⟨sq_nonneg t, by nlinarith [sq_nonneg r]⟩
    have he := PhysProof.Quantum.PhotonNumber.entropy_photon_number_inequality
      n hn ρA ρB ρC hA hB (t ^ 2) ht_mem hC
    have h1r : 1 - t ^ 2 = r ^ 2 := by linarith
    rwa [h1r] at he

theorem unified_validation_with_bosonic_epni :
    ((((((UnifiedValidation ∧ CHSHPredictionCertificate) ∧
      MerminExpansionCertificate ∧ AntibunchingSourceCertificate ∧
      SuperdenseCapacityCertificate ∧ Hydrogen2026Certificate) ∧
      HydrogenCorrectionCertificate) ∧ HydrogenFiniteMassCertificate) ∧
      TeleportationChannelCertificate ∧ SuperdenseOperationalCertificate ∧
      HOMInterferenceCertificate ∧ HOMMeasurementCertificate) ∧
      UniversalCloningCertificate ∧ QuantumSpeedLimitCertificate ∧
      ElectroweakHiggsCertificate ∧ CasimirModeSumCertificate ∧
      PhotonSphereShadowCertificate ∧ QCDAsymptoticFreedomCertificate ∧
      BlackHoleThermodynamicsCertificate ∧ LandauerThermodynamicsCertificate ∧
      JosephsonMetrologyCertificate ∧ PageWoottersRelationalTimeCertificate ∧
      AharonovBohmGaugeHolonomyCertificate) ∧
    HOMPhotonNumberUnifiedCertificate :=
  ⟨unified_validation_with_derived_physics, hom_photon_number_unified_certificate⟩

example : HOMPhotonNumberUnifiedCertificate := unified_validation_with_bosonic_epni.2

assert_no_sorry hom_photon_number_unified_certificate
assert_pure_kernel hom_photon_number_unified_certificate
assert_no_sorry unified_validation_with_bosonic_epni
assert_pure_kernel unified_validation_with_bosonic_epni

end PhysProof
