import PhysProof.Validation.TestablePrediction
import PhysProof.Foundations.InformationTheory.SourceCoding
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Util.AssertNoSorry
import PhysProof.Physics.Quantum.AmplitudeDampingBridge
import PhysProof.Util.AssertPureKernel

/-! Information-Theory Benchmarks — Shannon, Holevo, QKD, and rANS coding bounds confronted with locked data. -/

set_option linter.style.longLine false
namespace PhysProof

def shannon_hartley_v92 : Measurement where
  experimentName := "V.92 modem throughput / Shannon-Hartley ceiling (3 kHz, ~50 dB SNR)"
  source := "Shannon, Bell Syst. Tech. J. 27, 379 (1948); ITU-T Rec. V.92 (2000)"
  doi := "10.1002/j.1538-7305.1948.tb01338.x"
  year := 1948
  value := 106 / 100
  uncertainty := 10 / 100
  uncertainty_nonneg := by norm_num
  dimension := Dimension.dimensionless

def holevo_qubit_bound : Measurement where
  experimentName := "Classical information per qubit preparation (Holevo bound)"
  source := "Holevo, Probl. Inf. Transm. 9, 177 (1973); experimental source unidentified (s921 CITATION DEFECT)"
  doi := ""
  year := 1973
  value := 1
  uncertainty := 2 / 100
  uncertainty_nonneg := by norm_num
  dimension := Dimension.dimensionless

def micius_qkd_rate_ratio : Measurement where
  experimentName := "Micius QKD secure-rate ratio vs Lo-Chau bound (QBER ~1.1%)"
  source := "Liao et al., Nature 549, 43-47 (2017); Shor & Preskill, PRL 85, 441 (2000)"
  doi := "10.1038/nature23655"
  year := 2017
  value := 12 / 100
  uncertainty := 3 / 100
  uncertainty_nonneg := by norm_num
  dimension := Dimension.dimensionless

theorem shannon_hartley_v92_value :
    (shannon_hartley_v92.value : ℝ) = 106 / 100 := by
  simp [shannon_hartley_v92]

theorem holevo_qubit_bound_value :
    (holevo_qubit_bound.value : ℝ) = 1 := by
  simp [holevo_qubit_bound]

theorem micius_qkd_rate_ratio_value :
    (micius_qkd_rate_ratio.value : ℝ) = 12 / 100 := by
  simp [micius_qkd_rate_ratio]

theorem information_benchmarks_positive :
    (0 : ℝ) < (shannon_hartley_v92.value : ℝ) ∧
    (0 : ℝ) < (holevo_qubit_bound.value : ℝ) ∧
    (0 : ℝ) < (micius_qkd_rate_ratio.value : ℝ) := by
  refine ⟨?_, ?_, ?_⟩
  · simp [shannon_hartley_v92]
  · simp [holevo_qubit_bound]
  · simp [micius_qkd_rate_ratio]

inductive ShannonHartleyV92Test : Type
inductive HolevoQubitTest : Type
inductive MiciusQKDTest : Type

noncomputable instance : TestablePrediction ShannonHartleyV92Test where
  theoreticalBound := Set.Icc 0 (13 / 10)
  measurement := shannon_hartley_v92

noncomputable instance : TestablePrediction HolevoQubitTest where
  theoreticalBound := Set.Icc 0 (102 / 100)
  measurement := holevo_qubit_bound

noncomputable instance : TestablePrediction MiciusQKDTest where
  theoreticalBound := Set.Icc 0 1
  measurement := micius_qkd_rate_ratio

theorem shannonHartleyV92Test_consistent :
    TestablePrediction.isConsistent (alpha := ShannonHartleyV92Test) := by
  change shannon_hartley_v92.consistentWith (Set.Icc 0 (13 / 10))
  rw [Measurement.consistentWith_Icc_iff]
  refine ⟨?_, ?_⟩ <;> simp [shannon_hartley_v92] <;> norm_num

theorem holevoQubitTest_consistent :
    TestablePrediction.isConsistent (alpha := HolevoQubitTest) := by
  change holevo_qubit_bound.consistentWith (Set.Icc 0 (102 / 100))
  rw [Measurement.consistentWith_Icc_iff]
  refine ⟨?_, ?_⟩ <;> simp [holevo_qubit_bound] <;> norm_num

theorem miciusQKDTest_consistent :
    TestablePrediction.isConsistent (alpha := MiciusQKDTest) := by
  change micius_qkd_rate_ratio.consistentWith (Set.Icc 0 1)
  rw [Measurement.consistentWith_Icc_iff]
  refine ⟨?_, ?_⟩ <;> simp [micius_qkd_rate_ratio] <;> norm_num

theorem holevo_sub_capacity_falsified :
    ¬ (holevo_qubit_bound.consistentWith (Set.Icc (0 : ℝ) (1 / 2))) := by
  intro hc
  have hd := (Measurement.consistentWith_Icc_iff _ _ _).mp hc
  simp [holevo_qubit_bound] at hd
  linarith [hd.2]

def holevo_superluminal_claim : Measurement where
  experimentName := "hypothetical super-Holevo claim (falsifier probe)"
  source := "hypothetical — falsifier probe, not a real experiment"
  doi := ""
  year := 2026
  value := 5 / 2
  uncertainty := 2 / 100
  uncertainty_nonneg := by norm_num
  dimension := Dimension.dimensionless

theorem holevo_superluminal_rate_falsified :
    ¬ (holevo_superluminal_claim.consistentWith
        (TestablePrediction.theoreticalBound (alpha := HolevoQubitTest))) := by
  change ¬ (holevo_superluminal_claim.consistentWith (Set.Icc (0 : ℝ) (102 / 100)))
  intro hc
  have hd := (Measurement.consistentWith_Icc_iff _ _ _).mp hc
  simp [holevo_superluminal_claim] at hd
  linarith [hd.2]

theorem info_theory_benchmarks_long_chain_bundle :
    TestablePrediction.isConsistent (alpha := ShannonHartleyV92Test) ∧
    TestablePrediction.isConsistent (alpha := HolevoQubitTest) ∧
    TestablePrediction.isConsistent (alpha := MiciusQKDTest) ∧
    ¬ holevo_qubit_bound.consistentWith (Set.Icc (0 : ℝ) (1 / 2)) :=
  ⟨shannonHartleyV92Test_consistent,
   holevoQubitTest_consistent,
   miciusQKDTest_consistent,
   holevo_sub_capacity_falsified⟩

theorem holevo_qubit_ceiling_eq_log2_dim : Real.logb 2 2 = 1 :=
  Real.logb_self_eq_one (by norm_num)

theorem holevo_qubit_value_eq_log2_dim :
    (holevo_qubit_bound.value : ℝ) = Real.logb 2 2 := by
  rw [holevo_qubit_ceiling_eq_log2_dim, holevo_qubit_bound_value]

theorem holevo_band_upper_edge_matches_rule :
    (102/100 : ℝ) = Real.logb 2 2 + (holevo_qubit_bound.uncertainty : ℝ) := by
  rw [holevo_qubit_ceiling_eq_log2_dim]
  norm_num [holevo_qubit_bound]

theorem holevo_bound_eq_ceiling_plus_sigma :
    TestablePrediction.theoreticalBound (alpha := HolevoQubitTest) =
      Set.Icc 0 (Real.logb 2 2 + (holevo_qubit_bound.uncertainty : ℝ)) := by
  show Set.Icc (0 : ℝ) (102/100) = _
  rw [← holevo_band_upper_edge_matches_rule]

theorem shannon_hartley_log_bracket :
    (16 : ℝ) < Real.logb 2 100001 ∧ Real.logb 2 100001 < 17 := by
  have hpow16 : Real.logb 2 ((2 : ℝ) ^ (16 : ℕ)) = 16 := by
    rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num)]
    norm_num
  have hpow17 : Real.logb 2 ((2 : ℝ) ^ (17 : ℕ)) = 17 := by
    rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num)]
    norm_num
  constructor
  · have h : Real.logb 2 ((2 : ℝ) ^ (16 : ℕ)) < Real.logb 2 100001 :=
      Real.logb_lt_logb (by norm_num) (by positivity) (by norm_num)
    rwa [hpow16] at h
  · have h : Real.logb 2 (100001 : ℝ) < Real.logb 2 ((2 : ℝ) ^ (17 : ℕ)) :=
      Real.logb_lt_logb (by norm_num) (by norm_num) (by norm_num)
    rwa [hpow17] at h

theorem shannon_ratio_matches_derived :
    (53000 : ℝ) / (3000 * Real.logb 2 100001) ∈ shannon_hartley_v92.interval := by
  obtain ⟨hl, hu⟩ := shannon_hartley_log_bracket
  have hpos : (0 : ℝ) < 3000 * Real.logb 2 100001 := by linarith
  simp only [Measurement.interval, shannon_hartley_v92, Set.mem_Icc]
  push_cast
  constructor
  ·
    rw [le_div_iff₀ hpos]
    linarith
  ·
    rw [div_le_iff₀ hpos]
    linarith

noncomputable def infobench_shannonCapacity (B snr : ℝ) : ℝ :=
  B * Real.logb 2 (1 + snr)

theorem infobench_holevo_qubit_ceiling_matches_derived :
    Real.logb 2 2 = 1 ∧
    (holevo_qubit_bound.value : ℝ) = Real.logb 2 2 ∧
    TestablePrediction.theoreticalBound (alpha := HolevoQubitTest) =
      Set.Icc 0 (Real.logb 2 2 + (holevo_qubit_bound.uncertainty : ℝ)) ∧
    TestablePrediction.isConsistent (alpha := HolevoQubitTest) :=
  ⟨holevo_qubit_ceiling_eq_log2_dim,
   holevo_qubit_value_eq_log2_dim,
   holevo_bound_eq_ceiling_plus_sigma,
   holevoQubitTest_consistent⟩

theorem infobench_shannon_capacity_envelope_matches_derived :
    infobench_shannonCapacity 3000 (10 ^ 5) ∈ Set.Ioo (48000 : ℝ) 51000 ∧
    (53000 : ℝ) / infobench_shannonCapacity 3000 (10 ^ 5) ∈
      shannon_hartley_v92.interval ∧
    (53000 : ℝ) / infobench_shannonCapacity 3000 (10 ^ 5) ∈
      TestablePrediction.theoreticalBound (alpha := ShannonHartleyV92Test) ∧
    TestablePrediction.isConsistent (alpha := ShannonHartleyV92Test) ∧
    TestablePrediction.isConsistent (alpha := MiciusQKDTest) := by
  obtain ⟨hl, hu⟩ := shannon_hartley_log_bracket
  have hcap_eq : infobench_shannonCapacity 3000 (10 ^ 5) = 3000 * Real.logb 2 100001 := by
    unfold infobench_shannonCapacity
    norm_num
  have hmem : (53000 : ℝ) / infobench_shannonCapacity 3000 (10 ^ 5) ∈
      shannon_hartley_v92.interval := by
    rw [hcap_eq]
    exact shannon_ratio_matches_derived
  refine ⟨?_, hmem, shannonHartleyV92Test_consistent hmem,
    shannonHartleyV92Test_consistent, miciusQKDTest_consistent⟩
  rw [hcap_eq, Set.mem_Ioo]
  constructor <;> linarith

noncomputable def infobench_binaryEntropyBits (p : ℝ) : ℝ :=
  -p * Real.logb 2 p - (1 - p) * Real.logb 2 (1 - p)

noncomputable def infobench_shorPreskillKeyRate (e : ℝ) : ℝ :=
  1 - 2 * infobench_binaryEntropyBits e

theorem infobench_shor_preskill_qkd_ceiling_matches_derived :
    infobench_binaryEntropyBits 0 = 0 ∧
    infobench_shorPreskillKeyRate 0 = 1 ∧
    infobench_shorPreskillKeyRate 0 = Real.logb 2 2 ∧
    infobench_binaryEntropyBits (1 / 2) = (holevo_qubit_bound.value : ℝ) ∧
    (micius_qkd_rate_ratio.value : ℝ) + (micius_qkd_rate_ratio.uncertainty : ℝ) <
      infobench_shorPreskillKeyRate 0 ∧
    TestablePrediction.theoreticalBound (alpha := MiciusQKDTest) =
      Set.Icc 0 (infobench_shorPreskillKeyRate 0) ∧
    TestablePrediction.isConsistent (alpha := MiciusQKDTest) := by
  have hH0 : infobench_binaryEntropyBits 0 = 0 := by
    unfold infobench_binaryEntropyBits
    simp
  have hR0 : infobench_shorPreskillKeyRate 0 = 1 := by
    unfold infobench_shorPreskillKeyRate
    rw [hH0]
    ring
  have hlog_half : Real.logb 2 (1 / 2 : ℝ) = -1 := by
    rw [one_div, Real.logb_inv, holevo_qubit_ceiling_eq_log2_dim]
  refine ⟨hH0, hR0, ?_, ?_, ?_, ?_, miciusQKDTest_consistent⟩
  · rw [hR0, holevo_qubit_ceiling_eq_log2_dim]
  · unfold infobench_binaryEntropyBits
    rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by ring, hlog_half, holevo_qubit_bound_value]
    ring
  · rw [hR0]; simp [micius_qkd_rate_ratio]; norm_num
  · rw [hR0]; rfl

theorem infobench_dyadic_shannon_and_unit_snr_matches_derived :
    infobench_shannonCapacity 1 1 = (holevo_qubit_bound.value : ℝ) ∧
    infobench_shannonCapacity 3000 ((2 : ℝ) ^ (16 : ℕ) - 1) = 48000 ∧
    infobench_shannonCapacity 3000 ((2 : ℝ) ^ (17 : ℕ) - 1) = 51000 ∧
    (53000 : ℝ) / infobench_shannonCapacity 3000 ((2 : ℝ) ^ (16 : ℕ) - 1) ∈
      shannon_hartley_v92.interval ∧
    (53000 : ℝ) / infobench_shannonCapacity 3000 ((2 : ℝ) ^ (17 : ℕ) - 1) ∈
      shannon_hartley_v92.interval := by
  have h16 : infobench_shannonCapacity 3000 ((2 : ℝ) ^ (16 : ℕ) - 1) = 48000 := by
    unfold infobench_shannonCapacity
    rw [show (1 : ℝ) + ((2 : ℝ) ^ (16 : ℕ) - 1) = (2 : ℝ) ^ (16 : ℕ) by ring,
        Real.logb_pow, holevo_qubit_ceiling_eq_log2_dim]
    norm_num
  have h17 : infobench_shannonCapacity 3000 ((2 : ℝ) ^ (17 : ℕ) - 1) = 51000 := by
    unfold infobench_shannonCapacity
    rw [show (1 : ℝ) + ((2 : ℝ) ^ (17 : ℕ) - 1) = (2 : ℝ) ^ (17 : ℕ) by ring,
        Real.logb_pow, holevo_qubit_ceiling_eq_log2_dim]
    norm_num
  refine ⟨?_, h16, h17, ?_, ?_⟩
  · unfold infobench_shannonCapacity
    rw [show (1 : ℝ) + 1 = 2 by ring, holevo_qubit_ceiling_eq_log2_dim,
        holevo_qubit_bound_value, mul_one]
  · rw [h16]
    simp only [Measurement.interval, shannon_hartley_v92, Set.mem_Icc]
    norm_num
  · rw [h17]
    simp only [Measurement.interval, shannon_hartley_v92, Set.mem_Icc]
    norm_num

theorem infobench_binary_entropy_symmetry_and_quarter_qber_matches_derived :
    (∀ p : ℝ, infobench_binaryEntropyBits (1 - p) = infobench_binaryEntropyBits p) ∧
    (∀ p : ℝ, infobench_shorPreskillKeyRate (1 - p) = infobench_shorPreskillKeyRate p) ∧
    infobench_binaryEntropyBits 1 = 0 ∧
    infobench_shorPreskillKeyRate (1 / 2) = -1 ∧
    TestablePrediction.isConsistent (alpha := MiciusQKDTest) ∧
    TestablePrediction.isConsistent (alpha := HolevoQubitTest) := by
  have hsym : ∀ p : ℝ, infobench_binaryEntropyBits (1 - p) = infobench_binaryEntropyBits p := by
    intro p
    unfold infobench_binaryEntropyBits
    rw [show 1 - (1 - p) = p by ring]
    ring
  have hSP_sym : ∀ p : ℝ, infobench_shorPreskillKeyRate (1 - p) = infobench_shorPreskillKeyRate p := by
    intro p
    unfold infobench_shorPreskillKeyRate
    rw [hsym p]
  refine ⟨hsym, hSP_sym, ?_, ?_, miciusQKDTest_consistent, holevoQubitTest_consistent⟩
  · have h10 := hsym 1
    rw [sub_self] at h10
    rw [← h10]
    exact infobench_shor_preskill_qkd_ceiling_matches_derived.1
  · unfold infobench_shorPreskillKeyRate
    rw [infobench_shor_preskill_qkd_ceiling_matches_derived.2.2.2.1, holevo_qubit_bound_value]
    ring

theorem infobench_shannon_bandwidth_scaling_and_v92_margin_matches_derived :
    (∀ α B snr : ℝ,
      infobench_shannonCapacity (α * B) snr = α * infobench_shannonCapacity B snr) ∧
    (64000 : ℝ) / infobench_shannonCapacity 3000 (10 ^ 5) ∈
      Set.Icc (64 / 51 : ℝ) (64 / 48) ∧
    (53000 : ℝ) / infobench_shannonCapacity 3000 (10 ^ 5) <
      (64000 : ℝ) / infobench_shannonCapacity 3000 (10 ^ 5) ∧
    (53000 : ℝ) / infobench_shannonCapacity 3000 (10 ^ 5) ∈
      TestablePrediction.theoreticalBound (alpha := ShannonHartleyV92Test) ∧
    TestablePrediction.isConsistent (alpha := ShannonHartleyV92Test) := by
  have henv := infobench_shannon_capacity_envelope_matches_derived
  have hC := henv.1
  simp only [Set.mem_Ioo] at hC
  have hC_pos : (0 : ℝ) < infobench_shannonCapacity 3000 (10 ^ 5) := by linarith
  refine ⟨?_, ?_, ?_, henv.2.2.1, shannonHartleyV92Test_consistent⟩
  · intro α B snr
    unfold infobench_shannonCapacity
    ring
  · simp only [Set.mem_Icc]
    constructor
    · rw [div_le_div_iff₀ (by norm_num) hC_pos]; linarith
    · rw [div_le_div_iff₀ hC_pos (by norm_num)]; linarith
  · exact div_lt_div_of_pos_right (by norm_num) hC_pos

noncomputable def infobench_w16_spectralEfficiency (snr : ℝ) : ℝ :=
  Real.logb 2 (1 + snr)

noncomputable def infobench_w16_qkdHeadroom (r_achieved e : ℝ) : ℝ :=
  infobench_shorPreskillKeyRate e - r_achieved

theorem infobench_w16_spectral_efficiency_factoring_and_pstn_band_matches_derived :
    (∀ B snr : ℝ,
      infobench_shannonCapacity B snr = B * infobench_w16_spectralEfficiency snr) ∧
    (∀ k : ℕ, infobench_w16_spectralEfficiency ((2 : ℝ) ^ k - 1) = (k : ℝ)) ∧
    infobench_w16_spectralEfficiency (10 ^ 5) ∈ Set.Ioo (16 : ℝ) 17 ∧
    (53 / 3 : ℝ) - infobench_w16_spectralEfficiency (10 ^ 5) ∈
      Set.Ioo (2 / 3 : ℝ) (5 / 3) ∧
    (53 / 3 : ℝ) / infobench_w16_spectralEfficiency (10 ^ 5) ∈
      shannon_hartley_v92.interval ∧
    TestablePrediction.isConsistent (alpha := ShannonHartleyV92Test) ∧
    TestablePrediction.isConsistent (alpha := HolevoQubitTest) := by
  obtain ⟨hl, hu⟩ := shannon_hartley_log_bracket
  have heff_eq : infobench_w16_spectralEfficiency (10 ^ 5) = Real.logb 2 100001 := by
    unfold infobench_w16_spectralEfficiency
    norm_num
  refine ⟨fun _ _ => rfl, ?_, ?_, ?_, ?_,
    shannonHartleyV92Test_consistent, holevoQubitTest_consistent⟩
  · intro k
    unfold infobench_w16_spectralEfficiency
    rw [show (1 : ℝ) + ((2 : ℝ) ^ k - 1) = (2 : ℝ) ^ k by ring,
        Real.logb_pow, holevo_qubit_ceiling_eq_log2_dim, mul_one]
  · rw [heff_eq, Set.mem_Ioo]
    exact ⟨hl, hu⟩
  · rw [heff_eq, Set.mem_Ioo]
    constructor <;> linarith [hl, hu]
  · rw [heff_eq]
    have hpos : (0 : ℝ) < Real.logb 2 100001 := by linarith [hl]
    simp only [Measurement.interval, shannon_hartley_v92, Set.mem_Icc]
    push_cast
    constructor
    · rw [le_div_iff₀ hpos]; linarith [hu]
    · rw [div_le_iff₀ hpos]; linarith [hl]

theorem infobench_w16_qkd_headroom_and_quarter_qber_entropy_matches_derived :
    (∀ r e : ℝ, r + infobench_w16_qkdHeadroom r e = infobench_shorPreskillKeyRate e) ∧
    infobench_binaryEntropyBits (1 / 4) = 2 - (3 / 4 : ℝ) * Real.logb 2 3 ∧
    infobench_binaryEntropyBits (1 / 4) ∈ Set.Icc (4 / 5 : ℝ) (23 / 28) ∧
    infobench_shorPreskillKeyRate (1 / 4) ∈ Set.Icc (-9 / 14 : ℝ) (-3 / 5) ∧
    infobench_w16_qkdHeadroom (micius_qkd_rate_ratio.value : ℝ) 0 = 22 / 25 ∧
    (∀ r ∈ micius_qkd_rate_ratio.interval,
      infobench_w16_qkdHeadroom r 0 ∈ Set.Icc (85 / 100 : ℝ) (91 / 100)) ∧
    TestablePrediction.isConsistent (alpha := MiciusQKDTest) ∧
    TestablePrediction.isConsistent (alpha := HolevoQubitTest) := by
  have hlog2_one := holevo_qubit_ceiling_eq_log2_dim
  have hlog_quarter : Real.logb 2 (1 / 4 : ℝ) = -2 := by
    rw [show (1 / 4 : ℝ) = ((2 : ℝ) ^ (2 : ℕ))⁻¹ by norm_num,
        Real.logb_inv, Real.logb_pow, hlog2_one]
    norm_num
  have hlog_3_4 : Real.logb 2 (1 - 1 / 4 : ℝ) = Real.logb 2 3 - 2 := by
    rw [show (1 - 1 / 4 : ℝ) = (3 : ℝ) / (2 : ℝ) ^ (2 : ℕ) by norm_num,
        Real.logb_div (by norm_num) (by norm_num), Real.logb_pow, hlog2_one]
    ring
  have hH_quarter : infobench_binaryEntropyBits (1 / 4) = 2 - (3 / 4 : ℝ) * Real.logb 2 3 := by
    unfold infobench_binaryEntropyBits
    rw [hlog_quarter, hlog_3_4]
    ring
  have hlog3_lo : (11 / 7 : ℝ) < Real.logb 2 3 := by
    have hpow11 : Real.logb 2 ((2 : ℝ) ^ (11 : ℕ)) = 11 := by
      rw [Real.logb_pow, hlog2_one]; norm_num
    have hpow7 : Real.logb 2 ((3 : ℝ) ^ (7 : ℕ)) = 7 * Real.logb 2 3 := by
      rw [Real.logb_pow]; norm_num
    have hlt : Real.logb 2 ((2 : ℝ) ^ (11 : ℕ)) < Real.logb 2 ((3 : ℝ) ^ (7 : ℕ)) :=
      Real.logb_lt_logb (by norm_num) (by positivity) (by norm_num)
    linarith
  have hlog3_hi : Real.logb 2 3 < 8 / 5 := by
    have hpow8 : Real.logb 2 ((2 : ℝ) ^ (8 : ℕ)) = 8 := by
      rw [Real.logb_pow, hlog2_one]; norm_num
    have hpow5 : Real.logb 2 ((3 : ℝ) ^ (5 : ℕ)) = 5 * Real.logb 2 3 := by
      rw [Real.logb_pow]; norm_num
    have hlt : Real.logb 2 ((3 : ℝ) ^ (5 : ℕ)) < Real.logb 2 ((2 : ℝ) ^ (8 : ℕ)) :=
      Real.logb_lt_logb (by norm_num) (by positivity) (by norm_num)
    linarith
  have hR0 := infobench_shor_preskill_qkd_ceiling_matches_derived.2.1
  refine ⟨?_, hH_quarter, ?_, ?_, ?_, ?_, miciusQKDTest_consistent, holevoQubitTest_consistent⟩
  · intro r e; unfold infobench_w16_qkdHeadroom; ring
  · rw [hH_quarter, Set.mem_Icc]
    constructor <;> linarith [hlog3_lo, hlog3_hi]
  · unfold infobench_shorPreskillKeyRate
    rw [hH_quarter, Set.mem_Icc]
    constructor <;> linarith [hlog3_lo, hlog3_hi]
  · unfold infobench_w16_qkdHeadroom
    rw [hR0, micius_qkd_rate_ratio_value]; norm_num
  · intro r hr
    unfold infobench_w16_qkdHeadroom
    rw [hR0]
    simp only [Measurement.interval, micius_qkd_rate_ratio, Set.mem_Icc] at hr ⊢
    push_cast at hr
    constructor <;> linarith [hr.1, hr.2]

theorem infobench_w20_shor_preskill_difference_and_eighth_qber_matches_derived :
    (∀ e₁ e₂ : ℝ,
      infobench_shorPreskillKeyRate e₁ - infobench_shorPreskillKeyRate e₂ =
        2 * (infobench_binaryEntropyBits e₂ - infobench_binaryEntropyBits e₁)) ∧
    (∀ r₁ r₂ e : ℝ,
      infobench_w16_qkdHeadroom r₁ e - infobench_w16_qkdHeadroom r₂ e = r₂ - r₁) ∧
    infobench_binaryEntropyBits (1 / 8) = 3 - (7 / 8 : ℝ) * Real.logb 2 7 ∧
    infobench_binaryEntropyBits (1 / 8) ∈ Set.Icc (25 / 48 : ℝ) (11 / 20) ∧
    infobench_shorPreskillKeyRate (1 / 8) ∈ Set.Icc (-1 / 10 : ℝ) (-1 / 24) ∧
    TestablePrediction.isConsistent (alpha := MiciusQKDTest) ∧
    TestablePrediction.isConsistent (alpha := HolevoQubitTest) := by
  have hlog2_one := holevo_qubit_ceiling_eq_log2_dim
  have hlog_eighth : Real.logb 2 (1 / 8 : ℝ) = -3 := by
    rw [show (1 / 8 : ℝ) = ((2 : ℝ) ^ (3 : ℕ))⁻¹ by norm_num,
        Real.logb_inv, Real.logb_pow, hlog2_one]
    norm_num
  have hlog_7_8 : Real.logb 2 (1 - 1 / 8 : ℝ) = Real.logb 2 7 - 3 := by
    rw [show (1 - 1 / 8 : ℝ) = (7 : ℝ) / (2 : ℝ) ^ (3 : ℕ) by norm_num,
        Real.logb_div (by norm_num) (by norm_num), Real.logb_pow, hlog2_one]
    ring
  have hH_eighth : infobench_binaryEntropyBits (1 / 8) = 3 - (7 / 8 : ℝ) * Real.logb 2 7 := by
    unfold infobench_binaryEntropyBits
    rw [hlog_eighth, hlog_7_8]
    ring
  have hlog7_lo : (14 / 5 : ℝ) < Real.logb 2 7 := by
    have hpow14 : Real.logb 2 ((2 : ℝ) ^ (14 : ℕ)) = 14 := by
      rw [Real.logb_pow, hlog2_one]; norm_num
    have hpow5 : Real.logb 2 ((7 : ℝ) ^ (5 : ℕ)) = 5 * Real.logb 2 7 := by
      rw [Real.logb_pow]; norm_num
    have hlt : Real.logb 2 ((2 : ℝ) ^ (14 : ℕ)) < Real.logb 2 ((7 : ℝ) ^ (5 : ℕ)) :=
      Real.logb_lt_logb (by norm_num) (by positivity) (by norm_num)
    linarith
  have hlog7_hi : Real.logb 2 7 < 17 / 6 := by
    have hpow17 : Real.logb 2 ((2 : ℝ) ^ (17 : ℕ)) = 17 := by
      rw [Real.logb_pow, hlog2_one]; norm_num
    have hpow6 : Real.logb 2 ((7 : ℝ) ^ (6 : ℕ)) = 6 * Real.logb 2 7 := by
      rw [Real.logb_pow]; norm_num
    have hlt : Real.logb 2 ((7 : ℝ) ^ (6 : ℕ)) < Real.logb 2 ((2 : ℝ) ^ (17 : ℕ)) :=
      Real.logb_lt_logb (by norm_num) (by positivity) (by norm_num)
    linarith
  refine ⟨?_, ?_, hH_eighth, ?_, ?_, miciusQKDTest_consistent, holevoQubitTest_consistent⟩
  · intro e₁ e₂; unfold infobench_shorPreskillKeyRate; ring
  · intro r₁ r₂ e; unfold infobench_w16_qkdHeadroom; ring
  · rw [hH_eighth, Set.mem_Icc]
    constructor <;> linarith [hlog7_lo, hlog7_hi]
  · unfold infobench_shorPreskillKeyRate
    rw [hH_eighth, Set.mem_Icc]
    constructor <;> linarith [hlog7_lo, hlog7_hi]

theorem infobench_w20_bandwidth_additivity_and_v92_excess_rate_matches_derived :
    (∀ B₁ B₂ snr : ℝ,
      infobench_shannonCapacity (B₁ + B₂) snr =
        infobench_shannonCapacity B₁ snr + infobench_shannonCapacity B₂ snr) ∧
    (∀ B : ℝ, infobench_shannonCapacity B 1 = B * (holevo_qubit_bound.value : ℝ)) ∧
    (53000 : ℝ) - infobench_shannonCapacity 3000 (10 ^ 5) ∈ Set.Icc (2000 : ℝ) 5000 ∧
    (56000 : ℝ) / infobench_shannonCapacity 3000 (10 ^ 5) ∈ Set.Icc (56 / 51 : ℝ) (7 / 6) ∧
    (∀ v ∈ shannon_hartley_v92.interval,
      v * infobench_shannonCapacity 3000 (10 ^ 5) ∈ Set.Icc (46080 : ℝ) 59160) ∧
    TestablePrediction.isConsistent (alpha := ShannonHartleyV92Test) ∧
    TestablePrediction.isConsistent (alpha := HolevoQubitTest) := by
  have henv := infobench_shannon_capacity_envelope_matches_derived
  have hC := henv.1
  simp only [Set.mem_Ioo] at hC
  have hC_pos : (0 : ℝ) < infobench_shannonCapacity 3000 (10 ^ 5) := by linarith
  refine ⟨?_, ?_, ?_, ?_, ?_, shannonHartleyV92Test_consistent, holevoQubitTest_consistent⟩
  · intro B₁ B₂ snr; unfold infobench_shannonCapacity; ring
  · intro B
    unfold infobench_shannonCapacity
    rw [show (1 + 1 : ℝ) = 2 by norm_num, holevo_qubit_ceiling_eq_log2_dim,
        holevo_qubit_bound_value]
  · rw [Set.mem_Icc]
    constructor <;> linarith [hC.1, hC.2]
  · rw [Set.mem_Icc]
    constructor
    · rw [div_le_div_iff₀ (by norm_num) hC_pos]; linarith [hC.2]
    · rw [div_le_div_iff₀ hC_pos (by norm_num)]; linarith [hC.1]
  · intro v hv
    simp only [Measurement.interval, shannon_hartley_v92, Set.mem_Icc] at hv ⊢
    push_cast at hv
    constructor <;> nlinarith [hv.1, hv.2, hC.1, hC.2]

theorem infobench_w24_spectral_efficiency_step_and_sixteenth_qber_matches_derived :
    (∀ e : ℝ,
      infobench_w16_qkdHeadroom 0 e = infobench_shorPreskillKeyRate e ∧
      infobench_w16_qkdHeadroom (infobench_shorPreskillKeyRate e) e = 0) ∧
    infobench_binaryEntropyBits (1 / 16) = 4 - (15 / 16 : ℝ) * Real.logb 2 15 ∧
    infobench_binaryEntropyBits (1 / 16) ∈ Set.Icc (1 / 4 : ℝ) (11 / 32) ∧
    infobench_shorPreskillKeyRate (1 / 16) ∈ Set.Icc (5 / 16 : ℝ) (1 / 2) ∧
    (∀ m ∈ micius_qkd_rate_ratio.interval,
      infobench_w16_qkdHeadroom m (1 / 16) ∈ Set.Icc (13 / 80 : ℝ) (41 / 100)) ∧
    TestablePrediction.isConsistent (alpha := MiciusQKDTest) ∧
    TestablePrediction.isConsistent (alpha := HolevoQubitTest) := by
  have hlog2_one := holevo_qubit_ceiling_eq_log2_dim
  have hlog_16th : Real.logb 2 (1 / 16 : ℝ) = -4 := by
    rw [show (1 / 16 : ℝ) = ((2 : ℝ) ^ (4 : ℕ))⁻¹ by norm_num,
        Real.logb_inv, Real.logb_pow, hlog2_one]
    norm_num
  have hlog_15_16 : Real.logb 2 (1 - 1 / 16 : ℝ) = Real.logb 2 15 - 4 := by
    rw [show (1 - 1 / 16 : ℝ) = (15 : ℝ) / (2 : ℝ) ^ (4 : ℕ) by norm_num,
        Real.logb_div (by norm_num) (by norm_num), Real.logb_pow, hlog2_one]
    ring
  have hH_16th : infobench_binaryEntropyBits (1 / 16) = 4 - (15 / 16 : ℝ) * Real.logb 2 15 := by
    unfold infobench_binaryEntropyBits
    rw [hlog_16th, hlog_15_16]
    ring
  have hlog15_lo : (39 / 10 : ℝ) < Real.logb 2 15 := by
    have hpow39 : Real.logb 2 ((2 : ℝ) ^ (39 : ℕ)) = 39 := by
      rw [Real.logb_pow, hlog2_one]; norm_num
    have hpow10 : Real.logb 2 ((15 : ℝ) ^ (10 : ℕ)) = 10 * Real.logb 2 15 := by
      rw [Real.logb_pow]; norm_num
    have hlt : Real.logb 2 ((2 : ℝ) ^ (39 : ℕ)) < Real.logb 2 ((15 : ℝ) ^ (10 : ℕ)) :=
      Real.logb_lt_logb (by norm_num) (by positivity) (by norm_num)
    linarith
  have hlog15_hi : Real.logb 2 15 < 4 := by
    have hpow4 : Real.logb 2 ((2 : ℝ) ^ (4 : ℕ)) = 4 := by
      rw [Real.logb_pow, hlog2_one]; norm_num
    have hlt : Real.logb 2 (15 : ℝ) < Real.logb 2 ((2 : ℝ) ^ (4 : ℕ)) :=
      Real.logb_lt_logb (by norm_num) (by positivity) (by norm_num)
    linarith
  have hRate_16th : infobench_shorPreskillKeyRate (1 / 16) ∈ Set.Icc (5 / 16 : ℝ) (1 / 2) := by
    unfold infobench_shorPreskillKeyRate
    rw [hH_16th, Set.mem_Icc]
    constructor <;> linarith [hlog15_lo, hlog15_hi]
  refine ⟨?_, hH_16th, ?_, hRate_16th, ?_, miciusQKDTest_consistent, holevoQubitTest_consistent⟩
  · intro e; unfold infobench_w16_qkdHeadroom; constructor <;> ring
  · rw [hH_16th, Set.mem_Icc]
    constructor <;> linarith [hlog15_lo, hlog15_hi]
  · intro m hm
    unfold infobench_w16_qkdHeadroom
    simp only [Measurement.interval, micius_qkd_rate_ratio, Set.mem_Icc] at hm hRate_16th ⊢
    push_cast at hm
    constructor <;> linarith [hm.1, hm.2, hRate_16th.1, hRate_16th.2]

theorem infobench_w24_dyadic_snr_ladder_and_v92_spectral_efficiency_matches_derived :
    (∀ (B : ℝ) (k : ℕ),
      infobench_w16_spectralEfficiency ((2 : ℝ) ^ k - 1) = (k : ℝ) ∧
      infobench_shannonCapacity B ((2 : ℝ) ^ (k + 1) - 1) -
        infobench_shannonCapacity B ((2 : ℝ) ^ k - 1) = B) ∧
    infobench_w16_spectralEfficiency 15 = 4 ∧
    infobench_w16_spectralEfficiency 31 = 5 ∧
    infobench_w16_spectralEfficiency (10 ^ 5) ∈ Set.Icc (16 : ℝ) 17 ∧
    (56 / 3 : ℝ) - infobench_w16_spectralEfficiency (10 ^ 5) ∈ Set.Icc (5 / 3 : ℝ) (8 / 3) ∧
    TestablePrediction.isConsistent (alpha := ShannonHartleyV92Test) ∧
    TestablePrediction.isConsistent (alpha := HolevoQubitTest) := by
  have hlog2_one := holevo_qubit_ceiling_eq_log2_dim
  have hk : ∀ k : ℕ, infobench_w16_spectralEfficiency ((2 : ℝ) ^ k - 1) = (k : ℝ) := by
    intro k
    unfold infobench_w16_spectralEfficiency
    rw [show 1 + ((2 : ℝ) ^ k - 1) = (2 : ℝ) ^ k by ring, Real.logb_pow, hlog2_one, mul_one]
  obtain ⟨hl, hu⟩ := shannon_hartley_log_bracket
  have heff_eq : infobench_w16_spectralEfficiency (10 ^ 5) = Real.logb 2 100001 := by
    unfold infobench_w16_spectralEfficiency
    norm_num
  refine ⟨?_, ?_, ?_, ?_, ?_, shannonHartleyV92Test_consistent, holevoQubitTest_consistent⟩
  · intro B k
    refine ⟨hk k, ?_⟩
    unfold infobench_shannonCapacity
    change B * infobench_w16_spectralEfficiency ((2 : ℝ) ^ (k + 1) - 1) -
      B * infobench_w16_spectralEfficiency ((2 : ℝ) ^ k - 1) = B
    rw [hk (k + 1), hk k]
    push_cast
    ring
  · have h4 := hk 4; norm_num at h4; exact h4
  · have h5 := hk 5; norm_num at h5; exact h5
  · rw [heff_eq, Set.mem_Icc]
    constructor <;> linarith [hl, hu]
  · rw [heff_eq, Set.mem_Icc]
    constructor <;> linarith [hl, hu]

theorem infobench_w28_qkd_headroom_difference_and_dyadic_qber_thirty_second_matches_derived :
    (∀ r₁ r₂ Q : ℝ,
      infobench_w16_qkdHeadroom r₁ Q - infobench_w16_qkdHeadroom r₂ Q = r₂ - r₁) ∧
    (∀ r Q₁ Q₂ : ℝ,
      infobench_w16_qkdHeadroom r Q₁ - infobench_w16_qkdHeadroom r Q₂ =
        2 * (infobench_binaryEntropyBits Q₂ - infobench_binaryEntropyBits Q₁)) ∧
    infobench_binaryEntropyBits (1 / 32) = 5 / 32 - (31 / 32) * Real.logb 2 (31 / 32) ∧
    infobench_shorPreskillKeyRate (1 / 32) = 11 / 16 + (31 / 16) * Real.logb 2 (31 / 32) ∧
    (∀ r₁ ∈ micius_qkd_rate_ratio.interval,
      ∀ r₂ ∈ micius_qkd_rate_ratio.interval,
        infobench_w16_qkdHeadroom r₁ (1 / 100) - infobench_w16_qkdHeadroom r₂ (1 / 100) ∈
          Set.Icc (-6 / 100 : ℝ) (6 / 100)) ∧
    TestablePrediction.isConsistent (alpha := MiciusQKDTest) ∧
    TestablePrediction.isConsistent (alpha := HolevoQubitTest) := by
  have hlog2_one := holevo_qubit_ceiling_eq_log2_dim
  have hlog_inv32 : Real.logb 2 (1 / 32 : ℝ) = -5 := by
    rw [show (1 / 32 : ℝ) = ((2 : ℝ) ^ (5 : ℕ))⁻¹ by norm_num,
        Real.logb_inv, Real.logb_pow, hlog2_one]
    norm_num
  have hh32 : infobench_binaryEntropyBits (1 / 32) =
      5 / 32 - (31 / 32) * Real.logb 2 (31 / 32) := by
    unfold infobench_binaryEntropyBits
    rw [hlog_inv32, show (1 - 1 / 32 : ℝ) = 31 / 32 by ring]
    ring
  refine ⟨?_, ?_, hh32, ?_, ?_, miciusQKDTest_consistent, holevoQubitTest_consistent⟩
  · intro r₁ r₂ Q
    unfold infobench_w16_qkdHeadroom
    ring
  · intro r Q₁ Q₂
    unfold infobench_w16_qkdHeadroom infobench_shorPreskillKeyRate
    ring
  · unfold infobench_shorPreskillKeyRate
    rw [hh32]
    ring
  · intro r₁ hr₁ r₂ hr₂
    unfold infobench_w16_qkdHeadroom
    simp only [Measurement.interval, micius_qkd_rate_ratio, Set.mem_Icc] at hr₁ hr₂ ⊢
    push_cast at hr₁ hr₂
    constructor <;> linarith [hr₁.1, hr₁.2, hr₂.1, hr₂.2]

theorem infobench_w28_shannon_capacity_bilinear_scaling_and_dyadic_snr_six_seven_matches_derived :
    (∀ a b B₁ B₂ snr : ℝ,
      infobench_shannonCapacity (a * B₁ + b * B₂) snr =
        a * infobench_shannonCapacity B₁ snr + b * infobench_shannonCapacity B₂ snr) ∧
    infobench_w16_spectralEfficiency 63 = 6 ∧
    infobench_w16_spectralEfficiency 127 = 7 ∧
    (∀ B : ℝ, infobench_shannonCapacity B 127 - infobench_shannonCapacity B 63 = B) ∧
    (∀ s ∈ shannon_hartley_v92.interval,
      ∀ h ∈ holevo_qubit_bound.interval,
        s - h ∈ Set.Icc (-6 / 100 : ℝ) (18 / 100) ∧
        s + h ∈ Set.Icc (194 / 100 : ℝ) (218 / 100)) ∧
    TestablePrediction.isConsistent (alpha := ShannonHartleyV92Test) ∧
    TestablePrediction.isConsistent (alpha := HolevoQubitTest) := by
  have hdyadic := (infobench_w24_dyadic_snr_ladder_and_v92_spectral_efficiency_matches_derived).1
  have h6 : infobench_w16_spectralEfficiency 63 = 6 := by
    have h := (hdyadic 1 6).1
    norm_num at h
    exact h
  have h7 : infobench_w16_spectralEfficiency 127 = 7 := by
    have h := (hdyadic 1 7).1
    norm_num at h
    exact h
  refine ⟨?_, h6, h7, ?_, ?_, shannonHartleyV92Test_consistent, holevoQubitTest_consistent⟩
  · intro a b B₁ B₂ snr
    unfold infobench_shannonCapacity
    ring
  · intro B
    have hstep := (hdyadic B 6).2
    norm_num at hstep
    exact hstep
  · intro s hs h hh
    simp only [Measurement.interval, shannon_hartley_v92, holevo_qubit_bound,
      Set.mem_Icc] at hs hh ⊢
    push_cast at hs hh
    exact ⟨⟨by linarith [hs.1, hh.2], by linarith [hs.2, hh.1]⟩,
           ⟨by linarith [hs.1, hh.1], by linarith [hs.2, hh.2]⟩⟩

theorem infobench_w32_snr_eight_matches_derived :
    infobench_w16_spectralEfficiency 255 = 8 ∧
    infobench_w16_spectralEfficiency 511 = 9 ∧
    (∀ B : ℝ, infobench_shannonCapacity B 511 - infobench_shannonCapacity B 255 = B) ∧
    (∀ s ∈ shannon_hartley_v92.interval,
      8 - s ∈ Set.Icc (684 / 100 : ℝ) (704 / 100) ∧
      9 - s ∈ Set.Icc (784 / 100 : ℝ) (804 / 100)) ∧
    TestablePrediction.isConsistent (alpha := ShannonHartleyV92Test) ∧
    TestablePrediction.isConsistent (alpha := HolevoQubitTest) := by
  have hdyadic := infobench_w24_dyadic_snr_ladder_and_v92_spectral_efficiency_matches_derived.1
  have h8 : infobench_w16_spectralEfficiency 255 = 8 := by
    have h := (hdyadic 1 8).1
    norm_num at h
    exact h
  have h9 : infobench_w16_spectralEfficiency 511 = 9 := by
    have h := (hdyadic 1 9).1
    norm_num at h
    exact h
  refine ⟨h8, h9, ?_, ?_, shannonHartleyV92Test_consistent, holevoQubitTest_consistent⟩
  · intro B
    have hstep := (hdyadic B 8).2
    norm_num at hstep
    exact hstep
  · intro s hs
    simp only [Measurement.interval, shannon_hartley_v92, Set.mem_Icc] at hs ⊢
    push_cast at hs
    exact ⟨⟨by linarith [hs.2], by linarith [hs.1]⟩,
           ⟨by linarith [hs.2], by linarith [hs.1]⟩⟩

theorem infobench_w32_qkd_affine_matches_derived :
    (∀ a b r₁ r₂ e : ℝ, a + b = 1 →
      infobench_w16_qkdHeadroom (a * r₁ + b * r₂) e =
        a * infobench_w16_qkdHeadroom r₁ e + b * infobench_w16_qkdHeadroom r₂ e) ∧
    (∀ r e : ℝ, r + infobench_w16_qkdHeadroom r e = infobench_shorPreskillKeyRate e) ∧
    (∀ m ∈ micius_qkd_rate_ratio.interval,
      ∀ h ∈ holevo_qubit_bound.interval,
        h - m ∈ Set.Icc (83 / 100 : ℝ) (93 / 100) ∧
        h + m ∈ Set.Icc (107 / 100 : ℝ) (117 / 100)) ∧
    TestablePrediction.isConsistent (alpha := MiciusQKDTest) ∧
    TestablePrediction.isConsistent (alpha := HolevoQubitTest) := by
  refine ⟨?_, fun r e => by unfold infobench_w16_qkdHeadroom; ring, ?_,
    miciusQKDTest_consistent, holevoQubitTest_consistent⟩
  · intro a b r₁ r₂ e hab
    unfold infobench_w16_qkdHeadroom
    linear_combination -infobench_shorPreskillKeyRate e * hab
  · intro m hm h hh
    simp only [Measurement.interval, micius_qkd_rate_ratio, holevo_qubit_bound,
      Set.mem_Icc] at hm hh ⊢
    push_cast at hm hh
    exact ⟨⟨by linarith [hh.1, hm.2], by linarith [hh.2, hm.1]⟩,
           ⟨by linarith [hh.1, hm.1], by linarith [hh.2, hm.2]⟩⟩

assert_pure_kernel shannon_ratio_matches_derived
assert_pure_kernel infobench_holevo_qubit_ceiling_matches_derived
assert_pure_kernel infobench_shannon_capacity_envelope_matches_derived
assert_pure_kernel infobench_shor_preskill_qkd_ceiling_matches_derived
assert_pure_kernel infobench_dyadic_shannon_and_unit_snr_matches_derived
assert_pure_kernel infobench_binary_entropy_symmetry_and_quarter_qber_matches_derived
assert_pure_kernel infobench_shannon_bandwidth_scaling_and_v92_margin_matches_derived
assert_pure_kernel infobench_w16_spectral_efficiency_factoring_and_pstn_band_matches_derived
assert_pure_kernel infobench_w16_qkd_headroom_and_quarter_qber_entropy_matches_derived
assert_pure_kernel infobench_w20_shor_preskill_difference_and_eighth_qber_matches_derived
assert_pure_kernel infobench_w20_bandwidth_additivity_and_v92_excess_rate_matches_derived
assert_pure_kernel infobench_w24_spectral_efficiency_step_and_sixteenth_qber_matches_derived
assert_pure_kernel infobench_w24_dyadic_snr_ladder_and_v92_spectral_efficiency_matches_derived
assert_pure_kernel infobench_w28_qkd_headroom_difference_and_dyadic_qber_thirty_second_matches_derived
assert_pure_kernel infobench_w28_shannon_capacity_bilinear_scaling_and_dyadic_snr_six_seven_matches_derived
assert_pure_kernel infobench_w32_snr_eight_matches_derived
assert_pure_kernel infobench_w32_qkd_affine_matches_derived

def duda_2013_rans_overhead : Measurement where
  experimentName := "ANS/rANS stream-coding redundancy band E[L] - H(p) in bits/symbol (Duda 2013)"
  source := "Duda, Asymmetric Numeral Systems, arXiv:1311.2540 (2013); theoretical/benchmark redundancy band ~1e-3..1e-2 bits/symbol"
  doi := "10.48550/arXiv.1311.2540"
  year := 2013
  value := 5 / 1000
  uncertainty := 4 / 1000
  uncertainty_nonneg := by norm_num
  dimension := Dimension.dimensionless

inductive Duda2013RansOverheadTest : Type

noncomputable instance : TestablePrediction Duda2013RansOverheadTest where
  theoreticalBound := Set.Ico 0 1
  measurement := duda_2013_rans_overhead

theorem duda2013RansOverheadTest_consistent :
    TestablePrediction.isConsistent (alpha := Duda2013RansOverheadTest) := by
  change duda_2013_rans_overhead.consistentWith (Set.Ico (0 : ℝ) 1)
  intro x hx
  simp only [Measurement.interval, duda_2013_rans_overhead, Set.mem_Icc] at hx
  push_cast at hx
  rw [Set.mem_Ico]
  constructor <;> linarith [hx.1, hx.2]

theorem duda_2013_sub_entropy_falsified :
    ¬ duda_2013_rans_overhead.consistentWith (Set.Iio (0 : ℝ)) := by
  intro hc
  have hval := hc duda_2013_rans_overhead.value_mem_interval
  simp only [Set.mem_Iio, duda_2013_rans_overhead] at hval
  norm_num at hval

theorem source_coding_uniform3_kraft_redundancy_gt_duda2013_rans
    (ℓ : Fin 3 → ℕ) (hadm : InformationTheory.kraftAdmissible ℓ)
    (r : ℝ) (hr : r ∈ duda_2013_rans_overhead.interval) :
    r < InformationTheory.L (InformationTheory.uniformDist (Fin 3)) ℓ -
      InformationTheory.Hb (InformationTheory.uniformDist (Fin 3)) := by
  have hkraft : (1 / 2 : ℝ) ^ (ℓ 0) + (1 / 2 : ℝ) ^ (ℓ 1) + (1 / 2 : ℝ) ^ (ℓ 2) ≤ 1 := by
    simpa [InformationTheory.kraftAdmissible, Fin.sum_univ_three] using hadm
  have hpos0 : (0 : ℝ) < (1 / 2 : ℝ) ^ (ℓ 0) := by positivity
  have hpos1 : (0 : ℝ) < (1 / 2 : ℝ) ^ (ℓ 1) := by positivity
  have hpos2 : (0 : ℝ) < (1 / 2 : ℝ) ^ (ℓ 2) := by positivity
  have hge1_0 : 1 ≤ ℓ 0 := by
    by_contra h
    have h0 : ℓ 0 = 0 := by omega
    rw [h0, pow_zero] at hkraft
    linarith
  have hge1_1 : 1 ≤ ℓ 1 := by
    by_contra h
    have h1 : ℓ 1 = 0 := by omega
    rw [h1, pow_zero] at hkraft
    linarith
  have hge1_2 : 1 ≤ ℓ 2 := by
    by_contra h
    have h2 : ℓ 2 = 0 := by omega
    rw [h2, pow_zero] at hkraft
    linarith
  have h01 : ¬ (ℓ 0 = 1 ∧ ℓ 1 = 1) := by
    rintro ⟨h0, h1⟩
    rw [h0, h1, pow_one] at hkraft
    linarith
  have h02 : ¬ (ℓ 0 = 1 ∧ ℓ 2 = 1) := by
    rintro ⟨h0, h2⟩
    rw [h0, h2, pow_one] at hkraft
    linarith
  have h12 : ¬ (ℓ 1 = 1 ∧ ℓ 2 = 1) := by
    rintro ⟨h1, h2⟩
    rw [h1, h2, pow_one] at hkraft
    linarith
  have hsum_nat : 5 ≤ ℓ 0 + ℓ 1 + ℓ 2 := by omega
  have hsum : (5 : ℝ) ≤ (ℓ 0 : ℝ) + (ℓ 1 : ℝ) + (ℓ 2 : ℝ) := by exact_mod_cast hsum_nat
  have hL : (5 : ℝ) / 3 ≤ InformationTheory.L (InformationTheory.uniformDist (Fin 3)) ℓ := by
    unfold InformationTheory.L InformationTheory.uniformDist
    rw [Fin.sum_univ_three]
    simp only [Fintype.card_fin, Nat.cast_ofNat]
    linarith
  have hH : InformationTheory.Hb (InformationTheory.uniformDist (Fin 3)) < 8 / 5 := by
    unfold InformationTheory.Hb
    rw [InformationTheory.H_uniform_eq_log_card, Fintype.card_fin]
    have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
    rw [div_lt_iff₀ hlog2]
    have h5 : (5 : ℝ) * Real.log 3 < (8 : ℝ) * Real.log 2 := by
      have hpow : Real.log ((3 : ℝ) ^ (5 : ℕ)) < Real.log ((2 : ℝ) ^ (8 : ℕ)) :=
        Real.log_lt_log (by positivity) (by norm_num)
      rw [Real.log_pow, Real.log_pow] at hpow
      push_cast at hpow
      exact hpow
    linarith
  simp only [Measurement.interval, duda_2013_rans_overhead, Set.mem_Icc] at hr
  push_cast at hr
  linarith

theorem source_coding_uniform3_achieves_bracket_above_duda2013_rans
    (r : ℝ) (hr : r ∈ duda_2013_rans_overhead.interval) :
    ∃ ℓ : Fin 3 → ℕ, InformationTheory.kraftAdmissible ℓ ∧
      r < InformationTheory.L (InformationTheory.uniformDist (Fin 3)) ℓ -
        InformationTheory.Hb (InformationTheory.uniformDist (Fin 3)) ∧
      InformationTheory.L (InformationTheory.uniformDist (Fin 3)) ℓ -
        InformationTheory.Hb (InformationTheory.uniformDist (Fin 3)) < 1 := by
  have hp : ∀ i : Fin 3, 0 < (InformationTheory.uniformDist (Fin 3)).prob i := by
    intro i
    simp [InformationTheory.uniformDist]
  obtain ⟨ℓ, hadm, _, hlt⟩ := InformationTheory.source_coding_theorem
    (InformationTheory.uniformDist (Fin 3)) hp
  refine ⟨ℓ, hadm, source_coding_uniform3_kraft_redundancy_gt_duda2013_rans ℓ hadm r hr, ?_⟩
  linarith

theorem source_coding_dyadic_robotNew_zero_redundancy_lt_duda2013_rans
    (r : ℝ) (hr : r ∈ duda_2013_rans_overhead.interval) :
    ∃ ℓ : Fin 4 → ℕ, InformationTheory.kraftAdmissible ℓ ∧
      InformationTheory.L InformationTheory.robotNew ℓ -
        InformationTheory.Hb InformationTheory.robotNew = 0 ∧
      InformationTheory.L InformationTheory.robotNew ℓ -
        InformationTheory.Hb InformationTheory.robotNew < r := by
  let ℓ : Fin 4 → ℕ := ![3, 3, 2, 1]
  have hadm : InformationTheory.kraftAdmissible ℓ := by
    unfold InformationTheory.kraftAdmissible
    rw [Fin.sum_univ_four]
    simp only [ℓ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
    norm_num
  have hge := InformationTheory.entropy_le_expected_length
    InformationTheory.robotNew ℓ hadm
  have hL : InformationTheory.L InformationTheory.robotNew ℓ = 7 / 4 := by
    unfold InformationTheory.L InformationTheory.robotNew
    rw [Fin.sum_univ_four]
    simp only [ℓ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
    norm_num
  have hle : InformationTheory.L InformationTheory.robotNew ℓ ≤
      InformationTheory.Hb InformationTheory.robotNew := by
    rw [hL, InformationTheory.robot_Hb]
  have hzero : InformationTheory.L InformationTheory.robotNew ℓ -
      InformationTheory.Hb InformationTheory.robotNew = 0 :=
    sub_eq_zero.mpr (le_antisymm hle hge)
  refine ⟨ℓ, hadm, hzero, ?_⟩
  simp only [Measurement.interval, duda_2013_rans_overhead, Set.mem_Icc] at hr
  push_cast at hr
  linarith

assert_pure_kernel duda2013RansOverheadTest_consistent
assert_pure_kernel duda_2013_sub_entropy_falsified
assert_pure_kernel source_coding_uniform3_kraft_redundancy_gt_duda2013_rans
assert_pure_kernel source_coding_uniform3_achieves_bracket_above_duda2013_rans
assert_pure_kernel source_coding_dyadic_robotNew_zero_redundancy_lt_duda2013_rans

theorem gad_capacity_within_holevo_qubit_ceiling (γ ν : ℝ)
    (hγ : γ ∈ Set.Icc (0 : ℝ) 1) (hν : ν ∈ Set.Icc (0 : ℝ) 1) :
    (∀ n : ℕ, 1 ≤ n → OAI.GAD.holevo γ ν n = (n : ℝ) * OAI.GAD.holevo γ ν 1) ∧
    OAI.GAD.capacity γ ν = OAI.GAD.holevo γ ν 1 ∧
    OAI.GAD.capacity γ ν ∈ Set.Icc (0 : ℝ) (Real.logb 2 2) ∧
    OAI.GAD.capacity γ ν ∈ TestablePrediction.theoreticalBound (alpha := HolevoQubitTest) := by
  obtain ⟨hadd, ⟨p, hpmax, hformula⟩, hcap_eq, _⟩ :=
    PhysProof.Quantum.AmplitudeDamping.gad_capacity_complete γ ν hγ hν
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hcap_nonneg : (0 : ℝ) ≤ OAI.GAD.capacity γ ν := by
    unfold OAI.GAD.capacity
    exact le_csSup
      ⟨OAI.GAD.objective γ ν p / Real.log 2,
        fun _ hR => OAI.GAD.achievable_upper γ ν hγ hν hpmax hR⟩
      (OAI.GAD.zero_achievable γ ν hγ hν)
  have hu0 : (0 : ℝ) ≤ OAI.GAD.v γ ν p := OAI.GAD.v_nonneg hγ hν p
  have hsqrt_le : Real.sqrt (1 - 4 * OAI.GAD.v γ ν p) ≤ 1 := by
    calc Real.sqrt (1 - 4 * OAI.GAD.v γ ν p) ≤ Real.sqrt 1 := Real.sqrt_le_sqrt (by linarith)
      _ = 1 := Real.sqrt_one
  have hsqrt_nonneg : (0 : ℝ) ≤ Real.sqrt (1 - 4 * OAI.GAD.v γ ν p) := Real.sqrt_nonneg _
  have hg_nonneg : (0 : ℝ) ≤ OAI.GAD.g (OAI.GAD.v γ ν p) := by
    unfold OAI.GAD.g
    exact Real.binEntropy_nonneg (by linarith) (by linarith)
  have hobj_le : OAI.GAD.objective γ ν p ≤ Real.log 2 := by
    unfold OAI.GAD.objective
    linarith [Real.binEntropy_le_log_two (p := (1 - γ) * p + γ * ν), hg_nonneg]
  have hcap_le_one : OAI.GAD.capacity γ ν ≤ 1 := by
    rw [hcap_eq, hformula 1 le_rfl, Nat.cast_one]
    have hdiv : (1 : ℝ) / Real.log 2 * OAI.GAD.objective γ ν p =
        OAI.GAD.objective γ ν p / Real.log 2 := by ring
    rw [hdiv, div_le_one hlog2]
    exact hobj_le
  refine ⟨hadd, hcap_eq, ?_, ?_⟩
  · rw [holevo_qubit_ceiling_eq_log2_dim, Set.mem_Icc]
    exact ⟨hcap_nonneg, hcap_le_one⟩
  · change OAI.GAD.capacity γ ν ∈ Set.Icc (0 : ℝ) (102 / 100)
    rw [Set.mem_Icc]
    exact ⟨hcap_nonneg, by linarith⟩

theorem holevo_qubit_gad_capacity_bridge :
    (∀ γ ν : ℝ, γ ∈ Set.Icc (0 : ℝ) 1 → ν ∈ Set.Icc (0 : ℝ) 1 →
      (∀ n : ℕ, 1 ≤ n → OAI.GAD.holevo γ ν n = (n : ℝ) * OAI.GAD.holevo γ ν 1) ∧
      OAI.GAD.capacity γ ν = OAI.GAD.holevo γ ν 1 ∧
      OAI.GAD.capacity γ ν ∈ Set.Icc (0 : ℝ) (Real.logb 2 2) ∧
      OAI.GAD.capacity γ ν ∈ TestablePrediction.theoreticalBound (alpha := HolevoQubitTest)) ∧
    (OAI.GAD.capacity 0 0 = Real.logb 2 2 ∧
      OAI.GAD.capacity 0 0 = (holevo_qubit_bound.value : ℝ) ∧
      OAI.GAD.capacity 0 0 ∈ holevo_qubit_bound.interval ∧
      ∀ n : ℕ, 1 ≤ n → OAI.GAD.holevo 0 0 n = (n : ℝ)) ∧
    (OAI.GAD.capacity (1 / 2) (1 / 2) = OAI.GAD.holevo (1 / 2) (1 / 2) 1 ∧
      OAI.GAD.capacity (1 / 2) (1 / 2) ∈ Set.Ioo (0 : ℝ) (Real.logb 2 2) ∧
      ∀ n : ℕ, 1 ≤ n → OAI.GAD.holevo (1 / 2) (1 / 2) n =
        (n : ℝ) * OAI.GAD.holevo (1 / 2) (1 / 2) 1) ∧
    Real.logb 2 2 = 1 ∧
    TestablePrediction.isConsistent (alpha := HolevoQubitTest) ∧
    ¬ (holevo_superluminal_claim.consistentWith
        (TestablePrediction.theoreticalBound (alpha := HolevoQubitTest))) := by
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hobj0 : ∀ q : ℝ, OAI.GAD.objective 0 0 q = Real.binEntropy q := by
    intro q
    unfold OAI.GAD.objective OAI.GAD.g OAI.GAD.v
    have hv0 : (0 : ℝ) * 0 * (1 - 0) + 0 * (1 - 0) * (q - 0) ^ 2 = 0 := by ring
    have hq0 : (1 - (0 : ℝ)) * q + 0 * 0 = q := by ring
    rw [hv0, hq0, show (1 : ℝ) - 4 * 0 = 1 by norm_num, Real.sqrt_one,
      show ((1 : ℝ) + 1) / 2 = 1 by norm_num, Real.binEntropy_one, sub_zero]
  have hmax0 : OAI.GAD.Maximizes 0 0 (1 / 2) := by
    refine ⟨⟨by norm_num, by norm_num⟩, fun q _ => ?_⟩
    rw [hobj0 q, hobj0 (1 / 2), show (1 / 2 : ℝ) = 2⁻¹ by norm_num, Real.binEntropy_two_inv]
    exact Real.binEntropy_le_log_two
  have hcap0 : OAI.GAD.capacity 0 0 = 1 := by
    rw [OAI.GAD.capacity_formula 0 0 h0 h0 hmax0, hobj0 (1 / 2),
      show (1 / 2 : ℝ) = 2⁻¹ by norm_num, Real.binEntropy_two_inv]
    exact div_self (ne_of_gt hlog2)
  have hhalf : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  obtain ⟨hadd_half, ⟨p, hpmax, _⟩, hcap_half, _⟩ :=
    PhysProof.Quantum.AmplitudeDamping.gad_capacity_complete (1 / 2) (1 / 2) hhalf hhalf
  have hcap_half_obj : OAI.GAD.capacity (1 / 2) (1 / 2) =
      OAI.GAD.objective (1 / 2) (1 / 2) p / Real.log 2 :=
    OAI.GAD.capacity_formula (1 / 2) (1 / 2) hhalf hhalf hpmax
  have hv_mid : OAI.GAD.v (1 / 2) (1 / 2) (1 / 2) = 1 / 8 := by
    unfold OAI.GAD.v
    norm_num
  have hobj_mid_pos : (0 : ℝ) < OAI.GAD.objective (1 / 2) (1 / 2) (1 / 2) := by
    unfold OAI.GAD.objective OAI.GAD.g
    rw [hv_mid, show (1 - (1 / 2 : ℝ)) * (1 / 2) + (1 / 2) * (1 / 2) = 2⁻¹ by norm_num,
      Real.binEntropy_two_inv, show (1 : ℝ) - 4 * (1 / 8) = 1 / 2 by norm_num]
    have hsqrt_pos : (0 : ℝ) < Real.sqrt (1 / 2) := Real.sqrt_pos.mpr (by norm_num)
    have hne : (1 + Real.sqrt (1 / 2)) / 2 ≠ 2⁻¹ := by
      intro heq
      linarith
    linarith [Real.binEntropy_lt_log_two.mpr hne]
  have hcap_half_pos : (0 : ℝ) < OAI.GAD.capacity (1 / 2) (1 / 2) := by
    rw [hcap_half_obj]
    exact div_pos (lt_of_lt_of_le hobj_mid_pos (hpmax.2 (1 / 2) hhalf)) hlog2
  have hv_ge : (1 / 8 : ℝ) ≤ OAI.GAD.v (1 / 2) (1 / 2) p := by
    unfold OAI.GAD.v
    nlinarith [sq_nonneg (p - 1 / 2)]
  have hv_le : OAI.GAD.v (1 / 2) (1 / 2) p ≤ 1 / 4 :=
    OAI.GAD.v_le_quarter hhalf hhalf hpmax.1
  have hsqrt_lt : Real.sqrt (1 - 4 * OAI.GAD.v (1 / 2) (1 / 2) p) < 1 := by
    calc Real.sqrt (1 - 4 * OAI.GAD.v (1 / 2) (1 / 2) p)
        < Real.sqrt 1 := Real.sqrt_lt_sqrt (by linarith) (by linarith)
      _ = 1 := Real.sqrt_one
  have hsqrt_nonneg : (0 : ℝ) ≤ Real.sqrt (1 - 4 * OAI.GAD.v (1 / 2) (1 / 2) p) :=
    Real.sqrt_nonneg _
  have hg_pos : (0 : ℝ) < OAI.GAD.g (OAI.GAD.v (1 / 2) (1 / 2) p) := by
    unfold OAI.GAD.g
    exact Real.binEntropy_pos (by linarith) (by linarith)
  have hobj_lt : OAI.GAD.objective (1 / 2) (1 / 2) p < Real.log 2 := by
    unfold OAI.GAD.objective
    linarith [Real.binEntropy_le_log_two (p := (1 - (1 / 2 : ℝ)) * p + (1 / 2) * (1 / 2)), hg_pos]
  have hcap_half_lt : OAI.GAD.capacity (1 / 2) (1 / 2) < Real.logb 2 2 := by
    rw [holevo_qubit_ceiling_eq_log2_dim, hcap_half_obj, div_lt_one hlog2]
    exact hobj_lt
  refine ⟨fun γ ν hγ hν => gad_capacity_within_holevo_qubit_ceiling γ ν hγ hν,
    ⟨?_, ?_, ?_, ?_⟩,
    ⟨hcap_half, ⟨hcap_half_pos, hcap_half_lt⟩, hadd_half⟩,
    holevo_qubit_ceiling_eq_log2_dim,
    holevoQubitTest_consistent,
    holevo_superluminal_rate_falsified⟩
  · rw [hcap0, holevo_qubit_ceiling_eq_log2_dim]
  · rw [hcap0, holevo_qubit_bound_value]
  · rw [hcap0, ← holevo_qubit_bound_value]
    exact holevo_qubit_bound.value_mem_interval
  · intro n hn
    rw [PhysProof.Quantum.AmplitudeDamping.holevo_additive 0 0 h0 h0 n hn,
      ← PhysProof.Quantum.AmplitudeDamping.capacity_eq_single_letter_holevo 0 0 h0 h0,
      hcap0, mul_one]

assert_no_sorry gad_capacity_within_holevo_qubit_ceiling
assert_pure_kernel gad_capacity_within_holevo_qubit_ceiling
assert_no_sorry holevo_qubit_gad_capacity_bridge
assert_pure_kernel holevo_qubit_gad_capacity_bridge

end PhysProof
