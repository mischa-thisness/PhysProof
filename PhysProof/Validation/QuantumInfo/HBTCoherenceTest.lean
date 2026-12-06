import PhysProof.Validation.TestablePrediction
import PhysProof.Util.AssertPureKernel
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Data.Nat.Choose.Cast

/-! Hanbury Brown-Twiss — g²(0) Photon Statistics Benchmarks — Three Hanbury Brown-Twiss g²(0) coherence-function benchmarks distinguishing thermal, coherent. -/

set_option linter.style.longLine false

namespace PhysProof

def hbt_thermal_g2_zero : Measurement where
  experimentName := "HBT thermal-light g²(0) = 2 (Glauber 1963)"
  source := "Glauber, Phys. Rev. 130, 2529 (1963); Hanbury Brown & Twiss Nature 177 (1956)"
  doi := "10.1103/PhysRev.130.2529"
  year := 1963
  value := 2
  uncertainty := 0
  uncertainty_nonneg := le_refl 0
  dimension := Dimension.dimensionless

def hbt_coherent_g2_zero : Measurement where
  experimentName := "HBT coherent-state g²(0) = 1 (Poisson)"
  source := "Glauber, Phys. Rev. 130, 2529 (1963); Arecchi PRL 15, 912 (1965)"
  doi := "10.1103/PhysRevLett.15.912"
  year := 1965
  value := 1
  uncertainty := 0
  uncertainty_nonneg := le_refl 0
  dimension := Dimension.dimensionless

def beveratos_2002_nv_g2_zero : Measurement where
  experimentName := "Beveratos 2002 N-V single-photon g²(0)"
  source := "Beveratos et al., Phys. Rev. Lett. 89, 187901 (2002)"
  doi := "10.1103/PhysRevLett.89.187901"
  year := 2002
  value := 7 / 100
  uncertainty := 2 / 100
  uncertainty_nonneg := by norm_num
  dimension := Dimension.dimensionless

theorem hbt_thermal_g2_zero_value :
    (hbt_thermal_g2_zero.value : ℝ) = 2 := by
  simp [hbt_thermal_g2_zero]

theorem hbt_coherent_g2_zero_value :
    (hbt_coherent_g2_zero.value : ℝ) = 1 := by
  simp [hbt_coherent_g2_zero]

theorem beveratos_2002_nv_g2_zero_value :
    (beveratos_2002_nv_g2_zero.value : ℝ) = 7 / 100 := by
  simp [beveratos_2002_nv_g2_zero]

theorem hbt_strict_coherence_hierarchy :
    (beveratos_2002_nv_g2_zero.value : ℝ) <
      (hbt_coherent_g2_zero.value : ℝ) ∧
    (hbt_coherent_g2_zero.value : ℝ) <
      (hbt_thermal_g2_zero.value : ℝ) := by
  refine ⟨?_, ?_⟩
  · simp only [beveratos_2002_nv_g2_zero, hbt_coherent_g2_zero]
    norm_num
  · simp only [hbt_coherent_g2_zero, hbt_thermal_g2_zero]
    norm_num

theorem all_g2_zero_nonneg :
    (0 : ℝ) ≤ (hbt_thermal_g2_zero.value : ℝ) ∧
    (0 : ℝ) ≤ (hbt_coherent_g2_zero.value : ℝ) ∧
    (0 : ℝ) ≤ (beveratos_2002_nv_g2_zero.value : ℝ) := by
  refine ⟨?_, ?_, ?_⟩
  · simp [hbt_thermal_g2_zero]
  · simp [hbt_coherent_g2_zero]
  · simp [beveratos_2002_nv_g2_zero]; norm_num

theorem beveratos_non_classical :
    (beveratos_2002_nv_g2_zero.value : ℝ) <
      (hbt_coherent_g2_zero.value : ℝ) := by
  simp [beveratos_2002_nv_g2_zero, hbt_coherent_g2_zero]
  norm_num

inductive HBTThermalTest : Type
inductive HBTCoherentTest : Type
inductive Beveratos2002NVTest : Type

noncomputable instance : TestablePrediction HBTThermalTest where
  theoreticalBound := Set.Icc 2 2
  measurement := hbt_thermal_g2_zero

noncomputable instance : TestablePrediction HBTCoherentTest where
  theoreticalBound := Set.Icc 1 1
  measurement := hbt_coherent_g2_zero

noncomputable instance : TestablePrediction Beveratos2002NVTest where
  theoreticalBound := Set.Icc 0 (3/10)
  measurement := beveratos_2002_nv_g2_zero

theorem hbtThermalTest_consistent :
    TestablePrediction.isConsistent (alpha := HBTThermalTest) := by
  change hbt_thermal_g2_zero.consistentWith (Set.Icc 2 2)
  rw [Measurement.consistentWith_Icc_iff]
  refine ⟨?_, ?_⟩ <;> simp [hbt_thermal_g2_zero]

theorem hbtCoherentTest_consistent :
    TestablePrediction.isConsistent (alpha := HBTCoherentTest) := by
  change hbt_coherent_g2_zero.consistentWith (Set.Icc 1 1)
  rw [Measurement.consistentWith_Icc_iff]
  refine ⟨?_, ?_⟩ <;> simp [hbt_coherent_g2_zero]

theorem beveratos2002NVTest_consistent :
    TestablePrediction.isConsistent (alpha := Beveratos2002NVTest) := by
  change beveratos_2002_nv_g2_zero.consistentWith (Set.Icc 0 (3/10))
  rw [Measurement.consistentWith_Icc_iff]
  refine ⟨?_, ?_⟩ <;> simp [beveratos_2002_nv_g2_zero] <;> norm_num

theorem negative_g2_zero_falsified :
    ¬ (beveratos_2002_nv_g2_zero.consistentWith
         (Set.Iic (-1/10 : ℝ))) := by
  intro h
  have hval : (beveratos_2002_nv_g2_zero.value : ℝ) ∈
      beveratos_2002_nv_g2_zero.interval :=
    beveratos_2002_nv_g2_zero.value_mem_interval
  have hin : (beveratos_2002_nv_g2_zero.value : ℝ) ∈ Set.Iic (-1/10 : ℝ) :=
    h hval
  simp [Set.mem_Iic, beveratos_2002_nv_g2_zero] at hin
  norm_num at hin

theorem classical_quantum_g2_zero_boundary :
    beveratos_2002_nv_g2_zero.value ∈ Set.Ico (0 : ℚ) 1 ∧
    hbt_coherent_g2_zero.value ∈ Set.Icc (1 : ℚ) 1 ∧
    hbt_thermal_g2_zero.value ∈ Set.Ici (1 : ℚ) := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [Set.mem_Ico, beveratos_2002_nv_g2_zero]
    refine ⟨?_, ?_⟩ <;> norm_num
  · simp only [Set.mem_Icc, hbt_coherent_g2_zero]
    exact ⟨le_refl _, le_refl _⟩
  · simp only [Set.mem_Ici, hbt_thermal_g2_zero]
    norm_num

noncomputable def g2ofDist (p : ℕ → ℝ) : ℝ :=
  (∑' n : ℕ, (n : ℝ) * ((n : ℝ) - 1) * p n) / (∑' n : ℕ, (n : ℝ) * p n) ^ 2

theorem g2_geometric_eq_two {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    g2ofDist (fun n => (1 - x) * x ^ n) = 2 := by
  have hnorm : ‖x‖ < 1 := by rw [Real.norm_eq_abs, abs_of_pos hx0]; exact hx1
  have h1x : (0 : ℝ) < 1 - x := by linarith
  have hx : x ≠ 0 := ne_of_gt hx0
  have h1x' : (1 : ℝ) - x ≠ 0 := ne_of_gt h1x
  have key : HasSum (fun n : ℕ => (n : ℝ) * ((n : ℝ) - 1) * x ^ n)
      (2 * x ^ 2 * (1 / (1 - x) ^ (2 + 1))) := by
    have hc := (hasSum_choose_mul_geometric_of_norm_lt_one 2 hnorm).mul_left (2 * x ^ 2)
    have heq : (fun n : ℕ => 2 * x ^ 2 * ((((n + 2).choose 2 : ℕ) : ℝ) * x ^ n))
        = fun n : ℕ => ((n + 2 : ℕ) : ℝ) * (((n + 2 : ℕ) : ℝ) - 1) * x ^ (n + 2) := by
      funext n
      rw [Nat.cast_choose_two]
      push_cast
      ring
    rw [heq] at hc
    have h2 := (hasSum_nat_add_iff
      (f := fun m : ℕ => (m : ℝ) * ((m : ℝ) - 1) * x ^ m) 2).mp hc
    have hr : (∑ i ∈ Finset.range 2, ((i : ℝ) * ((i : ℝ) - 1) * x ^ i)) = 0 := by
      simp [Finset.sum_range_succ]
    rwa [hr, add_zero] at h2
  have hm2 : ∑' n : ℕ, (n : ℝ) * ((n : ℝ) - 1) * ((1 - x) * x ^ n)
      = (1 - x) * (2 * x ^ 2 * (1 / (1 - x) ^ (2 + 1))) := by
    calc ∑' n : ℕ, (n : ℝ) * ((n : ℝ) - 1) * ((1 - x) * x ^ n)
        = ∑' n : ℕ, (1 - x) * ((n : ℝ) * ((n : ℝ) - 1) * x ^ n) :=
          tsum_congr fun n => by ring
      _ = (1 - x) * ∑' n : ℕ, (n : ℝ) * ((n : ℝ) - 1) * x ^ n := tsum_mul_left
      _ = (1 - x) * (2 * x ^ 2 * (1 / (1 - x) ^ (2 + 1))) := by rw [key.tsum_eq]
  have hm1 : ∑' n : ℕ, (n : ℝ) * ((1 - x) * x ^ n) = (1 - x) * (x / (1 - x) ^ 2) := by
    calc ∑' n : ℕ, (n : ℝ) * ((1 - x) * x ^ n)
        = ∑' n : ℕ, (1 - x) * ((n : ℝ) * x ^ n) := tsum_congr fun n => by ring
      _ = (1 - x) * ∑' n : ℕ, (n : ℝ) * x ^ n := tsum_mul_left
      _ = (1 - x) * (x / (1 - x) ^ 2) := by
          rw [tsum_coe_mul_geometric_of_norm_lt_one hnorm]
  simp only [g2ofDist]
  rw [hm2, hm1]
  field_simp

theorem g2_poisson_eq_one {lam : ℝ} (hlam : 0 < lam) :
    g2ofDist (fun n => Real.exp (-lam) * lam ^ n / (n.factorial : ℝ)) = 1 := by
  have hexp : HasSum (fun n : ℕ => lam ^ n / (n.factorial : ℝ)) (Real.exp lam) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp lam
  have hcancel : Real.exp (-lam) * Real.exp lam = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have h1 : HasSum (fun n : ℕ => (n : ℝ) * lam ^ n / (n.factorial : ℝ))
      (lam * Real.exp lam) := by
    have h := hexp.mul_left lam
    have heq : (fun n : ℕ => lam * (lam ^ n / (n.factorial : ℝ)))
        = fun n : ℕ => ((n + 1 : ℕ) : ℝ) * lam ^ (n + 1) / ((n + 1 : ℕ).factorial : ℝ) := by
      funext n
      rw [Nat.factorial_succ]
      push_cast
      rw [mul_div_mul_left _ _ (by positivity : ((n : ℝ) + 1) ≠ 0)]
      ring
    rw [heq] at h
    have h2 := (hasSum_nat_add_iff
      (f := fun m : ℕ => (m : ℝ) * lam ^ m / (m.factorial : ℝ)) 1).mp h
    have hr : (∑ i ∈ Finset.range 1, ((i : ℝ) * lam ^ i / (i.factorial : ℝ))) = 0 := by
      simp
    rwa [hr, add_zero] at h2
  have h2m : HasSum (fun n : ℕ => (n : ℝ) * ((n : ℝ) - 1) * lam ^ n / (n.factorial : ℝ))
      (lam ^ 2 * Real.exp lam) := by
    have h := hexp.mul_left (lam ^ 2)
    have heq : (fun n : ℕ => lam ^ 2 * (lam ^ n / (n.factorial : ℝ)))
        = fun n : ℕ => ((n + 2 : ℕ) : ℝ) * (((n + 2 : ℕ) : ℝ) - 1) * lam ^ (n + 2)
            / ((n + 2 : ℕ).factorial : ℝ) := by
      funext n
      have hf : ((n.factorial : ℝ)) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_pos.ne'
      have ha : ((n : ℝ) + 1) ≠ 0 := by positivity
      have hb : ((n : ℝ) + 1 + 1) ≠ 0 := by positivity
      rw [show (n + 2 : ℕ) = (n + 1) + 1 from by omega, Nat.factorial_succ,
        Nat.factorial_succ]
      push_cast
      field_simp
      ring
    rw [heq] at h
    have h2 := (hasSum_nat_add_iff
      (f := fun m : ℕ => (m : ℝ) * ((m : ℝ) - 1) * lam ^ m / (m.factorial : ℝ)) 2).mp h
    have hr : (∑ i ∈ Finset.range 2,
        ((i : ℝ) * ((i : ℝ) - 1) * lam ^ i / (i.factorial : ℝ))) = 0 := by
      simp [Finset.sum_range_succ]
    rwa [hr, add_zero] at h2
  have hm1 : ∑' n : ℕ, (n : ℝ) * (Real.exp (-lam) * lam ^ n / (n.factorial : ℝ)) = lam := by
    calc ∑' n : ℕ, (n : ℝ) * (Real.exp (-lam) * lam ^ n / (n.factorial : ℝ))
        = ∑' n : ℕ, Real.exp (-lam) * ((n : ℝ) * lam ^ n / (n.factorial : ℝ)) :=
          tsum_congr fun n => by ring
      _ = Real.exp (-lam) * ∑' n : ℕ, (n : ℝ) * lam ^ n / (n.factorial : ℝ) := tsum_mul_left
      _ = Real.exp (-lam) * (lam * Real.exp lam) := by rw [h1.tsum_eq]
      _ = lam * (Real.exp (-lam) * Real.exp lam) := by ring
      _ = lam := by rw [hcancel, mul_one]
  have hm2 : ∑' n : ℕ, (n : ℝ) * ((n : ℝ) - 1) * (Real.exp (-lam) * lam ^ n / (n.factorial : ℝ))
      = lam ^ 2 := by
    calc ∑' n : ℕ, (n : ℝ) * ((n : ℝ) - 1) * (Real.exp (-lam) * lam ^ n / (n.factorial : ℝ))
        = ∑' n : ℕ, Real.exp (-lam) * ((n : ℝ) * ((n : ℝ) - 1) * lam ^ n / (n.factorial : ℝ)) :=
          tsum_congr fun n => by ring
      _ = Real.exp (-lam) * ∑' n : ℕ, (n : ℝ) * ((n : ℝ) - 1) * lam ^ n / (n.factorial : ℝ) :=
          tsum_mul_left
      _ = Real.exp (-lam) * (lam ^ 2 * Real.exp lam) := by rw [h2m.tsum_eq]
      _ = lam ^ 2 * (Real.exp (-lam) * Real.exp lam) := by ring
      _ = lam ^ 2 := by rw [hcancel, mul_one]
  simp only [g2ofDist]
  rw [hm2, hm1]
  exact div_self (pow_ne_zero 2 (ne_of_gt hlam))

theorem g2_fock_one_eq_zero :
    g2ofDist (fun n => if n = 1 then (1 : ℝ) else 0) = 0 := by
  have hnum : (∑' n : ℕ, (n : ℝ) * ((n : ℝ) - 1) * (if n = 1 then (1 : ℝ) else 0)) = 0 := by
    rw [tsum_eq_single 1 (fun b' hb' => by simp [hb'])]
    norm_num
  have hden : (∑' n : ℕ, (n : ℝ) * (if n = 1 then (1 : ℝ) else 0)) = 1 := by
    rw [tsum_eq_single 1 (fun b' hb' => by simp [hb'])]
    norm_num
  simp only [g2ofDist]
  rw [hnum, hden]
  norm_num

theorem hbt_thermal_g2_derived {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    g2ofDist (fun n => (1 - x) * x ^ n) = (hbt_thermal_g2_zero.value : ℝ) := by
  rw [g2_geometric_eq_two hx0 hx1, hbt_thermal_g2_zero_value]

theorem hbt_coherent_g2_derived {lam : ℝ} (hlam : 0 < lam) :
    g2ofDist (fun n => Real.exp (-lam) * lam ^ n / (n.factorial : ℝ))
      = (hbt_coherent_g2_zero.value : ℝ) := by
  rw [g2_poisson_eq_one hlam, hbt_coherent_g2_zero_value]

theorem fock_one_at_antibunching_band_floor :
    g2ofDist (fun n => if n = 1 then (1 : ℝ) else 0) ∈ Set.Icc (0 : ℝ) (3 / 10) := by
  rw [g2_fock_one_eq_zero]
  exact ⟨le_refl 0, by norm_num⟩

theorem beveratos_long_chain_strictly_non_classical :
    (beveratos_2002_nv_g2_zero.value : ℝ) +
      (beveratos_2002_nv_g2_zero.uncertainty : ℝ) <
    (hbt_coherent_g2_zero.value : ℝ) ∧
    (hbt_coherent_g2_zero.value : ℝ) ≤
    (hbt_thermal_g2_zero.value : ℝ) := by
  have h_coh := hbt_coherent_g2_zero_value
  have h_bev := beveratos_2002_nv_g2_zero_value
  have h_th := hbt_thermal_g2_zero_value
  have h_bev_unc : (beveratos_2002_nv_g2_zero.uncertainty : ℝ) = 2 / 100 := by
    simp [beveratos_2002_nv_g2_zero]
  rw [h_coh, h_bev, h_th, h_bev_unc]
  refine ⟨?_, ?_⟩
  · norm_num
  · norm_num

noncomputable def g2Fock (N : ℕ) : ℝ :=
  ((N : ℝ) * ((N : ℝ) - 1)) / (N : ℝ) ^ 2

theorem g2ofDist_fock_eq_g2Fock (N : ℕ) :
    g2ofDist (fun n => if n = N then (1 : ℝ) else 0) = g2Fock N := by
  have hnum : (∑' n : ℕ, (n : ℝ) * ((n : ℝ) - 1) * (if n = N then (1 : ℝ) else 0)) =
      (N : ℝ) * ((N : ℝ) - 1) := by
    rw [tsum_eq_single N (fun b' hb' => by simp [hb'])]
    simp
  have hden : (∑' n : ℕ, (n : ℝ) * (if n = N then (1 : ℝ) else 0)) = (N : ℝ) := by
    rw [tsum_eq_single N (fun b' hb' => by simp [hb'])]
    simp
  simp only [g2ofDist, g2Fock, hnum, hden]

theorem g2_fock_n_eq (N : ℕ) (hN : 1 ≤ N) :
    g2Fock N = 1 - 1 / (N : ℝ) := by
  have hN0 : (N : ℝ) ≠ 0 := by positivity
  unfold g2Fock
  field_simp

theorem g2_fock_two_eq_half : g2Fock 2 = 1 / 2 := by
  rw [g2_fock_n_eq 2 (by omega)]
  norm_num

theorem hbt_thermal_g2_matches_derived {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    g2ofDist (fun n => (1 - x) * x ^ n) = (hbt_thermal_g2_zero.value : ℝ) ∧
    g2ofDist (fun n => (1 - x) * x ^ n) ∈
      TestablePrediction.theoreticalBound (alpha := HBTThermalTest) := by
  refine ⟨hbt_thermal_g2_derived hx0 hx1, ?_⟩
  rw [g2_geometric_eq_two hx0 hx1]
  change (2 : ℝ) ∈ Set.Icc 2 2
  exact ⟨le_refl 2, le_refl 2⟩

theorem hbt_coherent_g2_matches_derived {lam : ℝ} (hlam : 0 < lam) :
    g2ofDist (fun n => Real.exp (-lam) * lam ^ n / (n.factorial : ℝ)) =
      (hbt_coherent_g2_zero.value : ℝ) ∧
    g2ofDist (fun n => Real.exp (-lam) * lam ^ n / (n.factorial : ℝ)) ∈
      TestablePrediction.theoreticalBound (alpha := HBTCoherentTest) := by
  refine ⟨hbt_coherent_g2_derived hlam, ?_⟩
  rw [g2_poisson_eq_one hlam]
  change (1 : ℝ) ∈ Set.Icc 1 1
  exact ⟨le_refl 1, le_refl 1⟩

theorem hbt_fock_one_floor_matches_derived :
    g2ofDist (fun n => if n = 1 then (1 : ℝ) else 0) = 0 ∧
    g2ofDist (fun n => if n = 1 then (1 : ℝ) else 0) ∈
      TestablePrediction.theoreticalBound (alpha := Beveratos2002NVTest) :=
  ⟨g2_fock_one_eq_zero, fock_one_at_antibunching_band_floor⟩

theorem hbt_fock_two_threshold_matches_derived :
    g2ofDist (fun n => if n = 2 then (1 : ℝ) else 0) = 1 / 2 ∧
    g2Fock 2 = 1 / 2 ∧
    ∀ v ∈ TestablePrediction.theoreticalBound (alpha := Beveratos2002NVTest),
      v < g2Fock 2 := by
  refine ⟨?_, g2_fock_two_eq_half, ?_⟩
  · rw [g2ofDist_fock_eq_g2Fock 2, g2_fock_two_eq_half]
  · intro v hv
    change v ∈ Set.Icc (0 : ℝ) (3 / 10) at hv
    rw [g2_fock_two_eq_half]
    linarith [hv.2]

theorem hbt_w3_fock_ladder_subpoisson_and_beveratos_margin_matches_derived
    (N : ℕ) (hN : 1 ≤ N) {lam : ℝ} (hlam : 0 < lam) :
    g2ofDist (fun n => if n = N then (1 : ℝ) else 0) = 1 - 1 / (N : ℝ) ∧
    g2Fock N <
      g2ofDist (fun n => Real.exp (-lam) * lam ^ n / (n.factorial : ℝ)) ∧
    g2Fock 3 = 2 / 3 ∧
    (beveratos_2002_nv_g2_zero.value : ℝ) +
      (beveratos_2002_nv_g2_zero.uncertainty : ℝ) + 41 / 100 = g2Fock 2 := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hpos : (0 : ℝ) < 1 / (N : ℝ) := div_pos one_pos hNpos
  refine ⟨by rw [g2ofDist_fock_eq_g2Fock N, g2_fock_n_eq N hN], ?_, ?_, ?_⟩
  · rw [g2_fock_n_eq N hN, g2_poisson_eq_one hlam]
    linarith
  · rw [g2_fock_n_eq 3 (by omega)]
    norm_num
  · rw [g2_fock_two_eq_half]
    simp [beveratos_2002_nv_g2_zero]
    norm_num

theorem hbt_w3_glauber_hierarchy_gaps_and_falsifier_matches_derived
    {x lam : ℝ} (hx0 : 0 < x) (hx1 : x < 1) (hlam : 0 < lam) :
    g2ofDist (fun n => (1 - x) * x ^ n) -
      g2ofDist (fun n => Real.exp (-lam) * lam ^ n / (n.factorial : ℝ)) =
        (hbt_coherent_g2_zero.value : ℝ) ∧
    g2ofDist (fun n => Real.exp (-lam) * lam ^ n / (n.factorial : ℝ)) -
      g2ofDist (fun n => if n = 1 then (1 : ℝ) else 0) =
        (hbt_coherent_g2_zero.value : ℝ) ∧
    beveratos_2002_nv_g2_zero.consistentWith (Set.Icc (g2Fock 1) (g2Fock 2)) ∧
    TestablePrediction.isConsistent (alpha := HBTThermalTest) ∧
    TestablePrediction.isConsistent (alpha := HBTCoherentTest) ∧
    TestablePrediction.isConsistent (alpha := Beveratos2002NVTest) ∧
    ¬ beveratos_2002_nv_g2_zero.consistentWith (Set.Iic (-1 / 10 : ℝ)) := by
  have hf1 : g2Fock 1 = 0 := by
    rw [g2_fock_n_eq 1 (le_refl 1)]
    norm_num
  refine ⟨?_, ?_, ?_, hbtThermalTest_consistent, hbtCoherentTest_consistent,
    beveratos2002NVTest_consistent, negative_g2_zero_falsified⟩
  · rw [g2_geometric_eq_two hx0 hx1, g2_poisson_eq_one hlam, hbt_coherent_g2_zero_value]
    norm_num
  · rw [g2_poisson_eq_one hlam, g2_fock_one_eq_zero, hbt_coherent_g2_zero_value]
    norm_num
  · rw [hf1, g2_fock_two_eq_half, Measurement.consistentWith_Icc_iff]
    simp [beveratos_2002_nv_g2_zero]
    norm_num

theorem hbt_w15_fock_consecutive_increment_and_four_photon_matches_derived
    (N : ℕ) (hN : 1 ≤ N) :
    g2Fock (N + 1) - g2Fock N = 1 / ((N : ℝ) * ((N : ℝ) + 1)) ∧
    g2Fock N < g2Fock (N + 1) ∧
    g2Fock 4 = 3 / 4 ∧
    g2ofDist (fun n => if n = 4 then (1 : ℝ) else 0) = 3 / 4 ∧
    beveratos_2002_nv_g2_zero.consistentWith (Set.Icc (5 / 100 : ℝ) (9 / 100)) ∧
    TestablePrediction.isConsistent (alpha := Beveratos2002NVTest) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hN1pos : (0 : ℝ) < (N : ℝ) + 1 := by linarith
  have hNne : (N : ℝ) ≠ 0 := ne_of_gt hNpos
  have hN1ne : (N : ℝ) + 1 ≠ 0 := ne_of_gt hN1pos
  have hdiff : g2Fock (N + 1) - g2Fock N = 1 / ((N : ℝ) * ((N : ℝ) + 1)) := by
    rw [g2_fock_n_eq (N + 1) (by omega), g2_fock_n_eq N hN]
    push_cast
    field_simp [hNne, hN1ne]
    ring
  have hf4 : g2Fock 4 = 3 / 4 := by
    rw [g2_fock_n_eq 4 (by omega)]
    norm_num
  refine ⟨hdiff, ?_, hf4, ?_, ?_, beveratos2002NVTest_consistent⟩
  · have hpos : (0 : ℝ) < 1 / ((N : ℝ) * ((N : ℝ) + 1)) :=
      div_pos one_pos (mul_pos hNpos hN1pos)
    linarith [hdiff]
  · rw [g2ofDist_fock_eq_g2Fock 4, hf4]
  · rw [Measurement.consistentWith_Icc_iff]
    simp [beveratos_2002_nv_g2_zero]
    norm_num

theorem hbt_w15_thermal_coherent_ratio_and_beveratos_suppression_matches_derived
    {x lam : ℝ} (hx0 : 0 < x) (hx1 : x < 1) (hlam : 0 < lam) :
    g2ofDist (fun n => (1 - x) * x ^ n) /
      g2ofDist (fun n => Real.exp (-lam) * lam ^ n / (n.factorial : ℝ)) =
        (hbt_thermal_g2_zero.value : ℝ) ∧
    (hbt_coherent_g2_zero.value : ℝ) - (beveratos_2002_nv_g2_zero.value : ℝ) = 93 / 100 ∧
    (hbt_thermal_g2_zero.value : ℝ) - (beveratos_2002_nv_g2_zero.value : ℝ) = 193 / 100 ∧
    hbt_thermal_g2_zero.consistentWith (Set.Icc (2 : ℝ) 2) ∧
    hbt_coherent_g2_zero.consistentWith (Set.Icc (1 : ℝ) 1) ∧
    TestablePrediction.isConsistent (alpha := HBTThermalTest) ∧
    TestablePrediction.isConsistent (alpha := HBTCoherentTest) := by
  refine ⟨?_, ?_, ?_, hbtThermalTest_consistent, hbtCoherentTest_consistent,
    hbtThermalTest_consistent, hbtCoherentTest_consistent⟩
  · rw [g2_geometric_eq_two hx0 hx1, g2_poisson_eq_one hlam, hbt_thermal_g2_zero_value]
    norm_num
  · simp [hbt_coherent_g2_zero, beveratos_2002_nv_g2_zero]
    norm_num
  · simp [hbt_thermal_g2_zero, beveratos_2002_nv_g2_zero]
    norm_num

theorem hbt_w19_fock_deficit_sum_and_five_photon_matches_derived
    (M N : ℕ) (hM : 1 ≤ M) (hN : 1 ≤ N) :
    (1 - g2Fock M) + (1 - g2Fock N) =
      ((M : ℝ) + (N : ℝ)) / ((M : ℝ) * (N : ℝ)) ∧
    g2Fock 5 = 4 / 5 ∧
    g2ofDist (fun n => if n = 5 then (1 : ℝ) else 0) = 4 / 5 ∧
    beveratos_2002_nv_g2_zero.consistentWith (Set.Icc (5 / 100 : ℝ) (9 / 100)) ∧
    TestablePrediction.isConsistent (alpha := Beveratos2002NVTest) := by
  have hMne : (M : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr (by omega))
  have hNne : (N : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr (by omega))
  have hf5 : g2Fock 5 = 4 / 5 := by
    rw [g2_fock_n_eq 5 (by omega)]
    norm_num
  refine ⟨?_, hf5, ?_, ?_, beveratos2002NVTest_consistent⟩
  · rw [g2_fock_n_eq M hM, g2_fock_n_eq N hN]
    field_simp [hMne, hNne]
    ring
  · rw [g2ofDist_fock_eq_g2Fock 5, hf5]
  · rw [Measurement.consistentWith_Icc_iff]
    simp [beveratos_2002_nv_g2_zero]
    norm_num

theorem hbt_w19_thermal_fock_midpoint_and_beveratos_envelope_matches_derived
    {x lam : ℝ} (hx0 : 0 < x) (hx1 : x < 1) (hlam : 0 < lam) :
    (g2ofDist (fun n => (1 - x) * x ^ n) +
      g2ofDist (fun n => if n = 1 then (1 : ℝ) else 0)) / 2 =
      g2ofDist (fun n => Real.exp (-lam) * lam ^ n / (n.factorial : ℝ)) ∧
    (∀ b ∈ beveratos_2002_nv_g2_zero.interval,
      g2Fock 2 - b ∈ Set.Icc (41 / 100 : ℝ) (45 / 100)) ∧
    hbt_thermal_g2_zero.consistentWith (Set.Icc (2 : ℝ) 2) ∧
    hbt_coherent_g2_zero.consistentWith (Set.Icc (1 : ℝ) 1) := by
  refine ⟨?_, ?_, hbtThermalTest_consistent, hbtCoherentTest_consistent⟩
  · rw [g2_geometric_eq_two hx0 hx1, g2_fock_one_eq_zero, g2_poisson_eq_one hlam]
    norm_num
  · intro b hb
    rw [Measurement.interval, Set.mem_Icc] at hb
    simp only [beveratos_2002_nv_g2_zero] at hb
    push_cast at hb
    rw [g2_fock_two_eq_half, Set.mem_Icc]
    exact ⟨by linarith [hb.2], by linarith [hb.1]⟩

theorem hbt_w23_fock_harmonic_midpoint_and_six_photon_matches_derived
    (N : ℕ) (hN : 1 ≤ N) :
    (1 + g2Fock N) / 2 = g2Fock (2 * N) ∧
    g2Fock 6 = 5 / 6 ∧
    g2ofDist (fun n => if n = 6 then (1 : ℝ) else 0) = 5 / 6 ∧
    (1 + g2Fock 3) / 2 = 5 / 6 ∧
    beveratos_2002_nv_g2_zero.consistentWith (Set.Icc (5 / 100 : ℝ) (9 / 100)) ∧
    TestablePrediction.isConsistent (alpha := Beveratos2002NVTest) := by
  have h2N : 1 ≤ 2 * N := by omega
  have hNne : (N : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr (by omega))
  have hf6 : g2Fock 6 = 5 / 6 := by
    rw [g2_fock_n_eq 6 (by omega)]
    norm_num
  have hf3 : g2Fock 3 = 2 / 3 := by
    rw [g2_fock_n_eq 3 (by omega)]
    norm_num
  refine ⟨?_, hf6, ?_, ?_, ?_, beveratos2002NVTest_consistent⟩
  · rw [g2_fock_n_eq N hN, g2_fock_n_eq (2 * N) h2N]
    push_cast
    field_simp [hNne]
    ring
  · rw [g2ofDist_fock_eq_g2Fock 6, hf6]
  · rw [hf3]
    norm_num
  · rw [Measurement.consistentWith_Icc_iff]
    simp [beveratos_2002_nv_g2_zero]
    norm_num

theorem hbt_w23_fock_product_identity_and_beveratos_six_photon_margin_matches_derived
    (N : ℕ) (hN : 1 ≤ N) :
    (N : ℝ) * g2Fock N = (N : ℝ) - 1 ∧
    (∀ b ∈ beveratos_2002_nv_g2_zero.interval,
      g2Fock 6 - b ∈ Set.Icc (223 / 300 : ℝ) (47 / 60)) ∧
    hbt_thermal_g2_zero.consistentWith (Set.Icc (2 : ℝ) 2) ∧
    hbt_coherent_g2_zero.consistentWith (Set.Icc (1 : ℝ) 1) := by
  have hNne : (N : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr (by omega))
  have hf6 : g2Fock 6 = 5 / 6 := by
    rw [g2_fock_n_eq 6 (by omega)]
    norm_num
  refine ⟨?_, ?_, hbtThermalTest_consistent, hbtCoherentTest_consistent⟩
  · rw [g2_fock_n_eq N hN]
    field_simp [hNne]
  · intro b hb
    rw [Measurement.interval, Set.mem_Icc] at hb
    simp only [beveratos_2002_nv_g2_zero] at hb
    push_cast at hb
    rw [hf6, Set.mem_Icc]
    exact ⟨by linarith [hb.2], by linarith [hb.1]⟩

theorem hbt_w27_fock_product_deficit_and_seven_photon_matches_derived
    (M N : ℕ) (hM : 1 ≤ M) (hN : 1 ≤ N) :
    (1 - g2Fock M) * (1 - g2Fock N) = 1 - g2Fock (M * N) ∧
    g2Fock 7 = 6 / 7 ∧
    g2ofDist (fun n => if n = 7 then (1 : ℝ) else 0) = 6 / 7 ∧
    beveratos_2002_nv_g2_zero.consistentWith (Set.Icc (5 / 100 : ℝ) (9 / 100)) ∧
    TestablePrediction.isConsistent (alpha := Beveratos2002NVTest) := by
  have hMN : 1 ≤ M * N := Nat.mul_le_mul hM hN
  have hMne : (M : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr (by omega))
  have hNne : (N : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr (by omega))
  have hf7 : g2Fock 7 = 6 / 7 := by
    rw [g2_fock_n_eq 7 (by omega)]
    norm_num
  refine ⟨?_, hf7, ?_, ?_, beveratos2002NVTest_consistent⟩
  · rw [g2_fock_n_eq M hM, g2_fock_n_eq N hN, g2_fock_n_eq (M * N) hMN]
    push_cast
    field_simp [hMne, hNne]
    ring
  · rw [g2ofDist_fock_eq_g2Fock 7, hf7]
  · rw [Measurement.consistentWith_Icc_iff]
    simp [beveratos_2002_nv_g2_zero]
    norm_num

theorem hbt_w27_fock_two_step_increment_and_seven_photon_margin_matches_derived
    (N : ℕ) (hN : 1 ≤ N) :
    g2Fock (N + 2) - g2Fock N = 2 / ((N : ℝ) * ((N : ℝ) + 2)) ∧
    (∀ b ∈ beveratos_2002_nv_g2_zero.interval,
      g2Fock 7 - b ∈ Set.Icc (537 / 700 : ℝ) (113 / 140)) ∧
    hbt_thermal_g2_zero.consistentWith (Set.Icc (2 : ℝ) 2) ∧
    hbt_coherent_g2_zero.consistentWith (Set.Icc (1 : ℝ) 1) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hN2pos : (0 : ℝ) < (N : ℝ) + 2 := by linarith
  have hNne : (N : ℝ) ≠ 0 := ne_of_gt hNpos
  have hN2ne : (N : ℝ) + 2 ≠ 0 := ne_of_gt hN2pos
  have hf7 : g2Fock 7 = 6 / 7 := by
    rw [g2_fock_n_eq 7 (by omega)]
    norm_num
  refine ⟨?_, ?_, hbtThermalTest_consistent, hbtCoherentTest_consistent⟩
  · rw [g2_fock_n_eq (N + 2) (by omega), g2_fock_n_eq N hN]
    push_cast
    field_simp [hNne, hN2ne]
    ring
  · intro b hb
    rw [Measurement.interval, Set.mem_Icc] at hb
    simp only [beveratos_2002_nv_g2_zero] at hb
    push_cast at hb
    rw [hf7, Set.mem_Icc]
    exact ⟨by linarith [hb.2], by linarith [hb.1]⟩

theorem hbt_w31_fock_eight_and_step3_matches_derived
    (N : ℕ) (hN : 1 ≤ N) :
    g2Fock (N + 3) - g2Fock N = 3 / ((N : ℝ) * ((N : ℝ) + 3)) ∧
    g2Fock 8 = 7 / 8 ∧
    g2ofDist (fun n => if n = 8 then (1 : ℝ) else 0) = 7 / 8 ∧
    beveratos_2002_nv_g2_zero.consistentWith (Set.Icc (5 / 100 : ℝ) (9 / 100)) ∧
    TestablePrediction.isConsistent (alpha := Beveratos2002NVTest) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hN3pos : (0 : ℝ) < (N : ℝ) + 3 := by linarith
  have hNne : (N : ℝ) ≠ 0 := ne_of_gt hNpos
  have hN3ne : (N : ℝ) + 3 ≠ 0 := ne_of_gt hN3pos
  have hf8 : g2Fock 8 = 7 / 8 := by
    rw [g2_fock_n_eq 8 (by omega)]
    norm_num
  refine ⟨?_, hf8, ?_, ?_, beveratos2002NVTest_consistent⟩
  · rw [g2_fock_n_eq (N + 3) (by omega), g2_fock_n_eq N hN]
    push_cast
    field_simp [hNne, hN3ne]
    ring
  · rw [g2ofDist_fock_eq_g2Fock 8, hf8]
  · rw [Measurement.consistentWith_Icc_iff]
    norm_num [beveratos_2002_nv_g2_zero]

theorem hbt_w31_fock_sq_and_eight_gap_matches_derived
    (N : ℕ) (hN : 1 ≤ N) :
    (1 - g2Fock N) ^ 2 = 1 - g2Fock (N * N) ∧
    (∀ b ∈ beveratos_2002_nv_g2_zero.interval,
      g2Fock 8 - b ∈ Set.Icc (157 / 200 : ℝ) (33 / 40)) ∧
    hbt_thermal_g2_zero.consistentWith (Set.Icc (2 : ℝ) 2) ∧
    hbt_coherent_g2_zero.consistentWith (Set.Icc (1 : ℝ) 1) := by
  have hf8 : g2Fock 8 = 7 / 8 :=
    (hbt_w31_fock_eight_and_step3_matches_derived 1 le_rfl).2.1
  refine ⟨?_, ?_, hbtThermalTest_consistent, hbtCoherentTest_consistent⟩
  · rw [sq, (hbt_w27_fock_product_deficit_and_seven_photon_matches_derived N N hN hN).1]
  · intro b hb
    rw [Measurement.interval, Set.mem_Icc] at hb
    simp only [beveratos_2002_nv_g2_zero] at hb
    push_cast at hb
    rw [hf8, Set.mem_Icc]
    exact ⟨by linarith [hb.2], by linarith [hb.1]⟩

assert_pure_kernel g2ofDist_fock_eq_g2Fock
assert_pure_kernel g2_fock_n_eq
assert_pure_kernel g2_fock_two_eq_half
assert_pure_kernel hbt_thermal_g2_matches_derived
assert_pure_kernel hbt_coherent_g2_matches_derived
assert_pure_kernel hbt_fock_one_floor_matches_derived
assert_pure_kernel hbt_fock_two_threshold_matches_derived
assert_pure_kernel hbt_w3_fock_ladder_subpoisson_and_beveratos_margin_matches_derived
assert_pure_kernel hbt_w3_glauber_hierarchy_gaps_and_falsifier_matches_derived
assert_pure_kernel hbt_w15_fock_consecutive_increment_and_four_photon_matches_derived
assert_pure_kernel hbt_w15_thermal_coherent_ratio_and_beveratos_suppression_matches_derived
assert_pure_kernel hbt_w19_fock_deficit_sum_and_five_photon_matches_derived
assert_pure_kernel hbt_w19_thermal_fock_midpoint_and_beveratos_envelope_matches_derived
assert_pure_kernel hbt_w23_fock_harmonic_midpoint_and_six_photon_matches_derived
assert_pure_kernel hbt_w23_fock_product_identity_and_beveratos_six_photon_margin_matches_derived
assert_pure_kernel hbt_w27_fock_product_deficit_and_seven_photon_matches_derived
assert_pure_kernel hbt_w27_fock_two_step_increment_and_seven_photon_margin_matches_derived
assert_pure_kernel hbt_w31_fock_eight_and_step3_matches_derived
assert_pure_kernel hbt_w31_fock_sq_and_eight_gap_matches_derived

end PhysProof
