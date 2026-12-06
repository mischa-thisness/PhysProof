import PhysProof.Validation.TestablePrediction
import PhysProof.Validation.QuantumGravity.MyrheimMeyerTest

/-! Myrheim-Meyer Chain Ratio — High-Dimensional Extension (d=5,6,7) — Rational closed-form values of the Myrheim-Meyer chain-abundance ratio f(d) for a causal set sprinkled. -/

set_option linter.style.longLine false
namespace PhysProof

def mm_ratio_dim5 : Measurement where
  experimentName := "Myrheim-Meyer chain ratio f(5) in 5D"
  source := "Meyer, PhD thesis, MIT (1988); Myrheim CERN-TH-2538 (1978)"
  doi := "10.1142/S0217732309031958"
  year := 1988
  value := 1 / 224
  uncertainty := 1 / 10000
  uncertainty_nonneg := by norm_num
  dimension := Dimension.dimensionless

def mm_ratio_dim6 : Measurement where
  experimentName := "Myrheim-Meyer chain ratio f(6) in 6D"
  source := "Meyer, PhD thesis, MIT (1988); Bombelli-Henson-Sorkin (2009)"
  doi := "10.1142/S0217732309031958"
  year := 1988
  value := 1 / 840
  uncertainty := 1 / 20000
  uncertainty_nonneg := by norm_num
  dimension := Dimension.dimensionless

def mm_ratio_dim7 : Measurement where
  experimentName := "Myrheim-Meyer chain ratio f(7) in 7D"
  source := "Meyer, PhD thesis, MIT (1988); Reid, Phys. Rev. D 67, 024034 (2003)"
  doi := "10.1103/PhysRevD.67.024034"
  year := 1988
  value := 1 / 3168
  uncertainty := 1 / 200000
  uncertainty_nonneg := by norm_num
  dimension := Dimension.dimensionless

theorem mm_ratio_dim5_value : (mm_ratio_dim5.value : ℝ) = 1 / 224 := by
  simp [mm_ratio_dim5]

theorem mm_ratio_dim6_value : (mm_ratio_dim6.value : ℝ) = 1 / 840 := by
  simp [mm_ratio_dim6]

theorem mm_ratio_dim7_value : (mm_ratio_dim7.value : ℝ) = 1 / 3168 := by
  simp [mm_ratio_dim7]

theorem mm_ratio_dim5_positive : (0 : ℝ) < (mm_ratio_dim5.value : ℝ) := by
  simp [mm_ratio_dim5]

theorem mm_ratio_dim6_positive : (0 : ℝ) < (mm_ratio_dim6.value : ℝ) := by
  simp [mm_ratio_dim6]

theorem mm_ratio_dim7_positive : (0 : ℝ) < (mm_ratio_dim7.value : ℝ) := by
  simp [mm_ratio_dim7]

theorem mm_hi_ratio_monotone_5_6 :
    (mm_ratio_dim6.value : ℝ) < (mm_ratio_dim5.value : ℝ) := by
  simp [mm_ratio_dim5, mm_ratio_dim6]
  norm_num

theorem mm_hi_ratio_monotone_6_7 :
    (mm_ratio_dim7.value : ℝ) < (mm_ratio_dim6.value : ℝ) := by
  simp [mm_ratio_dim6, mm_ratio_dim7]
  norm_num

theorem mm_hi_ratio_monotone_5_7 :
    (mm_ratio_dim7.value : ℝ) < (mm_ratio_dim5.value : ℝ) := by
  simp [mm_ratio_dim5, mm_ratio_dim7]
  norm_num

inductive MMRatioDim5Test : Type
inductive MMRatioDim6Test : Type
inductive MMRatioDim7Test : Type

noncomputable instance : TestablePrediction MMRatioDim5Test where
  theoreticalBound := Set.Icc (1/250) (1/200)
  measurement := mm_ratio_dim5

noncomputable instance : TestablePrediction MMRatioDim6Test where
  theoreticalBound := Set.Icc (1/1000) (1/800)
  measurement := mm_ratio_dim6

noncomputable instance : TestablePrediction MMRatioDim7Test where
  theoreticalBound := Set.Icc (1/4000) (1/3000)
  measurement := mm_ratio_dim7

theorem mmRatioDim5Test_consistent :
    TestablePrediction.isConsistent (alpha := MMRatioDim5Test) := by
  change mm_ratio_dim5.consistentWith (Set.Icc (1/250) (1/200))
  rw [Measurement.consistentWith_Icc_iff]
  refine ⟨?_, ?_⟩ <;> simp [mm_ratio_dim5] <;> norm_num

theorem mmRatioDim6Test_consistent :
    TestablePrediction.isConsistent (alpha := MMRatioDim6Test) := by
  change mm_ratio_dim6.consistentWith (Set.Icc (1/1000) (1/800))
  rw [Measurement.consistentWith_Icc_iff]
  refine ⟨?_, ?_⟩ <;> simp [mm_ratio_dim6] <;> norm_num

theorem mmRatioDim7Test_consistent :
    TestablePrediction.isConsistent (alpha := MMRatioDim7Test) := by
  change mm_ratio_dim7.consistentWith (Set.Icc (1/4000) (1/3000))
  rw [Measurement.consistentWith_Icc_iff]
  refine ⟨?_, ?_⟩ <;> simp [mm_ratio_dim7] <;> norm_num

theorem mm_hi_bands_disjoint_5_6 :
    Disjoint (Set.Icc (1/250 : ℝ) (1/200))
             (Set.Icc (1/1000 : ℝ) (1/800)) := by
  rw [Set.disjoint_left]
  rintro f ⟨h5_lo, _⟩ ⟨_, h6_hi⟩
  linarith

theorem mm_hi_bands_disjoint_6_7 :
    Disjoint (Set.Icc (1/1000 : ℝ) (1/800))
             (Set.Icc (1/4000 : ℝ) (1/3000)) := by
  rw [Set.disjoint_left]
  rintro f ⟨h6_lo, _⟩ ⟨_, h7_hi⟩
  linarith

theorem mm_hi_bands_disjoint_5_7 :
    Disjoint (Set.Icc (1/250 : ℝ) (1/200))
             (Set.Icc (1/4000 : ℝ) (1/3000)) := by
  rw [Set.disjoint_left]
  rintro f ⟨h5_lo, _⟩ ⟨_, h7_hi⟩
  linarith

theorem mm_bands_disjoint_2_4 :
    Disjoint (Set.Icc (1/5 : ℝ) (3/10)) (Set.Icc (1/100 : ℝ) (1/40)) := by
  rw [Set.disjoint_left]
  rintro f ⟨h2_lo, _⟩ ⟨_, h4_hi⟩
  linarith

theorem mm_bands_disjoint_4_5 :
    Disjoint (Set.Icc (1/100 : ℝ) (1/40)) (Set.Icc (1/250 : ℝ) (1/200)) := by
  rw [Set.disjoint_left]
  rintro f ⟨h4_lo, _⟩ ⟨_, h5_hi⟩
  linarith

theorem mm_bands_disjoint_2_5 :
    Disjoint (Set.Icc (1/5 : ℝ) (3/10)) (Set.Icc (1/250 : ℝ) (1/200)) := by
  rw [Set.disjoint_left]
  rintro f ⟨h2_lo, _⟩ ⟨_, h5_hi⟩
  linarith

theorem mm_bands_disjoint_2_6 :
    Disjoint (Set.Icc (1/5 : ℝ) (3/10)) (Set.Icc (1/1000 : ℝ) (1/800)) := by
  rw [Set.disjoint_left]
  rintro f ⟨h2_lo, _⟩ ⟨_, h6_hi⟩
  linarith

theorem mm_bands_disjoint_2_7 :
    Disjoint (Set.Icc (1/5 : ℝ) (3/10)) (Set.Icc (1/4000 : ℝ) (1/3000)) := by
  rw [Set.disjoint_left]
  rintro f ⟨h2_lo, _⟩ ⟨_, h7_hi⟩
  linarith

theorem mm_bands_disjoint_4_6 :
    Disjoint (Set.Icc (1/100 : ℝ) (1/40)) (Set.Icc (1/1000 : ℝ) (1/800)) := by
  rw [Set.disjoint_left]
  rintro f ⟨h4_lo, _⟩ ⟨_, h6_hi⟩
  linarith

theorem mm_bands_disjoint_4_7 :
    Disjoint (Set.Icc (1/100 : ℝ) (1/40)) (Set.Icc (1/4000 : ℝ) (1/3000)) := by
  rw [Set.disjoint_left]
  rintro f ⟨h4_lo, _⟩ ⟨_, h7_hi⟩
  linarith

theorem mm_published_bands_mutually_exclusive_2_4_5_6_7 :
    Disjoint (Set.Icc (1/5 : ℝ) (3/10)) (Set.Icc (1/100 : ℝ) (1/40)) ∧
    Disjoint (Set.Icc (1/5 : ℝ) (3/10)) (Set.Icc (1/250 : ℝ) (1/200)) ∧
    Disjoint (Set.Icc (1/5 : ℝ) (3/10)) (Set.Icc (1/1000 : ℝ) (1/800)) ∧
    Disjoint (Set.Icc (1/5 : ℝ) (3/10)) (Set.Icc (1/4000 : ℝ) (1/3000)) ∧
    Disjoint (Set.Icc (1/100 : ℝ) (1/40)) (Set.Icc (1/250 : ℝ) (1/200)) ∧
    Disjoint (Set.Icc (1/100 : ℝ) (1/40)) (Set.Icc (1/1000 : ℝ) (1/800)) ∧
    Disjoint (Set.Icc (1/100 : ℝ) (1/40)) (Set.Icc (1/4000 : ℝ) (1/3000)) ∧
    Disjoint (Set.Icc (1/250 : ℝ) (1/200)) (Set.Icc (1/1000 : ℝ) (1/800)) ∧
    Disjoint (Set.Icc (1/250 : ℝ) (1/200)) (Set.Icc (1/4000 : ℝ) (1/3000)) ∧
    Disjoint (Set.Icc (1/1000 : ℝ) (1/800)) (Set.Icc (1/4000 : ℝ) (1/3000)) :=
  ⟨mm_bands_disjoint_2_4, mm_bands_disjoint_2_5, mm_bands_disjoint_2_6,
   mm_bands_disjoint_2_7, mm_bands_disjoint_4_5, mm_bands_disjoint_4_6,
   mm_bands_disjoint_4_7, mm_hi_bands_disjoint_5_6, mm_hi_bands_disjoint_5_7,
   mm_hi_bands_disjoint_6_7⟩

theorem mm_hi_ratio_falsifier
    (f_obs : ℝ) (h_above : f_obs > 1 / 224)
    (f_d : ℝ) (h_eq : f_obs = f_d)
    (h_below_ceiling : f_d ≤ 1 / 224) :
    False := by
  rw [h_eq] at h_above
  linarith

theorem mm_hi_obs_not_both_5_6
    (f_obs : ℝ)
    (h5 : f_obs ∈ Set.Icc (1/250 : ℝ) (1/200))
    (h6 : f_obs ∈ Set.Icc (1/1000 : ℝ) (1/800)) :
    False := by
  obtain ⟨h5_lo, _⟩ := h5
  obtain ⟨_, h6_hi⟩ := h6
  linarith

theorem mm_hi_obs_not_both_6_7
    (f_obs : ℝ)
    (h6 : f_obs ∈ Set.Icc (1/1000 : ℝ) (1/800))
    (h7 : f_obs ∈ Set.Icc (1/4000 : ℝ) (1/3000)) :
    False := by
  obtain ⟨h6_lo, _⟩ := h6
  obtain ⟨_, h7_hi⟩ := h7
  linarith

theorem mm_high_dim_long_chain_monotone_disjoint_bundle :
    ((mm_ratio_dim6.value : ℝ) < (mm_ratio_dim5.value : ℝ) ∧
     (mm_ratio_dim7.value : ℝ) < (mm_ratio_dim6.value : ℝ) ∧
     (mm_ratio_dim7.value : ℝ) < (mm_ratio_dim5.value : ℝ)) ∧
    Disjoint (Set.Icc (1/250 : ℝ) (1/200)) (Set.Icc (1/1000 : ℝ) (1/800)) ∧
    Disjoint (Set.Icc (1/1000 : ℝ) (1/800)) (Set.Icc (1/4000 : ℝ) (1/3000)) ∧
    Disjoint (Set.Icc (1/250 : ℝ) (1/200)) (Set.Icc (1/4000 : ℝ) (1/3000)) :=
  ⟨⟨mm_hi_ratio_monotone_5_6,
    mm_hi_ratio_monotone_6_7,
    mm_hi_ratio_monotone_5_7⟩,
   mm_hi_bands_disjoint_5_6,
   mm_hi_bands_disjoint_6_7,
   mm_hi_bands_disjoint_5_7⟩

theorem mmRatio_five : mmRatio 5 = 1 / 224 := by
  norm_num [mmRatio, Nat.factorial]

theorem mmRatio_six : mmRatio 6 = 1 / 840 := by
  norm_num [mmRatio, Nat.factorial]

theorem mmRatio_seven : mmRatio 7 = 1 / 3168 := by
  norm_num [mmRatio, Nat.factorial]

theorem mm_ratio_dim5_eq_closed_form : mm_ratio_dim5.value = mmRatio 5 := by
  simp [mm_ratio_dim5, mmRatio_five]

theorem mm_ratio_dim6_eq_closed_form : mm_ratio_dim6.value = mmRatio 6 := by
  simp [mm_ratio_dim6, mmRatio_six]

theorem mm_ratio_dim7_eq_closed_form : mm_ratio_dim7.value = mmRatio 7 := by
  simp [mm_ratio_dim7, mmRatio_seven]

theorem mm_window_excludes_neighbor_integer_dims (f_obs : ℝ)
    (hlow : (1 : ℝ) / 70 ≤ f_obs) (hhigh : f_obs ≤ 1 / 50) :
    f_obs ≠ ((mmRatio 3 : ℚ) : ℝ) ∧ f_obs ≠ ((mmRatio 5 : ℚ) : ℝ) ∧
      ((mmRatio 4 : ℚ) : ℝ) ∈ Set.Icc (1 / 70 : ℝ) (1 / 50) := by
  refine ⟨?_, ?_, ?_⟩
  · intro h
    rw [mmRatio_three] at h
    push_cast at h
    linarith
  · intro h
    rw [mmRatio_five] at h
    push_cast at h
    linarith
  · rw [mmRatio_four, Set.mem_Icc]
    refine ⟨by norm_num, by norm_num⟩

theorem mm_window_excludes_dim2 (f_obs : ℝ) (hhigh : f_obs ≤ 1 / 50) :
    f_obs ≠ ((mmRatio 2 : ℚ) : ℝ) := by
  intro h
  rw [mmRatio_two] at h
  push_cast at h
  linarith

theorem mmRatio_le_of_five_le (d : ℕ) (hd : 5 ≤ d) : mmRatio d ≤ 1 / 224 := by
  induction d, hd using Nat.le_induction with
  | base => rw [mmRatio_five]
  | succ n hn ih => exact le_of_lt (lt_of_lt_of_le (mmRatio_succ_lt n (by omega)) ih)

theorem mm_hi_ratio_falsifier_closed_form (f_obs : ℝ) (h_above : f_obs > 1 / 224)
    (d : ℕ) (hd : 5 ≤ d) (h_eq : f_obs = ((mmRatio d : ℚ) : ℝ)) : False := by
  have h : ((mmRatio d : ℚ) : ℝ) ≤ 1 / 224 := by
    rw [show (1 / 224 : ℝ) = ((1 / 224 : ℚ) : ℝ) by norm_num]
    exact Rat.cast_le.mpr (mmRatio_le_of_five_le d hd)
  rw [h_eq] at h_above
  linarith

theorem mm_hi_closed_form_ratios_matches_derived :
    ((mmRatio 5 : ℚ) : ℝ) ∈ mm_ratio_dim5.interval ∧
    ((mmRatio 6 : ℚ) : ℝ) ∈ mm_ratio_dim6.interval ∧
    ((mmRatio 7 : ℚ) : ℝ) ∈ mm_ratio_dim7.interval ∧
    mm_ratio_dim5.value = mmRatio 5 ∧
    mm_ratio_dim6.value = mmRatio 6 ∧
    mm_ratio_dim7.value = mmRatio 7 ∧
    TestablePrediction.isConsistent (alpha := MMRatioDim5Test) ∧
    TestablePrediction.isConsistent (alpha := MMRatioDim6Test) ∧
    TestablePrediction.isConsistent (alpha := MMRatioDim7Test) := by
  refine ⟨?_, ?_, ?_, mm_ratio_dim5_eq_closed_form, mm_ratio_dim6_eq_closed_form,
    mm_ratio_dim7_eq_closed_form, mmRatioDim5Test_consistent,
    mmRatioDim6Test_consistent, mmRatioDim7Test_consistent⟩
  · rw [mmRatio_five, Measurement.interval, Set.mem_Icc]
    simp [mm_ratio_dim5]
  · rw [mmRatio_six, Measurement.interval, Set.mem_Icc]
    simp [mm_ratio_dim6]
  · rw [mmRatio_seven, Measurement.interval, Set.mem_Icc]
    simp [mm_ratio_dim7]

theorem mm_hi_dimension_separation_matches_derived :
    mmRatio 7 < mmRatio 6 ∧
    mmRatio 6 < mmRatio 5 ∧
    (∀ d : ℕ, 5 ≤ d → mmRatio d ≤ mmRatio 5) ∧
    ((mmRatio 4 : ℚ) : ℝ) ∈ Set.Icc (1 / 70 : ℝ) (1 / 50) ∧
    Disjoint (TestablePrediction.theoreticalBound (alpha := MMRatioDim5Test))
             (TestablePrediction.theoreticalBound (alpha := MMRatioDim6Test)) ∧
    Disjoint (TestablePrediction.theoreticalBound (alpha := MMRatioDim6Test))
             (TestablePrediction.theoreticalBound (alpha := MMRatioDim7Test)) ∧
    Disjoint (TestablePrediction.theoreticalBound (alpha := MMRatioDim5Test))
             (TestablePrediction.theoreticalBound (alpha := MMRatioDim7Test)) := by
  refine ⟨mmRatio_succ_lt 6 (by omega), mmRatio_succ_lt 5 (by omega), ?_, ?_,
    mm_hi_bands_disjoint_5_6, mm_hi_bands_disjoint_6_7, mm_hi_bands_disjoint_5_7⟩
  · intro d hd
    rw [mmRatio_five]
    exact mmRatio_le_of_five_le d hd
  · rw [mmRatio_four, Set.mem_Icc]
    push_cast; constructor <;> norm_num

example : mm_ratio_dim6.value = mmRatio 6 :=
  mm_hi_closed_form_ratios_matches_derived.2.2.2.2.1
example : mmRatio 7 < mmRatio 6 :=
  mm_hi_dimension_separation_matches_derived.1

theorem mm_hi_w5_le_of_six_le (d : ℕ) (hd : 6 ≤ d) : mmRatio d ≤ 1 / 840 := by
  induction d, hd using Nat.le_induction with
  | base => rw [mmRatio_six]
  | succ k hk ih =>
    have hstep : mmRatio (k + 1) < mmRatio k := mmRatio_succ_lt k (by omega)
    linarith

theorem mm_hi_w5_le_of_seven_le (d : ℕ) (hd : 7 ≤ d) : mmRatio d ≤ 1 / 3168 := by
  induction d, hd using Nat.le_induction with
  | base => rw [mmRatio_seven]
  | succ k hk ih =>
    have hstep : mmRatio (k + 1) < mmRatio k := mmRatio_succ_lt k (by omega)
    linarith

theorem mm_hi_w5_step_recurrence_matches_derived :
    mmRatio 5 = mmRatio 4 * (15 / 56) ∧
    mmRatio 6 = mmRatio 5 * (4 / 15) ∧
    mmRatio 7 = mmRatio 6 * (35 / 132) ∧
    mm_ratio_dim6.value = mm_ratio_dim5.value * (4 / 15) ∧
    mm_ratio_dim7.value = mm_ratio_dim6.value * (35 / 132) ∧
    mm_ratio_dim7.value = mmRatio 4 * (5 / 264) ∧
    ((mm_ratio_dim5.value * (4 / 15) : ℚ) : ℝ) ∈ mm_ratio_dim6.interval ∧
    ((mm_ratio_dim6.value * (35 / 132) : ℚ) : ℝ) ∈ mm_ratio_dim7.interval ∧
    ((mm_ratio_dim5.value * (4 / 15) : ℚ) : ℝ) ∈
      TestablePrediction.theoreticalBound (alpha := MMRatioDim6Test) ∧
    ((mm_ratio_dim6.value * (35 / 132) : ℚ) : ℝ) ∈
      TestablePrediction.theoreticalBound (alpha := MMRatioDim7Test) := by
  refine ⟨by norm_num [mmRatio_five, mmRatio_four],
          by norm_num [mmRatio_six, mmRatio_five],
          by norm_num [mmRatio_seven, mmRatio_six],
          by norm_num [mm_ratio_dim6, mm_ratio_dim5],
          by norm_num [mm_ratio_dim7, mm_ratio_dim6],
          by norm_num [mm_ratio_dim7, mmRatio_four],
          ?_, ?_, ?_, ?_⟩
  · rw [Measurement.interval, Set.mem_Icc]
    simp only [mm_ratio_dim5, mm_ratio_dim6]
    push_cast; constructor <;> norm_num
  · rw [Measurement.interval, Set.mem_Icc]
    simp only [mm_ratio_dim6, mm_ratio_dim7]
    push_cast; constructor <;> norm_num
  · change ((mm_ratio_dim5.value * (4 / 15) : ℚ) : ℝ) ∈
      Set.Icc (1 / 1000 : ℝ) (1 / 800)
    rw [Set.mem_Icc]
    simp only [mm_ratio_dim5]
    push_cast; constructor <;> norm_num
  · change ((mm_ratio_dim6.value * (35 / 132) : ℚ) : ℝ) ∈
      Set.Icc (1 / 4000 : ℝ) (1 / 3000)
    rw [Set.mem_Icc]
    simp only [mm_ratio_dim6]
    push_cast; constructor <;> norm_num

theorem mm_hi_w5_tail_ceilings_and_intervals_matches_derived :
    (∀ d : ℕ, 6 ≤ d →
      mmRatio d ≤ mm_ratio_dim6.value ∧
      ((mmRatio d : ℚ) : ℝ) ∉
        TestablePrediction.theoreticalBound (alpha := MMRatioDim5Test)) ∧
    (∀ d : ℕ, 7 ≤ d →
      mmRatio d ≤ mm_ratio_dim7.value ∧
      ((mmRatio d : ℚ) : ℝ) ∉
        TestablePrediction.theoreticalBound (alpha := MMRatioDim6Test)) ∧
    ((mmRatio 5 : ℚ) : ℝ) ∈
      TestablePrediction.theoreticalBound (alpha := MMRatioDim5Test) ∧
    ((mmRatio 6 : ℚ) : ℝ) ∈
      TestablePrediction.theoreticalBound (alpha := MMRatioDim6Test) ∧
    ((mmRatio 7 : ℚ) : ℝ) ∈
      TestablePrediction.theoreticalBound (alpha := MMRatioDim7Test) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro d hd
    have hle6 : mmRatio d ≤ 1 / 840 := mm_hi_w5_le_of_six_le d hd
    refine ⟨by simpa [mm_ratio_dim6] using hle6, ?_⟩
    change ((mmRatio d : ℚ) : ℝ) ∉ Set.Icc (1 / 250 : ℝ) (1 / 200)
    rw [Set.mem_Icc]
    intro h
    have hleR : ((mmRatio d : ℚ) : ℝ) ≤ 1 / 840 := by
      rw [show (1 / 840 : ℝ) = ((1 / 840 : ℚ) : ℝ) by norm_num]
      exact Rat.cast_le.mpr hle6
    linarith [h.1, hleR]
  · intro d hd
    have hle7 : mmRatio d ≤ 1 / 3168 := mm_hi_w5_le_of_seven_le d hd
    refine ⟨by simpa [mm_ratio_dim7] using hle7, ?_⟩
    change ((mmRatio d : ℚ) : ℝ) ∉ Set.Icc (1 / 1000 : ℝ) (1 / 800)
    rw [Set.mem_Icc]
    intro h
    have hleR : ((mmRatio d : ℚ) : ℝ) ≤ 1 / 3168 := by
      rw [show (1 / 3168 : ℝ) = ((1 / 3168 : ℚ) : ℝ) by norm_num]
      exact Rat.cast_le.mpr hle7
    linarith [h.1, hleR]
  · change ((mmRatio 5 : ℚ) : ℝ) ∈ Set.Icc (1 / 250 : ℝ) (1 / 200)
    rw [mmRatio_five, Set.mem_Icc]
    push_cast; constructor <;> norm_num
  · change ((mmRatio 6 : ℚ) : ℝ) ∈ Set.Icc (1 / 1000 : ℝ) (1 / 800)
    rw [mmRatio_six, Set.mem_Icc]
    push_cast; constructor <;> norm_num
  · change ((mmRatio 7 : ℚ) : ℝ) ∈ Set.Icc (1 / 4000 : ℝ) (1 / 3000)
    rw [mmRatio_seven, Set.mem_Icc]
    push_cast; constructor <;> norm_num

example : mm_ratio_dim6.value = mm_ratio_dim5.value * (4 / 15) :=
  mm_hi_w5_step_recurrence_matches_derived.2.2.2.1

assert_pure_kernel mm_hi_closed_form_ratios_matches_derived
assert_pure_kernel mm_hi_dimension_separation_matches_derived
assert_pure_kernel mm_hi_w5_step_recurrence_matches_derived
assert_pure_kernel mm_hi_w5_tail_ceilings_and_intervals_matches_derived

theorem mmRatio_eight : mmRatio 8 = 1 / 12012 := by
  norm_num [mmRatio, Nat.factorial]

theorem mm_hi_s988_le_of_eight_le (d : ℕ) (hd : 8 ≤ d) : mmRatio d ≤ 1 / 12012 := by
  induction d, hd using Nat.le_induction with
  | base => rw [mmRatio_eight]
  | succ k hk ih =>
    have hstep : mmRatio (k + 1) < mmRatio k := mmRatio_succ_lt k (by omega)
    linarith

theorem mm_hi_s988_step_factor_chain_and_abundance_ratios_matches_derived :
    mm_w5_stepFactor 5 = 4 / 15 ∧
    mm_w5_stepFactor 6 = 35 / 132 ∧
    mm_w5_stepFactor 7 = 24 / 91 ∧
    mmRatio 6 = mmRatio 5 * mm_w5_stepFactor 5 ∧
    mmRatio 7 = mmRatio 6 * mm_w5_stepFactor 6 ∧
    mmRatio 8 = mmRatio 7 * mm_w5_stepFactor 7 ∧
    (∀ n : ℚ, n ≠ 0 →
      mm_w5_expectedTwoChains 5 n / n ^ 2 = mm_ratio_dim5.value ∧
      mm_w5_expectedTwoChains 6 n / n ^ 2 = mm_ratio_dim6.value ∧
      mm_w5_expectedTwoChains 7 n / n ^ 2 = mm_ratio_dim7.value ∧
      15 * mm_w5_expectedTwoChains 6 n = 4 * mm_w5_expectedTwoChains 5 n ∧
      132 * mm_w5_expectedTwoChains 7 n = 35 * mm_w5_expectedTwoChains 6 n) ∧
    TestablePrediction.isConsistent (alpha := MMRatioDim5Test) ∧
    TestablePrediction.isConsistent (alpha := MMRatioDim6Test) ∧
    TestablePrediction.isConsistent (alpha := MMRatioDim7Test) := by
  refine ⟨by norm_num [mm_w5_stepFactor],
          by norm_num [mm_w5_stepFactor],
          by norm_num [mm_w5_stepFactor],
          by norm_num [mmRatio_six, mmRatio_five, mm_w5_stepFactor],
          by norm_num [mmRatio_seven, mmRatio_six, mm_w5_stepFactor],
          by norm_num [mmRatio_eight, mmRatio_seven, mm_w5_stepFactor],
          ?_, mmRatioDim5Test_consistent, mmRatioDim6Test_consistent,
          mmRatioDim7Test_consistent⟩
  intro n hn
  have hn2 : n ^ 2 ≠ 0 := pow_ne_zero 2 hn
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold mm_w5_expectedTwoChains
    rw [mul_div_cancel_right₀ _ hn2, mm_ratio_dim5_eq_closed_form]
  · unfold mm_w5_expectedTwoChains
    rw [mul_div_cancel_right₀ _ hn2, mm_ratio_dim6_eq_closed_form]
  · unfold mm_w5_expectedTwoChains
    rw [mul_div_cancel_right₀ _ hn2, mm_ratio_dim7_eq_closed_form]
  · unfold mm_w5_expectedTwoChains
    rw [mmRatio_six, mmRatio_five]; ring
  · unfold mm_w5_expectedTwoChains
    rw [mmRatio_seven, mmRatio_six]; ring

theorem mm_hi_s988_interval_disjointness_and_dim8_ceiling_matches_derived :
    mmRatio 8 = 1 / 12012 ∧
    (∀ d : ℕ, 8 ≤ d →
      mmRatio d ≤ 1 / 12012 ∧
      ((mmRatio d : ℚ) : ℝ) ∉
        TestablePrediction.theoreticalBound (alpha := MMRatioDim7Test)) ∧
    Disjoint mm_ratio_dim4.interval mm_ratio_dim5.interval ∧
    Disjoint mm_ratio_dim5.interval mm_ratio_dim6.interval ∧
    Disjoint mm_ratio_dim6.interval mm_ratio_dim7.interval ∧
    Disjoint mm_ratio_dim5.interval mm_ratio_dim7.interval ∧
    TestablePrediction.isConsistent (alpha := MMRatioDim5Test) ∧
    TestablePrediction.isConsistent (alpha := MMRatioDim6Test) ∧
    TestablePrediction.isConsistent (alpha := MMRatioDim7Test) := by
  refine ⟨mmRatio_eight, ?_, ?_, ?_, ?_, ?_,
    mmRatioDim5Test_consistent, mmRatioDim6Test_consistent, mmRatioDim7Test_consistent⟩
  · intro d hd
    have hle8 : mmRatio d ≤ 1 / 12012 := mm_hi_s988_le_of_eight_le d hd
    refine ⟨hle8, ?_⟩
    change ((mmRatio d : ℚ) : ℝ) ∉ Set.Icc (1 / 4000 : ℝ) (1 / 3000)
    rw [Set.mem_Icc]
    intro h
    have hleR : ((mmRatio d : ℚ) : ℝ) ≤ 1 / 12012 := by
      rw [show (1 / 12012 : ℝ) = ((1 / 12012 : ℚ) : ℝ) by norm_num]
      exact Rat.cast_le.mpr hle8
    linarith [h.1, hleR]
  · rw [Set.disjoint_left]
    rintro x hx4 hx5
    rw [Measurement.interval, Set.mem_Icc] at hx4 hx5
    simp only [mm_ratio_dim4] at hx4
    simp only [mm_ratio_dim5] at hx5
    push_cast at hx4 hx5
    linarith [hx4.1, hx5.2]
  · rw [Set.disjoint_left]
    rintro x hx5 hx6
    rw [Measurement.interval, Set.mem_Icc] at hx5 hx6
    simp only [mm_ratio_dim5] at hx5
    simp only [mm_ratio_dim6] at hx6
    push_cast at hx5 hx6
    linarith [hx5.1, hx6.2]
  · rw [Set.disjoint_left]
    rintro x hx6 hx7
    rw [Measurement.interval, Set.mem_Icc] at hx6 hx7
    simp only [mm_ratio_dim6] at hx6
    simp only [mm_ratio_dim7] at hx7
    push_cast at hx6 hx7
    linarith [hx6.1, hx7.2]
  · rw [Set.disjoint_left]
    rintro x hx5 hx7
    rw [Measurement.interval, Set.mem_Icc] at hx5 hx7
    simp only [mm_ratio_dim5] at hx5
    simp only [mm_ratio_dim7] at hx7
    push_cast at hx5 hx7
    linarith [hx5.1, hx7.2]

assert_pure_kernel mm_hi_s988_step_factor_chain_and_abundance_ratios_matches_derived
assert_pure_kernel mm_hi_s988_interval_disjointness_and_dim8_ceiling_matches_derived

theorem mm_hi_s992_two_step_telescoping_and_relative_uncertainty_matches_derived :
    mm_w5_stepFactor 4 * mm_w5_stepFactor 5 = 1 / 14 ∧
    mm_w5_stepFactor 5 * mm_w5_stepFactor 6 = 7 / 99 ∧
    mm_w5_stepFactor 6 * mm_w5_stepFactor 7 = 10 / 143 ∧
    mm_w5_stepFactor 4 * mm_w5_stepFactor 5 * mm_w5_stepFactor 6 = 5 / 264 ∧
    mmRatio 6 / mmRatio 4 = mm_w5_stepFactor 4 * mm_w5_stepFactor 5 ∧
    mmRatio 7 / mmRatio 5 = mm_w5_stepFactor 5 * mm_w5_stepFactor 6 ∧
    mmRatio 8 / mmRatio 6 = mm_w5_stepFactor 6 * mm_w5_stepFactor 7 ∧
    mm_ratio_dim5.uncertainty / mm_ratio_dim5.value = 14 / 625 ∧
    mm_ratio_dim6.uncertainty / mm_ratio_dim6.value = 21 / 500 ∧
    mm_ratio_dim7.uncertainty / mm_ratio_dim7.value = 99 / 6250 ∧
    mm_ratio_dim5.uncertainty / mm_ratio_dim5.value < 1 / 20 ∧
    TestablePrediction.isConsistent (alpha := MMRatioDim5Test) ∧
    TestablePrediction.isConsistent (alpha := MMRatioDim6Test) ∧
    TestablePrediction.isConsistent (alpha := MMRatioDim7Test) := by
  refine ⟨by norm_num [mm_w5_stepFactor],
          by norm_num [mm_w5_stepFactor],
          by norm_num [mm_w5_stepFactor],
          by norm_num [mm_w5_stepFactor],
          by norm_num [mmRatio_six, mmRatio_four, mm_w5_stepFactor],
          by norm_num [mmRatio_seven, mmRatio_five, mm_w5_stepFactor],
          by norm_num [mmRatio_eight, mmRatio_six, mm_w5_stepFactor],
          by norm_num [mm_ratio_dim5],
          by norm_num [mm_ratio_dim6],
          by norm_num [mm_ratio_dim7],
          by norm_num [mm_ratio_dim5],
          mmRatioDim5Test_consistent, mmRatioDim6Test_consistent,
          mmRatioDim7Test_consistent⟩

theorem mm_hi_s992_asymptotic_fourfold_suppression_and_inverse_growth_matches_derived :
    (∀ d : ℕ, 1 ≤ d →
      4 * (d : ℚ) * (2 * (d : ℚ) - 1) * (mm_w5_stepFactor d - 1 / 4) = (d : ℚ) - 2) ∧
    mm_w5_stepFactor 4 - 1 / 4 = 1 / 56 ∧
    mm_w5_stepFactor 5 - 1 / 4 = 1 / 60 ∧
    mm_w5_stepFactor 6 - 1 / 4 = 1 / 66 ∧
    mm_w5_stepFactor 7 - 1 / 4 = 5 / 364 ∧
    1 / mmRatio 5 = 224 ∧
    1 / mmRatio 6 = 840 ∧
    1 / mmRatio 7 = 3168 ∧
    1 / mmRatio 8 = 12012 ∧
    ((mm_w5_stepFactor 7 : ℚ) : ℝ) ∈ Set.Icc (263 / 1000 : ℝ) (264 / 1000) ∧
    TestablePrediction.isConsistent (alpha := MMRatioDim5Test) ∧
    TestablePrediction.isConsistent (alpha := MMRatioDim6Test) ∧
    TestablePrediction.isConsistent (alpha := MMRatioDim7Test) := by
  refine ⟨?_,
          by norm_num [mm_w5_stepFactor],
          by norm_num [mm_w5_stepFactor],
          by norm_num [mm_w5_stepFactor],
          by norm_num [mm_w5_stepFactor],
          by norm_num [mmRatio_five],
          by norm_num [mmRatio_six],
          by norm_num [mmRatio_seven],
          by norm_num [mmRatio_eight],
          ?_, mmRatioDim5Test_consistent, mmRatioDim6Test_consistent,
          mmRatioDim7Test_consistent⟩
  · intro d hd
    unfold mm_w5_stepFactor
    have hd_ge : (1 : ℚ) ≤ (d : ℚ) := by exact_mod_cast hd
    have hd_ne : (d : ℚ) ≠ 0 := by linarith
    have h2d_ne : 2 * (d : ℚ) - 1 ≠ 0 := by linarith
    have hden : 2 * (d : ℚ) * (2 * (d : ℚ) - 1) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by norm_num) hd_ne) h2d_ne
    calc 4 * (d : ℚ) * (2 * (d : ℚ) - 1) *
          (((d : ℚ) + 1) * ((d : ℚ) - 1) / (2 * (d : ℚ) * (2 * (d : ℚ) - 1)) - 1 / 4)
      _ = 2 * ((2 * (d : ℚ) * (2 * (d : ℚ) - 1)) *
          (((d : ℚ) + 1) * ((d : ℚ) - 1) / (2 * (d : ℚ) * (2 * (d : ℚ) - 1)))) -
          (d : ℚ) * (2 * (d : ℚ) - 1) := by ring
      _ = 2 * (((d : ℚ) + 1) * ((d : ℚ) - 1)) - (d : ℚ) * (2 * (d : ℚ) - 1) := by
          rw [mul_div_cancel₀ _ hden]
      _ = (d : ℚ) - 2 := by ring
  · rw [Set.mem_Icc]
    simp only [mm_w5_stepFactor]
    push_cast
    constructor <;> norm_num

assert_pure_kernel mm_hi_s992_two_step_telescoping_and_relative_uncertainty_matches_derived
assert_pure_kernel mm_hi_s992_asymptotic_fourfold_suppression_and_inverse_growth_matches_derived

theorem mm_hi_s996_step_factor_strict_descent_and_dim8_recurrence_matches_derived :
    (∀ d : ℕ,
      4 * ((d : ℚ) + 1) * (2 * (d : ℚ) + 1) * (mm_w5_stepFactor (d + 1) - 1 / 4) =
        (d : ℚ) - 1) ∧
    mm_w5_stepFactor 4 - mm_w5_stepFactor 5 = mmRatio 6 ∧
    mm_w5_stepFactor 5 - mm_w5_stepFactor 6 = 1 / 660 ∧
    mm_w5_stepFactor 6 - mm_w5_stepFactor 7 = 17 * mmRatio 8 ∧
    ((mm_w5_stepFactor 6 : ℚ) : ℝ) ∈ Set.Icc (265 / 1000 : ℝ) (266 / 1000) ∧
    TestablePrediction.isConsistent (alpha := MMRatioDim5Test) ∧
    TestablePrediction.isConsistent (alpha := MMRatioDim6Test) ∧
    TestablePrediction.isConsistent (alpha := MMRatioDim7Test) := by
  refine ⟨?_,
          by norm_num [mm_w5_stepFactor, mmRatio_six],
          by norm_num [mm_w5_stepFactor],
          by norm_num [mm_w5_stepFactor, mmRatio_eight],
          ?_, mmRatioDim5Test_consistent, mmRatioDim6Test_consistent,
          mmRatioDim7Test_consistent⟩
  · intro d
    have h := (mm_hi_s992_asymptotic_fourfold_suppression_and_inverse_growth_matches_derived.1
      (d + 1) (by omega))
    push_cast at h
    linarith
  · rw [Set.mem_Icc]
    simp only [mm_w5_stepFactor]
    push_cast
    constructor <;> norm_num

theorem mm_hi_s996_expected_two_chains_high_dim_differences_and_band_margins_matches_derived :
    (∀ n : ℚ,
      4 * (mm_w5_expectedTwoChains 5 n - mm_w5_expectedTwoChains 6 n) =
        11 * mm_w5_expectedTwoChains 6 n ∧
      35 * (mm_w5_expectedTwoChains 6 n - mm_w5_expectedTwoChains 7 n) =
        97 * mm_w5_expectedTwoChains 7 n ∧
      24 * (mm_w5_expectedTwoChains 7 n - mm_w5_expectedTwoChains 8 n) =
        67 * mm_w5_expectedTwoChains 8 n) ∧
    mm_w5_expectedTwoChains 6 840 = 840 ∧
    mm_w5_expectedTwoChains 7 3168 = 3168 ∧
    (∀ v ∈ mm_ratio_dim5.interval, v ∈ Set.Icc (436 / 100000 : ℝ) (457 / 100000)) ∧
    (∀ v ∈ mm_ratio_dim6.interval, v ∈ Set.Icc (114 / 100000 : ℝ) (125 / 100000)) ∧
    TestablePrediction.isConsistent (alpha := MMRatioDim5Test) ∧
    TestablePrediction.isConsistent (alpha := MMRatioDim6Test) ∧
    TestablePrediction.isConsistent (alpha := MMRatioDim7Test) := by
  refine ⟨?_,
          by norm_num [mm_w5_expectedTwoChains, mmRatio_six],
          by norm_num [mm_w5_expectedTwoChains, mmRatio_seven],
          ?_, ?_, mmRatioDim5Test_consistent, mmRatioDim6Test_consistent,
          mmRatioDim7Test_consistent⟩
  · intro n
    refine ⟨?_, ?_, ?_⟩
    · unfold mm_w5_expectedTwoChains
      rw [mmRatio_five, mmRatio_six]
      ring
    · unfold mm_w5_expectedTwoChains
      rw [mmRatio_six, mmRatio_seven]
      ring
    · unfold mm_w5_expectedTwoChains
      rw [mmRatio_seven, mmRatio_eight]
      ring
  · intro v hv
    rw [Measurement.interval, Set.mem_Icc] at hv
    rw [Set.mem_Icc]
    simp only [mm_ratio_dim5] at hv
    push_cast at hv
    exact ⟨by linarith [hv.1], by linarith [hv.2]⟩
  · intro v hv
    rw [Measurement.interval, Set.mem_Icc] at hv
    rw [Set.mem_Icc]
    simp only [mm_ratio_dim6] at hv
    push_cast at hv
    exact ⟨by linarith [hv.1], by linarith [hv.2]⟩

assert_pure_kernel mm_hi_s996_step_factor_strict_descent_and_dim8_recurrence_matches_derived
assert_pure_kernel mm_hi_s996_expected_two_chains_high_dim_differences_and_band_margins_matches_derived

theorem mm_hi_s1000_high_dim_step_factor_telescoping_and_reciprocal_ratios_matches_derived :
    mm_w5_stepFactor 5 * mm_w5_stepFactor 6 = mmRatio 7 / mmRatio 5 ∧
    mm_w5_stepFactor 5 * mm_w5_stepFactor 6 * mm_w5_stepFactor 7 = mmRatio 8 / mmRatio 5 ∧
    1 / mmRatio 6 - 1 / mmRatio 5 = 616 ∧
    1 / mmRatio 7 - 1 / mmRatio 6 = 2328 ∧
    1 / mmRatio 8 - 1 / mmRatio 7 = 8844 ∧
    TestablePrediction.isConsistent (alpha := MMRatioDim5Test) ∧
    TestablePrediction.isConsistent (alpha := MMRatioDim6Test) := by
  refine ⟨by norm_num [mm_w5_stepFactor, mmRatio_five, mmRatio_seven],
          by norm_num [mm_w5_stepFactor, mmRatio_five, mmRatio_eight],
          by norm_num [mmRatio_five, mmRatio_six],
          by norm_num [mmRatio_six, mmRatio_seven],
          by norm_num [mmRatio_seven, mmRatio_eight],
          mmRatioDim5Test_consistent, mmRatioDim6Test_consistent⟩

theorem mm_hi_s1000_relative_uncertainties_and_dim7_interval_enclosure_matches_derived :
    mm_ratio_dim5.uncertainty / mm_ratio_dim5.value = 14 / 625 ∧
    mm_ratio_dim6.uncertainty / mm_ratio_dim6.value = 21 / 500 ∧
    mm_ratio_dim7.uncertainty / mm_ratio_dim7.value = 99 / 6250 ∧
    mm_w5_expectedTwoChains 5 224 = 224 ∧
    mm_w5_expectedTwoChains 8 12012 = 12012 ∧
    (∀ v ∈ mm_ratio_dim7.interval, v ∈ Set.Icc (31 / 100000 : ℝ) (33 / 100000)) ∧
    TestablePrediction.isConsistent (alpha := MMRatioDim7Test) := by
  refine ⟨by norm_num [mm_ratio_dim5],
          by norm_num [mm_ratio_dim6],
          by norm_num [mm_ratio_dim7],
          by norm_num [mm_w5_expectedTwoChains, mmRatio_five],
          by norm_num [mm_w5_expectedTwoChains, mmRatio_eight],
          ?_, mmRatioDim7Test_consistent⟩
  intro v hv
  rw [Measurement.interval, Set.mem_Icc] at hv
  rw [Set.mem_Icc]
  simp only [mm_ratio_dim7] at hv
  push_cast at hv
  exact ⟨by linarith [hv.1], by linarith [hv.2]⟩

assert_pure_kernel mm_hi_s1000_high_dim_step_factor_telescoping_and_reciprocal_ratios_matches_derived
assert_pure_kernel mm_hi_s1000_relative_uncertainties_and_dim7_interval_enclosure_matches_derived

theorem mm_hi_s1004_cumulative_reciprocal_sums_and_four_step_telescoping_matches_derived :
    1 / mmRatio 5 + 1 / mmRatio 6 = 1064 ∧
    1 / mmRatio 5 + 1 / mmRatio 6 + 1 / mmRatio 7 = 4232 ∧
    1 / mmRatio 5 + 1 / mmRatio 6 + 1 / mmRatio 7 + 1 / mmRatio 8 = 16244 ∧
    mm_w5_stepFactor 4 * mm_w5_stepFactor 5 * mm_w5_stepFactor 6 * mm_w5_stepFactor 7 =
      mmRatio 8 / mmRatio 4 ∧
    mmRatio 8 / mmRatio 4 = 5 / 1001 ∧
    TestablePrediction.isConsistent (alpha := MMRatioDim5Test) ∧
    TestablePrediction.isConsistent (alpha := MMRatioDim6Test) := by
  refine ⟨by norm_num [mmRatio_five, mmRatio_six],
          by norm_num [mmRatio_five, mmRatio_six, mmRatio_seven],
          by norm_num [mmRatio_five, mmRatio_six, mmRatio_seven, mmRatio_eight],
          by norm_num [mm_w5_stepFactor, mmRatio_four, mmRatio_eight],
          by norm_num [mmRatio_four, mmRatio_eight],
          mmRatioDim5Test_consistent, mmRatioDim6Test_consistent⟩

theorem mm_hi_s1004_normalized_interval_enclosures_and_step_factor_deficits_matches_derived :
    1 / 3 - mm_w5_stepFactor 5 = 1 / 15 ∧
    1 / 3 - mm_w5_stepFactor 6 = 3 / 44 ∧
    1 / 3 - mm_w5_stepFactor 7 = 19 / 273 ∧
    (∀ v ∈ mm_ratio_dim5.interval,
      224 * v ∈ Set.Icc (977 / 1000 : ℝ) (1023 / 1000)) ∧
    (∀ v ∈ mm_ratio_dim6.interval,
      840 * v ∈ Set.Icc (958 / 1000 : ℝ) (1042 / 1000)) ∧
    TestablePrediction.isConsistent (alpha := MMRatioDim7Test) := by
  refine ⟨by norm_num [mm_w5_stepFactor],
          by norm_num [mm_w5_stepFactor],
          by norm_num [mm_w5_stepFactor],
          ?_, ?_, mmRatioDim7Test_consistent⟩
  · intro v hv
    rw [Measurement.interval, Set.mem_Icc] at hv
    rw [Set.mem_Icc]
    simp only [mm_ratio_dim5] at hv
    push_cast at hv
    exact ⟨by linarith [hv.1], by linarith [hv.2]⟩
  · intro v hv
    rw [Measurement.interval, Set.mem_Icc] at hv
    rw [Set.mem_Icc]
    simp only [mm_ratio_dim6] at hv
    push_cast at hv
    exact ⟨by linarith [hv.1], by linarith [hv.2]⟩

assert_pure_kernel mm_hi_s1004_cumulative_reciprocal_sums_and_four_step_telescoping_matches_derived
assert_pure_kernel mm_hi_s1004_normalized_interval_enclosures_and_step_factor_deficits_matches_derived

theorem mm_hi_s1008_expected_two_chains_high_dim_benchmarks_and_ratios_matches_derived :
    mm_w5_expectedTwoChains 5 224 = 224 ∧
    mm_w5_expectedTwoChains 6 840 = 840 ∧
    mm_w5_expectedTwoChains 7 3168 = 3168 ∧
    mm_w5_expectedTwoChains 8 12012 = 12012 ∧
    (∀ n : ℚ,
      mm_w5_expectedTwoChains 5 n = (15 / 4) * mm_w5_expectedTwoChains 6 n ∧
      mm_w5_expectedTwoChains 6 n = (132 / 35) * mm_w5_expectedTwoChains 7 n) ∧
    TestablePrediction.isConsistent (alpha := MMRatioDim5Test) ∧
    TestablePrediction.isConsistent (alpha := MMRatioDim6Test) := by
  refine ⟨by norm_num [mm_w5_expectedTwoChains, mmRatio_five],
          by norm_num [mm_w5_expectedTwoChains, mmRatio_six],
          by norm_num [mm_w5_expectedTwoChains, mmRatio_seven],
          by norm_num [mm_w5_expectedTwoChains, mmRatio_eight],
          ?_, mmRatioDim5Test_consistent, mmRatioDim6Test_consistent⟩
  intro n
  refine ⟨?_, ?_⟩
  · unfold mm_w5_expectedTwoChains
    rw [mmRatio_five, mmRatio_six]
    ring
  · unfold mm_w5_expectedTwoChains
    rw [mmRatio_six, mmRatio_seven]
    ring

theorem mm_hi_s1008_normalized_dim7_enclosure_and_adjacent_step_differences_matches_derived :
    mm_w5_stepFactor 5 - mm_w5_stepFactor 6 = 1 / 660 ∧
    mm_w5_stepFactor 6 - mm_w5_stepFactor 7 = 17 / 12012 ∧
    mm_w5_stepFactor 6 - mm_w5_stepFactor 7 = 17 * mmRatio 8 ∧
    (∀ v ∈ mm_ratio_dim7.interval,
      3168 * v ∈ Set.Icc (984 / 1000 : ℝ) (1016 / 1000)) ∧
    (∀ v ∈ mm_ratio_dim7.interval,
      |v - 1 / 3168| ≤ 1 / 200000) ∧
    TestablePrediction.isConsistent (alpha := MMRatioDim7Test) := by
  refine ⟨by norm_num [mm_w5_stepFactor],
          by norm_num [mm_w5_stepFactor],
          by norm_num [mm_w5_stepFactor, mmRatio_eight],
          ?_, ?_, mmRatioDim7Test_consistent⟩
  · intro v hv
    rw [Measurement.interval, Set.mem_Icc] at hv
    rw [Set.mem_Icc]
    simp only [mm_ratio_dim7] at hv
    push_cast at hv
    exact ⟨by linarith [hv.1], by linarith [hv.2]⟩
  · intro v hv
    rw [Measurement.interval, Set.mem_Icc] at hv
    simp only [mm_ratio_dim7] at hv
    push_cast at hv
    rw [abs_le]
    exact ⟨by linarith [hv.1], by linarith [hv.2]⟩

assert_pure_kernel mm_hi_s1008_expected_two_chains_high_dim_benchmarks_and_ratios_matches_derived
assert_pure_kernel mm_hi_s1008_normalized_dim7_enclosure_and_adjacent_step_differences_matches_derived

theorem mm_hi_s1012_dim9_matches_derived :
    mmRatio 9 = 1 / 45760 ∧
    1 / mmRatio 9 = 45760 ∧
    mm_w5_stepFactor 8 = 21 / 80 ∧
    mmRatio 9 = mmRatio 8 * mm_w5_stepFactor 8 ∧
    mm_w5_expectedTwoChains 9 45760 = 45760 ∧
    (∀ n : ℚ,
      80 * mm_w5_expectedTwoChains 9 n = 21 * mm_w5_expectedTwoChains 8 n) ∧
    TestablePrediction.isConsistent (alpha := MMRatioDim5Test) ∧
    TestablePrediction.isConsistent (alpha := MMRatioDim6Test) := by
  refine ⟨by norm_num [mmRatio, Nat.factorial],
          by norm_num [mmRatio, Nat.factorial],
          by norm_num [mm_w5_stepFactor],
          by norm_num [mmRatio, Nat.factorial, mmRatio_eight, mm_w5_stepFactor],
          by norm_num [mm_w5_expectedTwoChains, mmRatio, Nat.factorial],
          ?_, mmRatioDim5Test_consistent, mmRatioDim6Test_consistent⟩
  intro n
  unfold mm_w5_expectedTwoChains
  rw [mmRatio_eight, show mmRatio 9 = 1 / 45760 by norm_num [mmRatio, Nat.factorial]]
  ring

theorem mm_hi_s1012_step_sum_matches_derived :
    4 - 1 / mm_w5_stepFactor 5 = 1 / 4 ∧
    4 - 1 / mm_w5_stepFactor 6 = 8 / 35 ∧
    4 - 1 / mm_w5_stepFactor 7 = 5 / 24 ∧
    4 - 1 / mm_w5_stepFactor 8 = 4 / 21 ∧
    ((mm_w5_stepFactor 8 : ℚ) : ℝ) ∈ Set.Icc (262 / 1000 : ℝ) (263 / 1000) ∧
    (∀ v ∈ mm_ratio_dim5.interval, |v - 1 / 224| ≤ 1 / 10000) ∧
    (∀ v ∈ mm_ratio_dim6.interval, |v - 1 / 840| ≤ 1 / 20000) ∧
    TestablePrediction.isConsistent (alpha := MMRatioDim7Test) := by
  refine ⟨by norm_num [mm_w5_stepFactor],
          by norm_num [mm_w5_stepFactor],
          by norm_num [mm_w5_stepFactor],
          by norm_num [mm_w5_stepFactor],
          ?_, ?_, ?_, mmRatioDim7Test_consistent⟩
  · rw [Set.mem_Icc]
    simp only [mm_w5_stepFactor]
    push_cast
    constructor <;> norm_num
  · intro v hv
    rw [Measurement.interval, Set.mem_Icc] at hv
    simp only [mm_ratio_dim5] at hv
    push_cast at hv
    rw [abs_le]
    exact ⟨by linarith [hv.1], by linarith [hv.2]⟩
  · intro v hv
    rw [Measurement.interval, Set.mem_Icc] at hv
    simp only [mm_ratio_dim6] at hv
    push_cast at hv
    rw [abs_le]
    exact ⟨by linarith [hv.1], by linarith [hv.2]⟩

assert_pure_kernel mm_hi_s1012_dim9_matches_derived
assert_pure_kernel mm_hi_s1012_step_sum_matches_derived

end PhysProof
