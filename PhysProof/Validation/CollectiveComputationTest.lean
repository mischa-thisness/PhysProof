import PhysProof.Validation.TestablePrediction
import PhysProof.Foundations.QuantumDarwinism.ClassicalBroadcast
import PhysProof.Util.AssertPureKernel

/-! Collective Computation Test (CAS) — The repo's first classical complex-adaptive-systems benchmark. -/

set_option linter.style.longLine false

namespace PhysProof

def dkfSparseCodeAccuracy : Measurement where
  experimentName := "Macaque conflict sparse-code predictive accuracy (1-3 individuals)"
  source := "Daniels, Krakauer & Flack, PNAS 109:14259 (2012)"
  doi := "10.1073/pnas.1203021109"
  year := 2012
  value := 72/100
  uncertainty := 8/100
  uncertainty_nonneg := by norm_num
  dimension := Dimension.dimensionless

def dkfDenseNullAccuracy : Measurement where
  experimentName := "Macaque conflict dense shuffled-null predictive accuracy"
  source := "Daniels, Krakauer & Flack, PNAS 109:14259 (2012)"
  doi := "10.1073/pnas.1203021109"
  year := 2012
  value := 30/100
  uncertainty := 13/100
  uncertainty_nonneg := by norm_num
  dimension := Dimension.dimensionless

def dkfSparseKL : ℚ := 4/100

def dkfDenseKL : ℚ := 21/100

theorem dkf_sparse_kl_ratio : dkfDenseKL / dkfSparseKL > 5 := by
  norm_num [dkfSparseKL, dkfDenseKL]

inductive CollectiveSparseCodeTest : Type

noncomputable instance : TestablePrediction CollectiveSparseCodeTest where
  theoreticalBound := Set.Icc (43/100) 1
  measurement := dkfSparseCodeAccuracy

theorem collectiveSparseCodeTest_consistent :
    TestablePrediction.isConsistent (alpha := CollectiveSparseCodeTest) := by
  change dkfSparseCodeAccuracy.consistentWith (Set.Icc (43/100) 1)
  rw [Measurement.consistentWith_Icc_iff]
  constructor <;> push_cast <;> norm_num [dkfSparseCodeAccuracy]

theorem dkf_falsifies_no_sparse_code (T : Prop)
    (hT : T → (dkfSparseCodeAccuracy.value : ℝ) -
        dkfSparseCodeAccuracy.uncertainty ≤
      (dkfDenseNullAccuracy.value : ℝ) + dkfDenseNullAccuracy.uncertainty) :
    ¬ T := by
  intro hT_true
  have h := hT hT_true
  norm_num [dkfSparseCodeAccuracy, dkfDenseNullAccuracy] at h

theorem cas_model_singleton_plateau_ratio_one :
    QuantumDarwinism.fragmentMutualInfo
        (QuantumDarwinism.casBroadcastSetup 47) {0} /
      (QuantumDarwinism.casBroadcastSetup 47).system_entropy = 1 := by
  rw [QuantumDarwinism.casBroadcast_plateau 47 {0}
    (Finset.singleton_ne_empty _)]
  exact div_self (ne_of_gt QuantumDarwinism.mixedQubit_entropy_pos)

theorem cas_model_full_env_ratio_one :
    QuantumDarwinism.fragmentMutualInfo
        (QuantumDarwinism.casBroadcastSetup 47) Finset.univ /
      (QuantumDarwinism.casBroadcastSetup 47).system_entropy = 1 := by
  rw [QuantumDarwinism.casBroadcast_ceiling_eq_S 47 (by norm_num)]
  exact div_self (ne_of_gt QuantumDarwinism.mixedQubit_entropy_pos)

theorem cas_model_redundancy_47 :
    QuantumDarwinism.redundancy
      (QuantumDarwinism.casBroadcastSetup 47) (1/2) = 47 := by
  rw [QuantumDarwinism.casBroadcast_redundancy 47 (by norm_num) (1/2)
    (by norm_num) (by norm_num)]
  norm_num

theorem cas_model_redundancy_puchalla_scale :
    QuantumDarwinism.redundancy
      (QuantumDarwinism.casBroadcastSetup 10) (1/2) = 10 := by
  rw [QuantumDarwinism.casBroadcast_redundancy 10 (by norm_num) (1/2)
    (by norm_num) (by norm_num)]
  norm_num

def gapGeneHbMI : Measurement where
  experimentName := "Drosophila gap gene hunchback (hb) positional mutual information (bits)"
  source := "Dubuis, Tkacik, Wieschaus, Gregor & Bialek, PNAS 110:16301 (2013)"
  doi := "10.1073/pnas.1315642110"
  year := 2013
  value := 226/100
  uncertainty := 4/100
  uncertainty_nonneg := by norm_num
  dimension := Dimension.dimensionless

def gapGeneKrMI : Measurement where
  experimentName := "Drosophila gap gene Kruppel (Kr) positional mutual information (bits)"
  source := "Dubuis, Tkacik, Wieschaus, Gregor & Bialek, PNAS 110:16301 (2013)"
  doi := "10.1073/pnas.1315642110"
  year := 2013
  value := 195/100
  uncertainty := 7/100
  uncertainty_nonneg := by norm_num
  dimension := Dimension.dimensionless

def gapGeneGtMI : Measurement where
  experimentName := "Drosophila gap gene giant (gt) positional mutual information (bits)"
  source := "Dubuis, Tkacik, Wieschaus, Gregor & Bialek, PNAS 110:16301 (2013)"
  doi := "10.1073/pnas.1315642110"
  year := 2013
  value := 184/100
  uncertainty := 5/100
  uncertainty_nonneg := by norm_num
  dimension := Dimension.dimensionless

def gapGeneKniMI : Measurement where
  experimentName := "Drosophila gap gene knirps (kni) positional mutual information (bits)"
  source := "Dubuis, Tkacik, Wieschaus, Gregor & Bialek, PNAS 110:16301 (2013)"
  doi := "10.1073/pnas.1315642110"
  year := 2013
  value := 175/100
  uncertainty := 5/100
  uncertainty_nonneg := by norm_num
  dimension := Dimension.dimensionless

def gapGeneQuadrupletMI : Measurement where
  experimentName := "Drosophila 4-gap-gene quadruplet joint positional mutual information (bits)"
  source := "Tkacik, Dubuis, Petkova, Walczak, Gregor & Bialek, Genetics 199:39 (2015)"
  doi := "10.1534/genetics.114.171850"
  year := 2015
  value := 430/100
  uncertainty := 7/100
  uncertainty_nonneg := by norm_num
  dimension := Dimension.dimensionless

theorem gapGene_single_exceeds_on_off_bound :
    (1 : ℚ) < gapGeneKniMI.value - gapGeneKniMI.uncertainty ∧
    (1 : ℚ) < gapGeneGtMI.value - gapGeneGtMI.uncertainty ∧
    (1 : ℚ) < gapGeneKrMI.value - gapGeneKrMI.uncertainty ∧
    (1 : ℚ) < gapGeneHbMI.value - gapGeneHbMI.uncertainty := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    norm_num [gapGeneKniMI, gapGeneGtMI, gapGeneKrMI, gapGeneHbMI]

theorem gapGene_quadruplet_subadditive_redundancy :
    gapGeneQuadrupletMI.value + gapGeneQuadrupletMI.uncertainty <
      (gapGeneHbMI.value - gapGeneHbMI.uncertainty) +
      (gapGeneKrMI.value - gapGeneKrMI.uncertainty) +
      (gapGeneGtMI.value - gapGeneGtMI.uncertainty) +
      (gapGeneKniMI.value - gapGeneKniMI.uncertainty) := by
  norm_num [gapGeneQuadrupletMI, gapGeneHbMI, gapGeneKrMI, gapGeneGtMI, gapGeneKniMI]

theorem coll_comp_cas_broadcast_matches_derived :
    QuantumDarwinism.fragmentMutualInfo
        (QuantumDarwinism.casBroadcastSetup 47) {0} /
      (QuantumDarwinism.casBroadcastSetup 47).system_entropy = 1 ∧
    QuantumDarwinism.fragmentMutualInfo
        (QuantumDarwinism.casBroadcastSetup 47) Finset.univ /
      (QuantumDarwinism.casBroadcastSetup 47).system_entropy = 1 ∧
    QuantumDarwinism.redundancy
      (QuantumDarwinism.casBroadcastSetup 47) (1/2) = 47 ∧
    dkfDenseKL / dkfSparseKL > 5 ∧
    TestablePrediction.isConsistent (alpha := CollectiveSparseCodeTest) :=
  ⟨cas_model_singleton_plateau_ratio_one,
   cas_model_full_env_ratio_one,
   cas_model_redundancy_47,
   dkf_sparse_kl_ratio,
   collectiveSparseCodeTest_consistent⟩

theorem coll_comp_gap_gene_redundancy_matches_derived :
    ((1 : ℚ) < gapGeneKniMI.value - gapGeneKniMI.uncertainty ∧
     (1 : ℚ) < gapGeneGtMI.value - gapGeneGtMI.uncertainty ∧
     (1 : ℚ) < gapGeneKrMI.value - gapGeneKrMI.uncertainty ∧
     (1 : ℚ) < gapGeneHbMI.value - gapGeneHbMI.uncertainty) ∧
    gapGeneQuadrupletMI.value + gapGeneQuadrupletMI.uncertainty + 32 / 10 <
      (gapGeneHbMI.value - gapGeneHbMI.uncertainty) +
      (gapGeneKrMI.value - gapGeneKrMI.uncertainty) +
      (gapGeneGtMI.value - gapGeneGtMI.uncertainty) +
      (gapGeneKniMI.value - gapGeneKniMI.uncertainty) := by
  refine ⟨gapGene_single_exceeds_on_off_bound, ?_⟩
  norm_num [gapGeneQuadrupletMI, gapGeneHbMI, gapGeneKrMI, gapGeneGtMI, gapGeneKniMI]

def coll_comp_w5_gap_gene_sum_value : ℚ :=
  gapGeneHbMI.value + gapGeneKrMI.value + gapGeneGtMI.value + gapGeneKniMI.value

def coll_comp_w5_fractional_redundancy : ℚ :=
  (coll_comp_w5_gap_gene_sum_value - gapGeneQuadrupletMI.value) / gapGeneQuadrupletMI.value

theorem coll_comp_w5_min_fraction_and_interval_separation_matches_derived :
    (QuantumDarwinism.minSufficientFraction (QuantumDarwinism.casBroadcastSetup 47) (1 / 2) = 1 / 47 ∧
     QuantumDarwinism.minSufficientFraction (QuantumDarwinism.casBroadcastSetup 10) (1 / 2) = 1 / 10 ∧
     QuantumDarwinism.redundancy (QuantumDarwinism.casBroadcastSetup 10) (1 / 2) = 10 ∧
     IsEmpty (QuantumDarwinism.PureGlobalState (QuantumDarwinism.casBroadcastSetup 47))) ∧
    (dkfDenseKL / dkfSparseKL = 21 / 4 ∧ dkfDenseKL / dkfSparseKL > 5) ∧
    dkfDenseNullAccuracy.value + dkfDenseNullAccuracy.uncertainty <
      dkfSparseCodeAccuracy.value - dkfSparseCodeAccuracy.uncertainty ∧
    dkfDenseNullAccuracy.consistentWith (Set.Icc (17 / 100 : ℝ) (43 / 100)) ∧
    TestablePrediction.isConsistent (alpha := CollectiveSparseCodeTest) := by
  refine ⟨⟨?_, ?_, cas_model_redundancy_puchalla_scale,
            QuantumDarwinism.casBroadcast_not_pure 47⟩,
          ⟨by norm_num [dkfDenseKL, dkfSparseKL], dkf_sparse_kl_ratio⟩,
          by norm_num [dkfDenseNullAccuracy, dkfSparseCodeAccuracy],
          ?_, collectiveSparseCodeTest_consistent⟩
  · have h := QuantumDarwinism.casBroadcast_minSufficientFraction 47 (by decide) (1 / 2)
      (by norm_num) (by norm_num)
    simpa using h
  · have h := QuantumDarwinism.casBroadcast_minSufficientFraction 10 (by decide) (1 / 2)
      (by norm_num) (by norm_num)
    simpa using h
  · exact Measurement.consistentWith_Icc _ _ _
      (by simp [dkfDenseNullAccuracy]; norm_num)
      (by simp [dkfDenseNullAccuracy]; norm_num)

theorem coll_comp_w5_gap_gene_fractional_redundancy_matches_derived :
    (coll_comp_w5_gap_gene_sum_value = 780 / 100 ∧
     (80 : ℚ) / 100 < coll_comp_w5_fractional_redundancy ∧
     coll_comp_w5_fractional_redundancy < 85 / 100) ∧
    (gapGeneKniMI.value < gapGeneGtMI.value ∧
     gapGeneGtMI.value < gapGeneKrMI.value ∧
     gapGeneKrMI.value < gapGeneHbMI.value) ∧
    gapGeneHbMI.consistentWith (Set.Icc (1 : ℝ) 3) ∧
    gapGeneKrMI.consistentWith (Set.Icc (1 : ℝ) 3) ∧
    gapGeneGtMI.consistentWith (Set.Icc (1 : ℝ) 3) ∧
    gapGeneKniMI.consistentWith (Set.Icc (1 : ℝ) 3) ∧
    gapGeneQuadrupletMI.consistentWith (Set.Icc (3 : ℝ) 5) := by
  refine ⟨⟨by norm_num [coll_comp_w5_gap_gene_sum_value, gapGeneHbMI, gapGeneKrMI,
                        gapGeneGtMI, gapGeneKniMI],
            by norm_num [coll_comp_w5_fractional_redundancy, coll_comp_w5_gap_gene_sum_value,
                        gapGeneHbMI, gapGeneKrMI, gapGeneGtMI, gapGeneKniMI, gapGeneQuadrupletMI],
            by norm_num [coll_comp_w5_fractional_redundancy, coll_comp_w5_gap_gene_sum_value,
                        gapGeneHbMI, gapGeneKrMI, gapGeneGtMI, gapGeneKniMI, gapGeneQuadrupletMI]⟩,
          ⟨by norm_num [gapGeneKniMI, gapGeneGtMI],
           by norm_num [gapGeneGtMI, gapGeneKrMI],
           by norm_num [gapGeneKrMI, gapGeneHbMI]⟩,
          ?_, ?_, ?_, ?_, ?_⟩
  · exact Measurement.consistentWith_Icc _ _ _
      (by simp [gapGeneHbMI]; norm_num)
      (by simp [gapGeneHbMI]; norm_num)
  · exact Measurement.consistentWith_Icc _ _ _
      (by simp [gapGeneKrMI]; norm_num)
      (by simp [gapGeneKrMI]; norm_num)
  · exact Measurement.consistentWith_Icc _ _ _
      (by simp [gapGeneGtMI]; norm_num)
      (by simp [gapGeneGtMI]; norm_num)
  · exact Measurement.consistentWith_Icc _ _ _
      (by simp [gapGeneKniMI]; norm_num)
      (by simp [gapGeneKniMI]; norm_num)
  · exact Measurement.consistentWith_Icc _ _ _
      (by simp [gapGeneQuadrupletMI]; norm_num)
      (by simp [gapGeneQuadrupletMI]; norm_num)

noncomputable def coll_comp_s987_gapGeneFractionalRedundancy
    (i_hb i_kr i_gt i_kni i_quad : ℝ) : ℝ :=
  (i_hb + i_kr + i_gt + i_kni - i_quad) / i_quad

theorem coll_comp_s987_holevo_delta_invariance_and_dkf_disjoint_matches_derived :
    (∀ δ : ℝ, 0 ≤ δ → δ < 1 →
      QuantumDarwinism.minSufficientFraction
        (QuantumDarwinism.casBroadcastSetup 47) δ = 1 / 47 ∧
      QuantumDarwinism.redundancy
        (QuantumDarwinism.casBroadcastSetup 47) δ = 47) ∧
    QuantumDarwinism.fragmentMutualInfo
      (QuantumDarwinism.casBroadcastSetup 47) ∅ = 0 ∧
    (∀ F : Finset (Fin 47),
      QuantumDarwinism.fragmentMutualInfo
        (QuantumDarwinism.casBroadcastSetup 47) F ≤
        (QuantumDarwinism.casBroadcastSetup 47).S_fragment F ∧
      (QuantumDarwinism.casBroadcastSetup 47).system_entropy -
        (QuantumDarwinism.casBroadcastSetup 47).S_fragment F ≤
        (QuantumDarwinism.casBroadcastSetup 47).S_system_fragment F) ∧
    dkfDenseNullAccuracy.disjointFrom dkfSparseCodeAccuracy ∧
    (dkfSparseCodeAccuracy.value : ℝ) - dkfSparseCodeAccuracy.uncertainty -
      ((dkfDenseNullAccuracy.value : ℝ) + dkfDenseNullAccuracy.uncertainty) = 21 / 100 := by
  refine ⟨?_, QuantumDarwinism.casBroadcast_I_empty 47, ?_, ?_,
          by norm_num [dkfSparseCodeAccuracy, dkfDenseNullAccuracy]⟩
  · intro δ hδ0 hδ1
    refine ⟨?_, ?_⟩
    · simpa using QuantumDarwinism.casBroadcast_minSufficientFraction 47 (by decide) δ hδ0 hδ1
    · simpa using QuantumDarwinism.casBroadcast_redundancy 47 (by decide) δ hδ0 hδ1
  · intro F
    exact ⟨QuantumDarwinism.casBroadcast_holevo_all 47 F,
           QuantumDarwinism.casBroadcast_arakiLieb 47 F⟩
  · apply Measurement.disjointFrom_of_upper_lt_lower
    norm_num [dkfDenseNullAccuracy, dkfSparseCodeAccuracy]

theorem coll_comp_s987_gap_gene_interval_redundancy_enclosure_matches_derived :
    coll_comp_s987_gapGeneFractionalRedundancy
      (gapGeneHbMI.value : ℝ) (gapGeneKrMI.value : ℝ)
      (gapGeneGtMI.value : ℝ) (gapGeneKniMI.value : ℝ)
      (gapGeneQuadrupletMI.value : ℝ) = 35 / 43 ∧
    (∀ i_hb ∈ gapGeneHbMI.interval,
      ∀ i_kr ∈ gapGeneKrMI.interval,
        ∀ i_gt ∈ gapGeneGtMI.interval,
          ∀ i_kni ∈ gapGeneKniMI.interval,
            ∀ i_quad ∈ gapGeneQuadrupletMI.interval,
              i_hb + i_kr + i_gt + i_kni ∈ Set.Icc (759 / 100 : ℝ) (801 / 100) ∧
              coll_comp_s987_gapGeneFractionalRedundancy
                i_hb i_kr i_gt i_kni i_quad ∈ Set.Icc (14 / 19 : ℝ) (42 / 47)) := by
  refine ⟨?_, ?_⟩
  · unfold coll_comp_s987_gapGeneFractionalRedundancy
    simp [gapGeneHbMI, gapGeneKrMI, gapGeneGtMI, gapGeneKniMI, gapGeneQuadrupletMI]
    norm_num
  · intro i_hb h_hb i_kr h_kr i_gt h_gt i_kni h_kni i_quad h_quad
    rw [Measurement.interval, Set.mem_Icc] at h_hb h_kr h_gt h_kni h_quad
    simp only [gapGeneHbMI] at h_hb
    simp only [gapGeneKrMI] at h_kr
    simp only [gapGeneGtMI] at h_gt
    simp only [gapGeneKniMI] at h_kni
    simp only [gapGeneQuadrupletMI] at h_quad
    unfold coll_comp_s987_gapGeneFractionalRedundancy
    have hq_pos : (0 : ℝ) < i_quad := by linarith [h_quad.1]
    refine ⟨?_, ?_⟩
    · rw [Set.mem_Icc]
      constructor <;> linarith [h_hb.1, h_hb.2, h_kr.1, h_kr.2, h_gt.1, h_gt.2, h_kni.1, h_kni.2]
    · rw [Set.mem_Icc]
      constructor
      · rw [le_div_iff₀ hq_pos]
        linarith [h_hb.1, h_kr.1, h_gt.1, h_kni.1, h_quad.2]
      · rw [div_le_iff₀ hq_pos]
        linarith [h_hb.2, h_kr.2, h_gt.2, h_kni.2, h_quad.1]

theorem coll_comp_s991_cas_broadcast_scaling_and_dkf_snr_matches_derived :
    (∀ (N : ℕ) (δ : ℝ), 1 ≤ N → 0 ≤ δ → δ < 1 →
      QuantumDarwinism.redundancy (QuantumDarwinism.casBroadcastSetup (2 * N)) δ =
        2 * QuantumDarwinism.redundancy (QuantumDarwinism.casBroadcastSetup N) δ ∧
      QuantumDarwinism.redundancy (QuantumDarwinism.casBroadcastSetup N) δ *
        QuantumDarwinism.minSufficientFraction (QuantumDarwinism.casBroadcastSetup N) δ = 1) ∧
    QuantumDarwinism.redundancy (QuantumDarwinism.casBroadcastSetup 47) (1 / 2) /
      QuantumDarwinism.redundancy (QuantumDarwinism.casBroadcastSetup 10) (1 / 2) = 47 / 10 ∧
    dkfDenseKL - dkfSparseKL = 17 / 100 ∧
    (∀ acc_s ∈ dkfSparseCodeAccuracy.interval,
      ∀ acc_d ∈ dkfDenseNullAccuracy.interval,
        acc_s - acc_d ∈ Set.Icc (21 / 100 : ℝ) (63 / 100) ∧
        acc_s / acc_d ∈ Set.Icc (64 / 43 : ℝ) (80 / 17)) := by
  refine ⟨?_, ?_, by norm_num [dkfDenseKL, dkfSparseKL], ?_⟩
  · intro N δ hN hδ0 hδ1
    have h2N : 1 ≤ 2 * N := by omega
    have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [QuantumDarwinism.casBroadcast_redundancy (2 * N) h2N δ hδ0 hδ1,
        QuantumDarwinism.casBroadcast_redundancy N hN δ hδ0 hδ1,
        QuantumDarwinism.casBroadcast_minSufficientFraction N hN δ hδ0 hδ1]
    push_cast
    exact ⟨rfl, mul_one_div_cancel hN_ne⟩
  · rw [cas_model_redundancy_47, cas_model_redundancy_puchalla_scale]
  · intro acc_s hs acc_d hd
    rw [Measurement.interval, Set.mem_Icc] at hs hd
    simp only [dkfSparseCodeAccuracy] at hs
    simp only [dkfDenseNullAccuracy] at hd
    have hd_pos : (0 : ℝ) < acc_d := by linarith [hd.1]
    refine ⟨⟨by linarith [hs.1, hd.2], by linarith [hs.2, hd.1]⟩, ?_⟩
    rw [Set.mem_Icc]
    constructor
    · rw [le_div_iff₀ hd_pos]
      linarith [hs.1, hd.2]
    · rw [div_le_iff₀ hd_pos]
      linarith [hs.2, hd.1]

theorem coll_comp_s991_gap_gene_per_gene_redundancy_and_mean_enclosure_matches_derived :
    (∀ i_hb i_kr i_gt i_kni i_quad : ℝ, i_quad ≠ 0 →
      1 + coll_comp_s987_gapGeneFractionalRedundancy i_hb i_kr i_gt i_kni i_quad =
        (i_hb + i_kr + i_gt + i_kni) / i_quad) ∧
    coll_comp_w5_gap_gene_sum_value / 4 = gapGeneKrMI.value ∧
    coll_comp_w5_gap_gene_sum_value - gapGeneQuadrupletMI.value = 7 / 2 ∧
    (∀ i_hb ∈ gapGeneHbMI.interval,
      ∀ i_kr ∈ gapGeneKrMI.interval,
        ∀ i_gt ∈ gapGeneGtMI.interval,
          ∀ i_kni ∈ gapGeneKniMI.interval,
            ∀ i_quad ∈ gapGeneQuadrupletMI.interval,
              (i_hb + i_kr + i_gt + i_kni) / 4 ∈ Set.Icc (759 / 400 : ℝ) (801 / 400) ∧
              (i_hb + i_kr + i_gt + i_kni) / i_quad ∈ Set.Icc (33 / 19 : ℝ) (89 / 47)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i_hb i_kr i_gt i_kni i_quad hq
    unfold coll_comp_s987_gapGeneFractionalRedundancy
    field_simp [hq]
    ring
  · norm_num [coll_comp_w5_gap_gene_sum_value, gapGeneHbMI, gapGeneKrMI, gapGeneGtMI, gapGeneKniMI]
  · norm_num [coll_comp_w5_gap_gene_sum_value, gapGeneHbMI, gapGeneKrMI, gapGeneGtMI,
              gapGeneKniMI, gapGeneQuadrupletMI]
  · intro i_hb h_hb i_kr h_kr i_gt h_gt i_kni h_kni i_quad h_quad
    have henc := coll_comp_s987_gap_gene_interval_redundancy_enclosure_matches_derived.2
      i_hb h_hb i_kr h_kr i_gt h_gt i_kni h_kni i_quad h_quad
    have hsum := henc.1
    have hred := henc.2
    rw [Set.mem_Icc] at hsum hred
    rw [Measurement.interval, Set.mem_Icc] at h_quad
    simp only [gapGeneQuadrupletMI] at h_quad
    have hq_ne : i_quad ≠ 0 := by linarith [h_quad.1]
    have hid : (i_hb + i_kr + i_gt + i_kni) / i_quad =
        1 + coll_comp_s987_gapGeneFractionalRedundancy i_hb i_kr i_gt i_kni i_quad := by
      unfold coll_comp_s987_gapGeneFractionalRedundancy
      field_simp [hq_ne]
      ring
    refine ⟨⟨by linarith [hsum.1], by linarith [hsum.2]⟩, ?_⟩
    rw [hid, Set.mem_Icc]
    constructor <;> linarith [hred.1, hred.2]

noncomputable def coll_comp_s995_dkfErrorRate (acc : ℝ) : ℝ :=
  1 - acc

noncomputable def coll_comp_s995_dkfErrorReductionFactor (acc_s acc_d : ℝ) : ℝ :=
  coll_comp_s995_dkfErrorRate acc_d / coll_comp_s995_dkfErrorRate acc_s

noncomputable def coll_comp_s995_gapGeneSynergyDeficit (i_hb i_kr i_gt i_kni i_quad : ℝ) : ℝ :=
  i_quad / (i_hb + i_kr + i_gt + i_kni)

theorem coll_comp_s995_cas_composite_redundancy_and_dkf_error_reduction_matches_derived :
    (∀ (M N : ℕ) (δ : ℝ), 1 ≤ M → 1 ≤ N → 0 ≤ δ → δ < 1 →
      QuantumDarwinism.redundancy (QuantumDarwinism.casBroadcastSetup (M + N)) δ =
        QuantumDarwinism.redundancy (QuantumDarwinism.casBroadcastSetup M) δ +
          QuantumDarwinism.redundancy (QuantumDarwinism.casBroadcastSetup N) δ ∧
      QuantumDarwinism.minSufficientFraction (QuantumDarwinism.casBroadcastSetup M) δ +
        QuantumDarwinism.minSufficientFraction (QuantumDarwinism.casBroadcastSetup N) δ =
        (QuantumDarwinism.redundancy (QuantumDarwinism.casBroadcastSetup M) δ +
          QuantumDarwinism.redundancy (QuantumDarwinism.casBroadcastSetup N) δ) *
          (QuantumDarwinism.minSufficientFraction (QuantumDarwinism.casBroadcastSetup M) δ *
            QuantumDarwinism.minSufficientFraction (QuantumDarwinism.casBroadcastSetup N) δ)) ∧
    (∀ acc_s acc_d : ℝ,
      coll_comp_s995_dkfErrorRate acc_d - coll_comp_s995_dkfErrorRate acc_s = acc_s - acc_d) ∧
    coll_comp_s995_dkfErrorReductionFactor
      (dkfSparseCodeAccuracy.value : ℝ) (dkfDenseNullAccuracy.value : ℝ) = 5 / 2 ∧
    (∀ acc_s ∈ dkfSparseCodeAccuracy.interval,
      ∀ acc_d ∈ dkfDenseNullAccuracy.interval,
        coll_comp_s995_dkfErrorReductionFactor acc_s acc_d ∈
          Set.Icc (19 / 12 : ℝ) (83 / 20)) ∧
    TestablePrediction.isConsistent (alpha := CollectiveSparseCodeTest) := by
  refine ⟨?_, ?_, ?_, ?_, collectiveSparseCodeTest_consistent⟩
  · intro M N δ hM hN hδ0 hδ1
    have hMN : 1 ≤ M + N := by omega
    have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [QuantumDarwinism.casBroadcast_redundancy (M + N) hMN δ hδ0 hδ1,
        QuantumDarwinism.casBroadcast_redundancy M hM δ hδ0 hδ1,
        QuantumDarwinism.casBroadcast_redundancy N hN δ hδ0 hδ1,
        QuantumDarwinism.casBroadcast_minSufficientFraction M hM δ hδ0 hδ1,
        QuantumDarwinism.casBroadcast_minSufficientFraction N hN δ hδ0 hδ1]
    push_cast
    refine ⟨rfl, ?_⟩
    field_simp [hM_ne, hN_ne]
    ring
  · intro acc_s acc_d
    unfold coll_comp_s995_dkfErrorRate
    ring
  · unfold coll_comp_s995_dkfErrorReductionFactor coll_comp_s995_dkfErrorRate
    simp [dkfSparseCodeAccuracy, dkfDenseNullAccuracy]
    norm_num
  · intro acc_s hs acc_d hd
    rw [Measurement.interval, Set.mem_Icc] at hs hd
    simp only [dkfSparseCodeAccuracy] at hs
    simp only [dkfDenseNullAccuracy] at hd
    unfold coll_comp_s995_dkfErrorReductionFactor coll_comp_s995_dkfErrorRate
    have hs_pos : (0 : ℝ) < 1 - acc_s := by linarith [hs.2]
    rw [Set.mem_Icc]
    constructor
    · rw [le_div_iff₀ hs_pos]
      linarith [hs.1, hd.2]
    · rw [div_le_iff₀ hs_pos]
      linarith [hs.2, hd.1]

theorem coll_comp_s995_gap_gene_efficiency_reciprocity_and_anterior_posterior_matches_derived :
    (∀ i_hb i_kr i_gt i_kni i_quad : ℝ,
      i_quad ≠ 0 → i_hb + i_kr + i_gt + i_kni ≠ 0 →
      (1 + coll_comp_s987_gapGeneFractionalRedundancy i_hb i_kr i_gt i_kni i_quad) *
        coll_comp_s995_gapGeneSynergyDeficit i_hb i_kr i_gt i_kni i_quad = 1 ∧
      1 - coll_comp_s995_gapGeneSynergyDeficit i_hb i_kr i_gt i_kni i_quad =
        (i_hb + i_kr + i_gt + i_kni - i_quad) / (i_hb + i_kr + i_gt + i_kni)) ∧
    coll_comp_s995_gapGeneSynergyDeficit
      (gapGeneHbMI.value : ℝ) (gapGeneKrMI.value : ℝ)
      (gapGeneGtMI.value : ℝ) (gapGeneKniMI.value : ℝ)
      (gapGeneQuadrupletMI.value : ℝ) = 43 / 78 ∧
    (∀ i_hb ∈ gapGeneHbMI.interval,
      ∀ i_kr ∈ gapGeneKrMI.interval,
        ∀ i_gt ∈ gapGeneGtMI.interval,
          ∀ i_kni ∈ gapGeneKniMI.interval,
            ∀ i_quad ∈ gapGeneQuadrupletMI.interval,
              i_hb - i_kni ∈ Set.Icc (42 / 100 : ℝ) (60 / 100) ∧
              coll_comp_s995_gapGeneSynergyDeficit i_hb i_kr i_gt i_kni i_quad ∈
                Set.Icc (47 / 89 : ℝ) (19 / 33)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i_hb i_kr i_gt i_kni i_quad hq hsum
    unfold coll_comp_s987_gapGeneFractionalRedundancy coll_comp_s995_gapGeneSynergyDeficit
    constructor
    · field_simp [hq, hsum]
      ring
    · field_simp [hsum]
  · unfold coll_comp_s995_gapGeneSynergyDeficit
    simp [gapGeneHbMI, gapGeneKrMI, gapGeneGtMI, gapGeneKniMI, gapGeneQuadrupletMI]
    norm_num
  · intro i_hb h_hb i_kr h_kr i_gt h_gt i_kni h_kni i_quad h_quad
    have henc := coll_comp_s987_gap_gene_interval_redundancy_enclosure_matches_derived.2
      i_hb h_hb i_kr h_kr i_gt h_gt i_kni h_kni i_quad h_quad
    have hsum := henc.1
    rw [Set.mem_Icc] at hsum
    rw [Measurement.interval, Set.mem_Icc] at h_hb h_kni h_quad
    simp only [gapGeneHbMI] at h_hb
    simp only [gapGeneKniMI] at h_kni
    simp only [gapGeneQuadrupletMI] at h_quad
    have hsum_pos : (0 : ℝ) < i_hb + i_kr + i_gt + i_kni := by linarith [hsum.1]
    refine ⟨⟨by linarith [h_hb.1, h_kni.2], by linarith [h_hb.2, h_kni.1]⟩, ?_⟩
    unfold coll_comp_s995_gapGeneSynergyDeficit
    rw [Set.mem_Icc]
    constructor
    · rw [le_div_iff₀ hsum_pos]
      linarith [h_quad.1, hsum.2]
    · rw [div_le_iff₀ hsum_pos]
      linarith [h_quad.2, hsum.1]

noncomputable def coll_comp_s999_dkfOddsRatio (acc : ℝ) : ℝ :=
  acc / (1 - acc)

noncomputable def coll_comp_s999_gapGeneNormalizedRedundancy
    (i_hb i_kr i_gt i_kni i_quad : ℝ) : ℝ :=
  (i_hb + i_kr + i_gt + i_kni - i_quad) / (i_hb + i_kr + i_gt + i_kni)

theorem coll_comp_s999_dkf_predictive_odds_factorization_and_enclosure_matches_derived :
    (∀ acc : ℝ, 1 - acc ≠ 0 →
      1 + coll_comp_s999_dkfOddsRatio acc = 1 / coll_comp_s995_dkfErrorRate acc) ∧
    (∀ acc_s acc_d : ℝ, 1 - acc_s ≠ 0 → acc_d ≠ 0 → 1 - acc_d ≠ 0 →
      coll_comp_s999_dkfOddsRatio acc_s / coll_comp_s999_dkfOddsRatio acc_d =
        (acc_s / acc_d) * coll_comp_s995_dkfErrorReductionFactor acc_s acc_d) ∧
    coll_comp_s999_dkfOddsRatio (dkfSparseCodeAccuracy.value : ℝ) = 18 / 7 ∧
    coll_comp_s999_dkfOddsRatio (dkfDenseNullAccuracy.value : ℝ) = 3 / 7 ∧
    (∀ acc_s ∈ dkfSparseCodeAccuracy.interval,
      coll_comp_s999_dkfOddsRatio acc_s ∈ Set.Icc (16 / 9 : ℝ) 4) ∧
    (∀ acc_d ∈ dkfDenseNullAccuracy.interval,
      coll_comp_s999_dkfOddsRatio acc_d ∈ Set.Icc (17 / 83 : ℝ) (43 / 57)) ∧
    TestablePrediction.isConsistent (alpha := CollectiveSparseCodeTest) := by
  refine ⟨?_, ?_,
    by unfold coll_comp_s999_dkfOddsRatio; simp [dkfSparseCodeAccuracy]; norm_num,
    by unfold coll_comp_s999_dkfOddsRatio; simp [dkfDenseNullAccuracy]; norm_num,
    ?_, ?_, collectiveSparseCodeTest_consistent⟩
  · intro acc hacc
    unfold coll_comp_s999_dkfOddsRatio coll_comp_s995_dkfErrorRate
    field_simp [hacc]
    ring
  · intro acc_s acc_d hs hd0 hd1
    unfold coll_comp_s999_dkfOddsRatio coll_comp_s995_dkfErrorReductionFactor
      coll_comp_s995_dkfErrorRate
    field_simp [hs, hd0, hd1]
  · intro acc_s hs
    rw [Measurement.interval, Set.mem_Icc] at hs
    simp only [dkfSparseCodeAccuracy] at hs
    unfold coll_comp_s999_dkfOddsRatio
    have hpos : (0 : ℝ) < 1 - acc_s := by linarith [hs.2]
    rw [Set.mem_Icc]
    constructor
    · rw [le_div_iff₀ hpos]; linarith [hs.1]
    · rw [div_le_iff₀ hpos]; linarith [hs.2]
  · intro acc_d hd
    rw [Measurement.interval, Set.mem_Icc] at hd
    simp only [dkfDenseNullAccuracy] at hd
    unfold coll_comp_s999_dkfOddsRatio
    have hpos : (0 : ℝ) < 1 - acc_d := by linarith [hd.2]
    rw [Set.mem_Icc]
    constructor
    · rw [le_div_iff₀ hpos]; linarith [hd.1]
    · rw [div_le_iff₀ hpos]; linarith [hd.2]

theorem coll_comp_s999_gap_gene_normalized_redundancy_partition_and_pair_balance_matches_derived :
    (∀ i_hb i_kr i_gt i_kni i_quad : ℝ,
      i_quad ≠ 0 → i_hb + i_kr + i_gt + i_kni ≠ 0 →
      coll_comp_s995_gapGeneSynergyDeficit i_hb i_kr i_gt i_kni i_quad +
        coll_comp_s999_gapGeneNormalizedRedundancy i_hb i_kr i_gt i_kni i_quad = 1 ∧
      coll_comp_s999_gapGeneNormalizedRedundancy i_hb i_kr i_gt i_kni i_quad /
        coll_comp_s995_gapGeneSynergyDeficit i_hb i_kr i_gt i_kni i_quad =
        coll_comp_s987_gapGeneFractionalRedundancy i_hb i_kr i_gt i_kni i_quad) ∧
    coll_comp_s999_gapGeneNormalizedRedundancy
      (gapGeneHbMI.value : ℝ) (gapGeneKrMI.value : ℝ)
      (gapGeneGtMI.value : ℝ) (gapGeneKniMI.value : ℝ)
      (gapGeneQuadrupletMI.value : ℝ) = 35 / 78 ∧
    (∀ i_hb ∈ gapGeneHbMI.interval,
      ∀ i_kr ∈ gapGeneKrMI.interval,
        ∀ i_gt ∈ gapGeneGtMI.interval,
          ∀ i_kni ∈ gapGeneKniMI.interval,
            ∀ i_quad ∈ gapGeneQuadrupletMI.interval,
              (i_hb + i_kni) - (i_kr + i_gt) ∈ Set.Icc (1 / 100 : ℝ) (43 / 100) ∧
              coll_comp_s999_gapGeneNormalizedRedundancy i_hb i_kr i_gt i_kni i_quad ∈
                Set.Icc (14 / 33 : ℝ) (42 / 89)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i_hb i_kr i_gt i_kni i_quad hq hsum
    unfold coll_comp_s995_gapGeneSynergyDeficit coll_comp_s999_gapGeneNormalizedRedundancy
      coll_comp_s987_gapGeneFractionalRedundancy
    constructor
    · field_simp [hsum]
      ring
    · field_simp [hq, hsum]
  · unfold coll_comp_s999_gapGeneNormalizedRedundancy
    simp [gapGeneHbMI, gapGeneKrMI, gapGeneGtMI, gapGeneKniMI, gapGeneQuadrupletMI]
    norm_num
  · intro i_hb h_hb i_kr h_kr i_gt h_gt i_kni h_kni i_quad h_quad
    have henc := coll_comp_s995_gap_gene_efficiency_reciprocity_and_anterior_posterior_matches_derived.2.2
      i_hb h_hb i_kr h_kr i_gt h_gt i_kni h_kni i_quad h_quad
    have heff := henc.2
    rw [Set.mem_Icc] at heff
    have hsum_enc := (coll_comp_s987_gap_gene_interval_redundancy_enclosure_matches_derived.2
      i_hb h_hb i_kr h_kr i_gt h_gt i_kni h_kni i_quad h_quad).1
    rw [Set.mem_Icc] at hsum_enc
    have hsum_ne : i_hb + i_kr + i_gt + i_kni ≠ 0 := by linarith [hsum_enc.1]
    have hpart : coll_comp_s999_gapGeneNormalizedRedundancy i_hb i_kr i_gt i_kni i_quad =
        1 - coll_comp_s995_gapGeneSynergyDeficit i_hb i_kr i_gt i_kni i_quad := by
      unfold coll_comp_s999_gapGeneNormalizedRedundancy coll_comp_s995_gapGeneSynergyDeficit
      field_simp [hsum_ne]
    rw [Measurement.interval, Set.mem_Icc] at h_hb h_kr h_gt h_kni
    simp only [gapGeneHbMI] at h_hb
    simp only [gapGeneKrMI] at h_kr
    simp only [gapGeneGtMI] at h_gt
    simp only [gapGeneKniMI] at h_kni
    refine ⟨⟨by linarith [h_hb.1, h_kni.1, h_kr.2, h_gt.2],
             by linarith [h_hb.2, h_kni.2, h_kr.1, h_gt.1]⟩, ?_⟩
    rw [hpart, Set.mem_Icc]
    constructor <;> linarith [heff.1, heff.2]

noncomputable def coll_comp_s1003_dkfAccuracyFromOdds (odds : ℝ) : ℝ :=
  odds / (1 + odds)

noncomputable def coll_comp_s1003_gapGeneEfficiencyMinusRedundancy
    (i_hb i_kr i_gt i_kni i_quad : ℝ) : ℝ :=
  (2 * i_quad - (i_hb + i_kr + i_gt + i_kni)) / (i_hb + i_kr + i_gt + i_kni)

theorem coll_comp_s1003_dkf_odds_accuracy_involution_and_excess_odds_matches_derived :
    (∀ acc : ℝ, 1 - acc ≠ 0 →
      coll_comp_s1003_dkfAccuracyFromOdds (coll_comp_s999_dkfOddsRatio acc) = acc) ∧
    (∀ odds : ℝ, 1 + odds ≠ 0 →
      coll_comp_s999_dkfOddsRatio (coll_comp_s1003_dkfAccuracyFromOdds odds) = odds) ∧
    (∀ acc_s acc_d : ℝ, 1 - acc_s ≠ 0 → 1 - acc_d ≠ 0 →
      coll_comp_s999_dkfOddsRatio acc_s - coll_comp_s999_dkfOddsRatio acc_d =
        (acc_s - acc_d) / ((1 - acc_s) * (1 - acc_d))) ∧
    coll_comp_s999_dkfOddsRatio (dkfSparseCodeAccuracy.value : ℝ) -
      coll_comp_s999_dkfOddsRatio (dkfDenseNullAccuracy.value : ℝ) = 15 / 7 ∧
    (∀ acc_s ∈ dkfSparseCodeAccuracy.interval,
      ∀ acc_d ∈ dkfDenseNullAccuracy.interval,
        coll_comp_s999_dkfOddsRatio acc_s - coll_comp_s999_dkfOddsRatio acc_d ∈
          Set.Icc (175 / 171 : ℝ) (315 / 83)) ∧
    TestablePrediction.isConsistent (alpha := CollectiveSparseCodeTest) := by
  refine ⟨?_, ?_, ?_,
    by unfold coll_comp_s999_dkfOddsRatio
       simp [dkfSparseCodeAccuracy, dkfDenseNullAccuracy]; norm_num,
    ?_, collectiveSparseCodeTest_consistent⟩
  · intro acc hacc
    unfold coll_comp_s1003_dkfAccuracyFromOdds coll_comp_s999_dkfOddsRatio
    have hsum : 1 + acc / (1 - acc) = 1 / (1 - acc) := by
      field_simp [hacc]
      ring
    rw [hsum]
    field_simp [hacc]
  · intro odds hodds
    unfold coll_comp_s999_dkfOddsRatio coll_comp_s1003_dkfAccuracyFromOdds
    have hsub : 1 - odds / (1 + odds) = 1 / (1 + odds) := by
      field_simp [hodds]
      ring
    rw [hsub]
    field_simp [hodds]
  · intro acc_s acc_d hs hd
    unfold coll_comp_s999_dkfOddsRatio
    field_simp [hs, hd]
    ring
  · intro acc_s hs acc_d hd
    have h_s := coll_comp_s999_dkf_predictive_odds_factorization_and_enclosure_matches_derived.2.2.2.2.1
      acc_s hs
    have h_d := coll_comp_s999_dkf_predictive_odds_factorization_and_enclosure_matches_derived.2.2.2.2.2.1
      acc_d hd
    rw [Set.mem_Icc] at h_s h_d ⊢
    constructor <;> linarith [h_s.1, h_s.2, h_d.1, h_d.2]

theorem coll_comp_s1003_gap_gene_efficiency_redundancy_excess_matches_derived :
    (∀ i_hb i_kr i_gt i_kni i_quad : ℝ,
      i_hb + i_kr + i_gt + i_kni ≠ 0 →
      coll_comp_s995_gapGeneSynergyDeficit i_hb i_kr i_gt i_kni i_quad -
        coll_comp_s999_gapGeneNormalizedRedundancy i_hb i_kr i_gt i_kni i_quad =
        coll_comp_s1003_gapGeneEfficiencyMinusRedundancy i_hb i_kr i_gt i_kni i_quad ∧
      coll_comp_s1003_gapGeneEfficiencyMinusRedundancy i_hb i_kr i_gt i_kni i_quad =
        2 * coll_comp_s995_gapGeneSynergyDeficit i_hb i_kr i_gt i_kni i_quad - 1) ∧
    coll_comp_s1003_gapGeneEfficiencyMinusRedundancy
      (gapGeneHbMI.value : ℝ) (gapGeneKrMI.value : ℝ)
      (gapGeneGtMI.value : ℝ) (gapGeneKniMI.value : ℝ)
      (gapGeneQuadrupletMI.value : ℝ) = 4 / 39 ∧
    (∀ i_hb ∈ gapGeneHbMI.interval,
      ∀ i_kr ∈ gapGeneKrMI.interval,
        ∀ i_gt ∈ gapGeneGtMI.interval,
          ∀ i_kni ∈ gapGeneKniMI.interval,
            ∀ i_quad ∈ gapGeneQuadrupletMI.interval,
              coll_comp_s1003_gapGeneEfficiencyMinusRedundancy i_hb i_kr i_gt i_kni i_quad ∈
                Set.Icc (5 / 89 : ℝ) (5 / 33)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i_hb i_kr i_gt i_kni i_quad hsum
    unfold coll_comp_s995_gapGeneSynergyDeficit coll_comp_s999_gapGeneNormalizedRedundancy
      coll_comp_s1003_gapGeneEfficiencyMinusRedundancy
    constructor
    · field_simp [hsum]
      ring
    · field_simp [hsum]
  · unfold coll_comp_s1003_gapGeneEfficiencyMinusRedundancy
    simp [gapGeneHbMI, gapGeneKrMI, gapGeneGtMI, gapGeneKniMI, gapGeneQuadrupletMI]
    norm_num
  · intro i_hb h_hb i_kr h_kr i_gt h_gt i_kni h_kni i_quad h_quad
    have heff := (coll_comp_s995_gap_gene_efficiency_reciprocity_and_anterior_posterior_matches_derived.2.2
      i_hb h_hb i_kr h_kr i_gt h_gt i_kni h_kni i_quad h_quad).2
    rw [Set.mem_Icc] at heff
    have hsum_enc := (coll_comp_s987_gap_gene_interval_redundancy_enclosure_matches_derived.2
      i_hb h_hb i_kr h_kr i_gt h_gt i_kni h_kni i_quad h_quad).1
    rw [Set.mem_Icc] at hsum_enc
    have hsum_ne : i_hb + i_kr + i_gt + i_kni ≠ 0 := by linarith [hsum_enc.1]
    have hid : coll_comp_s1003_gapGeneEfficiencyMinusRedundancy i_hb i_kr i_gt i_kni i_quad =
        2 * coll_comp_s995_gapGeneSynergyDeficit i_hb i_kr i_gt i_kni i_quad - 1 := by
      unfold coll_comp_s1003_gapGeneEfficiencyMinusRedundancy coll_comp_s995_gapGeneSynergyDeficit
      field_simp [hsum_ne]
    rw [hid, Set.mem_Icc]
    constructor <;> linarith [heff.1, heff.2]

noncomputable def coll_comp_s1007_dkfOddsMultiplier (acc_s acc_d : ℝ) : ℝ :=
  coll_comp_s999_dkfOddsRatio acc_s / coll_comp_s999_dkfOddsRatio acc_d

noncomputable def coll_comp_s1007_gapGeneEfficiencyToRedundancyRatio
    (i_hb i_kr i_gt i_kni i_quad : ℝ) : ℝ :=
  i_quad / (i_hb + i_kr + i_gt + i_kni - i_quad)

theorem coll_comp_s1007_dkf_diagnostic_odds_multiplier_and_error_odds_duality_matches_derived :
    (∀ acc_s acc_d : ℝ, 1 - acc_s ≠ 0 → 1 - acc_d ≠ 0 → acc_d ≠ 0 →
      coll_comp_s1007_dkfOddsMultiplier acc_s acc_d =
        (acc_s / acc_d) * coll_comp_s995_dkfErrorReductionFactor acc_s acc_d) ∧
    (∀ odds : ℝ, 1 + odds ≠ 0 →
      coll_comp_s995_dkfErrorRate (coll_comp_s1003_dkfAccuracyFromOdds odds) =
        1 / (1 + odds)) ∧
    coll_comp_s1007_dkfOddsMultiplier
      (dkfSparseCodeAccuracy.value : ℝ) (dkfDenseNullAccuracy.value : ℝ) = 6 ∧
    (∀ acc_s ∈ dkfSparseCodeAccuracy.interval,
      ∀ acc_d ∈ dkfDenseNullAccuracy.interval,
        coll_comp_s1007_dkfOddsMultiplier acc_s acc_d ∈
          Set.Icc (304 / 129 : ℝ) (332 / 17)) ∧
    TestablePrediction.isConsistent (alpha := CollectiveSparseCodeTest) := by
  refine ⟨?_, ?_,
    by unfold coll_comp_s1007_dkfOddsMultiplier coll_comp_s999_dkfOddsRatio
       simp [dkfSparseCodeAccuracy, dkfDenseNullAccuracy]; norm_num,
    ?_, collectiveSparseCodeTest_consistent⟩
  · intro acc_s acc_d hs hd had
    unfold coll_comp_s1007_dkfOddsMultiplier coll_comp_s999_dkfOddsRatio
      coll_comp_s995_dkfErrorReductionFactor coll_comp_s995_dkfErrorRate
    field_simp [hs, hd, had]
  · intro odds hodds
    unfold coll_comp_s995_dkfErrorRate coll_comp_s1003_dkfAccuracyFromOdds
    field_simp [hodds]
    ring
  · intro acc_s hs acc_d hd
    have h_s := coll_comp_s999_dkf_predictive_odds_factorization_and_enclosure_matches_derived.2.2.2.2.1
      acc_s hs
    have h_d := coll_comp_s999_dkf_predictive_odds_factorization_and_enclosure_matches_derived.2.2.2.2.2.1
      acc_d hd
    rw [Set.mem_Icc] at h_s h_d
    unfold coll_comp_s1007_dkfOddsMultiplier
    have hd_pos : (0 : ℝ) < coll_comp_s999_dkfOddsRatio acc_d := by linarith [h_d.1]
    rw [Set.mem_Icc]
    constructor
    · rw [le_div_iff₀ hd_pos]; linarith [h_s.1, h_d.2]
    · rw [div_le_iff₀ hd_pos]; linarith [h_s.2, h_d.1]

theorem coll_comp_s1007_gap_gene_efficiency_redundancy_ratio_and_reciprocity_matches_derived :
    (∀ i_hb i_kr i_gt i_kni i_quad : ℝ,
      i_hb + i_kr + i_gt + i_kni ≠ 0 →
      i_hb + i_kr + i_gt + i_kni - i_quad ≠ 0 →
      coll_comp_s995_gapGeneSynergyDeficit i_hb i_kr i_gt i_kni i_quad /
        coll_comp_s999_gapGeneNormalizedRedundancy i_hb i_kr i_gt i_kni i_quad =
        coll_comp_s1007_gapGeneEfficiencyToRedundancyRatio i_hb i_kr i_gt i_kni i_quad) ∧
    (∀ i_hb i_kr i_gt i_kni i_quad : ℝ,
      i_quad ≠ 0 →
      i_hb + i_kr + i_gt + i_kni - i_quad ≠ 0 →
      coll_comp_s1007_gapGeneEfficiencyToRedundancyRatio i_hb i_kr i_gt i_kni i_quad *
        coll_comp_s987_gapGeneFractionalRedundancy i_hb i_kr i_gt i_kni i_quad = 1) ∧
    coll_comp_s1007_gapGeneEfficiencyToRedundancyRatio
      (gapGeneHbMI.value : ℝ) (gapGeneKrMI.value : ℝ)
      (gapGeneGtMI.value : ℝ) (gapGeneKniMI.value : ℝ)
      (gapGeneQuadrupletMI.value : ℝ) = 43 / 35 ∧
    (∀ i_hb ∈ gapGeneHbMI.interval,
      ∀ i_kr ∈ gapGeneKrMI.interval,
        ∀ i_gt ∈ gapGeneGtMI.interval,
          ∀ i_kni ∈ gapGeneKniMI.interval,
            ∀ i_quad ∈ gapGeneQuadrupletMI.interval,
              coll_comp_s1007_gapGeneEfficiencyToRedundancyRatio i_hb i_kr i_gt i_kni i_quad ∈
                Set.Icc (415 / 387 : ℝ) (445 / 313)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i_hb i_kr i_gt i_kni i_quad hsum hred
    unfold coll_comp_s995_gapGeneSynergyDeficit coll_comp_s999_gapGeneNormalizedRedundancy
      coll_comp_s1007_gapGeneEfficiencyToRedundancyRatio
    field_simp [hsum, hred]
  · intro i_hb i_kr i_gt i_kni i_quad hquad hred
    unfold coll_comp_s1007_gapGeneEfficiencyToRedundancyRatio
      coll_comp_s987_gapGeneFractionalRedundancy
    field_simp [hquad, hred]
  · unfold coll_comp_s1007_gapGeneEfficiencyToRedundancyRatio
    simp [gapGeneHbMI, gapGeneKrMI, gapGeneGtMI, gapGeneKniMI, gapGeneQuadrupletMI]
    norm_num
  · intro i_hb h_hb i_kr h_kr i_gt h_gt i_kni h_kni i_quad h_quad
    rw [Measurement.interval, Set.mem_Icc] at h_hb h_kr h_gt h_kni h_quad
    simp only [gapGeneHbMI] at h_hb
    simp only [gapGeneKrMI] at h_kr
    simp only [gapGeneGtMI] at h_gt
    simp only [gapGeneKniMI] at h_kni
    simp only [gapGeneQuadrupletMI] at h_quad
    unfold coll_comp_s1007_gapGeneEfficiencyToRedundancyRatio
    have hred_pos : (0 : ℝ) < i_hb + i_kr + i_gt + i_kni - i_quad := by
      linarith [h_hb.1, h_kr.1, h_gt.1, h_kni.1, h_quad.2]
    rw [Set.mem_Icc]
    constructor
    · rw [le_div_iff₀ hred_pos]
      linarith [h_hb.2, h_kr.2, h_gt.2, h_kni.2, h_quad.1]
    · rw [div_le_iff₀ hred_pos]
      linarith [h_hb.1, h_kr.1, h_gt.1, h_kni.1, h_quad.2]

theorem coll_comp_s1011_dkf_kl_matches_derived :
    (∀ a_s a_d : ℝ, 1 - a_s ≠ 0 → 1 - a_d ≠ 0 →
      coll_comp_s999_dkfOddsRatio a_s - coll_comp_s999_dkfOddsRatio a_d =
        (a_s - a_d) /
          (coll_comp_s995_dkfErrorRate a_s * coll_comp_s995_dkfErrorRate a_d)) ∧
    (dkfDenseKL : ℝ) - (dkfSparseKL : ℝ) = 17 / 100 ∧
    ((dkfDenseKL : ℝ) - (dkfSparseKL : ℝ)) / (dkfDenseKL : ℝ) = 17 / 21 ∧
    (∀ a_s ∈ dkfSparseCodeAccuracy.interval,
      ∀ a_d ∈ dkfDenseNullAccuracy.interval,
        coll_comp_s995_dkfErrorRate a_s + coll_comp_s995_dkfErrorRate a_d ∈
          Set.Icc (77 / 100 : ℝ) (119 / 100)) ∧
    TestablePrediction.isConsistent (alpha := CollectiveSparseCodeTest) := by
  refine ⟨?_,
    by simp [dkfDenseKL, dkfSparseKL]; norm_num,
    by simp [dkfDenseKL, dkfSparseKL]; norm_num,
    ?_, collectiveSparseCodeTest_consistent⟩
  · intro a_s a_d hs hd
    unfold coll_comp_s999_dkfOddsRatio coll_comp_s995_dkfErrorRate
    field_simp [hs, hd]
    ring
  · intro a_s hs a_d hd
    rw [Measurement.interval, Set.mem_Icc] at hs hd
    simp only [dkfSparseCodeAccuracy] at hs
    simp only [dkfDenseNullAccuracy] at hd
    unfold coll_comp_s995_dkfErrorRate
    rw [Set.mem_Icc]
    constructor <;> linarith [hs.1, hs.2, hd.1, hd.2]

theorem coll_comp_s1011_gap_gene_matches_derived :
    (∀ i_hb i_kr i_gt i_kni i_quad : ℝ,
      i_hb + i_kr + i_gt + i_kni - i_quad ≠ 0 →
      1 + coll_comp_s1007_gapGeneEfficiencyToRedundancyRatio i_hb i_kr i_gt i_kni i_quad =
        1 / coll_comp_s999_gapGeneNormalizedRedundancy i_hb i_kr i_gt i_kni i_quad) ∧
    1 + coll_comp_s1007_gapGeneEfficiencyToRedundancyRatio
      (gapGeneHbMI.value : ℝ) (gapGeneKrMI.value : ℝ)
      (gapGeneGtMI.value : ℝ) (gapGeneKniMI.value : ℝ)
      (gapGeneQuadrupletMI.value : ℝ) = 78 / 35 ∧
    (∀ i_hb ∈ gapGeneHbMI.interval,
      ∀ i_kr ∈ gapGeneKrMI.interval,
        ∀ i_gt ∈ gapGeneGtMI.interval,
          ∀ i_kni ∈ gapGeneKniMI.interval,
            ∀ i_quad ∈ gapGeneQuadrupletMI.interval,
              1 + coll_comp_s1007_gapGeneEfficiencyToRedundancyRatio
                i_hb i_kr i_gt i_kni i_quad ∈
                Set.Icc (802 / 387 : ℝ) (758 / 313)) ∧
    TestablePrediction.isConsistent (alpha := CollectiveSparseCodeTest) := by
  have hs1007 := coll_comp_s1007_gap_gene_efficiency_redundancy_ratio_and_reciprocity_matches_derived
  refine ⟨?_, ?_, ?_, collectiveSparseCodeTest_consistent⟩
  · intro i_hb i_kr i_gt i_kni i_quad hred
    unfold coll_comp_s1007_gapGeneEfficiencyToRedundancyRatio
      coll_comp_s999_gapGeneNormalizedRedundancy
    field_simp [hred]
    ring
  · rw [hs1007.2.2.1]; norm_num
  · intro i_hb h_hb i_kr h_kr i_gt h_gt i_kni h_kni i_quad h_quad
    have henc := hs1007.2.2.2 i_hb h_hb i_kr h_kr i_gt h_gt i_kni h_kni i_quad h_quad
    rw [Set.mem_Icc] at henc ⊢
    constructor <;> linarith [henc.1, henc.2]

assert_pure_kernel coll_comp_cas_broadcast_matches_derived
assert_pure_kernel coll_comp_gap_gene_redundancy_matches_derived
assert_pure_kernel coll_comp_w5_min_fraction_and_interval_separation_matches_derived
assert_pure_kernel coll_comp_w5_gap_gene_fractional_redundancy_matches_derived
assert_pure_kernel coll_comp_s987_holevo_delta_invariance_and_dkf_disjoint_matches_derived
assert_pure_kernel coll_comp_s987_gap_gene_interval_redundancy_enclosure_matches_derived
assert_pure_kernel coll_comp_s991_cas_broadcast_scaling_and_dkf_snr_matches_derived
assert_pure_kernel coll_comp_s991_gap_gene_per_gene_redundancy_and_mean_enclosure_matches_derived
assert_pure_kernel coll_comp_s995_cas_composite_redundancy_and_dkf_error_reduction_matches_derived
assert_pure_kernel coll_comp_s995_gap_gene_efficiency_reciprocity_and_anterior_posterior_matches_derived
assert_pure_kernel coll_comp_s999_dkf_predictive_odds_factorization_and_enclosure_matches_derived
assert_pure_kernel coll_comp_s999_gap_gene_normalized_redundancy_partition_and_pair_balance_matches_derived
assert_pure_kernel coll_comp_s1003_dkf_odds_accuracy_involution_and_excess_odds_matches_derived
assert_pure_kernel coll_comp_s1003_gap_gene_efficiency_redundancy_excess_matches_derived
assert_pure_kernel coll_comp_s1007_dkf_diagnostic_odds_multiplier_and_error_odds_duality_matches_derived
assert_pure_kernel coll_comp_s1007_gap_gene_efficiency_redundancy_ratio_and_reciprocity_matches_derived
assert_pure_kernel coll_comp_s1011_dkf_kl_matches_derived
assert_pure_kernel coll_comp_s1011_gap_gene_matches_derived

end PhysProof

namespace PhysProof
assert_no_sorry dkf_sparse_kl_ratio
assert_no_sorry collectiveSparseCodeTest_consistent
assert_no_sorry dkf_falsifies_no_sparse_code
assert_no_sorry cas_model_singleton_plateau_ratio_one
assert_no_sorry cas_model_full_env_ratio_one
assert_no_sorry cas_model_redundancy_47
assert_no_sorry cas_model_redundancy_puchalla_scale
assert_no_sorry gapGene_single_exceeds_on_off_bound
assert_no_sorry gapGene_quadruplet_subadditive_redundancy
assert_no_sorry coll_comp_cas_broadcast_matches_derived
assert_no_sorry coll_comp_gap_gene_redundancy_matches_derived
assert_no_sorry coll_comp_w5_min_fraction_and_interval_separation_matches_derived
assert_no_sorry coll_comp_w5_gap_gene_fractional_redundancy_matches_derived
assert_no_sorry coll_comp_s987_holevo_delta_invariance_and_dkf_disjoint_matches_derived
assert_no_sorry coll_comp_s987_gap_gene_interval_redundancy_enclosure_matches_derived
assert_no_sorry coll_comp_s991_cas_broadcast_scaling_and_dkf_snr_matches_derived
assert_no_sorry coll_comp_s991_gap_gene_per_gene_redundancy_and_mean_enclosure_matches_derived
assert_no_sorry coll_comp_s995_cas_composite_redundancy_and_dkf_error_reduction_matches_derived
assert_no_sorry coll_comp_s995_gap_gene_efficiency_reciprocity_and_anterior_posterior_matches_derived
assert_no_sorry coll_comp_s999_dkf_predictive_odds_factorization_and_enclosure_matches_derived
assert_no_sorry coll_comp_s999_gap_gene_normalized_redundancy_partition_and_pair_balance_matches_derived
assert_no_sorry coll_comp_s1003_dkf_odds_accuracy_involution_and_excess_odds_matches_derived
assert_no_sorry coll_comp_s1003_gap_gene_efficiency_redundancy_excess_matches_derived
assert_no_sorry coll_comp_s1007_dkf_diagnostic_odds_multiplier_and_error_odds_duality_matches_derived
assert_no_sorry coll_comp_s1007_gap_gene_efficiency_redundancy_ratio_and_reciprocity_matches_derived
assert_no_sorry coll_comp_s1011_dkf_kl_matches_derived
assert_no_sorry coll_comp_s1011_gap_gene_matches_derived
assert_pure_kernel coll_comp_cas_broadcast_matches_derived
assert_pure_kernel coll_comp_gap_gene_redundancy_matches_derived
assert_pure_kernel coll_comp_w5_min_fraction_and_interval_separation_matches_derived
assert_pure_kernel coll_comp_w5_gap_gene_fractional_redundancy_matches_derived
assert_pure_kernel coll_comp_s987_holevo_delta_invariance_and_dkf_disjoint_matches_derived
assert_pure_kernel coll_comp_s987_gap_gene_interval_redundancy_enclosure_matches_derived
assert_pure_kernel coll_comp_s991_cas_broadcast_scaling_and_dkf_snr_matches_derived
assert_pure_kernel coll_comp_s991_gap_gene_per_gene_redundancy_and_mean_enclosure_matches_derived
assert_pure_kernel coll_comp_s995_cas_composite_redundancy_and_dkf_error_reduction_matches_derived
assert_pure_kernel coll_comp_s995_gap_gene_efficiency_reciprocity_and_anterior_posterior_matches_derived
assert_pure_kernel coll_comp_s999_dkf_predictive_odds_factorization_and_enclosure_matches_derived
assert_pure_kernel coll_comp_s999_gap_gene_normalized_redundancy_partition_and_pair_balance_matches_derived
assert_pure_kernel coll_comp_s1003_dkf_odds_accuracy_involution_and_excess_odds_matches_derived
assert_pure_kernel coll_comp_s1003_gap_gene_efficiency_redundancy_excess_matches_derived
assert_pure_kernel coll_comp_s1007_dkf_diagnostic_odds_multiplier_and_error_odds_duality_matches_derived
assert_pure_kernel coll_comp_s1007_gap_gene_efficiency_redundancy_ratio_and_reciprocity_matches_derived
assert_pure_kernel coll_comp_s1011_dkf_kl_matches_derived
assert_pure_kernel coll_comp_s1011_gap_gene_matches_derived
end PhysProof
