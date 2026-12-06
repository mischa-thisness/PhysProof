import PhysProof.Physics.Quantum.GHZBipartitionMap
import PhysProof.Validation.QuantumInfo.QuantumDarwinismTest

/-! Six-qubit GHZ — explicit all-cut fidelity bridge — The constructed six-qubit balanced GHZ target excludes every finite mixture of normalized products over nontrivial physical. -/

set_option linter.style.longLine false

open scoped BigOperators

namespace PhysProof

theorem qd_A_excludes_explicit_six_qubit_products {J : Type*} [Fintype J]
    (cuts : J → GHZBipartitionMap.NontrivialCut 6) (weight : J → ℝ)
    (x : ∀ j, GHZBipartitionMap.LeftSpace (cuts j).val)
    (y : ∀ j, GHZBipartitionMap.RightSpace (cuts j).val)
    (hweight : ∀ j, 0 ≤ weight j) (hsum : ∑ j, weight j = 1)
    (hx : ∀ j, ‖x j‖ = 1) (hy : ∀ j, ‖y j‖ = 1) :
    GHZFidelityWitness.ensembleFidelity (GHZBipartitionMap.ghz 6) weight
      (fun j => GHZBipartitionMap.cutProduct (cuts j).val (x j) (y j)) ∉
      qdPhotonicBranchingFidelityA.interval := by
  have hbound := GHZBipartitionMap.ghz_product_ensemble_fidelity_le cuts weight x y
    hweight hsum hx hy
  intro hmem
  have hlo := hmem.1
  norm_num [Measurement.interval, qdPhotonicBranchingFidelityA] at hlo
  linarith

theorem ghz_six_qubit_product_ceiling_matches_derived {J : Type*} [Fintype J]
    (cuts : J → GHZBipartitionMap.NontrivialCut 6) (weight : J → ℝ)
    (x : ∀ j, GHZBipartitionMap.LeftSpace (cuts j).val)
    (y : ∀ j, GHZBipartitionMap.RightSpace (cuts j).val)
    (hweight : ∀ j, 0 ≤ weight j) (hsum : ∑ j, weight j = 1)
    (hx : ∀ j, ‖x j‖ = 1) (hy : ∀ j, ‖y j‖ = 1) :
    GHZFidelityWitness.ensembleFidelity (GHZBipartitionMap.ghz 6) weight
      (fun j => GHZBipartitionMap.cutProduct (cuts j).val (x j) (y j)) ≤ 1 / 2 :=
  GHZBipartitionMap.ghz_product_ensemble_fidelity_le cuts weight x y hweight hsum hx hy

theorem ghz_six_qubit_separation_matches_derived {J : Type*} [Fintype J]
    (cuts : J → GHZBipartitionMap.NontrivialCut 6) (weight : J → ℝ)
    (x : ∀ j, GHZBipartitionMap.LeftSpace (cuts j).val)
    (y : ∀ j, GHZBipartitionMap.RightSpace (cuts j).val)
    (hweight : ∀ j, 0 ≤ weight j) (hsum : ∑ j, weight j = 1)
    (hx : ∀ j, ‖x j‖ = 1) (hy : ∀ j, ‖y j‖ = 1) :
    GHZFidelityWitness.ensembleFidelity (GHZBipartitionMap.ghz 6) weight
      (fun j => GHZBipartitionMap.cutProduct (cuts j).val (x j) (y j)) ∉
      qdPhotonicBranchingFidelityA.interval :=
  qd_A_excludes_explicit_six_qubit_products cuts weight x y hweight hsum hx hy

theorem ghz_bip_w6_six_qubit_branch_saturation_and_gap_matches_derived :
    ‖GHZBipartitionMap.ghz 6‖ = 1 ∧
    (∀ (S : GHZBipartitionMap.NontrivialCut 6) (i : Fin 2),
      GHZFidelityWitness.pureFidelity (GHZBipartitionMap.ghz 6)
        (GHZBipartitionMap.branches (Fin 6) i) = 1 / 2) ∧
    (∀ v ∈ qdPhotonicBranchingFidelityA.interval,
      ∀ (S : GHZBipartitionMap.NontrivialCut 6) (i : Fin 2),
        GHZFidelityWitness.pureFidelity (GHZBipartitionMap.ghz 6)
          (GHZBipartitionMap.branches (Fin 6) i) + 357 / 1000 ≤ v) ∧
    TestablePrediction.isConsistent (alpha := QDPhotonicObjectivityTestA) := by
  refine ⟨GHZBipartitionMap.ghz_norm (by norm_num),
    fun S i => GHZBipartitionMap.ghz_branch_fidelity S i, ?_,
    qdPhotonicObjectivityTestA_consistent⟩
  intro v hv S i
  rw [GHZBipartitionMap.ghz_branch_fidelity S i]
  norm_num [Measurement.interval, qdPhotonicBranchingFidelityA] at hv
  linarith [hv.1]

theorem ghz_bip_w6_six_qubit_not_cut_product_matches_derived :
    GHZFidelityWitness.pureFidelity (GHZBipartitionMap.ghz 6)
      (GHZBipartitionMap.ghz 6) = 1 ∧
    GHZFidelityWitness.pureFidelity (GHZBipartitionMap.ghz 6)
      (GHZBipartitionMap.ghz 6) ∈
      TestablePrediction.theoreticalBound (alpha := QDPhotonicObjectivityTestA) ∧
    (∀ (S : GHZBipartitionMap.NontrivialCut 6),
      ¬ ∃ (x : GHZBipartitionMap.LeftSpace S.val)
          (y : GHZBipartitionMap.RightSpace S.val),
        ‖x‖ = 1 ∧ ‖y‖ = 1 ∧
        GHZBipartitionMap.ghz 6 = GHZBipartitionMap.cutProduct S.val x y) := by
  have hself : GHZFidelityWitness.pureFidelity (GHZBipartitionMap.ghz 6)
      (GHZBipartitionMap.ghz 6) = 1 := by
    simp [GHZFidelityWitness.pureFidelity, inner_self_eq_norm_sq_to_K,
      GHZBipartitionMap.ghz_norm (show 0 < 6 by norm_num)]
  refine ⟨hself, ?_, ?_⟩
  · change GHZFidelityWitness.pureFidelity (GHZBipartitionMap.ghz 6)
      (GHZBipartitionMap.ghz 6) ∈ Set.Icc (1 / 2) 1
    rw [hself, Set.mem_Icc]
    constructor <;> norm_num
  · rintro S ⟨x, y, hx, hy, heq⟩
    have hle := GHZBipartitionMap.ghz_cut_product_fidelity_le S x y hx hy
    rw [← heq, hself] at hle
    norm_num at hle

theorem ghz_bip_w3_six_qubit_mixed_cut_branch_ensemble_matches_derived
    (cuts : Fin 2 → GHZBipartitionMap.NontrivialCut 6)
    (weight : Fin 2 → ℝ) (hsum : ∑ i, weight i = 1) :
    GHZFidelityWitness.ensembleFidelity (GHZBipartitionMap.ghz 6) weight
      (fun i : Fin 2 => GHZBipartitionMap.cutProduct (cuts i).val
        (GHZBipartitionMap.branches {k // k ∈ (cuts i).val} i)
        (GHZBipartitionMap.branches {k // k ∉ (cuts i).val} i)) = 1 / 2 ∧
    GHZFidelityWitness.ensembleFidelity (GHZBipartitionMap.ghz 6) weight
      (fun i : Fin 2 => GHZBipartitionMap.cutProduct (cuts i).val
        (GHZBipartitionMap.branches {k // k ∈ (cuts i).val} i)
        (GHZBipartitionMap.branches {k // k ∉ (cuts i).val} i)) ∈
      TestablePrediction.theoreticalBound (alpha := QDPhotonicObjectivityTestA) ∧
    (qdPhotonicBranchingFidelityA.value : ℝ) -
      GHZFidelityWitness.ensembleFidelity (GHZBipartitionMap.ghz 6) weight
        (fun i : Fin 2 => GHZBipartitionMap.cutProduct (cuts i).val
          (GHZBipartitionMap.branches {k // k ∈ (cuts i).val} i)
          (GHZBipartitionMap.branches {k // k ∉ (cuts i).val} i)) = 359 / 1000 := by
  have hsat : GHZFidelityWitness.ensembleFidelity (GHZBipartitionMap.ghz 6) weight
      (fun i : Fin 2 => GHZBipartitionMap.cutProduct (cuts i).val
        (GHZBipartitionMap.branches {k // k ∈ (cuts i).val} i)
        (GHZBipartitionMap.branches {k // k ∉ (cuts i).val} i)) = 1 / 2 := by
    unfold GHZFidelityWitness.ensembleFidelity
    simp only [GHZBipartitionMap.cutProduct_branch,
      GHZBipartitionMap.ghz_branch_fidelity (cuts 0), ← Finset.sum_mul, hsum, one_mul]
  refine ⟨hsat, ?_, ?_⟩
  · change _ ∈ Set.Icc (1 / 2 : ℝ) 1
    rw [hsat, Set.mem_Icc]
    constructor <;> norm_num
  · rw [hsat]
    norm_num [qdPhotonicBranchingFidelityA]

theorem ghz_bip_w3_cut_product_gap_and_trivial_cut_control_matches_derived
    (S : GHZBipartitionMap.NontrivialCut 6)
    (x : GHZBipartitionMap.LeftSpace S.val)
    (y : GHZBipartitionMap.RightSpace S.val)
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    GHZFidelityWitness.pureFidelity (GHZBipartitionMap.ghz 6)
      (GHZBipartitionMap.cutProduct S.val x y) ≤ 1 / 2 ∧
    (∀ v ∈ qdPhotonicBranchingFidelityA.interval,
      GHZFidelityWitness.pureFidelity (GHZBipartitionMap.ghz 6)
        (GHZBipartitionMap.cutProduct S.val x y) + 357 / 1000 ≤ v) ∧
    GHZBipartitionMap.branches {i : Fin 6 // i ∈ (∅ : Finset (Fin 6))} 0 =
      GHZBipartitionMap.branches {i : Fin 6 // i ∈ (∅ : Finset (Fin 6))} 1 ∧
    (∃ (x₀ : GHZBipartitionMap.LeftSpace (∅ : Finset (Fin 3)))
       (y₀ : GHZBipartitionMap.RightSpace (∅ : Finset (Fin 3))),
      ‖x₀‖ = 1 ∧ ‖y₀‖ = 1 ∧
      GHZBipartitionMap.ghz 3 = GHZBipartitionMap.cutProduct ∅ x₀ y₀ ∧
      GHZFidelityWitness.pureFidelity (GHZBipartitionMap.ghz 3)
        (GHZBipartitionMap.cutProduct ∅ x₀ y₀) = 1) := by
  have hle := GHZBipartitionMap.ghz_cut_product_fidelity_le S x y hx hy
  refine ⟨hle, ?_, GHZBipartitionMap.empty_side_branches_coincide 6,
    GHZBipartitionMap.empty_cut_product_control⟩
  intro v hv
  norm_num [Measurement.interval, qdPhotonicBranchingFidelityA] at hv
  linarith [hle, hv.1]

theorem ghz_bip_w15_three_qubit_saturation_and_setting_a_excess_matches_derived :
    GHZFidelityWitness.pureFidelity (GHZBipartitionMap.ghz 3) (GHZBipartitionMap.ghz 3) = 1 ∧
    GHZFidelityWitness.ensembleFidelity (GHZBipartitionMap.ghz 3) (fun _ : Fin 2 => 1 / 2)
      (fun j : Fin 2 => GHZBipartitionMap.cutProduct (GHZBipartitionMap.exampleCuts j).val
        (GHZBipartitionMap.branches {i // i ∈ (GHZBipartitionMap.exampleCuts j).val} j)
        (GHZBipartitionMap.branches {i // i ∉ (GHZBipartitionMap.exampleCuts j).val} j)) = 1 / 2 ∧
    (∀ S : GHZBipartitionMap.NontrivialCut 3,
      ¬ ∃ (x : GHZBipartitionMap.LeftSpace S.val)
          (y : GHZBipartitionMap.RightSpace S.val),
        ‖x‖ = 1 ∧ ‖y‖ = 1 ∧
        GHZBipartitionMap.ghz 3 = GHZBipartitionMap.cutProduct S.val x y) ∧
    ((qdPhotonicBranchingFidelityA.value : ℝ) - qdPhotonicBranchingFidelityA.uncertainty) -
      1 / 2 = 357 / 1000 ∧
    ((qdPhotonicBranchingFidelityA.value : ℝ) + qdPhotonicBranchingFidelityA.uncertainty) -
      1 / 2 = 361 / 1000 ∧
    qdPhotonicBranchingFidelityA.consistentWith (Set.Icc (857 / 1000 : ℝ) (861 / 1000)) ∧
    TestablePrediction.isConsistent (alpha := QDPhotonicObjectivityTestA) := by
  refine ⟨GHZBipartitionMap.three_qubit_self_fidelity,
    GHZBipartitionMap.three_qubit_mixture_saturates.2.2.2,
    GHZBipartitionMap.three_qubit_not_product, ?_, ?_, ?_,
    qdPhotonicObjectivityTestA_consistent⟩
  · norm_num [qdPhotonicBranchingFidelityA]
  · norm_num [qdPhotonicBranchingFidelityA]
  · rw [Measurement.consistentWith_Icc_iff]
    norm_num [qdPhotonicBranchingFidelityA]

theorem ghz_bip_w15_cut_isometry_norm_and_setting_ab_gap_matches_derived :
    (∀ S : Finset (Fin 6), ‖GHZBipartitionMap.cutIsometry S (GHZBipartitionMap.ghz 6)‖ = 1) ∧
    (∀ (S : Finset (Fin 6)) (x : GHZBipartitionMap.LeftSpace S)
       (y : GHZBipartitionMap.RightSpace S),
      ‖x‖ = 1 → ‖y‖ = 1 → ‖GHZBipartitionMap.cutProduct S x y‖ = 1) ∧
    (qdPhotonicBranchingFidelityA.value : ℝ) -
      (qdPhotonicBranchingFidelityB.value : ℝ) = 156 / 1000 ∧
    qdPhotonicBranchingFidelityB.consistentWith (Set.Icc (699 / 1000 : ℝ) (707 / 1000)) ∧
    TestablePrediction.isConsistent (alpha := QDPhotonicObjectivityTestA) ∧
    TestablePrediction.isConsistent (alpha := QDPhotonicObjectivityTestB) := by
  refine ⟨?_, fun S x y hx hy => GHZBipartitionMap.cutProduct_norm S x y hx hy,
    ?_, ?_, qdPhotonicObjectivityTestA_consistent, qdPhotonicObjectivityTestB_consistent⟩
  · intro S
    rw [(GHZBipartitionMap.cutIsometry S).norm_map]
    exact GHZBipartitionMap.ghz_norm (by norm_num)
  · norm_num [qdPhotonicBranchingFidelityA, qdPhotonicBranchingFidelityB]
  · rw [Measurement.consistentWith_Icc_iff]
    norm_num [qdPhotonicBranchingFidelityB]

example : ‖GHZBipartitionMap.ghz 6‖ = 1 := GHZBipartitionMap.ghz_norm (by norm_num)

theorem ghz_bip_w18_branch_sum_unity_and_setting_a_interval_span_matches_derived :
    (∀ S : GHZBipartitionMap.NontrivialCut 6,
      GHZFidelityWitness.pureFidelity (GHZBipartitionMap.ghz 6)
        (GHZBipartitionMap.branches (Fin 6) 0) +
      GHZFidelityWitness.pureFidelity (GHZBipartitionMap.ghz 6)
        (GHZBipartitionMap.branches (Fin 6) 1) =
      GHZFidelityWitness.pureFidelity (GHZBipartitionMap.ghz 6)
        (GHZBipartitionMap.ghz 6)) ∧
    (∀ S : GHZBipartitionMap.NontrivialCut 6,
      GHZBipartitionMap.cutProduct S.val
        (GHZBipartitionMap.branches {k // k ∈ S.val} 0)
        (GHZBipartitionMap.branches {k // k ∉ S.val} 0) =
        GHZBipartitionMap.branches (Fin 6) 0 ∧
      GHZBipartitionMap.cutProduct S.val
        (GHZBipartitionMap.branches {k // k ∈ S.val} 1)
        (GHZBipartitionMap.branches {k // k ∉ S.val} 1) =
        GHZBipartitionMap.branches (Fin 6) 1) ∧
    ((qdPhotonicBranchingFidelityA.value : ℝ) + qdPhotonicBranchingFidelityA.uncertainty) -
      ((qdPhotonicBranchingFidelityA.value : ℝ) - qdPhotonicBranchingFidelityA.uncertainty) =
      4 / 1000 ∧
    qdPhotonicBranchingFidelityA.consistentWith (Set.Icc (857 / 1000 : ℝ) (861 / 1000)) ∧
    TestablePrediction.isConsistent (alpha := QDPhotonicObjectivityTestA) := by
  refine ⟨?_, fun S => ⟨GHZBipartitionMap.cutProduct_branch S.val 0,
    GHZBipartitionMap.cutProduct_branch S.val 1⟩, ?_, ?_,
    qdPhotonicObjectivityTestA_consistent⟩
  · intro S
    rw [GHZBipartitionMap.ghz_branch_fidelity S 0,
        GHZBipartitionMap.ghz_branch_fidelity S 1,
        ghz_bip_w6_six_qubit_not_cut_product_matches_derived.1]
    norm_num
  · norm_num [qdPhotonicBranchingFidelityA]
  · rw [Measurement.consistentWith_Icc_iff]
    norm_num [qdPhotonicBranchingFidelityA]

theorem ghz_bip_w18_cut_ensemble_headroom_and_setting_b_margin_matches_derived
    {J : Type*} [Fintype J]
    (cuts : J → GHZBipartitionMap.NontrivialCut 6) (weight : J → ℝ)
    (x : ∀ j, GHZBipartitionMap.LeftSpace (cuts j).val)
    (y : ∀ j, GHZBipartitionMap.RightSpace (cuts j).val)
    (hweight : ∀ j, 0 ≤ weight j) (hsum : ∑ j, weight j = 1)
    (hx : ∀ j, ‖x j‖ = 1) (hy : ∀ j, ‖y j‖ = 1) :
    (359 / 1000 : ℝ) ≤
      (qdPhotonicBranchingFidelityA.value : ℝ) -
        GHZFidelityWitness.ensembleFidelity (GHZBipartitionMap.ghz 6) weight
          (fun j => GHZBipartitionMap.cutProduct (cuts j).val (x j) (y j)) ∧
    (203 / 1000 : ℝ) ≤
      (qdPhotonicBranchingFidelityB.value : ℝ) -
        GHZFidelityWitness.ensembleFidelity (GHZBipartitionMap.ghz 6) weight
          (fun j => GHZBipartitionMap.cutProduct (cuts j).val (x j) (y j)) ∧
    (1 / 2 : ℝ) ≤
      1 - GHZFidelityWitness.ensembleFidelity (GHZBipartitionMap.ghz 6) weight
        (fun j => GHZBipartitionMap.cutProduct (cuts j).val (x j) (y j)) ∧
    qdPhotonicBranchingFidelityB.consistentWith (Set.Icc (699 / 1000 : ℝ) (707 / 1000)) ∧
    TestablePrediction.isConsistent (alpha := QDPhotonicObjectivityTestB) := by
  have hle := GHZBipartitionMap.ghz_product_ensemble_fidelity_le cuts weight x y
    hweight hsum hx hy
  refine ⟨?_, ?_, by linarith [hle], ?_, qdPhotonicObjectivityTestB_consistent⟩
  · norm_num [qdPhotonicBranchingFidelityA]
    linarith [hle]
  · norm_num [qdPhotonicBranchingFidelityB]
    linarith [hle]
  · rw [Measurement.consistentWith_Icc_iff]
    norm_num [qdPhotonicBranchingFidelityB]

theorem ghz_bip_w22_three_vs_six_qubit_self_and_branch_fidelities_matches_derived
    (S : GHZBipartitionMap.NontrivialCut 6) :
    GHZFidelityWitness.pureFidelity (GHZBipartitionMap.ghz 3) (GHZBipartitionMap.ghz 3) =
      GHZFidelityWitness.pureFidelity (GHZBipartitionMap.ghz 6) (GHZBipartitionMap.ghz 6) ∧
    GHZFidelityWitness.pureFidelity (GHZBipartitionMap.ghz 6)
        (GHZBipartitionMap.cutProduct S.val
          (GHZBipartitionMap.branches {k // k ∈ S.val} 0)
          (GHZBipartitionMap.branches {k // k ∉ S.val} 0)) -
      GHZFidelityWitness.pureFidelity (GHZBipartitionMap.ghz 6)
        (GHZBipartitionMap.cutProduct S.val
          (GHZBipartitionMap.branches {k // k ∈ S.val} 1)
          (GHZBipartitionMap.branches {k // k ∉ S.val} 1)) = 0 ∧
    GHZFidelityWitness.pureFidelity (GHZBipartitionMap.ghz 3) (GHZBipartitionMap.ghz 3) -
      (GHZFidelityWitness.pureFidelity (GHZBipartitionMap.ghz 6)
        (GHZBipartitionMap.branches (Fin 6) 0) +
       GHZFidelityWitness.pureFidelity (GHZBipartitionMap.ghz 6)
        (GHZBipartitionMap.branches (Fin 6) 1)) = 0 ∧
    qdPhotonicBranchingFidelityA.consistentWith (Set.Icc (857 / 1000 : ℝ) (861 / 1000)) ∧
    TestablePrediction.isConsistent (alpha := QDPhotonicObjectivityTestA) := by
  refine ⟨?_, ?_, ?_, ?_, qdPhotonicObjectivityTestA_consistent⟩
  · rw [GHZBipartitionMap.three_qubit_self_fidelity,
        ghz_bip_w6_six_qubit_not_cut_product_matches_derived.1]
  · rw [GHZBipartitionMap.cutProduct_branch S.val 0,
        GHZBipartitionMap.cutProduct_branch S.val 1,
        GHZBipartitionMap.ghz_branch_fidelity S 0,
        GHZBipartitionMap.ghz_branch_fidelity S 1]
    norm_num
  · rw [GHZBipartitionMap.three_qubit_self_fidelity,
        GHZBipartitionMap.ghz_branch_fidelity S 0,
        GHZBipartitionMap.ghz_branch_fidelity S 1]
    norm_num
  · rw [Measurement.consistentWith_Icc_iff]
    norm_num [qdPhotonicBranchingFidelityA]

theorem ghz_bip_w22_cut_product_ceiling_and_setting_ab_mean_excess_matches_derived
    (S : GHZBipartitionMap.NontrivialCut 6)
    (x : GHZBipartitionMap.LeftSpace S.val)
    (y : GHZBipartitionMap.RightSpace S.val)
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    GHZFidelityWitness.pureFidelity (GHZBipartitionMap.ghz 6)
      (GHZBipartitionMap.cutProduct S.val x y) ≤ 1 / 2 ∧
    (281 / 1000 : ℝ) ≤
      ((qdPhotonicBranchingFidelityA.value : ℝ) +
        (qdPhotonicBranchingFidelityB.value : ℝ)) / 2 -
        GHZFidelityWitness.pureFidelity (GHZBipartitionMap.ghz 6)
          (GHZBipartitionMap.cutProduct S.val x y) ∧
    (qdPhotonicPointerCoherenceB.value : ℝ) - (qdPhotonicPointerCoherenceA.value : ℝ) =
      19 / 1000 ∧
    qdPhotonicPointerCoherenceB.consistentWith (Set.Icc (14 / 1000 : ℝ) (26 / 1000)) ∧
    TestablePrediction.isConsistent (alpha := QDPhotonicObjectivityTestB) := by
  have hle := GHZBipartitionMap.ghz_cut_product_fidelity_le S x y hx hy
  refine ⟨hle, ?_, ?_, ?_, qdPhotonicObjectivityTestB_consistent⟩
  · norm_num [qdPhotonicBranchingFidelityA, qdPhotonicBranchingFidelityB]
    linarith [hle]
  · norm_num [qdPhotonicPointerCoherenceA, qdPhotonicPointerCoherenceB]
  · rw [Measurement.consistentWith_Icc_iff]
    norm_num [qdPhotonicPointerCoherenceB]

theorem ghz_bip_w26_cut_ensemble_mean_excess_and_setting_b_interval_span_matches_derived
    {J : Type*} [Fintype J]
    (cuts : J → GHZBipartitionMap.NontrivialCut 6) (weight : J → ℝ)
    (x : ∀ j, GHZBipartitionMap.LeftSpace (cuts j).val)
    (y : ∀ j, GHZBipartitionMap.RightSpace (cuts j).val)
    (hweight : ∀ j, 0 ≤ weight j) (hsum : ∑ j, weight j = 1)
    (hx : ∀ j, ‖x j‖ = 1) (hy : ∀ j, ‖y j‖ = 1) :
    (281 / 1000 : ℝ) ≤
      ((qdPhotonicBranchingFidelityA.value : ℝ) +
        (qdPhotonicBranchingFidelityB.value : ℝ)) / 2 -
        GHZFidelityWitness.ensembleFidelity (GHZBipartitionMap.ghz 6) weight
          (fun j => GHZBipartitionMap.cutProduct (cuts j).val (x j) (y j)) ∧
    (199 / 1000 : ℝ) ≤
      ((qdPhotonicBranchingFidelityB.value : ℝ) - qdPhotonicBranchingFidelityB.uncertainty) -
        GHZFidelityWitness.ensembleFidelity (GHZBipartitionMap.ghz 6) weight
          (fun j => GHZBipartitionMap.cutProduct (cuts j).val (x j) (y j)) ∧
    ((qdPhotonicBranchingFidelityB.value : ℝ) + qdPhotonicBranchingFidelityB.uncertainty) -
      ((qdPhotonicBranchingFidelityB.value : ℝ) - qdPhotonicBranchingFidelityB.uncertainty) =
      8 / 1000 ∧
    qdPhotonicBranchingFidelityB.consistentWith (Set.Icc (699 / 1000 : ℝ) (707 / 1000)) ∧
    TestablePrediction.isConsistent (alpha := QDPhotonicObjectivityTestB) := by
  have hle := GHZBipartitionMap.ghz_product_ensemble_fidelity_le cuts weight x y
    hweight hsum hx hy
  refine ⟨?_, ?_, ?_, ?_, qdPhotonicObjectivityTestB_consistent⟩
  · norm_num [qdPhotonicBranchingFidelityA, qdPhotonicBranchingFidelityB]
    linarith [hle]
  · norm_num [qdPhotonicBranchingFidelityB]
    linarith [hle]
  · norm_num [qdPhotonicBranchingFidelityB]
  · rw [Measurement.consistentWith_Icc_iff]
    norm_num [qdPhotonicBranchingFidelityB]

theorem ghz_bip_w26_cut_product_headroom_and_setting_a_lower_excess_matches_derived
    (S : GHZBipartitionMap.NontrivialCut 6)
    (x : GHZBipartitionMap.LeftSpace S.val)
    (y : GHZBipartitionMap.RightSpace S.val)
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    (1 / 2 : ℝ) ≤
      GHZFidelityWitness.pureFidelity (GHZBipartitionMap.ghz 6) (GHZBipartitionMap.ghz 6) -
        GHZFidelityWitness.pureFidelity (GHZBipartitionMap.ghz 6)
          (GHZBipartitionMap.cutProduct S.val x y) ∧
    (357 / 1000 : ℝ) ≤
      ((qdPhotonicBranchingFidelityA.value : ℝ) - qdPhotonicBranchingFidelityA.uncertainty) -
        GHZFidelityWitness.pureFidelity (GHZBipartitionMap.ghz 6)
          (GHZBipartitionMap.cutProduct S.val x y) ∧
    (qdPhotonicBranchingFidelityA.value : ℝ) - (qdPhotonicBranchingFidelityB.value : ℝ) =
      156 / 1000 ∧
    qdPhotonicBranchingFidelityA.consistentWith (Set.Icc (857 / 1000 : ℝ) (861 / 1000)) ∧
    TestablePrediction.isConsistent (alpha := QDPhotonicObjectivityTestA) := by
  have hle := GHZBipartitionMap.ghz_cut_product_fidelity_le S x y hx hy
  have hself := ghz_bip_w6_six_qubit_not_cut_product_matches_derived.1
  refine ⟨by linarith [hle, hself], ?_, ?_, ?_, qdPhotonicObjectivityTestA_consistent⟩
  · norm_num [qdPhotonicBranchingFidelityA]
    linarith [hle]
  · norm_num [qdPhotonicBranchingFidelityA, qdPhotonicBranchingFidelityB]
  · rw [Measurement.consistentWith_Icc_iff]
    norm_num [qdPhotonicBranchingFidelityA]

theorem ghz_bip_w30_cut_ensemble_setting_a_lower_excess_and_coherence_spans_matches_derived
    {J : Type*} [Fintype J]
    (cuts : J → GHZBipartitionMap.NontrivialCut 6) (weight : J → ℝ)
    (x : ∀ j, GHZBipartitionMap.LeftSpace (cuts j).val)
    (y : ∀ j, GHZBipartitionMap.RightSpace (cuts j).val)
    (hweight : ∀ j, 0 ≤ weight j) (hsum : ∑ j, weight j = 1)
    (hx : ∀ j, ‖x j‖ = 1) (hy : ∀ j, ‖y j‖ = 1) :
    (357 / 1000 : ℝ) ≤
      ((qdPhotonicBranchingFidelityA.value : ℝ) - qdPhotonicBranchingFidelityA.uncertainty) -
        GHZFidelityWitness.ensembleFidelity (GHZBipartitionMap.ghz 6) weight
          (fun j => GHZBipartitionMap.cutProduct (cuts j).val (x j) (y j)) ∧
    ((qdPhotonicPointerCoherenceA.value : ℝ) + qdPhotonicPointerCoherenceA.uncertainty) -
      ((qdPhotonicPointerCoherenceA.value : ℝ) - qdPhotonicPointerCoherenceA.uncertainty) =
      8 / 1000 ∧
    ((qdPhotonicPointerCoherenceB.value : ℝ) + qdPhotonicPointerCoherenceB.uncertainty) -
      ((qdPhotonicPointerCoherenceB.value : ℝ) - qdPhotonicPointerCoherenceB.uncertainty) =
      12 / 1000 ∧
    qdPhotonicBranchingFidelityA.consistentWith (Set.Icc (857 / 1000 : ℝ) (861 / 1000)) ∧
    TestablePrediction.isConsistent (alpha := QDPhotonicObjectivityTestA) := by
  have hle := GHZBipartitionMap.ghz_product_ensemble_fidelity_le cuts weight x y
    hweight hsum hx hy
  refine ⟨?_, ?_, ?_, ?_, qdPhotonicObjectivityTestA_consistent⟩
  · norm_num [qdPhotonicBranchingFidelityA]
    linarith [hle]
  · norm_num [qdPhotonicPointerCoherenceA]
  · norm_num [qdPhotonicPointerCoherenceB]
  · rw [Measurement.consistentWith_Icc_iff]
    norm_num [qdPhotonicBranchingFidelityA]

theorem ghz_bip_w30_branch_self_fidelity_deficits_and_setting_b_lower_excess_matches_derived
    (S : GHZBipartitionMap.NontrivialCut 6)
    (x : GHZBipartitionMap.LeftSpace S.val)
    (y : GHZBipartitionMap.RightSpace S.val)
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    GHZFidelityWitness.pureFidelity (GHZBipartitionMap.ghz 6) (GHZBipartitionMap.ghz 6) -
      GHZFidelityWitness.pureFidelity (GHZBipartitionMap.ghz 6)
        (GHZBipartitionMap.branches (Fin 6) 0) = 1 / 2 ∧
    GHZFidelityWitness.pureFidelity (GHZBipartitionMap.ghz 6) (GHZBipartitionMap.ghz 6) -
      GHZFidelityWitness.pureFidelity (GHZBipartitionMap.ghz 6)
        (GHZBipartitionMap.branches (Fin 6) 1) = 1 / 2 ∧
    (199 / 1000 : ℝ) ≤
      ((qdPhotonicBranchingFidelityB.value : ℝ) - qdPhotonicBranchingFidelityB.uncertainty) -
        GHZFidelityWitness.pureFidelity (GHZBipartitionMap.ghz 6)
          (GHZBipartitionMap.cutProduct S.val x y) ∧
    qdPhotonicBranchingFidelityB.consistentWith (Set.Icc (699 / 1000 : ℝ) (707 / 1000)) ∧
    TestablePrediction.isConsistent (alpha := QDPhotonicObjectivityTestB) := by
  have hle := GHZBipartitionMap.ghz_cut_product_fidelity_le S x y hx hy
  have hself := ghz_bip_w6_six_qubit_not_cut_product_matches_derived.1
  refine ⟨?_, ?_, ?_, ?_, qdPhotonicObjectivityTestB_consistent⟩
  · rw [hself, GHZBipartitionMap.ghz_branch_fidelity S 0]
    norm_num
  · rw [hself, GHZBipartitionMap.ghz_branch_fidelity S 1]
    norm_num
  · norm_num [qdPhotonicBranchingFidelityB]
    linarith [hle]
  · rw [Measurement.consistentWith_Icc_iff]
    norm_num [qdPhotonicBranchingFidelityB]

theorem ghz_w34_ensemble_upper_matches_derived
    {J : Type*} [Fintype J]
    (cuts : J → GHZBipartitionMap.NontrivialCut 6) (weight : J → ℝ)
    (x : ∀ j, GHZBipartitionMap.LeftSpace (cuts j).val)
    (y : ∀ j, GHZBipartitionMap.RightSpace (cuts j).val)
    (hweight : ∀ j, 0 ≤ weight j) (hsum : ∑ j, weight j = 1)
    (hx : ∀ j, ‖x j‖ = 1) (hy : ∀ j, ‖y j‖ = 1) :
    (361 / 1000 : ℝ) ≤
      ((qdPhotonicBranchingFidelityA.value : ℝ) + qdPhotonicBranchingFidelityA.uncertainty) -
        GHZFidelityWitness.ensembleFidelity (GHZBipartitionMap.ghz 6) weight
          (fun j => GHZBipartitionMap.cutProduct (cuts j).val (x j) (y j)) ∧
    (207 / 1000 : ℝ) ≤
      ((qdPhotonicBranchingFidelityB.value : ℝ) + qdPhotonicBranchingFidelityB.uncertainty) -
        GHZFidelityWitness.ensembleFidelity (GHZBipartitionMap.ghz 6) weight
          (fun j => GHZBipartitionMap.cutProduct (cuts j).val (x j) (y j)) ∧
    (qdPhotonicBranchingFidelityA.value : ℝ) + (qdPhotonicBranchingFidelityB.value : ℝ) =
      1562 / 1000 ∧
    qdPhotonicBranchingFidelityA.consistentWith (Set.Icc (857 / 1000 : ℝ) (861 / 1000)) ∧
    TestablePrediction.isConsistent (alpha := QDPhotonicObjectivityTestA) := by
  have hle := GHZBipartitionMap.ghz_product_ensemble_fidelity_le cuts weight x y
    hweight hsum hx hy
  refine ⟨?_, ?_, ?_, ?_, qdPhotonicObjectivityTestA_consistent⟩
  · norm_num [qdPhotonicBranchingFidelityA]
    linarith [hle]
  · norm_num [qdPhotonicBranchingFidelityB]
    linarith [hle]
  · norm_num [qdPhotonicBranchingFidelityA, qdPhotonicBranchingFidelityB]
  · rw [Measurement.consistentWith_Icc_iff]
    norm_num [qdPhotonicBranchingFidelityA]

theorem ghz_w34_prod_b_upper_matches_derived
    (S : GHZBipartitionMap.NontrivialCut 6)
    (x : GHZBipartitionMap.LeftSpace S.val)
    (y : GHZBipartitionMap.RightSpace S.val)
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    GHZFidelityWitness.pureFidelity (GHZBipartitionMap.ghz 3) (GHZBipartitionMap.ghz 3) -
      GHZFidelityWitness.pureFidelity (GHZBipartitionMap.ghz 6)
        (GHZBipartitionMap.branches (Fin 6) 0) = 1 / 2 ∧
    GHZFidelityWitness.pureFidelity (GHZBipartitionMap.ghz 3) (GHZBipartitionMap.ghz 3) -
      GHZFidelityWitness.pureFidelity (GHZBipartitionMap.ghz 6)
        (GHZBipartitionMap.branches (Fin 6) 1) = 1 / 2 ∧
    (207 / 1000 : ℝ) ≤
      ((qdPhotonicBranchingFidelityB.value : ℝ) + qdPhotonicBranchingFidelityB.uncertainty) -
        GHZFidelityWitness.pureFidelity (GHZBipartitionMap.ghz 6)
          (GHZBipartitionMap.cutProduct S.val x y) ∧
    qdPhotonicBranchingFidelityB.consistentWith (Set.Icc (699 / 1000 : ℝ) (707 / 1000)) ∧
    TestablePrediction.isConsistent (alpha := QDPhotonicObjectivityTestB) := by
  have hle := GHZBipartitionMap.ghz_cut_product_fidelity_le S x y hx hy
  refine ⟨?_, ?_, ?_, ?_, qdPhotonicObjectivityTestB_consistent⟩
  · rw [GHZBipartitionMap.three_qubit_self_fidelity, GHZBipartitionMap.ghz_branch_fidelity S 0]
    norm_num
  · rw [GHZBipartitionMap.three_qubit_self_fidelity, GHZBipartitionMap.ghz_branch_fidelity S 1]
    norm_num
  · norm_num [qdPhotonicBranchingFidelityB]
    linarith [hle]
  · rw [Measurement.consistentWith_Icc_iff]
    norm_num [qdPhotonicBranchingFidelityB]

assert_pure_kernel qd_A_excludes_explicit_six_qubit_products
assert_pure_kernel ghz_six_qubit_product_ceiling_matches_derived
assert_pure_kernel ghz_six_qubit_separation_matches_derived
assert_pure_kernel ghz_bip_w6_six_qubit_branch_saturation_and_gap_matches_derived
assert_pure_kernel ghz_bip_w6_six_qubit_not_cut_product_matches_derived
assert_pure_kernel ghz_bip_w3_six_qubit_mixed_cut_branch_ensemble_matches_derived
assert_pure_kernel ghz_bip_w3_cut_product_gap_and_trivial_cut_control_matches_derived
assert_pure_kernel ghz_bip_w15_three_qubit_saturation_and_setting_a_excess_matches_derived
assert_pure_kernel ghz_bip_w15_cut_isometry_norm_and_setting_ab_gap_matches_derived
assert_pure_kernel ghz_bip_w18_branch_sum_unity_and_setting_a_interval_span_matches_derived
assert_pure_kernel ghz_bip_w18_cut_ensemble_headroom_and_setting_b_margin_matches_derived
assert_pure_kernel ghz_bip_w22_three_vs_six_qubit_self_and_branch_fidelities_matches_derived
assert_pure_kernel ghz_bip_w22_cut_product_ceiling_and_setting_ab_mean_excess_matches_derived
assert_pure_kernel ghz_bip_w26_cut_ensemble_mean_excess_and_setting_b_interval_span_matches_derived
assert_pure_kernel ghz_bip_w26_cut_product_headroom_and_setting_a_lower_excess_matches_derived
assert_pure_kernel ghz_bip_w30_cut_ensemble_setting_a_lower_excess_and_coherence_spans_matches_derived
assert_pure_kernel ghz_bip_w30_branch_self_fidelity_deficits_and_setting_b_lower_excess_matches_derived
assert_pure_kernel ghz_w34_ensemble_upper_matches_derived
assert_pure_kernel ghz_w34_prod_b_upper_matches_derived

end PhysProof
