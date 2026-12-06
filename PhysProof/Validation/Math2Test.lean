import PhysProof.Validation.Measurement
import Mathlib.Combinatorics.Enumerative.Catalan.Tree
import Mathlib.Combinatorics.Enumerative.Bell
import Mathlib.Util.AssertNoSorry
import PhysProof.Util.AssertPureKernel

/-! Math 2.0 Validation (ETP and IGP24 population counts) — The two population counts behind slides 13–15 of Tao's Math 2.0 lecture. -/

set_option linter.style.longLine false

namespace PhysProof

def etp_equational_laws : Measurement where
  experimentName := "Equational Theories Project: equational laws on magmas"
  source := "Bolan et al., The Equational Theories Project (2025), abstract"
  doi := "10.48550/arXiv.2512.07087"
  year := 2025
  value := 4694
  uncertainty := 0
  uncertainty_nonneg := by norm_num
  dimension := Dimension.dimensionless

def etp_implication_edges : Measurement where
  experimentName := "Equational Theories Project: implication-graph edges determined"
  source := "Bolan et al., The Equational Theories Project (2025), abstract"
  doi := "10.48550/arXiv.2512.07087"
  year := 2025
  value := 22028942
  uncertainty := 0
  uncertainty_nonneg := by norm_num
  dimension := Dimension.dimensionless

def igp24_transitive_groups_degree24 : Measurement where
  experimentName := "Transitive permutation groups of degree 24 (up to conjugacy)"
  source := "OEIS A002106 (sequence data, n = 24); classification cited as Hulpke, Constructing transitive permutation groups (2005)"
  doi := "10.1016/j.jsc.2004.08.002"
  year := 2005
  value := 25000
  uncertainty := 0
  uncertainty_nonneg := by norm_num
  dimension := Dimension.dimensionless

theorem etp_edges_are_ordered_pairs :
    etp_equational_laws.value * (etp_equational_laws.value - 1) = etp_implication_edges.value := by
  norm_num [etp_equational_laws, etp_implication_edges]

theorem etp_over_22_million : (22000000 : ℚ) < etp_implication_edges.value := by
  norm_num [etp_implication_edges]

theorem igp24_count_matches_slide : igp24_transitive_groups_degree24.value = 25000 := rfl

def etp_enumerated_laws_by_order : List ℕ := [2, 5, 39, 364, 4284, 57882]

theorem etp_enumeration_reproduces_law_count :
    (((etp_enumerated_laws_by_order.take 5).sum : ℕ) : ℚ) = etp_equational_laws.value := by
  simp [etp_enumerated_laws_by_order, etp_equational_laws]

theorem etp_order_five_closed_form :
    etp_enumerated_laws_by_order[5] = catalan 6 * Nat.bell 7 / 2 := by
  rw [catalan_eq_centralBinom_div]
  norm_num [etp_enumerated_laws_by_order, Nat.bell_succ, ← Nat.range_succ_eq_Iic,
    Finset.sum_range_succ, Nat.choose, Nat.centralBinom]

theorem tao_order_five_estimate :
    etp_enumerated_laws_by_order[5] * (etp_enumerated_laws_by_order[5] - 1) = 3350268042 ∧
      etp_enumerated_laws_by_order.sum * (etp_enumerated_laws_by_order.sum - 1) = 3915693200 := by
  decide

theorem tao_pairs_estimate :
    etp_enumerated_laws_by_order[4].choose 2 * etp_enumerated_laws_by_order[4] = 39302212824 ∧
      etp_enumerated_laws_by_order[4].choose 2 * (etp_enumerated_laws_by_order.take 5).sum =
        43063629084 ∧
      (etp_enumerated_laws_by_order.take 5).sum.choose 2 * (etp_enumerated_laws_by_order.take 5).sum =
        51701926874 := by
  simp [etp_enumerated_laws_by_order, Nat.choose_two_right]

theorem math2_val_etp_graph_matches_derived :
    etp_equational_laws.value * (etp_equational_laws.value - 1) = etp_implication_edges.value ∧
    (22000000 : ℚ) < etp_implication_edges.value ∧
    (((etp_enumerated_laws_by_order.take 5).sum : ℕ) : ℚ) = etp_equational_laws.value :=
  ⟨etp_edges_are_ordered_pairs,
   etp_over_22_million,
   etp_enumeration_reproduces_law_count⟩

theorem math2_val_order_five_catalan_bell_matches_derived :
    etp_enumerated_laws_by_order[5] = catalan 6 * Nat.bell 7 / 2 ∧
    (etp_enumerated_laws_by_order[5] * (etp_enumerated_laws_by_order[5] - 1) = 3350268042 ∧
     etp_enumerated_laws_by_order.sum * (etp_enumerated_laws_by_order.sum - 1) = 3915693200) ∧
    (etp_enumerated_laws_by_order[4].choose 2 * etp_enumerated_laws_by_order[4] = 39302212824 ∧
     etp_enumerated_laws_by_order[4].choose 2 * (etp_enumerated_laws_by_order.take 5).sum =
       43063629084 ∧
     (etp_enumerated_laws_by_order.take 5).sum.choose 2 * (etp_enumerated_laws_by_order.take 5).sum =
       51701926874) :=
  ⟨etp_order_five_closed_form, tao_order_five_estimate, tao_pairs_estimate⟩

def math2_w5_odd_order_closed_form (n : ℕ) : ℕ :=
  catalan (n + 1) * Nat.bell (n + 2) / 2

def math2_w5_directed_edges (n : ℚ) : ℚ :=
  n * (n - 1)

theorem math2_w5_odd_order_catalan_bell_matches_derived :
    etp_enumerated_laws_by_order[1] = math2_w5_odd_order_closed_form 1 ∧
    etp_enumerated_laws_by_order[3] = math2_w5_odd_order_closed_form 3 ∧
    etp_enumerated_laws_by_order[5] = math2_w5_odd_order_closed_form 5 ∧
    etp_enumerated_laws_by_order.sum = 62576 := by
  refine ⟨?_, ?_, etp_order_five_closed_form, rfl⟩
  · unfold math2_w5_odd_order_closed_form
    have hc : catalan 2 = 2 := by rw [catalan_eq_centralBinom_div]; decide
    have hb : Nat.bell 3 = 5 := by norm_num [Nat.bell_succ, ← Nat.range_succ_eq_Iic, Finset.sum_range_succ, Nat.choose]
    rw [hc, hb]
    rfl
  · unfold math2_w5_odd_order_closed_form
    have hc : catalan 4 = 14 := by rw [catalan_eq_centralBinom_div]; decide
    have hb : Nat.bell 5 = 52 := by norm_num [Nat.bell_succ, ← Nat.range_succ_eq_Iic, Finset.sum_range_succ, Nat.choose]
    rw [hc, hb]
    rfl

theorem math2_w5_population_bounds_and_igp24_matches_derived :
    math2_w5_directed_edges etp_equational_laws.value = etp_implication_edges.value ∧
    (22000000 : ℚ) < etp_implication_edges.value ∧
    igp24_transitive_groups_degree24.value = 25000 ∧
    (3350000000 < etp_enumerated_laws_by_order[5] * (etp_enumerated_laws_by_order[5] - 1) ∧
     etp_enumerated_laws_by_order.sum * (etp_enumerated_laws_by_order.sum - 1) < 4000000000) ∧
    (etp_implication_edges.value : ℝ) ∈ Set.Icc (22028942 : ℝ) 22028942 ∧
    (etp_equational_laws.value : ℝ) ∈ Set.Icc (4694 : ℝ) 4694 ∧
    (igp24_transitive_groups_degree24.value : ℝ) ∈ Set.Icc (25000 : ℝ) 25000 := by
  refine ⟨etp_edges_are_ordered_pairs, etp_over_22_million, igp24_count_matches_slide,
          by decide, ?_, ?_, ?_⟩
  · simp [etp_implication_edges]
  · simp [etp_equational_laws]
  · simp [igp24_transitive_groups_degree24]

theorem math2_w6_catalan_tree_convolution_and_odd_orders_matches_derived :
    catalan 0 * catalan 1 + catalan 1 * catalan 0 = catalan 2 ∧
    catalan 0 * catalan 3 + catalan 1 * catalan 2 +
      catalan 2 * catalan 1 + catalan 3 * catalan 0 = catalan 4 ∧
    catalan 0 * catalan 5 + catalan 1 * catalan 4 + catalan 2 * catalan 3 +
      catalan 3 * catalan 2 + catalan 4 * catalan 1 + catalan 5 * catalan 0 = catalan 6 ∧
    (catalan 0 * catalan 5 + catalan 1 * catalan 4 + catalan 2 * catalan 3 +
      catalan 3 * catalan 2 + catalan 4 * catalan 1 + catalan 5 * catalan 0) *
      Nat.bell 7 / 2 = etp_enumerated_laws_by_order[5] ∧
    catalan 1 * Nat.bell 2 = etp_enumerated_laws_by_order[0] ∧
    (((etp_enumerated_laws_by_order.take 5).sum : ℕ) : ℚ) = etp_equational_laws.value := by
  have hc0 : catalan 0 = 1 := by rw [catalan_eq_centralBinom_div]; decide
  have hc1 : catalan 1 = 1 := by rw [catalan_eq_centralBinom_div]; decide
  have hc2 : catalan 2 = 2 := by rw [catalan_eq_centralBinom_div]; decide
  have hc3 : catalan 3 = 5 := by rw [catalan_eq_centralBinom_div]; decide
  have hc4 : catalan 4 = 14 := by rw [catalan_eq_centralBinom_div]; decide
  have hc5 : catalan 5 = 42 := by rw [catalan_eq_centralBinom_div]; decide
  have hc6 : catalan 6 = 132 := by rw [catalan_eq_centralBinom_div]; decide
  have hb2 : Nat.bell 2 = 2 := by norm_num [Nat.bell_succ, ← Nat.range_succ_eq_Iic, Finset.sum_range_succ, Nat.choose]
  have hb7 : Nat.bell 7 = 877 := by norm_num [Nat.bell_succ, ← Nat.range_succ_eq_Iic, Finset.sum_range_succ, Nat.choose]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hc0, hc1, hc2]
  · rw [hc0, hc1, hc2, hc3, hc4]
  · rw [hc0, hc1, hc2, hc3, hc4, hc5, hc6]
  · change (catalan 0 * catalan 5 + catalan 1 * catalan 4 + catalan 2 * catalan 3 +
      catalan 3 * catalan 2 + catalan 4 * catalan 1 + catalan 5 * catalan 0) *
      Nat.bell 7 / 2 = 57882
    rw [hc0, hc1, hc2, hc3, hc4, hc5, hb7]
  · change catalan 1 * Nat.bell 2 = 2
    rw [hc1, hb2]
  · exact_mod_cast etp_enumeration_reproduces_law_count

theorem math2_w6_edge_decomposition_and_pair_duality_matches_derived :
    2 * (etp_enumerated_laws_by_order.take 5).sum.choose 2 = 22028942 ∧
    (((2 * (etp_enumerated_laws_by_order.take 5).sum.choose 2 : ℕ) : ℚ) =
      etp_implication_edges.value) ∧
    (etp_enumerated_laws_by_order.take 5).sum *
        ((etp_enumerated_laws_by_order.take 5).sum - 1) +
      etp_enumerated_laws_by_order[5] * (etp_enumerated_laws_by_order[5] - 1) +
      2 * (etp_enumerated_laws_by_order.take 5).sum * etp_enumerated_laws_by_order[5] =
      etp_enumerated_laws_by_order.sum * (etp_enumerated_laws_by_order.sum - 1) ∧
    etp_enumerated_laws_by_order[4].choose 2 * etp_enumerated_laws_by_order[4] +
      etp_enumerated_laws_by_order[4].choose 2 * (etp_enumerated_laws_by_order.take 4).sum =
      etp_enumerated_laws_by_order[4].choose 2 * (etp_enumerated_laws_by_order.take 5).sum ∧
    igp24_transitive_groups_degree24.value = 25000 := by
  have h2 : 2 * (etp_enumerated_laws_by_order.take 5).sum.choose 2 = 22028942 := by
    simp [etp_enumerated_laws_by_order, Nat.choose_two_right]
  refine ⟨h2, ?_, by decide, ?_, igp24_count_matches_slide⟩
  · rw [h2]; rfl
  · simp [etp_enumerated_laws_by_order, Nat.choose_two_right]

theorem math2_s991_digraph_step_identity_and_order_growth_matches_derived :
    (∀ n : ℚ, math2_w5_directed_edges (n + 1) - math2_w5_directed_edges n = 2 * n) ∧
    ((etp_enumerated_laws_by_order[4] : ℚ) / etp_equational_laws.value) = 2142 / 2347 ∧
    (2142 / 2347 : ℚ) ∈ Set.Icc (91 / 100 : ℚ) (92 / 100) ∧
    ((etp_enumerated_laws_by_order[5] : ℚ) / etp_enumerated_laws_by_order[4]) = 9647 / 714 ∧
    (9647 / 714 : ℚ) ∈ Set.Icc (135 / 10 : ℚ) (136 / 10) ∧
    math2_w5_directed_edges etp_equational_laws.value = etp_implication_edges.value := by
  refine ⟨?_,
          by norm_num [etp_enumerated_laws_by_order, etp_equational_laws],
          by rw [Set.mem_Icc]; norm_num,
          by norm_num [etp_enumerated_laws_by_order],
          by rw [Set.mem_Icc]; norm_num,
          etp_edges_are_ordered_pairs⟩
  intro n
  unfold math2_w5_directed_edges
  ring

theorem math2_s991_order5_edge_expansion_ratio_and_igp24_matches_derived :
    math2_w5_directed_edges (etp_enumerated_laws_by_order[5] : ℚ) = 3350268042 ∧
    (3350268042 : ℚ) / etp_implication_edges.value ∈ Set.Icc (152 : ℚ) 153 ∧
    math2_w5_directed_edges (etp_enumerated_laws_by_order.sum : ℚ) = 3915693200 ∧
    (3915693200 : ℚ) / etp_implication_edges.value ∈ Set.Icc (177 : ℚ) 178 ∧
    igp24_transitive_groups_degree24.value = 25000 := by
  refine ⟨by norm_num [math2_w5_directed_edges, etp_enumerated_laws_by_order],
          by rw [Set.mem_Icc]; norm_num [etp_implication_edges],
          by norm_num [math2_w5_directed_edges, etp_enumerated_laws_by_order],
          by rw [Set.mem_Icc]; norm_num [etp_implication_edges],
          igp24_count_matches_slide⟩

theorem math2_s995_digraph_sum_split_and_cross_order_share_matches_derived :
    (∀ a b : ℚ,
      math2_w5_directed_edges (a + b) =
        math2_w5_directed_edges a + math2_w5_directed_edges b + 2 * a * b) ∧
    2 * etp_equational_laws.value * (etp_enumerated_laws_by_order[5] : ℚ) = 543396216 ∧
    (543396216 : ℚ) / math2_w5_directed_edges (etp_enumerated_laws_by_order.sum : ℚ) =
      67924527 / 489461650 ∧
    (67924527 / 489461650 : ℚ) ∈ Set.Icc (138 / 1000 : ℚ) (139 / 1000) ∧
    math2_w5_directed_edges etp_equational_laws.value = etp_implication_edges.value := by
  refine ⟨?_,
          by norm_num [etp_equational_laws, etp_enumerated_laws_by_order],
          by norm_num [math2_w5_directed_edges, etp_enumerated_laws_by_order],
          by rw [Set.mem_Icc]; norm_num,
          etp_edges_are_ordered_pairs⟩
  intro a b
  unfold math2_w5_directed_edges
  ring

theorem math2_s995_even_order_fixed_point_excess_and_igp24_ratio_matches_derived :
    math2_w5_odd_order_closed_form 2 = 37 ∧
    etp_enumerated_laws_by_order[2] - math2_w5_odd_order_closed_form 2 = 2 ∧
    math2_w5_odd_order_closed_form 4 = 4263 ∧
    etp_enumerated_laws_by_order[4] - math2_w5_odd_order_closed_form 4 = 21 ∧
    etp_implication_edges.value / igp24_transitive_groups_degree24.value = 11014471 / 12500 ∧
    (11014471 / 12500 : ℚ) ∈ Set.Icc (881 : ℚ) 882 := by
  have hc3 : catalan 3 = 5 := by rw [catalan_eq_centralBinom_div]; decide
  have hb4 : Nat.bell 4 = 15 := by norm_num [Nat.bell_succ, ← Nat.range_succ_eq_Iic, Finset.sum_range_succ, Nat.choose]
  have hc5 : catalan 5 = 42 := by rw [catalan_eq_centralBinom_div]; decide
  have hb6 : Nat.bell 6 = 203 := by norm_num [Nat.bell_succ, ← Nat.range_succ_eq_Iic, Finset.sum_range_succ, Nat.choose]
  have h2 : math2_w5_odd_order_closed_form 2 = 37 := by
    unfold math2_w5_odd_order_closed_form
    rw [hc3, hb4]
  have h4 : math2_w5_odd_order_closed_form 4 = 4263 := by
    unfold math2_w5_odd_order_closed_form
    rw [hc5, hb6]
  refine ⟨h2, ?_, h4, ?_,
          by norm_num [etp_implication_edges, igp24_transitive_groups_degree24],
          by rw [Set.mem_Icc]; norm_num⟩
  · rw [h2]; rfl
  · rw [h4]; rfl

theorem math2_s999_order_three_tree_bell_product_and_sub_order4_share_matches_derived :
    catalan 4 = 14 ∧
    Nat.bell 5 = 52 ∧
    math2_w5_odd_order_closed_form 3 = etp_enumerated_laws_by_order[3] ∧
    (etp_enumerated_laws_by_order.take 4).sum = 410 ∧
    ((etp_enumerated_laws_by_order.take 4).sum : ℚ) / etp_equational_laws.value = 205 / 2347 ∧
    (205 / 2347 : ℚ) ∈ Set.Icc (87 / 1000 : ℚ) (88 / 1000) ∧
    math2_w5_directed_edges etp_equational_laws.value = etp_implication_edges.value := by
  have hc4 : catalan 4 = 14 := by rw [catalan_eq_centralBinom_div]; decide
  have hb5 : Nat.bell 5 = 52 := by norm_num [Nat.bell_succ, ← Nat.range_succ_eq_Iic, Finset.sum_range_succ, Nat.choose]
  have h3 : math2_w5_odd_order_closed_form 3 = etp_enumerated_laws_by_order[3] := by
    change catalan 4 * Nat.bell 5 / 2 = 364
    rw [hc4, hb5]
  refine ⟨hc4, hb5, h3, by decide,
          by norm_num [etp_enumerated_laws_by_order, etp_equational_laws],
          by rw [Set.mem_Icc]; norm_num,
          etp_edges_are_ordered_pairs⟩

theorem math2_s999_intra_order4_edge_density_and_igp24_law_ratio_matches_derived :
    math2_w5_directed_edges (etp_enumerated_laws_by_order[4] : ℚ) = 18348372 ∧
    math2_w5_directed_edges ((etp_enumerated_laws_by_order.take 4).sum : ℚ) +
      math2_w5_directed_edges (etp_enumerated_laws_by_order[4] : ℚ) +
      2 * ((etp_enumerated_laws_by_order.take 4).sum : ℚ) *
        (etp_enumerated_laws_by_order[4] : ℚ) = etp_implication_edges.value ∧
    math2_w5_directed_edges (etp_enumerated_laws_by_order[4] : ℚ) /
      etp_implication_edges.value = 9174186 / 11014471 ∧
    (9174186 / 11014471 : ℚ) ∈ Set.Icc (832 / 1000 : ℚ) (833 / 1000) ∧
    (etp_enumerated_laws_by_order.sum : ℚ) /
      igp24_transitive_groups_degree24.value = 7822 / 3125 ∧
    (7822 / 3125 : ℚ) ∈ Set.Icc (25 / 10 : ℚ) (26 / 10) := by
  refine ⟨by norm_num [math2_w5_directed_edges, etp_enumerated_laws_by_order],
          by norm_num [math2_w5_directed_edges, etp_enumerated_laws_by_order, etp_implication_edges],
          by norm_num [math2_w5_directed_edges, etp_enumerated_laws_by_order, etp_implication_edges],
          by rw [Set.mem_Icc]; norm_num,
          by norm_num [etp_enumerated_laws_by_order, igp24_transitive_groups_degree24],
          by rw [Set.mem_Icc]; norm_num⟩

theorem math2_s1003_digraph_symmetry_and_order_three_to_four_growth_matches_derived :
    (∀ n : ℚ, math2_w5_directed_edges (1 - n) = math2_w5_directed_edges n) ∧
    ((etp_enumerated_laws_by_order[3] : ℚ) / (etp_enumerated_laws_by_order[2] : ℚ)) = 28 / 3 ∧
    (28 / 3 : ℚ) ∈ Set.Icc (93 / 10 : ℚ) (94 / 10) ∧
    ((etp_enumerated_laws_by_order[4] : ℚ) / (etp_enumerated_laws_by_order[3] : ℚ)) = 153 / 13 ∧
    (153 / 13 : ℚ) ∈ Set.Icc (117 / 10 : ℚ) (118 / 10) ∧
    math2_w5_directed_edges etp_equational_laws.value = etp_implication_edges.value := by
  refine ⟨by intro n; unfold math2_w5_directed_edges; ring,
          by norm_num [etp_enumerated_laws_by_order],
          by rw [Set.mem_Icc]; norm_num,
          by norm_num [etp_enumerated_laws_by_order],
          by rw [Set.mem_Icc]; norm_num,
          by norm_num [math2_w5_directed_edges, etp_equational_laws, etp_implication_edges]⟩

theorem math2_s1003_order_five_law_share_and_cross_order_ratio_matches_derived :
    (∀ a b : ℚ,
      math2_w5_directed_edges (a + b) - math2_w5_directed_edges (a - b) = 4 * a * b - 2 * b) ∧
    ((etp_enumerated_laws_by_order[5] : ℚ) / (etp_enumerated_laws_by_order.sum : ℚ)) =
      28941 / 31288 ∧
    (28941 / 31288 : ℚ) ∈ Set.Icc (924 / 1000 : ℚ) (925 / 1000) ∧
    (2 * etp_equational_laws.value * (etp_enumerated_laws_by_order[5] : ℚ)) /
      etp_implication_edges.value = 115764 / 4693 ∧
    (115764 / 4693 : ℚ) ∈ Set.Icc (246 / 10 : ℚ) (247 / 10) := by
  refine ⟨by intro a b; unfold math2_w5_directed_edges; ring,
          by norm_num [etp_enumerated_laws_by_order],
          by rw [Set.mem_Icc]; norm_num,
          by norm_num [etp_equational_laws, etp_enumerated_laws_by_order, etp_implication_edges],
          by rw [Set.mem_Icc]; norm_num⟩

theorem math2_s1007_digraph_difference_of_squares_and_order_two_to_three_growth_matches_derived :
    (∀ a b : ℚ,
      math2_w5_directed_edges a - math2_w5_directed_edges b = (a - b) * (a + b - 1)) ∧
    (etp_enumerated_laws_by_order.getD 3 0 : ℚ) /
      (etp_enumerated_laws_by_order.getD 2 0 : ℚ) = 28 / 3 ∧
    (28 / 3 : ℚ) ∈ Set.Icc (93 / 10 : ℚ) (94 / 10) ∧
    math2_w5_directed_edges (etp_enumerated_laws_by_order.getD 3 0 : ℚ) /
      math2_w5_directed_edges (etp_enumerated_laws_by_order.getD 2 0 : ℚ) = 22022 / 247 ∧
    (22022 / 247 : ℚ) ∈ Set.Icc (891 / 10 : ℚ) (892 / 10) := by
  refine ⟨by intro a b; unfold math2_w5_directed_edges; ring,
          by norm_num [etp_enumerated_laws_by_order],
          by rw [Set.mem_Icc]; norm_num,
          by norm_num [math2_w5_directed_edges, etp_enumerated_laws_by_order],
          by rw [Set.mem_Icc]; norm_num⟩

theorem math2_s1007_order_four_law_share_and_order_five_igp24_ratio_matches_derived :
    (∀ n : ℚ, math2_w5_directed_edges n + n = n ^ 2) ∧
    (etp_enumerated_laws_by_order.getD 4 0 : ℚ) / etp_equational_laws.value = 2142 / 2347 ∧
    (2142 / 2347 : ℚ) ∈ Set.Icc (912 / 1000 : ℚ) (913 / 1000) ∧
    (etp_enumerated_laws_by_order.getD 5 0 : ℚ) /
      igp24_transitive_groups_degree24.value = 28941 / 12500 ∧
    (28941 / 12500 : ℚ) ∈ Set.Icc (231 / 100 : ℚ) (232 / 100) := by
  refine ⟨by intro n; unfold math2_w5_directed_edges; ring,
          by norm_num [etp_enumerated_laws_by_order, etp_equational_laws],
          by rw [Set.mem_Icc]; norm_num,
          by norm_num [etp_enumerated_laws_by_order, igp24_transitive_groups_degree24],
          by rw [Set.mem_Icc]; norm_num⟩

theorem math2_s1011_digraph_scale_matches_derived :
    (∀ k n : ℚ,
      math2_w5_directed_edges (k * n) =
        k ^ 2 * math2_w5_directed_edges n + k * (k - 1) * n) ∧
    (etp_enumerated_laws_by_order.getD 2 0 : ℚ) /
      (etp_enumerated_laws_by_order.getD 1 0 : ℚ) = 39 / 5 ∧
    (39 / 5 : ℚ) ∈ Set.Icc (7 : ℚ) 8 ∧
    ((etp_enumerated_laws_by_order.getD 3 0 : ℚ) +
      (etp_enumerated_laws_by_order.getD 4 0 : ℚ)) / etp_equational_laws.value = 2324 / 2347 ∧
    (2324 / 2347 : ℚ) ∈ Set.Icc (99 / 100 : ℚ) 1 := by
  refine ⟨by intro k n; unfold math2_w5_directed_edges; ring,
          by norm_num [etp_enumerated_laws_by_order],
          by rw [Set.mem_Icc]; norm_num,
          by norm_num [etp_enumerated_laws_by_order, etp_equational_laws],
          by rw [Set.mem_Icc]; norm_num⟩

theorem math2_s1011_order_012_sum_matches_derived :
    (∀ m n : ℚ,
      math2_w5_directed_edges (m + n) - math2_w5_directed_edges m - math2_w5_directed_edges n =
        2 * m * n) ∧
    ((etp_enumerated_laws_by_order.getD 0 0 : ℚ) +
      (etp_enumerated_laws_by_order.getD 1 0 : ℚ) +
      (etp_enumerated_laws_by_order.getD 2 0 : ℚ)) / etp_equational_laws.value = 23 / 2347 ∧
    (23 / 2347 : ℚ) ∈ Set.Icc (9 / 1000 : ℚ) (10 / 1000) ∧
    etp_implication_edges.value / igp24_transitive_groups_degree24.value = 11014471 / 12500 ∧
    (11014471 / 12500 : ℚ) ∈ Set.Icc (881 : ℚ) 882 := by
  refine ⟨by intro m n; unfold math2_w5_directed_edges; ring,
          by norm_num [etp_enumerated_laws_by_order, etp_equational_laws],
          by rw [Set.mem_Icc]; norm_num,
          by norm_num [etp_implication_edges, igp24_transitive_groups_degree24],
          by rw [Set.mem_Icc]; norm_num⟩

example : etp_equational_laws.uncertainty = 0 ∧ etp_implication_edges.uncertainty = 0 ∧
    igp24_transitive_groups_degree24.uncertainty = 0 := ⟨rfl, rfl, rfl⟩

example : etp_enumerated_laws_by_order.length = 6 ∧ etp_enumerated_laws_by_order[4]? = some 4284 :=
  ⟨rfl, rfl⟩

example : catalan 6 = 132 ∧ Nat.bell 7 = 877 := by
  refine ⟨?_, ?_⟩
  · rw [catalan_eq_centralBinom_div]; decide
  · norm_num [Nat.bell_succ, ← Nat.range_succ_eq_Iic, Finset.sum_range_succ, Nat.choose]

assert_pure_kernel math2_val_etp_graph_matches_derived
assert_pure_kernel math2_val_order_five_catalan_bell_matches_derived
assert_pure_kernel math2_w5_odd_order_catalan_bell_matches_derived
assert_pure_kernel math2_w5_population_bounds_and_igp24_matches_derived
assert_pure_kernel math2_w6_catalan_tree_convolution_and_odd_orders_matches_derived
assert_pure_kernel math2_w6_edge_decomposition_and_pair_duality_matches_derived
assert_pure_kernel math2_s991_digraph_step_identity_and_order_growth_matches_derived
assert_pure_kernel math2_s991_order5_edge_expansion_ratio_and_igp24_matches_derived
assert_pure_kernel math2_s995_digraph_sum_split_and_cross_order_share_matches_derived
assert_pure_kernel math2_s995_even_order_fixed_point_excess_and_igp24_ratio_matches_derived
assert_pure_kernel math2_s999_order_three_tree_bell_product_and_sub_order4_share_matches_derived
assert_pure_kernel math2_s999_intra_order4_edge_density_and_igp24_law_ratio_matches_derived
assert_pure_kernel math2_s1003_digraph_symmetry_and_order_three_to_four_growth_matches_derived
assert_pure_kernel math2_s1003_order_five_law_share_and_cross_order_ratio_matches_derived
assert_pure_kernel math2_s1007_digraph_difference_of_squares_and_order_two_to_three_growth_matches_derived
assert_pure_kernel math2_s1007_order_four_law_share_and_order_five_igp24_ratio_matches_derived
assert_pure_kernel math2_s1011_digraph_scale_matches_derived
assert_pure_kernel math2_s1011_order_012_sum_matches_derived

end PhysProof

namespace PhysProof
assert_no_sorry etp_edges_are_ordered_pairs
assert_no_sorry etp_over_22_million
assert_no_sorry igp24_count_matches_slide
assert_no_sorry etp_enumeration_reproduces_law_count
assert_no_sorry etp_order_five_closed_form
assert_no_sorry tao_order_five_estimate
assert_no_sorry tao_pairs_estimate
assert_no_sorry math2_val_etp_graph_matches_derived
assert_no_sorry math2_val_order_five_catalan_bell_matches_derived
assert_no_sorry math2_w5_odd_order_catalan_bell_matches_derived
assert_no_sorry math2_w5_population_bounds_and_igp24_matches_derived
assert_no_sorry math2_w6_catalan_tree_convolution_and_odd_orders_matches_derived
assert_no_sorry math2_w6_edge_decomposition_and_pair_duality_matches_derived
assert_no_sorry math2_s991_digraph_step_identity_and_order_growth_matches_derived
assert_no_sorry math2_s991_order5_edge_expansion_ratio_and_igp24_matches_derived
assert_no_sorry math2_s995_digraph_sum_split_and_cross_order_share_matches_derived
assert_no_sorry math2_s995_even_order_fixed_point_excess_and_igp24_ratio_matches_derived
assert_no_sorry math2_s999_order_three_tree_bell_product_and_sub_order4_share_matches_derived
assert_no_sorry math2_s999_intra_order4_edge_density_and_igp24_law_ratio_matches_derived
assert_no_sorry math2_s1003_digraph_symmetry_and_order_three_to_four_growth_matches_derived
assert_no_sorry math2_s1003_order_five_law_share_and_cross_order_ratio_matches_derived
assert_no_sorry math2_s1007_digraph_difference_of_squares_and_order_two_to_three_growth_matches_derived
assert_no_sorry math2_s1007_order_four_law_share_and_order_five_igp24_ratio_matches_derived
assert_no_sorry math2_s1011_digraph_scale_matches_derived
assert_no_sorry math2_s1011_order_012_sum_matches_derived
assert_pure_kernel etp_edges_are_ordered_pairs
assert_pure_kernel etp_over_22_million
assert_pure_kernel igp24_count_matches_slide
assert_pure_kernel etp_enumeration_reproduces_law_count
assert_pure_kernel etp_order_five_closed_form
assert_pure_kernel tao_order_five_estimate
assert_pure_kernel tao_pairs_estimate
assert_pure_kernel math2_val_etp_graph_matches_derived
assert_pure_kernel math2_val_order_five_catalan_bell_matches_derived
assert_pure_kernel math2_w5_odd_order_catalan_bell_matches_derived
assert_pure_kernel math2_w5_population_bounds_and_igp24_matches_derived
assert_pure_kernel math2_w6_catalan_tree_convolution_and_odd_orders_matches_derived
assert_pure_kernel math2_w6_edge_decomposition_and_pair_duality_matches_derived
assert_pure_kernel math2_s991_digraph_step_identity_and_order_growth_matches_derived
assert_pure_kernel math2_s991_order5_edge_expansion_ratio_and_igp24_matches_derived
assert_pure_kernel math2_s995_digraph_sum_split_and_cross_order_share_matches_derived
assert_pure_kernel math2_s995_even_order_fixed_point_excess_and_igp24_ratio_matches_derived
assert_pure_kernel math2_s999_order_three_tree_bell_product_and_sub_order4_share_matches_derived
assert_pure_kernel math2_s999_intra_order4_edge_density_and_igp24_law_ratio_matches_derived
assert_pure_kernel math2_s1003_digraph_symmetry_and_order_three_to_four_growth_matches_derived
assert_pure_kernel math2_s1003_order_five_law_share_and_cross_order_ratio_matches_derived
assert_pure_kernel math2_s1007_digraph_difference_of_squares_and_order_two_to_three_growth_matches_derived
assert_pure_kernel math2_s1007_order_four_law_share_and_order_five_igp24_ratio_matches_derived
assert_pure_kernel math2_s1011_digraph_scale_matches_derived
assert_pure_kernel math2_s1011_order_012_sum_matches_derived
end PhysProof
