import PhysProof.Linter
import PhysProof.Foundations.Pregeometry.PoissonSpatialLaw
import Mathlib.Probability.ProductMeasure
import Mathlib.Tactic
import Mathlib.Util.AssertNoSorry
import PhysProof.Util.AssertPureKernel

/-! Mean Layer Sums over a Poisson Sprinkling — The expected sum of a bounded field over the sprinkled points whose associated region holds exactly a given number of other sprinkled points. -/

namespace PhysProof.Pregeometry.BenincasaDowkerFourDimensional

open MeasureTheory ProbabilityTheory PhysProof.Pregeometry.PoissonSpatial
open scoped NNReal

noncomputable section

variable {X : Type*}

def insertPoint (i : ℕ) (p : X × (ℕ → X)) : ℕ → X :=
  fun j => if j = i then p.1 else p.2 (if j < i then j else j - 1)

def skipIndex (i j : ℕ) : ℕ := if j < i then j else j + 1

theorem insertPoint_self (i : ℕ) (p : X × (ℕ → X)) : insertPoint i p i = p.1 := by
  simp [insertPoint]

theorem insertPoint_skip (i j : ℕ) (p : X × (ℕ → X)) : insertPoint i p (skipIndex i j) = p.2 j := by
  unfold insertPoint skipIndex
  by_cases h : j < i
  · rw [if_pos h, if_neg (by omega), if_pos h]
  · rw [if_neg h, if_neg (by omega), if_neg (by omega), Nat.add_sub_cancel]

theorem skipIndex_injective (i : ℕ) : Function.Injective (skipIndex i) := by
  intro a b h
  unfold skipIndex at h
  split_ifs at h <;> omega

theorem exists_skipIndex {i j : ℕ} (h : j ≠ i) : ∃ l, skipIndex i l = j := by
  unfold skipIndex
  rcases lt_or_gt_of_ne h with h | h
  · exact ⟨j, by rw [if_pos h]⟩
  · exact ⟨j - 1, by rw [if_neg (by omega)]; omega⟩

theorem sum_insertPoint (f : X → ℝ) {i m : ℕ} (hi : i ≤ m) (p : X × (ℕ → X)) :
    ∑ j ∈ Finset.range (m + 1), f (insertPoint i p j) =
      f p.1 + ∑ j ∈ Finset.range m, f (p.2 j) := by
  have hr : Finset.range (m + 1) = insert i ((Finset.range m).image (skipIndex i)) := by
    ext j
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_image]
    constructor
    · intro hj
      by_cases h : j = i
      · exact Or.inl h
      · obtain ⟨l, hl⟩ := exists_skipIndex h
        refine Or.inr ⟨l, ?_, hl⟩
        unfold skipIndex at hl
        split_ifs at hl <;> omega
    · rintro (h | ⟨l, hl, h⟩)
      · omega
      · unfold skipIndex at h
        split_ifs at h <;> omega
  have hn : i ∉ (Finset.range m).image (skipIndex i) := by
    simp only [Finset.mem_image, not_exists, not_and]
    intro l _ h
    unfold skipIndex at h
    split_ifs at h <;> omega
  rw [hr, Finset.sum_insert hn, insertPoint_self,
    Finset.sum_image fun a _ b _ h => skipIndex_injective i h]
  simp only [insertPoint_skip]

variable [MeasurableSpace X]

theorem measurable_insertPoint (i : ℕ) : Measurable (insertPoint (X := X) i) := by
  refine Measurable.of_eval fun j => ?_
  unfold insertPoint
  by_cases h : j = i
  · simp only [if_pos h]
    exact measurable_fst
  · simp only [if_neg h]
    exact (measurable_pi_apply _).comp measurable_snd

theorem map_insertPoint (μ : Measure X) [IsProbabilityMeasure μ] (i : ℕ) :
    (μ.prod (placementLaw μ)).map (insertPoint i) = placementLaw μ := by
  classical
  refine Measure.eq_infinitePi _ fun s t ht => ?_
  let u : Set X := if i ∈ s then t i else Set.univ
  let s' : Finset ℕ := s.preimage (skipIndex i) (skipIndex_injective i).injOn
  have hu : MeasurableSet u := by
    simp only [u]
    split_ifs with h
    · exact ht i h
    · exact MeasurableSet.univ
  have hpre : insertPoint i ⁻¹' (Set.pi s t) =
      u ×ˢ Set.pi s' fun j => t (skipIndex i j) := by
    ext p
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_prod, Finset.mem_coe]
    constructor
    · intro h
      constructor
      · simp only [u]
        split_ifs with hi
        · have := h i hi
          rwa [insertPoint_self] at this
        · exact Set.mem_univ _
      · intro j hj
        have := h (skipIndex i j) (Finset.mem_preimage.mp hj)
        rwa [insertPoint_skip] at this
    · rintro ⟨h1, h2⟩ j hj
      by_cases hji : j = i
      · subst hji
        rw [insertPoint_self]
        simpa only [u, if_pos hj] using h1
      · obtain ⟨l, rfl⟩ := exists_skipIndex hji
        rw [insertPoint_skip]
        exact h2 l (Finset.mem_preimage.mpr hj)
  have hs' : ∀ j ∈ s', MeasurableSet (t (skipIndex i j)) := fun j hj =>
    ht _ (Finset.mem_preimage.mp hj)
  have hm : MeasurableSet (Set.pi (s : Set ℕ) t) :=
    MeasurableSet.pi s.countable_toSet fun j hj => ht j hj
  rw [Measure.map_apply (measurable_insertPoint i) hm, hpre, Measure.prod_prod, placementLaw,
    Measure.infinitePi_pi _ hs']
  have himg : s'.image (skipIndex i) = s.erase i := by
    ext j
    simp only [s', Finset.mem_image, Finset.mem_preimage, Finset.mem_erase]
    constructor
    · rintro ⟨l, hl, rfl⟩
      refine ⟨?_, hl⟩
      unfold skipIndex
      split_ifs <;> omega
    · rintro ⟨h1, h2⟩
      obtain ⟨l, rfl⟩ := exists_skipIndex h1
      exact ⟨l, h2, rfl⟩
  have hprod : ∏ j ∈ s', μ (t (skipIndex i j)) = ∏ j ∈ s.erase i, μ (t j) := by
    rw [← himg, Finset.prod_image fun a _ b _ h => skipIndex_injective i h]
  rw [hprod]
  by_cases hi : i ∈ s
  · simp only [u, if_pos hi]
    exact Finset.mul_prod_erase s (fun j => μ (t j)) hi
  · simp only [u, if_neg hi, measure_univ, one_mul, Finset.erase_eq_of_notMem hi]

def layerWeight (A : X → Set X) (k : ℕ) (φ : X → ℝ) (y : X) (ω : ℕ × (ℕ → X)) : ℝ :=
  φ y * if countIn (A y) ω = (k : ℝ) then 1 else 0

def sprinkledLayerSum (A : X → Set X) (k : ℕ) (φ : X → ℝ) (ω : ℕ × (ℕ → X)) : ℝ :=
  ∑ i ∈ Finset.range ω.1, layerWeight A k φ (ω.2 i) ω

theorem measurable_layerWeight {A : X → Set X} (hA : MeasurableSet {p : X × X | p.2 ∈ A p.1})
    (k : ℕ) {φ : X → ℝ} (hφ : Measurable φ) (n : ℕ) :
    Measurable fun p : X × (ℕ → X) => layerWeight A k φ p.1 (n, p.2) := by
  have hc : Measurable fun p : X × (ℕ → X) => countIn (A p.1) (n, p.2) := by
    have h : (fun p : X × (ℕ → X) => countIn (A p.1) (n, p.2)) = fun p =>
        ∑ i ∈ Finset.range n,
          {p : X × X | p.2 ∈ A p.1}.indicator (fun _ => (1 : ℝ)) (p.1, p.2 i) := by
      funext p
      rfl
    rw [h]
    exact Finset.measurable_sum _ fun i _ => (measurable_const.indicator hA).comp
      (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd))
  exact (hφ.comp measurable_fst).mul
    (Measurable.ite (hc (measurableSet_singleton (k : ℝ))) measurable_const measurable_const)

theorem abs_layerWeight_le (A : X → Set X) (k : ℕ) {φ : X → ℝ} {C : ℝ} (hC : ∀ y, |φ y| ≤ C)
    (y : X) (ω : ℕ × (ℕ → X)) : |layerWeight A k φ y ω| ≤ C := by
  have h0 : 0 ≤ C := (abs_nonneg _).trans (hC y)
  unfold layerWeight
  split_ifs
  · rw [mul_one]
    exact hC y
  · rw [mul_zero, abs_zero]
    exact h0

theorem integral_fixed_layerSum (μ : Measure X) [IsProbabilityMeasure μ] {A : X → Set X}
    (hA : MeasurableSet {p : X × X | p.2 ∈ A p.1}) (hirr : ∀ y, y ∉ A y) (k : ℕ) {φ : X → ℝ}
    (hφ : Measurable φ) {C : ℝ} (hC : ∀ y, |φ y| ≤ C) (m : ℕ) :
    ∫ x, sprinkledLayerSum A k φ (m + 1, x) ∂placementLaw μ =
      ((m + 1 : ℕ) : ℝ) *
        ∫ p : X × (ℕ → X), layerWeight A k φ p.1 (m, p.2) ∂(μ.prod (placementLaw μ)) := by
  have hmeas : ∀ i, Measurable fun x : ℕ → X => layerWeight A k φ (x i) (m + 1, x) := by
    intro i
    have hp : Measurable fun x : ℕ → X => (x i, x) := (measurable_pi_apply i).prodMk measurable_id
    have h := (measurable_layerWeight hA k hφ (m + 1)).comp hp
    exact h
  have hint : ∀ i, Integrable (fun x : ℕ → X => layerWeight A k φ (x i) (m + 1, x))
      (placementLaw μ) := fun i =>
    Integrable.of_bound (hmeas i).aestronglyMeasurable C
      (Filter.Eventually.of_forall fun x => abs_layerWeight_le A k hC _ _)
  simp only [sprinkledLayerSum]
  rw [integral_finsetSum _ fun i _ => hint i]
  have hterm : ∀ i ∈ Finset.range (m + 1),
      ∫ x, layerWeight A k φ (x i) (m + 1, x) ∂placementLaw μ =
        ∫ p : X × (ℕ → X), layerWeight A k φ p.1 (m, p.2) ∂(μ.prod (placementLaw μ)) := by
    intro i hi
    have hi' : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    conv_lhs => rw [← map_insertPoint μ i]
    rw [integral_map (measurable_insertPoint i).aemeasurable (hmeas i).aestronglyMeasurable]
    refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
    have hcount : countIn (A p.1) (m + 1, insertPoint i p) = countIn (A p.1) (m, p.2) := by
      have h := sum_insertPoint ((A p.1).indicator fun _ => (1 : ℝ)) hi' p
      rw [Set.indicator_of_notMem (hirr p.1), zero_add] at h
      exact h
    simp only [insertPoint_self, layerWeight, hcount]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]

theorem probability_count_eq (r : ℝ≥0) (μ : Measure X) [IsProbabilityMeasure μ] {B : Set X}
    (hB : MeasurableSet B) (k : ℕ) :
    ∫ ω, (if countIn B ω = (k : ℝ) then (1 : ℝ) else 0) ∂spatialLaw r μ =
      ((r : ℝ) * μ.real B) ^ k / (k.factorial : ℝ) * Real.exp (-((r : ℝ) * μ.real B)) := by
  let F : ℝ → ℝ := fun t => if t = (k : ℝ) then 1 else 0
  have hF : Measurable F :=
    Measurable.ite (measurableSet_singleton (k : ℝ)) measurable_const measurable_const
  have h1 : ∫ ω, F (countIn B ω) ∂spatialLaw r μ = ∫ t, F t ∂((spatialLaw r μ).map (countIn B)) :=
    (integral_map (countIn_measurable B hB).aemeasurable hF.aestronglyMeasurable).symm
  have h2 : ∫ t, F t ∂((poissonMeasure (r * (μ B).toNNReal)).map (fun n : ℕ => (n : ℝ))) =
      ∫ n : ℕ, F n ∂poissonMeasure (r * (μ B).toNNReal) :=
    integral_map (measurable_of_countable _).aemeasurable hF.aestronglyMeasurable
  have h3 : (fun n : ℕ => F n) = ({k} : Set ℕ).indicator fun _ => (1 : ℝ) := by
    funext n
    by_cases hn : n = k
    · simp [F, hn]
    · simp [F, hn]
  change ∫ ω, F (countIn B ω) ∂spatialLaw r μ = _
  rw [h1, countIn_law r μ B hB, h2, h3, integral_indicator_const _ (measurableSet_singleton k),
    poissonMeasure_real_singleton]
  have h4 : ((r * (μ B).toNNReal : ℝ≥0) : ℝ) = (r : ℝ) * μ.real B := by
    rw [NNReal.coe_mul]
    rfl
  rw [h4, smul_eq_mul, mul_one]
  ring

theorem integrable_sprinkledLayerSum (r : ℝ≥0) (μ : Measure X) [IsProbabilityMeasure μ]
    {A : X → Set X} (hA : MeasurableSet {p : X × X | p.2 ∈ A p.1}) (k : ℕ)
    {φ : X → ℝ} (hφ : Measurable φ) {C : ℝ} (hC : ∀ y, |φ y| ≤ C) :
    Integrable (sprinkledLayerSum A k φ) (spatialLaw r μ) := by
  have hS : Measurable (sprinkledLayerSum A k φ) := by
    refine measurable_from_prod_countable_right fun n => ?_
    have hi : ∀ i, Measurable fun x : ℕ → X => layerWeight A k φ (x i) (n, x) := by
      intro i
      have hp : Measurable fun x : ℕ → X => (x i, x) :=
        (measurable_pi_apply i).prodMk measurable_id
      have h := (measurable_layerWeight hA k hφ n).comp hp
      exact h
    exact Finset.measurable_sum (Finset.range n) fun i _ => hi i
  refine (((PoissonCount.integrable_count r).comp_fst (placementLaw μ)).const_mul C).mono'
    hS.aestronglyMeasurable (Filter.Eventually.of_forall fun ω => ?_)
  rw [Real.norm_eq_abs]
  refine (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_sum fun i _ => abs_layerWeight_le A k hC _ _).trans (le_of_eq ?_))
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_comm]

theorem expected_sprinkledLayerSum (r : ℝ≥0) (μ : Measure X) [IsProbabilityMeasure μ]
    {A : X → Set X} (hA : MeasurableSet {p : X × X | p.2 ∈ A p.1}) (hirr : ∀ y, y ∉ A y) (k : ℕ)
    {φ : X → ℝ} (hφ : Measurable φ) {C : ℝ} (hC : ∀ y, |φ y| ≤ C) :
    ∫ ω, sprinkledLayerSum A k φ ω ∂spatialLaw r μ =
      (r : ℝ) * ∫ y, φ y * (((r : ℝ) * μ.real (A y)) ^ k / (k.factorial : ℝ) *
        Real.exp (-((r : ℝ) * μ.real (A y)))) ∂μ := by
  have hW : Measurable fun q : ℕ × (X × (ℕ → X)) => layerWeight A k φ q.2.1 (q.1, q.2.2) :=
    measurable_from_prod_countable_right fun n => measurable_layerWeight hA k hφ n
  have hWint : Integrable (fun q : ℕ × (X × (ℕ → X)) => layerWeight A k φ q.2.1 (q.1, q.2.2))
      ((poissonMeasure r).prod (μ.prod (placementLaw μ))) :=
    Integrable.of_bound hW.aestronglyMeasurable C
      (Filter.Eventually.of_forall fun q => abs_layerWeight_le A k hC _ _)
  have hSint := integrable_sprinkledLayerSum r μ hA k hφ hC
  let J : ℕ → ℝ := fun m =>
    ∫ p : X × (ℕ → X), layerWeight A k φ p.1 (m, p.2) ∂(μ.prod (placementLaw μ))
  let T : ℕ → ℝ := fun n => ∫ x, sprinkledLayerSum A k φ (n, x) ∂placementLaw μ
  have hJ : Integrable J (poissonMeasure r) := hWint.integral_prod_left
  have hT : Integrable T (poissonMeasure r) := hSint.integral_prod_left
  have sJ := (hasSum_integral_poissonMeasure hJ).mul_left (r : ℝ)
  have sT := hasSum_integral_poissonMeasure hT
  have hT0 : T 0 = 0 := by simp [T, sprinkledLayerSum]
  have hTs : ∀ m, T (m + 1) = ((m + 1 : ℕ) : ℝ) * J m := fun m =>
    integral_fixed_layerSum μ hA hirr k hφ hC m
  have hshift : HasSum (fun m : ℕ => (Real.exp (-(r : ℝ)) * (r : ℝ) ^ (m + 1) /
      ((m + 1).factorial : ℝ)) • T (m + 1)) ((r : ℝ) * ∫ n, J n ∂poissonMeasure r) := by
    have hfun : (fun m : ℕ => (Real.exp (-(r : ℝ)) * (r : ℝ) ^ (m + 1) /
        ((m + 1).factorial : ℝ)) • T (m + 1)) = fun m : ℕ => (r : ℝ) *
          ((Real.exp (-(r : ℝ)) * (r : ℝ) ^ m / (m.factorial : ℝ)) • J m) := by
      funext m
      have h := PoissonCount.weighted_mass_succ r m
      simp only [smul_eq_mul, hTs]
      rw [← mul_assoc, h, mul_assoc]
    rw [hfun]
    exact sJ
  have hshift' := (hasSum_nat_add_iff (f := fun n : ℕ =>
    (Real.exp (-(r : ℝ)) * (r : ℝ) ^ n / (n.factorial : ℝ)) • T n) 1).mp hshift
  rw [Finset.sum_range_one, hT0, smul_zero, add_zero] at hshift'
  have hTJ : ∫ n, T n ∂poissonMeasure r = (r : ℝ) * ∫ n, J n ∂poissonMeasure r :=
    sT.unique hshift'
  have hleft : ∫ ω, sprinkledLayerSum A k φ ω ∂spatialLaw r μ = ∫ n, T n ∂poissonMeasure r :=
    integral_prod _ hSint
  rw [hleft, hTJ]
  congr 1
  have hJy : ∫ n, J n ∂poissonMeasure r =
      ∫ y, (∫ n, (∫ x, layerWeight A k φ y (n, x) ∂placementLaw μ) ∂poissonMeasure r) ∂μ := by
    have h1 : ∀ n, J n = ∫ y, (∫ x, layerWeight A k φ y (n, x) ∂placementLaw μ) ∂μ := fun n =>
      integral_prod _ (Integrable.of_bound
        (measurable_layerWeight hA k hφ n).aestronglyMeasurable C
        (Filter.Eventually.of_forall fun q => abs_layerWeight_le A k hC _ _))
    simp only [h1]
    refine integral_integral_swap (f := fun (n : ℕ) (y : X) =>
      ∫ x, layerWeight A k φ y (n, x) ∂placementLaw μ) ?_
    have h2 : StronglyMeasurable fun q : (ℕ × X) × (ℕ → X) =>
        layerWeight A k φ q.1.2 (q.1.1, q.2) :=
      (hW.comp ((measurable_fst.comp measurable_fst).prodMk
        ((measurable_snd.comp measurable_fst).prodMk measurable_snd))).stronglyMeasurable
    refine Integrable.of_bound
      (h2.integral_prod_right' (ν := placementLaw μ)).aestronglyMeasurable C
      (Filter.Eventually.of_forall fun q => ?_)
    refine (norm_integral_le_of_norm_le_const (Filter.Eventually.of_forall fun x =>
      abs_layerWeight_le A k hC q.2 (q.1, x))).trans (le_of_eq ?_)
    rw [probReal_univ, mul_one]
  rw [hJy]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  have hAy : MeasurableSet (A y) := measurable_prodMk_left hA
  have hyint : Integrable (fun ω : ℕ × (ℕ → X) => layerWeight A k φ y ω)
      ((poissonMeasure r).prod (placementLaw μ)) :=
    Integrable.of_bound ((hW.comp (measurable_fst.prodMk
      (measurable_const.prodMk measurable_snd))).aestronglyMeasurable) C
      (Filter.Eventually.of_forall fun q => abs_layerWeight_le A k hC _ _)
  have h3 : ∫ n, (∫ x, layerWeight A k φ y (n, x) ∂placementLaw μ) ∂poissonMeasure r =
      ∫ ω, layerWeight A k φ y ω ∂spatialLaw r μ := (integral_prod _ hyint).symm
  simp only [h3]
  simp only [layerWeight]
  rw [integral_const_mul, probability_count_eq r μ hAy k]

end

end PhysProof.Pregeometry.BenincasaDowkerFourDimensional

namespace PhysProof.Pregeometry.BenincasaDowkerFourDimensional
assert_no_sorry map_insertPoint
assert_pure_kernel map_insertPoint
assert_no_sorry expected_sprinkledLayerSum
assert_pure_kernel expected_sprinkledLayerSum
end PhysProof.Pregeometry.BenincasaDowkerFourDimensional
