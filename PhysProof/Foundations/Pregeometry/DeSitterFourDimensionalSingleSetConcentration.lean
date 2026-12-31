import PhysProof.Linter
import PhysProof.Foundations.Pregeometry.DeSitterFourDimensionalCurvatureLimit
import PhysProof.Foundations.Pregeometry.SmearedCausalSetDAlembertian
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Util.AssertNoSorry

/-! 4D de Sitter Single-Set BD Limit — Smeared 4D BD operator at ε=ρ^(-α) (α∈(2/3,1), incl. 3/4) tends in L² and probability to □φ-Rφ/2 at one tip; one chart, smearing needed, not full action, α∈(3/5,2/3] open. -/

noncomputable section

open MeasureTheory Set Filter Topology Metric ProbabilityTheory
open scoped ContDiff NNReal ENNReal
open PhysProof.Pregeometry.DeSitterFourDimensional
open PhysProof.Pregeometry.BenincasaDowkerFourDimensional
open PhysProof.Pregeometry.BenincasaDowkerTwoDimensionalIntegrals
open PhysProof.Pregeometry.SmearedCausalSetDAlembertian
open PhysProof.Pregeometry.PoissonSpatial
open PhysProof.SpacetimePointDictionary

namespace PhysProof.Pregeometry.DeSitterFourDimensionalSingleSet

def bd4SmearWeight (ε : ℝ) (n : ℕ) : ℝ :=
  binomWeight n 0 ε - 9 * binomWeight n 1 ε +
    16 * binomWeight n 2 ε - 8 * binomWeight n 3 ε

def natCountIn4 (A : Set Event4) (s : ℕ × (ℕ → Event4)) : ℕ :=
  letI := Classical.decPred (· ∈ A)
  ((Finset.range s.1).filter fun i => s.2 i ∈ A).card

def smearedTipSum4 (ε : ℝ) (φ : Event4 → ℝ) (x : Event4)
    (s : ℕ × (ℕ → Event4)) : ℝ :=
  ∑ i ∈ Finset.range s.1,
    (chronologicalPast x).indicator φ (s.2 i) *
      bd4SmearWeight ε (natCountIn4 (openInterval (s.2 i) x) s)

def smearedSprinkledOperator4 (ρ ε : ℝ) (φ : Event4 → ℝ) (x : Event4)
    (s : ℕ × (ℕ → Event4)) : ℝ :=
  (4 / Real.sqrt 6) * Real.sqrt (ε * ρ) * (-φ x + ε * smearedTipSum4 ε φ x s)

def smearedVarBound4 (H : ℝ) (p x : Event4) (M ρ ε : ℝ) : ℝ :=
  let T := (x.1 - p.1) / (-x.1)
  let G := T ^ 2 * (1 + T) ^ 2
  (6400000 * Real.sqrt 6 * Real.pi / 3) * (M ^ 2 * G / H ^ 2) *
      (ρ * ε ^ 2 * Real.sqrt (ε * ρ)) +
    (3840000000 * Real.pi ^ 2) * (M ^ 2 * G ^ 2 / H ^ 4) * (ρ ^ 2 * ε ^ 3)

def witnessNonzeroField (y : Event4) : ℝ := 1 + (y.2 0) ^ 2

private theorem binomWeight_one_eq (n k : ℕ) :
    binomWeight n k 1 = if n = k then 1 else 0 := by
  unfold binomWeight
  by_cases hnk : n = k
  · subst hnk
    simp
  · by_cases hkn : k ≤ n
    · have hne : n - k ≠ 0 := by omega
      simp [hkn, hnk, zero_pow hne]
    · simp [hkn, hnk]

theorem bd4SmearWeight_one_values :
    bd4SmearWeight 1 0 = 1 ∧
      bd4SmearWeight 1 1 = -9 ∧
      bd4SmearWeight 1 2 = 16 ∧
      bd4SmearWeight 1 3 = -8 ∧
      ∀ n, 4 ≤ n → bd4SmearWeight 1 n = 0 := by
  refine ⟨?_, ?_, ?_, ?_, fun n hn => ?_⟩ <;>
    simp only [bd4SmearWeight, binomWeight_one_eq]
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · have h0 : n ≠ 0 := by omega
    have h1 : n ≠ 1 := by omega
    have h2 : n ≠ 2 := by omega
    have h3 : n ≠ 3 := by omega
    simp [h0, h1, h2, h3]

theorem abs_bd4SmearWeight_le {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (n : ℕ) :
    |bd4SmearWeight ε n| ≤ 16 := by
  have hb0 := binomWeight_nonneg (m := n) (k := 0) hε0 hε1
  have hb1 := binomWeight_nonneg (m := n) (k := 1) hε0 hε1
  have hb2 := binomWeight_nonneg (m := n) (k := 2) hε0 hε1
  have hb3 := binomWeight_nonneg (m := n) (k := 3) hε0 hε1
  have hsum : binomWeight n 0 ε + binomWeight n 1 ε +
      binomWeight n 2 ε + binomWeight n 3 ε ≤ 1 := by
    have hbin : ∑ j ∈ Finset.range (n + 1), binomWeight n j ε = 1 := by
      have h1 := add_pow ε (1 - ε) n
      rw [add_sub_cancel, one_pow] at h1
      rw [h1]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      unfold binomWeight
      rw [ite_eq_left hjn]
      ring
    have hle := Finset.sum_le_sum_of_subset_of_nonneg
      (f := fun j => binomWeight n j ε)
      (Finset.inter_subset_right : Finset.range 4 ∩ Finset.range (n + 1) ⊆ Finset.range (n + 1))
      fun j _ _ => binomWeight_nonneg hε0 hε1
    rw [hbin] at hle
    have h4 : ∑ j ∈ Finset.range 4, binomWeight n j ε =
        ∑ j ∈ Finset.range 4 ∩ Finset.range (n + 1), binomWeight n j ε := by
      symm
      refine Finset.sum_subset Finset.inter_subset_left fun j hj hnot => ?_
      have hgt : n < j := by
        simp only [Finset.mem_inter, Finset.mem_range] at hj hnot
        omega
      simp [binomWeight, not_le.mpr hgt]
    rw [← h4, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_one] at hle
    exact hle
  unfold bd4SmearWeight
  rw [abs_le]
  constructor <;> linarith

private theorem natCountIn4_cast_eq_countIn (A : Set Event4) (s : ℕ × (ℕ → Event4)) :
    (natCountIn4 A s : ℝ) = countIn A s := by
  classical
  rw [countIn_eq_card]
  unfold natCountIn4
  congr 1

private theorem natCountIn4_eq_floor_countIn (A : Set Event4) (s : ℕ × (ℕ → Event4)) :
    natCountIn4 A s = Nat.floor (countIn A s) := by
  rw [← natCountIn4_cast_eq_countIn, Nat.floor_natCast]

private theorem natCountIn4_union_disjoint (B₁ B₂ : Set Event4) (hdisj : Disjoint B₁ B₂)
    (s : ℕ × (ℕ → Event4)) :
    natCountIn4 (B₁ ∪ B₂) s = natCountIn4 B₁ s + natCountIn4 B₂ s := by
  have hcast : (natCountIn4 (B₁ ∪ B₂) s : ℝ) =
      ((natCountIn4 B₁ s + natCountIn4 B₂ s : ℕ) : ℝ) := by
    rw [Nat.cast_add, natCountIn4_cast_eq_countIn, natCountIn4_cast_eq_countIn,
      natCountIn4_cast_eq_countIn, countIn, countIn, countIn, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h1 : s.2 i ∈ B₁
    · have h2 : s.2 i ∉ B₂ := Set.disjoint_left.mp hdisj h1
      simp [Set.mem_union, h1, h2]
    · by_cases h2 : s.2 i ∈ B₂
      · simp [Set.mem_union, h1, h2]
      · simp [Set.mem_union, h1, h2]
  exact_mod_cast hcast

theorem smearedSprinkledOperator4_one (ρ : ℝ) (φ : Event4 → ℝ) (x : Event4)
    (s : ℕ × (ℕ → Event4)) :
    smearedSprinkledOperator4 ρ 1 φ x s = sprinkledOperator ρ φ x s := by
  obtain ⟨h0, h1, h2, h3, -⟩ := bdCoefficient_four_values
  obtain ⟨w0, w1, w2, w3, wge⟩ := bd4SmearWeight_one_values
  unfold smearedSprinkledOperator4 smearedTipSum4 sprinkledOperator
  rw [bdElementCoefficient_four, one_mul, one_mul,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
    h0, h1, h2, h3]
  have hsum :
      ∑ i ∈ Finset.range s.1, (chronologicalPast x).indicator φ (s.2 i) *
          bd4SmearWeight 1 (natCountIn4 (openInterval (s.2 i) x) s) =
        sprinkledLayerSum (fun y => openInterval y x) 0 ((chronologicalPast x).indicator φ) s -
        9 * sprinkledLayerSum (fun y => openInterval y x) 1 ((chronologicalPast x).indicator φ) s +
        16 * sprinkledLayerSum (fun y => openInterval y x) 2 ((chronologicalPast x).indicator φ) s -
        8 * sprinkledLayerSum (fun y => openInterval y x) 3
          ((chronologicalPast x).indicator φ) s := by
    simp only [sprinkledLayerSum, layerWeight, Finset.mul_sum, ← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    set k := natCountIn4 (openInterval (s.2 i) x) s
    have hkc : countIn (openInterval (s.2 i) x) s = (k : ℝ) :=
      (natCountIn4_cast_eq_countIn _ s).symm
    rw [hkc]
    rcases k with _ | _ | _ | _ | m
    · simp [w0]
    · simp [w1]; ring
    · simp [w2]; ring
    · simp [w3]; ring
    · have hm4 : 4 ≤ m + 4 := by omega
      have hm0 : 0 ≤ (m : ℝ) := Nat.cast_nonneg m
      have hn0 : (m : ℝ) + 4 ≠ 0 := by linarith
      have hn1 : (m : ℝ) + 4 ≠ 1 := by linarith
      have hn2 : (m : ℝ) + 4 ≠ 2 := by linarith
      have hn3 : (m : ℝ) + 4 ≠ 3 := by linarith
      rw [show m + 1 + 1 + 1 + 1 = m + 4 by omega, wge (m + 4) hm4]
      rw [show ((m + 4 : ℕ) : ℝ) = (m : ℝ) + 4 by push_cast; ring]
      simp [hn0, hn1, hn2, hn3]
  rw [hsum]
  ring

theorem integral_poisson_bd4SmearWeight (lam : ℝ≥0) {ε : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    (∫ n : ℕ, bd4SmearWeight ε n ∂poissonMeasure lam) =
      layerKernel (ε * (lam : ℝ)) := by
  have hint : ∀ k : ℕ, Integrable (fun n : ℕ => binomWeight n k ε) (poissonMeasure lam) :=
    fun k =>
      Integrable.of_bound (measurable_of_countable _).aestronglyMeasurable 1
        (Filter.Eventually.of_forall fun n => by
          rw [Real.norm_eq_abs, abs_of_nonneg (binomWeight_nonneg hε0 hε1)]
          exact binomWeight_le_one hε0 hε1)
  have h01 : Integrable (fun n : ℕ => binomWeight n 0 ε - 9 * binomWeight n 1 ε)
      (poissonMeasure lam) := (hint 0).sub ((hint 1).const_mul 9)
  have h012 : Integrable (fun n : ℕ =>
      binomWeight n 0 ε - 9 * binomWeight n 1 ε + 16 * binomWeight n 2 ε)
      (poissonMeasure lam) := h01.add ((hint 2).const_mul 16)
  unfold bd4SmearWeight
  rw [integral_sub h012 ((hint 3).const_mul 8), integral_add h01 ((hint 2).const_mul 16),
    integral_sub (hint 0) ((hint 1).const_mul 9), integral_const_mul, integral_const_mul,
    integral_const_mul,
    integral_poisson_binomWeight lam 0 hε0 hε1,
    integral_poisson_binomWeight lam 1 hε0 hε1,
    integral_poisson_binomWeight lam 2 hε0 hε1,
    integral_poisson_binomWeight lam 3 hε0 hε1]
  unfold layerKernel layerPolynomial
  norm_num [Nat.factorial]
  ring

private theorem measurable_natFloor4 : Measurable (Nat.floor : ℝ → ℕ) := by
  refine measurable_to_countable' fun n => ?_
  rcases n with _ | k
  · have hpre : (Nat.floor : ℝ → ℕ) ⁻¹' {0} = Set.Iio (1 : ℝ) := by
      ext t
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_Iio, Nat.floor_eq_zero]
    rw [hpre]
    exact measurableSet_Iio
  · have hpre : (Nat.floor : ℝ → ℕ) ⁻¹' {k + 1} = Set.Ico ((k + 1 : ℕ) : ℝ) ((k + 2 : ℕ) : ℝ) := by
      ext t
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_Ico]
      constructor
      · intro h
        have ht0 : 0 ≤ t := by
          by_contra hlt
          have := Nat.floor_of_nonpos (le_of_not_ge hlt)
          omega
        have hle := Nat.floor_le ht0
        have hlt := Nat.lt_floor_add_one t
        rw [h] at hle hlt
        refine ⟨hle, ?_⟩
        push_cast at hlt ⊢
        linarith
      · rintro ⟨h1, h2⟩
        have ht0 : 0 ≤ t := le_trans (Nat.cast_nonneg _) h1
        rw [Nat.floor_eq_iff ht0]
        refine ⟨h1, ?_⟩
        push_cast at h2 ⊢
        linarith
    rw [hpre]
    exact measurableSet_Ico

private theorem measurable_natCountIn4_openInterval_comp {α : Type*} [MeasurableSpace α]
    (x : Event4) (n : ℕ) {f : α → Event4} (hf : Measurable f)
    {g : α → ℕ → Event4} (hg : Measurable g) :
    Measurable fun a : α => natCountIn4 (openInterval (f a) x) (n, g a) := by
  have hcast : (fun a : α => natCountIn4 (openInterval (f a) x) (n, g a)) =
      fun a => Nat.floor (∑ j ∈ Finset.range n,
        {p : Event4 × Event4 | p.2 ∈ openInterval p.1 x}.indicator
          (fun _ => (1 : ℝ)) (f a, g a j)) := by
    funext a
    rw [natCountIn4_eq_floor_countIn]
    rfl
  rw [hcast]
  refine measurable_natFloor4.comp (Finset.measurable_sum (Finset.range n) fun j _ => ?_)
  exact (measurable_const.indicator (measurableSet_openInterval_pair x)).comp
    (hf.prodMk ((measurable_pi_apply j).comp hg))

private def weightedSum4 (x : Event4) (w : ℕ → ℝ) (g : Event4 → ℝ)
    (s : ℕ × (ℕ → Event4)) : ℝ :=
  ∑ i ∈ Finset.range s.1, g (s.2 i) * w (natCountIn4 (openInterval (s.2 i) x) s)

private def offDiagSum4 (x : Event4) (w : ℕ → ℝ) (g : Event4 → ℝ)
    (s : ℕ × (ℕ → Event4)) : ℝ :=
  ∑ ij ∈ (Finset.range s.1).offDiag,
    (g (s.2 ij.1) * w (natCountIn4 (openInterval (s.2 ij.1) x) s)) *
    (g (s.2 ij.2) * w (natCountIn4 (openInterval (s.2 ij.2) x) s))

private theorem measurable_weightedSum4 (x : Event4) (w : ℕ → ℝ) {g : Event4 → ℝ}
    (hg : Measurable g) :
    Measurable (weightedSum4 x w g) := by
  refine measurable_from_prod_countable_right fun n => ?_
  exact Finset.measurable_sum (Finset.range n) fun i _ =>
    (hg.comp (measurable_pi_apply i)).mul
      ((measurable_of_countable w).comp
        (measurable_natCountIn4_openInterval_comp x n (measurable_pi_apply i) measurable_id))

private theorem measurable_offDiagSum4 (x : Event4) (w : ℕ → ℝ) {g : Event4 → ℝ}
    (hg : Measurable g) :
    Measurable (offDiagSum4 x w g) := by
  refine measurable_from_prod_countable_right fun n => ?_
  exact Finset.measurable_sum (Finset.range n).offDiag fun ij _ =>
    ((hg.comp (measurable_pi_apply ij.1)).mul
      ((measurable_of_countable w).comp
        (measurable_natCountIn4_openInterval_comp x n
          (measurable_pi_apply ij.1) measurable_id))).mul
    ((hg.comp (measurable_pi_apply ij.2)).mul
      ((measurable_of_countable w).comp
        (measurable_natCountIn4_openInterval_comp x n
          (measurable_pi_apply ij.2) measurable_id)))

private theorem weightedSum4_sq_eq (x : Event4) (w : ℕ → ℝ) (g : Event4 → ℝ)
    (s : ℕ × (ℕ → Event4)) :
    (weightedSum4 x w g s) ^ 2 =
      weightedSum4 x (fun n => (w n) ^ 2) (fun y => (g y) ^ 2) s +
      offDiagSum4 x w g s := by
  unfold weightedSum4 offDiagSum4
  rw [sq, Finset.sum_mul_sum, ← Finset.sum_product']
  have hpart : (Finset.range s.1 ×ˢ Finset.range s.1) =
      (Finset.range s.1).diag ∪ (Finset.range s.1).offDiag :=
    (Finset.diag_union_offDiag (Finset.range s.1)).symm
  rw [hpart, Finset.sum_union (Finset.disjoint_diag_offDiag _)]
  congr 1
  rw [Finset.sum_diag]
  refine Finset.sum_congr rfl fun i _ => by ring

theorem measurable_smearedSprinkledOperator4 (ρ ε : ℝ) {φ : Event4 → ℝ}
    (hφ : Measurable φ) (x : Event4) :
    Measurable (smearedSprinkledOperator4 ρ ε φ x) := by
  have htip : Measurable (smearedTipSum4 ε φ x) :=
    measurable_weightedSum4 x (bd4SmearWeight ε)
      (hφ.indicator (isOpen_chronologicalPast x).measurableSet)
  unfold smearedSprinkledOperator4
  exact measurable_const.mul (measurable_const.add (measurable_const.mul htip))

private theorem integrable_poisson_sq (r : ℝ≥0) :
    Integrable (fun n : ℕ => (n : ℝ) ^ 2) (poissonMeasure r) := by
  have hs := PoissonCount.hasSum_secondMoment r
  have hnorm : HasSum (fun n : ℕ => ‖(n : ℝ) ^ 2‖ * (poissonMeasure r).real {n})
      ((r : ℝ) ^ 2 + (r : ℝ)) := by
    refine hs.congr_fun fun n => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), poissonMeasure_real_singleton]
    ring
  refine ⟨(measurable_of_countable _).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun _ => sq_nonneg _)]
  have hsum_enn : (∫⁻ n : ℕ, ENNReal.ofReal ((n : ℝ) ^ 2) ∂poissonMeasure r) =
      ∑' n : ℕ, ENNReal.ofReal (‖(n : ℝ) ^ 2‖ * (poissonMeasure r).real {n}) := by
    rw [lintegral_countable']
    refine tsum_congr fun n => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ENNReal.ofReal_mul (sq_nonneg _),
      measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  rw [hsum_enn, ← ENNReal.ofReal_tsum_of_nonneg
    (fun n => mul_nonneg (norm_nonneg _) measureReal_nonneg) hnorm.summable]
  exact ENNReal.ofReal_lt_top

private theorem ae_forall_mem_restrict4 {μ : Measure Event4} {D : Set Event4}
    (hD : MeasurableSet D) [IsFiniteMeasure (μ.restrict D)] [NeZero (μ.restrict D)] (ρ : ℝ≥0) :
    ∀ᵐ s ∂finiteVolumeLaw ρ (μ.restrict D), ∀ i : ℕ, s.2 i ∈ D := by
  let μD : Measure Event4 := μ.restrict D
  let m : ENNReal := μD Set.univ
  let P : Measure Event4 := m⁻¹ • μD
  have hPprob : IsProbabilityMeasure P := by
    refine ⟨?_⟩
    simp only [P, smul_apply, smul_eq_mul]
    exact ENNReal.inv_mul_cancel
      (fun h => NeZero.ne μD (Measure.measure_univ_eq_zero.mp h)) (measure_ne_top _ _)
  have hPc : P Dᶜ = 0 := by
    simp only [P, μD, smul_apply, smul_eq_mul, Measure.restrict_apply hD.compl,
      compl_inter_self, measure_empty, mul_zero]
  have hpi : ∀ i : ℕ, ∀ᵐ seq ∂placementLaw P, seq i ∈ D := by
    intro i
    have hmap : (placementLaw P).map (fun seq : ℕ → Event4 => seq i) = P :=
      (measurePreserving_eval_infinitePi (fun _ : ℕ => P) i).map_eq
    rw [ae_iff]
    have hpre : {seq : ℕ → Event4 | ¬ seq i ∈ D} = (fun seq : ℕ → Event4 => seq i) ⁻¹' Dᶜ := rfl
    rw [hpre, ← Measure.map_apply (measurable_pi_apply i) hD.compl, hmap, hPc]
  have hall : ∀ᵐ seq ∂placementLaw P, ∀ i : ℕ, seq i ∈ D := ae_all_iff.mpr hpi
  have hsnd : Measure.map Prod.snd (finiteVolumeLaw ρ μD) = placementLaw P := by
    unfold finiteVolumeLaw spatialLaw
    rw [Measure.map_snd_prod, measure_univ, one_smul]
  have hmeas : MeasurableSet {seq : ℕ → Event4 | ∀ i : ℕ, seq i ∈ D} := by
    have : {seq : ℕ → Event4 | ∀ i : ℕ, seq i ∈ D} =
        ⋂ i : ℕ, (fun seq : ℕ → Event4 => seq i) ⁻¹' D := by
      ext seq; simp
    rw [this]
    exact MeasurableSet.iInter fun i => hD.preimage (measurable_pi_apply i)
  rw [ae_iff] at hall ⊢
  change (finiteVolumeLaw ρ μD) (Prod.snd ⁻¹' {seq : ℕ → Event4 | ∀ i : ℕ, seq i ∈ D}ᶜ) = 0
  rw [← Measure.map_apply measurable_snd hmeas.compl, hsnd]
  exact hall

private theorem openInterval_subset_past {p x : Event4} :
    openInterval p x ⊆ chronologicalPast x := fun _ hz => hz.2

private theorem openInterval_subset_of_mem {p x y : Event4} (hy : y ∈ openInterval p x) :
    openInterval y x ⊆ openInterval p x := by
  intro z hz
  have h1 : ‖z.2 - p.2‖ ≤ ‖z.2 - y.2‖ + ‖y.2 - p.2‖ := by
    have := norm_add_le (z.2 - y.2) (y.2 - p.2)
    simpa [sub_add_sub_cancel] using this
  exact ⟨by linarith [hy.1, hz.1], hz.2⟩

private theorem memLp_weightedSum4 (r : ℝ≥0) (P : Measure Event4) [IsProbabilityMeasure P]
    (x : Event4) (w : ℕ → ℝ) (W : ℝ) (hw : ∀ n, |w n| ≤ W)
    {g : Event4 → ℝ} (hg : Measurable g) (M : ℝ) (hM : ∀ y, |g y| ≤ M) :
    MemLp (weightedSum4 x w g) 2 (spatialLaw r P) := by
  have hW0 : 0 ≤ W := (abs_nonneg _).trans (hw 0)
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM (0, 0))
  rw [memLp_two_iff_integrable_sq (measurable_weightedSum4 x w hg).aestronglyMeasurable]
  have hdom : Integrable (fun s : ℕ × (ℕ → Event4) => (W * M) ^ 2 * (s.1 : ℝ) ^ 2)
      (spatialLaw r P) :=
    ((integrable_poisson_sq r).const_mul ((W * M) ^ 2)).comp_fst (placementLaw P)
  refine hdom.mono' ((measurable_weightedSum4 x w hg).pow_const 2).aestronglyMeasurable
    (Filter.Eventually.of_forall fun s => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  have habs : |weightedSum4 x w g s| ≤ W * M * (s.1 : ℝ) := by
    unfold weightedSum4
    calc
      |∑ i ∈ Finset.range s.1, g (s.2 i) * w (natCountIn4 (openInterval (s.2 i) x) s)|
          ≤ ∑ i ∈ Finset.range s.1,
              |g (s.2 i) * w (natCountIn4 (openInterval (s.2 i) x) s)| :=
            Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i ∈ Finset.range s.1, (W * M) := by
            refine Finset.sum_le_sum fun i _ => ?_
            rw [abs_mul, mul_comm W M]
            exact mul_le_mul (hM _) (hw _) (abs_nonneg _) hM0
      _ = W * M * (s.1 : ℝ) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_comm]
  have hsq := sq_le_sq' (by linarith [abs_nonneg (weightedSum4 x w g s)]) habs
  rw [sq_abs] at hsq
  calc
    (weightedSum4 x w g s) ^ 2 ≤ (W * M * (s.1 : ℝ)) ^ 2 := hsq
    _ = (W * M) ^ 2 * (s.1 : ℝ) ^ 2 := by ring

private theorem smearedTipSum4_ae_eq_weightedSum4
    {H : ℝ} (hH : 0 < H) {p x : Event4} (hx : x.1 < 0)
    (hpx : p ∈ chronologicalPast x) (ρ : ℝ≥0) (ε : ℝ) (φ : Event4 → ℝ) :
    letI : IsFiniteMeasure ((deSitter4Measure H).restrict (openInterval p x)) :=
      isFiniteMeasure_deSitter4Measure_openInterval hH hx
    letI : NeZero ((deSitter4Measure H).restrict (openInterval p x)) :=
      neZero_deSitter4Measure_openInterval hH hx hpx
    smearedTipSum4 ε φ x =ᵐ[
      finiteVolumeLaw ρ ((deSitter4Measure H).restrict (openInterval p x))]
      weightedSum4 x (bd4SmearWeight ε) ((openInterval p x).indicator φ) := by
  have hfin : IsFiniteMeasure ((deSitter4Measure H).restrict (openInterval p x)) :=
    isFiniteMeasure_deSitter4Measure_openInterval hH hx
  have hne : NeZero ((deSitter4Measure H).restrict (openInterval p x)) :=
    neZero_deSitter4Measure_openInterval hH hx hpx
  filter_upwards [ae_forall_mem_restrict4 (μ := deSitter4Measure H)
    (isOpen_openInterval p x).measurableSet ρ] with s hs
  unfold smearedTipSum4 weightedSum4
  refine Finset.sum_congr rfl fun i _ => ?_
  have hsi : s.2 i ∈ openInterval p x := hs i
  have hsp : s.2 i ∈ chronologicalPast x := openInterval_subset_past hsi
  simp only [Set.indicator_of_mem hsi, Set.indicator_of_mem hsp]

theorem memLp_smearedSprinkledOperator4
    {H : ℝ} (hH : 0 < H) {p x : Event4} (hx : x.1 < 0)
    (hpx : p ∈ chronologicalPast x) (ρ : ℝ≥0) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    {φ : Event4 → ℝ} (hφ : Measurable φ) {M : ℝ}
    (hbound : ∀ y ∈ openInterval p x, |φ y| ≤ M) :
    letI : IsFiniteMeasure ((deSitter4Measure H).restrict (openInterval p x)) :=
      isFiniteMeasure_deSitter4Measure_openInterval hH hx
    letI : NeZero ((deSitter4Measure H).restrict (openInterval p x)) :=
      neZero_deSitter4Measure_openInterval hH hx hpx
    MemLp (smearedSprinkledOperator4 (ρ : ℝ) ε φ x) 2
      (finiteVolumeLaw ρ ((deSitter4Measure H).restrict (openInterval p x))) := by
  have hfin : IsFiniteMeasure ((deSitter4Measure H).restrict (openInterval p x)) :=
    isFiniteMeasure_deSitter4Measure_openInterval hH hx
  have hne : NeZero ((deSitter4Measure H).restrict (openInterval p x)) :=
    neZero_deSitter4Measure_openInterval hH hx hpx
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hbound _ (midpoint_mem_openInterval hpx))
  let D : Set Event4 := openInterval p x
  have hDm : MeasurableSet D := (isOpen_openInterval p x).measurableSet
  have hφD_bd : ∀ y, |D.indicator φ y| ≤ M := fun y => by
    by_cases hy : y ∈ D
    · simpa [Set.indicator_of_mem hy] using hbound y hy
    · simpa [Set.indicator_of_notMem hy] using hM0
  have hmem_w : MemLp (weightedSum4 x (bd4SmearWeight ε) (D.indicator φ)) 2
      (finiteVolumeLaw ρ ((deSitter4Measure H).restrict D)) :=
    memLp_weightedSum4 _ _ x (bd4SmearWeight ε) 16 (abs_bd4SmearWeight_le hε0 hε1)
      (hφ.indicator hDm) M hφD_bd
  have hmem_tip : MemLp (smearedTipSum4 ε φ x) 2
      (finiteVolumeLaw ρ ((deSitter4Measure H).restrict D)) :=
    hmem_w.ae_eq (smearedTipSum4_ae_eq_weightedSum4 hH hx hpx ρ ε φ).symm
  unfold smearedSprinkledOperator4
  exact ((memLp_const (-φ x)).add (hmem_tip.const_mul ε)).const_mul _

private theorem integral_natCountIn4_eq_poisson (r : ℝ≥0) (P : Measure Event4)
    [IsProbabilityMeasure P] (B : Set Event4) (hB : MeasurableSet B) (w : ℕ → ℝ) :
    (∫ s, w (natCountIn4 B s) ∂spatialLaw r P) =
      ∫ n : ℕ, w n ∂poissonMeasure (r * (P B).toNNReal) := by
  let F : ℝ → ℝ := fun t => w (Nat.floor t)
  have hF : Measurable F := (measurable_of_countable w).comp measurable_natFloor4
  have h1 : (∫ s, w (natCountIn4 B s) ∂spatialLaw r P) =
      ∫ s, F (countIn B s) ∂spatialLaw r P := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun s => ?_)
    simp [F, natCountIn4_eq_floor_countIn]
  rw [h1, ← integral_map (countIn_measurable B hB).aemeasurable hF.aestronglyMeasurable,
    countIn_law r P B hB,
    integral_map (measurable_of_countable _).aemeasurable hF.aestronglyMeasurable]
  refine integral_congr_ae (Filter.Eventually.of_forall fun n => ?_)
  simp [F]

private theorem expected_weightedSum4 (r : ℝ≥0) (P : Measure Event4) [IsProbabilityMeasure P]
    (x : Event4) (w : ℕ → ℝ) (W : ℝ) (hw : ∀ n, |w n| ≤ W)
    {g : Event4 → ℝ} (hg : Measurable g) (M : ℝ) (hM : ∀ y, |g y| ≤ M) :
    (∫ s, weightedSum4 x w g s ∂spatialLaw r P) =
      (r : ℝ) * ∫ y : Event4,
        g y * (∫ n : ℕ, w n ∂poissonMeasure (r * (P (openInterval y x)).toNNReal)) ∂P := by
  have hW0 : 0 ≤ W := (abs_nonneg _).trans (hw 0)
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM (0, 0))
  have hWM : ∀ (n : ℕ) (y : Event4), ‖g y * w n‖ ≤ W * M := fun n y => by
    rw [Real.norm_eq_abs, abs_mul, mul_comm W M]
    exact mul_le_mul (hM y) (hw n) (abs_nonneg _) hM0
  have hS_int : Integrable (weightedSum4 x w g) (spatialLaw r P) :=
    (memLp_weightedSum4 r P x w W hw hg M hM).integrable one_le_two
  let term : ℕ × (Event4 × (ℕ → Event4)) → ℝ := fun q =>
    g q.2.1 * w (natCountIn4 (openInterval q.2.1 x) (q.1, q.2.2))
  have hterm_meas : Measurable term := by
    refine measurable_from_prod_countable_right fun n => ?_
    exact (hg.comp measurable_fst).mul
      ((measurable_of_countable w).comp
        (measurable_natCountIn4_openInterval_comp x n measurable_fst measurable_snd))
  have hterm_int : Integrable term ((poissonMeasure r).prod (P.prod (placementLaw P))) :=
    Integrable.of_bound hterm_meas.aestronglyMeasurable (W * M)
      (Filter.Eventually.of_forall fun _ => hWM _ _)
  let J : ℕ → ℝ := fun m =>
    ∫ q : Event4 × (ℕ → Event4), term (m, q) ∂(P.prod (placementLaw P))
  let T : ℕ → ℝ := fun n => ∫ seq, weightedSum4 x w g (n, seq) ∂placementLaw P
  have hJ : Integrable J (poissonMeasure r) := hterm_int.integral_prod_left
  have hT : Integrable T (poissonMeasure r) := hS_int.integral_prod_left
  have hT0 : T 0 = 0 := by simp [T, weightedSum4]
  have hTs : ∀ m : ℕ, T (m + 1) = ((m + 1 : ℕ) : ℝ) * J m := by
    intro m
    have hmi : ∀ i : ℕ, Measurable fun seq : ℕ → Event4 =>
        g (seq i) * w (natCountIn4 (openInterval (seq i) x) (m + 1, seq)) := fun i =>
      (hg.comp (measurable_pi_apply i)).mul
        ((measurable_of_countable w).comp
          (measurable_natCountIn4_openInterval_comp x (m + 1)
            (measurable_pi_apply i) measurable_id))
    have hinti : ∀ i : ℕ, Integrable (fun seq : ℕ → Event4 =>
        g (seq i) * w (natCountIn4 (openInterval (seq i) x) (m + 1, seq)))
        (placementLaw P) := fun i =>
      Integrable.of_bound (hmi i).aestronglyMeasurable (W * M)
        (Filter.Eventually.of_forall fun _ => hWM _ _)
    dsimp only [T, weightedSum4]
    rw [integral_finsetSum _ fun i _ => hinti i]
    have hsingle : ∀ i ∈ Finset.range (m + 1),
        (∫ seq, g (seq i) * w (natCountIn4 (openInterval (seq i) x) (m + 1, seq))
          ∂placementLaw P) = J m := by
      intro i hi
      have hi' : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      conv_lhs => rw [← map_insertPoint P i]
      rw [integral_map (measurable_insertPoint i).aemeasurable (hmi i).aestronglyMeasurable]
      refine integral_congr_ae (Filter.Eventually.of_forall fun q => ?_)
      have hcnt : natCountIn4 (openInterval q.1 x) (m + 1, insertPoint i q) =
          natCountIn4 (openInterval q.1 x) (m, q.2) := by
        have h := sum_insertPoint ((openInterval q.1 x).indicator fun _ => (1 : ℝ)) hi' q
        rw [Set.indicator_of_notMem (notMem_openInterval_self x q.1), zero_add] at h
        have h' : (natCountIn4 (openInterval q.1 x) (m + 1, insertPoint i q) : ℝ) =
            (natCountIn4 (openInterval q.1 x) (m, q.2) : ℝ) := by
          simpa [natCountIn4_cast_eq_countIn, countIn] using h
        exact_mod_cast h'
      simp only [insertPoint_self, hcnt, term]
    rw [Finset.sum_congr rfl hsingle, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have sJ := (hasSum_integral_poissonMeasure hJ).mul_left (r : ℝ)
  have sT := hasSum_integral_poissonMeasure hT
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
  have hleft : ∫ s, weightedSum4 x w g s ∂spatialLaw r P = ∫ n, T n ∂poissonMeasure r :=
    integral_prod _ hS_int
  rw [hleft, hTJ]
  congr 1
  have hJy : ∫ n, J n ∂poissonMeasure r =
      ∫ y : Event4, (∫ n, (∫ seq, term (n, (y, seq))
        ∂placementLaw P) ∂poissonMeasure r) ∂P := by
    have h1 : ∀ n, J n = ∫ y : Event4, (∫ seq, term (n, (y, seq))
        ∂placementLaw P) ∂P := fun n =>
      integral_prod _ (Integrable.of_bound
        ((hterm_meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable) (W * M)
        (Filter.Eventually.of_forall fun _ => hWM _ _))
    simp only [h1]
    refine integral_integral_swap (f := fun (n : ℕ) (y : Event4) =>
      ∫ seq, term (n, (y, seq)) ∂placementLaw P) ?_
    have h2 : StronglyMeasurable fun q : (ℕ × Event4) × (ℕ → Event4) =>
        term (q.1.1, (q.1.2, q.2)) :=
      (hterm_meas.comp ((measurable_fst.comp measurable_fst).prodMk
        ((measurable_snd.comp measurable_fst).prodMk measurable_snd))).stronglyMeasurable
    refine Integrable.of_bound
      ((h2.integral_prod_right' (ν := placementLaw P)).aestronglyMeasurable)
      (W * M) (Filter.Eventually.of_forall fun _ => ?_)
    refine (norm_integral_le_of_norm_le_const (Filter.Eventually.of_forall fun _ =>
      hWM _ _)).trans (le_of_eq ?_)
    rw [probReal_univ, mul_one]
  rw [hJy]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  dsimp only
  have hpm : Measurable fun s : ℕ × (ℕ → Event4) => term (s.1, (y, s.2)) :=
    hterm_meas.comp (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))
  have hpint : Integrable (fun s : ℕ × (ℕ → Event4) => term (s.1, (y, s.2)))
      ((poissonMeasure r).prod (placementLaw P)) :=
    Integrable.of_bound hpm.aestronglyMeasurable (W * M)
      (Filter.Eventually.of_forall fun _ => hWM _ _)
  have h3 : ∫ n, (∫ seq, term (n, (y, seq)) ∂placementLaw P) ∂poissonMeasure r =
      ∫ s, term (s.1, (y, s.2)) ∂spatialLaw r P :=
    (integral_prod _ hpint).symm
  rw [h3]
  change (∫ s, g y * w (natCountIn4 (openInterval y x) s) ∂spatialLaw r P) = _
  rw [integral_const_mul,
    integral_natCountIn4_eq_poisson r P (openInterval y x)
      (isOpen_openInterval y x).measurableSet w]

private theorem integral_fin3_poisson_map4 (r₀ r₁ r₂ : ℝ≥0)
    (f : ℕ → ℕ → ℕ → ℝ) (C : ℝ) (hf : ∀ a b c, |f a b c| ≤ C) :
    (∫ v : Fin 3 → ℝ, f (Nat.floor (v 0)) (Nat.floor (v 1)) (Nat.floor (v 2))
        ∂Measure.pi (fun i : Fin 3 =>
          (poissonMeasure (![r₀, r₁, r₂] i)).map (fun n : ℕ => (n : ℝ)))) =
      ∫ a : ℕ, (∫ b : ℕ, (∫ c : ℕ, f a b c ∂poissonMeasure r₂)
        ∂poissonMeasure r₁) ∂poissonMeasure r₀ := by
  let g : (Fin 3 → ℕ) → (Fin 3 → ℝ) := fun v i => (v i : ℝ)
  have hg_meas : Measurable g := Measurable.of_eval fun i =>
    (measurable_of_countable _).comp (measurable_pi_apply i)
  have hmap_pi : (Measure.pi (fun i : Fin 3 => poissonMeasure (![r₀, r₁, r₂] i))).map g =
      Measure.pi (fun i : Fin 3 =>
        (poissonMeasure (![r₀, r₁, r₂] i)).map (fun n : ℕ => (n : ℝ))) := by
    symm
    refine Measure.pi_eq fun s hs => ?_
    rw [Measure.map_apply hg_meas (MeasurableSet.univ_pi hs)]
    have hpre : g ⁻¹' Set.univ.pi s =
        Set.univ.pi (fun i => (fun n : ℕ => (n : ℝ)) ⁻¹' s i) := by
      ext v; simp [g, Set.mem_pi]
    rw [hpre, Measure.pi_pi]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Measure.map_apply (measurable_of_countable _) (hs i)]
  let F : (Fin 3 → ℝ) → ℝ := fun v => f (Nat.floor (v 0)) (Nat.floor (v 1)) (Nat.floor (v 2))
  have hF_meas : Measurable F := by
    let h0 : Measurable fun v : Fin 3 → ℝ =>
        (Nat.floor (v 0), Nat.floor (v 1), Nat.floor (v 2)) :=
      (measurable_natFloor4.comp (measurable_pi_apply 0)).prodMk
        ((measurable_natFloor4.comp (measurable_pi_apply 1)).prodMk
          (measurable_natFloor4.comp (measurable_pi_apply 2)))
    exact (measurable_of_countable (fun t : ℕ × ℕ × ℕ => f t.1 t.2.1 t.2.2)).comp h0
  change ∫ v, F v ∂_ = _
  rw [← hmap_pi, integral_map hg_meas.aemeasurable hF_meas.aestronglyMeasurable]
  have hcomp : ∀ v : Fin 3 → ℕ, F (g v) = f (v 0) (v 1) (v 2) := fun v => by simp [F, g]
  simp_rw [hcomp]
  have he1 := measurePreserving_piFinSuccAbove
    (fun i : Fin 3 => poissonMeasure (![r₀, r₁, r₂] i)) 0
  have he2 := measurePreserving_piFinSuccAbove
    (fun i : Fin 2 => poissonMeasure (![r₁, r₂] i)) 0
  have he3 : MeasurePreserving (fun v : Fin 1 → ℕ => v 0)
      (Measure.pi fun _ : Fin 1 => poissonMeasure r₂) (poissonMeasure r₂) :=
    measurePreserving_eval (fun _ : Fin 1 => poissonMeasure r₂) 0
  have h2_eq : (fun i : Fin 2 => poissonMeasure (![r₀, r₁, r₂] ((0 : Fin 3).succAbove i))) =
      fun i : Fin 2 => poissonMeasure (![r₁, r₂] i) := by
    funext i; fin_cases i <;> rfl
  have h3_eq : (fun i : Fin 1 => poissonMeasure (![r₁, r₂] ((0 : Fin 2).succAbove i))) =
      fun _ : Fin 1 => poissonMeasure r₂ := by
    funext i; fin_cases i; rfl
  have he1' : MeasurePreserving
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℕ) 0)
      (Measure.pi fun i : Fin 3 => poissonMeasure (![r₀, r₁, r₂] i))
      ((poissonMeasure r₀).prod (Measure.pi fun i : Fin 2 => poissonMeasure (![r₁, r₂] i))) := by
    simpa only [h2_eq, Matrix.cons_val_zero] using he1
  have he2' : MeasurePreserving
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 2 => ℕ) 0)
      (Measure.pi fun i : Fin 2 => poissonMeasure (![r₁, r₂] i))
      ((poissonMeasure r₁).prod (Measure.pi fun _ : Fin 1 => poissonMeasure r₂)) := by
    simpa only [h3_eq, Matrix.cons_val_zero] using he2
  have hmp23 : MeasurePreserving
      (fun v : Fin 2 → ℕ => (v 0, v 1))
      (Measure.pi fun i : Fin 2 => poissonMeasure (![r₁, r₂] i))
      ((poissonMeasure r₁).prod (poissonMeasure r₂)) :=
    ((MeasurePreserving.id (poissonMeasure r₁)).prod he3).comp he2'
  have hmp123 : MeasurePreserving
      (fun v : Fin 3 → ℕ => (v 0, (v 1, v 2)))
      (Measure.pi fun i : Fin 3 => poissonMeasure (![r₀, r₁, r₂] i))
      ((poissonMeasure r₀).prod ((poissonMeasure r₁).prod (poissonMeasure r₂))) :=
    ((MeasurePreserving.id (poissonMeasure r₀)).prod hmp23).comp he1'
  let f3 : ℕ × (ℕ × ℕ) → ℝ := fun t => f t.1 t.2.1 t.2.2
  have hf3_int : Integrable f3
      ((poissonMeasure r₀).prod ((poissonMeasure r₁).prod (poissonMeasure r₂))) :=
    Integrable.of_bound (measurable_of_countable f3).aestronglyMeasurable C
      (Filter.Eventually.of_forall fun t => by
        rw [Real.norm_eq_abs]; exact hf t.1 t.2.1 t.2.2)
  have hmap_int := integral_map
    (μ := Measure.pi fun i : Fin 3 => poissonMeasure (![r₀, r₁, r₂] i))
    hmp123.measurable.aemeasurable (measurable_of_countable f3).aestronglyMeasurable
  rw [hmp123.map_eq] at hmap_int
  change ∫ v : Fin 3 → ℕ, f3 (v 0, (v 1, v 2)) ∂_ = _
  rw [← hmap_int, integral_prod _ hf3_int]
  refine integral_congr_ae (Filter.Eventually.of_forall fun a => ?_)
  exact integral_prod _ (Integrable.of_bound (measurable_of_countable _).aestronglyMeasurable C
    (Filter.Eventually.of_forall fun bc => by rw [Real.norm_eq_abs]; exact hf a bc.1 bc.2))

private theorem integral_three_disjoint_natCountIn4 (r : ℝ≥0) (P : Measure Event4)
    [IsProbabilityMeasure P] (B₀ B₁ B₂ : Set Event4)
    (h₀ : MeasurableSet B₀) (h₁ : MeasurableSet B₁) (h₂ : MeasurableSet B₂)
    (h01 : Disjoint B₀ B₁) (h02 : Disjoint B₀ B₂) (h12 : Disjoint B₁ B₂)
    (f : ℕ → ℕ → ℕ → ℝ) (C : ℝ) (hf : ∀ a b c, |f a b c| ≤ C) :
    (∫ s, f (natCountIn4 B₀ s) (natCountIn4 B₁ s) (natCountIn4 B₂ s) ∂spatialLaw r P) =
      ∫ a : ℕ, (∫ b : ℕ, (∫ c : ℕ, f a b c
        ∂poissonMeasure (r * (P B₂).toNNReal))
        ∂poissonMeasure (r * (P B₁).toNNReal))
        ∂poissonMeasure (r * (P B₀).toNNReal) := by
  let A : Fin 3 → Set Event4 := ![B₀, B₁, B₂]
  have hA : ∀ i : Fin 3, MeasurableSet (A i) := fun i => by fin_cases i <;> assumption
  have hdisj : Pairwise fun i j : Fin 3 => Disjoint (A i) (A j) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [A, Disjoint.symm]
  have hlaw := countIn_family_law_of_pairwise_disjoint r P A hA hdisj
  let F : (Fin 3 → ℝ) → ℝ := fun v => f (Nat.floor (v 0)) (Nat.floor (v 1)) (Nat.floor (v 2))
  have hF_meas : Measurable F := by
    let h0 : Measurable fun v : Fin 3 → ℝ =>
        (Nat.floor (v 0), Nat.floor (v 1), Nat.floor (v 2)) :=
      (measurable_natFloor4.comp (measurable_pi_apply 0)).prodMk
        ((measurable_natFloor4.comp (measurable_pi_apply 1)).prodMk
          (measurable_natFloor4.comp (measurable_pi_apply 2)))
    exact (measurable_of_countable (fun t : ℕ × ℕ × ℕ => f t.1 t.2.1 t.2.2)).comp h0
  have hm : Measurable (fun s (i : Fin 3) => countIn (A i) s) :=
    Measurable.of_eval fun i => countIn_measurable (A i) (hA i)
  have h1 : (∫ s, f (natCountIn4 B₀ s) (natCountIn4 B₁ s) (natCountIn4 B₂ s) ∂spatialLaw r P) =
      ∫ s, F (fun i => countIn (A i) s) ∂spatialLaw r P := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun s => ?_)
    have hA0 : A 0 = B₀ := rfl
    have hA1 : A 1 = B₁ := rfl
    have hA2 : A 2 = B₂ := rfl
    dsimp only [F]
    rw [hA0, hA1, hA2, natCountIn4_eq_floor_countIn, natCountIn4_eq_floor_countIn,
      natCountIn4_eq_floor_countIn]
  rw [h1, ← integral_map hm.aemeasurable hF_meas.aestronglyMeasurable, hlaw]
  have hvec : ∀ i : Fin 3, r * (P (A i)).toNNReal =
      ![r * (P B₀).toNNReal, r * (P B₁).toNNReal, r * (P B₂).toNNReal] i := fun i => by
    fin_cases i <;> rfl
  simp_rw [hvec]
  exact integral_fin3_poisson_map4 _ _ _ f C hf

open Classical in
private theorem measurable_offDiagTerm4 (x : Event4) (w : ℕ → ℝ) {g : Event4 → ℝ}
    (hg : Measurable g) :
    Measurable fun q : ℕ × ((Event4 × Event4) × (ℕ → Event4)) =>
      (g q.2.1.1 * w (natCountIn4 (openInterval q.2.1.1 x) (q.1, q.2.2) +
          (if q.2.1.2 ∈ openInterval q.2.1.1 x then 1 else 0))) *
      (g q.2.1.2 * w (natCountIn4 (openInterval q.2.1.2 x) (q.1, q.2.2) +
          (if q.2.1.1 ∈ openInterval q.2.1.2 x then 1 else 0))) := by
  have h1 : Measurable fun q : ℕ × ((Event4 × Event4) × (ℕ → Event4)) =>
      natCountIn4 (openInterval q.2.1.1 x) (q.1, q.2.2) :=
    measurable_from_prod_countable_right
      (f := fun q : ℕ × ((Event4 × Event4) × (ℕ → Event4)) =>
        natCountIn4 (openInterval q.2.1.1 x) (q.1, q.2.2)) fun n =>
      measurable_natCountIn4_openInterval_comp x n (measurable_fst.comp measurable_fst)
        measurable_snd
  have h2 : Measurable fun q : ℕ × ((Event4 × Event4) × (ℕ → Event4)) =>
      natCountIn4 (openInterval q.2.1.2 x) (q.1, q.2.2) :=
    measurable_from_prod_countable_right
      (f := fun q : ℕ × ((Event4 × Event4) × (ℕ → Event4)) =>
        natCountIn4 (openInterval q.2.1.2 x) (q.1, q.2.2)) fun n =>
      measurable_natCountIn4_openInterval_comp x n (measurable_snd.comp measurable_fst)
        measurable_snd
  have hp12 : Measurable fun q : ℕ × ((Event4 × Event4) × (ℕ → Event4)) => q.2.1 :=
    measurable_fst.comp measurable_snd
  have hS1 : MeasurableSet {q : ℕ × ((Event4 × Event4) × (ℕ → Event4)) |
      q.2.1.2 ∈ openInterval q.2.1.1 x} := by
    have heq : {q : ℕ × ((Event4 × Event4) × (ℕ → Event4)) |
        q.2.1.2 ∈ openInterval q.2.1.1 x} =
        (fun q : ℕ × ((Event4 × Event4) × (ℕ → Event4)) => q.2.1) ⁻¹'
          {p : Event4 × Event4 | p.2 ∈ openInterval p.1 x} := by
      ext q; rfl
    rw [heq]
    exact (measurableSet_openInterval_pair x).preimage hp12
  have hS2 : MeasurableSet {q : ℕ × ((Event4 × Event4) × (ℕ → Event4)) |
      q.2.1.1 ∈ openInterval q.2.1.2 x} := by
    have heq : {q : ℕ × ((Event4 × Event4) × (ℕ → Event4)) |
        q.2.1.1 ∈ openInterval q.2.1.2 x} =
        (Prod.swap ∘ fun q : ℕ × ((Event4 × Event4) × (ℕ → Event4)) => q.2.1) ⁻¹'
          {p : Event4 × Event4 | p.2 ∈ openInterval p.1 x} := by
      ext q; rfl
    rw [heq]
    exact (measurableSet_openInterval_pair x).preimage (measurable_swap.comp hp12)
  have hi1 : Measurable fun q : ℕ × ((Event4 × Event4) × (ℕ → Event4)) =>
      if q.2.1.2 ∈ openInterval q.2.1.1 x then (1 : ℕ) else 0 := by
    have heq : (fun q : ℕ × ((Event4 × Event4) × (ℕ → Event4)) =>
        if q.2.1.2 ∈ openInterval q.2.1.1 x then (1 : ℕ) else 0) =
        {q : ℕ × ((Event4 × Event4) × (ℕ → Event4)) |
          q.2.1.2 ∈ openInterval q.2.1.1 x}.indicator (fun _ => (1 : ℕ)) := by
      funext q
      by_cases h : q.2.1.2 ∈ openInterval q.2.1.1 x
      · simp [h]
      · simp [h]
    rw [heq]
    exact measurable_const.indicator hS1
  have hi2 : Measurable fun q : ℕ × ((Event4 × Event4) × (ℕ → Event4)) =>
      if q.2.1.1 ∈ openInterval q.2.1.2 x then (1 : ℕ) else 0 := by
    have heq : (fun q : ℕ × ((Event4 × Event4) × (ℕ → Event4)) =>
        if q.2.1.1 ∈ openInterval q.2.1.2 x then (1 : ℕ) else 0) =
        {q : ℕ × ((Event4 × Event4) × (ℕ → Event4)) |
          q.2.1.1 ∈ openInterval q.2.1.2 x}.indicator (fun _ => (1 : ℕ)) := by
      funext q
      by_cases h : q.2.1.1 ∈ openInterval q.2.1.2 x
      · simp [h]
      · simp [h]
    rw [heq]
    exact measurable_const.indicator hS2
  have hadd : Measurable fun p : ℕ × ℕ => p.1 + p.2 := measurable_of_countable _
  have hw1 : Measurable fun q : ℕ × ((Event4 × Event4) × (ℕ → Event4)) =>
      w (natCountIn4 (openInterval q.2.1.1 x) (q.1, q.2.2) +
        (if q.2.1.2 ∈ openInterval q.2.1.1 x then 1 else 0)) :=
    (measurable_of_countable w).comp (hadd.comp (h1.prodMk hi1))
  have hw2 : Measurable fun q : ℕ × ((Event4 × Event4) × (ℕ → Event4)) =>
      w (natCountIn4 (openInterval q.2.1.2 x) (q.1, q.2.2) +
        (if q.2.1.1 ∈ openInterval q.2.1.2 x then 1 else 0)) :=
    (measurable_of_countable w).comp (hadd.comp (h2.prodMk hi2))
  exact ((hg.comp (measurable_fst.comp hp12)).mul hw1).mul
    ((hg.comp (measurable_snd.comp hp12)).mul hw2)

open Classical in
private theorem expected_offDiagSum4_single (P : Measure Event4) [IsProbabilityMeasure P]
    (x : Event4) (w : ℕ → ℝ) (W : ℝ) (hw : ∀ n, |w n| ≤ W)
    {g : Event4 → ℝ} (hg : Measurable g) (M : ℝ) (hM : ∀ y, |g y| ≤ M)
    (m i j : ℕ) (hi_lt : i < m + 2) (hj_lt : j < m + 2) (hne : i ≠ j) :
    (∫ seq, (g (seq i) * w (natCountIn4 (openInterval (seq i) x) (m + 2, seq))) *
          (g (seq j) * w (natCountIn4 (openInterval (seq j) x) (m + 2, seq)))
      ∂placementLaw P) =
      ∫ q : (Event4 × Event4) × (ℕ → Event4),
        (g q.1.1 * w (natCountIn4 (openInterval q.1.1 x) (m, q.2) +
            (if q.1.2 ∈ openInterval q.1.1 x then 1 else 0))) *
        (g q.1.2 * w (natCountIn4 (openInterval q.1.2 x) (m, q.2) +
            (if q.1.1 ∈ openInterval q.1.2 x then 1 else 0)))
      ∂((P.prod P).prod (placementLaw P)) := by
  have hW0 : 0 ≤ W := (abs_nonneg _).trans (hw 0)
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM (0, 0))
  have hWM2 : ∀ (n₁ n₂ : ℕ) (y₁ y₂ : Event4),
      ‖(g y₁ * w n₁) * (g y₂ * w n₂)‖ ≤ (W * M) ^ 2 := fun n₁ n₂ y₁ y₂ => by
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, sq]
    have h1 : |g y₁| * |w n₁| ≤ W * M := by
      rw [mul_comm W M]; exact mul_le_mul (hM y₁) (hw n₁) (abs_nonneg _) hM0
    have h2 : |g y₂| * |w n₂| ≤ W * M := by
      rw [mul_comm W M]; exact mul_le_mul (hM y₂) (hw n₂) (abs_nonneg _) hM0
    exact mul_le_mul h1 h2 (by positivity) (by positivity)
  let j' : ℕ := if j < i then j else j - 1
  have hskip : skipIndex i j' = j := by
    dsimp only [j', skipIndex]
    by_cases hlt : j < i
    · simp only [hlt, ↓reduceIte]
    · have hge' : ¬ j - 1 < i := by omega
      simp only [hlt, hge', ↓reduceIte]
      omega
  have hj'_le : j' ≤ m := by dsimp only [j']; split_ifs <;> omega
  have hi_le : i ≤ m + 1 := by omega
  let ins2 : (Event4 × Event4) × (ℕ → Event4) → (ℕ → Event4) :=
    fun q => insertPoint i (q.1.1, insertPoint j' (q.1.2, q.2))
  let F : (ℕ → Event4) → ℝ := fun seq =>
    (g (seq i) * w (natCountIn4 (openInterval (seq i) x) (m + 2, seq))) *
    (g (seq j) * w (natCountIn4 (openInterval (seq j) x) (m + 2, seq)))
  let term2m : (Event4 × Event4) × (ℕ → Event4) → ℝ := fun q =>
    (g q.1.1 * w (natCountIn4 (openInterval q.1.1 x) (m, q.2) +
        (if q.1.2 ∈ openInterval q.1.1 x then 1 else 0))) *
    (g q.1.2 * w (natCountIn4 (openInterval q.1.2 x) (m, q.2) +
        (if q.1.1 ∈ openInterval q.1.2 x then 1 else 0)))
  have hF_meas : Measurable F :=
    ((hg.comp (measurable_pi_apply i)).mul
      ((measurable_of_countable w).comp
        (measurable_natCountIn4_openInterval_comp x (m + 2)
          (measurable_pi_apply i) measurable_id))).mul
    ((hg.comp (measurable_pi_apply j)).mul
      ((measurable_of_countable w).comp
        (measurable_natCountIn4_openInterval_comp x (m + 2)
          (measurable_pi_apply j) measurable_id)))
  have hpt : ∀ (y₁ y₂ : Event4) (seq : ℕ → Event4),
      F (ins2 ((y₁, y₂), seq)) = term2m ((y₁, y₂), seq) := by
    intro y₁ y₂ seq
    have hev1 : ins2 ((y₁, y₂), seq) i = y₁ := insertPoint_self i _
    have hev2 : ins2 ((y₁, y₂), seq) j = y₂ := by
      dsimp only [ins2]
      rw [← hskip, insertPoint_skip]
      dsimp only
      exact insertPoint_self j' (y₂, seq)
    have hsum_ins2 : ∀ B : Set Event4,
        natCountIn4 B (m + 2, ins2 ((y₁, y₂), seq)) =
          (if y₁ ∈ B then 1 else 0) + (if y₂ ∈ B then 1 else 0) + natCountIn4 B (m, seq) := by
      intro B
      have h1 := sum_insertPoint (B.indicator fun _ => (1 : ℝ)) hi_le
        (y₁, insertPoint j' (y₂, seq))
      have h2 := sum_insertPoint (B.indicator fun _ => (1 : ℝ)) hj'_le (y₂, seq)
      rw [h2] at h1
      have hcast : (natCountIn4 B (m + 2, ins2 ((y₁, y₂), seq)) : ℝ) =
          ((if y₁ ∈ B then (1 : ℕ) else 0) + (if y₂ ∈ B then (1 : ℕ) else 0) +
            natCountIn4 B (m, seq) : ℕ) := by
        rw [natCountIn4_cast_eq_countIn, countIn]
        push_cast
        rw [natCountIn4_cast_eq_countIn, countIn]
        have hi1 : B.indicator (fun _ => (1 : ℝ)) y₁ = if y₁ ∈ B then 1 else 0 := by
          by_cases hy : y₁ ∈ B <;> simp [hy]
        have hi2 : B.indicator (fun _ => (1 : ℝ)) y₂ = if y₂ ∈ B then 1 else 0 := by
          by_cases hy : y₂ ∈ B <;> simp [hy]
        linarith
      exact_mod_cast hcast
    have hc1 : natCountIn4 (openInterval y₁ x) (m + 2, ins2 ((y₁, y₂), seq)) =
        natCountIn4 (openInterval y₁ x) (m, seq) +
          (if y₂ ∈ openInterval y₁ x then 1 else 0) := by
      rw [hsum_ins2, ite_eq_right (fun h => (notMem_openInterval_self x y₁ h).elim),
        zero_add, add_comm]
    have hc2 : natCountIn4 (openInterval y₂ x) (m + 2, ins2 ((y₁, y₂), seq)) =
        natCountIn4 (openInterval y₂ x) (m, seq) +
          (if y₁ ∈ openInterval y₂ x then 1 else 0) := by
      rw [hsum_ins2, ite_eq_right (fun h => (notMem_openInterval_self x y₂ h).elim),
        add_zero, add_comm]
    dsimp only [F, term2m]
    rw [hev1, hev2, hc1, hc2]
  have hstep1 : (∫ seq, F seq ∂placementLaw P) =
      ∫ y₁ : Event4, (∫ seq', F (insertPoint i (y₁, seq')) ∂placementLaw P) ∂P := by
    conv_lhs => rw [← map_insertPoint P i]
    rw [integral_map (measurable_insertPoint i).aemeasurable hF_meas.aestronglyMeasurable]
    exact integral_prod _ (Integrable.of_bound
      (hF_meas.comp (measurable_insertPoint i)).aestronglyMeasurable ((W * M) ^ 2)
      (Filter.Eventually.of_forall fun _ => hWM2 _ _ _ _))
  have hstep2 : ∀ y₁ : Event4,
      (∫ seq', F (insertPoint i (y₁, seq')) ∂placementLaw P) =
        ∫ y₂ : Event4, (∫ seq, term2m ((y₁, y₂), seq) ∂placementLaw P) ∂P := by
    intro y₁
    have hFm : Measurable fun seq' : ℕ → Event4 => F (insertPoint i (y₁, seq')) :=
      hF_meas.comp ((measurable_insertPoint i).comp (measurable_const.prodMk measurable_id))
    have hFm2 : Measurable fun q : Event4 × (ℕ → Event4) =>
        F (insertPoint i (y₁, insertPoint j' q)) :=
      hFm.comp (measurable_insertPoint j')
    conv_lhs => rw [← map_insertPoint P j']
    rw [integral_map (measurable_insertPoint j').aemeasurable hFm.aestronglyMeasurable]
    rw [integral_prod (fun q : Event4 × (ℕ → Event4) =>
        F (insertPoint i (y₁, insertPoint j' q)))
      (Integrable.of_bound hFm2.aestronglyMeasurable ((W * M) ^ 2)
        (Filter.Eventually.of_forall fun _ => hWM2 _ _ _ _))]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y₂ => ?_)
    refine integral_congr_ae (Filter.Eventually.of_forall fun seq => ?_)
    exact hpt y₁ y₂ seq
  have ht_int_m : Integrable term2m ((P.prod P).prod (placementLaw P)) :=
    Integrable.of_bound
      ((measurable_offDiagTerm4 x w hg).comp
        (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      ((W * M) ^ 2) (Filter.Eventually.of_forall fun _ => hWM2 _ _ _ _)
  change (∫ seq, F seq ∂placementLaw P) = ∫ q, term2m q ∂((P.prod P).prod (placementLaw P))
  rw [hstep1]
  simp_rw [hstep2]
  rw [integral_prod _ ht_int_m]
  exact (integral_prod _ ht_int_m.integral_prod_left).symm

open Classical in
private theorem expected_offDiagSum4 (r : ℝ≥0) (P : Measure Event4) [IsProbabilityMeasure P]
    (x : Event4) (w : ℕ → ℝ) (W : ℝ) (hw : ∀ n, |w n| ≤ W)
    {g : Event4 → ℝ} (hg : Measurable g) (M : ℝ) (hM : ∀ y, |g y| ≤ M) :
    (∫ s, offDiagSum4 x w g s ∂spatialLaw r P) =
      (r : ℝ) ^ 2 * ∫ y : Event4 × Event4,
        g y.1 * g y.2 *
          (∫ a : ℕ, (∫ b : ℕ, (∫ c : ℕ,
              w (a + c + (if y.2 ∈ openInterval y.1 x then 1 else 0)) *
              w (b + c + (if y.1 ∈ openInterval y.2 x then 1 else 0))
            ∂poissonMeasure (r * (P (openInterval y.1 x ∩ openInterval y.2 x)).toNNReal))
            ∂poissonMeasure (r * (P (openInterval y.2 x \ openInterval y.1 x)).toNNReal))
            ∂poissonMeasure (r * (P (openInterval y.1 x \ openInterval y.2 x)).toNNReal))
        ∂(P.prod P) := by
  have hW0 : 0 ≤ W := (abs_nonneg _).trans (hw 0)
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM (0, 0))
  have hWM2 : ∀ (n₁ n₂ : ℕ) (y₁ y₂ : Event4),
      ‖(g y₁ * w n₁) * (g y₂ * w n₂)‖ ≤ (W * M) ^ 2 := fun n₁ n₂ y₁ y₂ => by
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, sq]
    have h1 : |g y₁| * |w n₁| ≤ W * M := by
      rw [mul_comm W M]; exact mul_le_mul (hM y₁) (hw n₁) (abs_nonneg _) hM0
    have h2 : |g y₂| * |w n₂| ≤ W * M := by
      rw [mul_comm W M]; exact mul_le_mul (hM y₂) (hw n₂) (abs_nonneg _) hM0
    exact mul_le_mul h1 h2 (by positivity) (by positivity)
  have hS_int : Integrable (offDiagSum4 x w g) (spatialLaw r P) := by
    refine (((integrable_poisson_sq r).comp_fst (placementLaw P)).const_mul ((W * M) ^ 2)).mono'
      (measurable_offDiagSum4 x w hg).aestronglyMeasurable
      (Filter.Eventually.of_forall fun s => ?_)
    refine (norm_sum_le _ _).trans ?_
    refine (Finset.sum_le_sum fun ij _ => hWM2 _ _ _ _).trans ?_
    rw [Finset.sum_const, Finset.offDiag_card, Finset.card_range, nsmul_eq_mul]
    have hle : ((s.1 * s.1 - s.1 : ℕ) : ℝ) ≤ (s.1 : ℝ) ^ 2 := by
      have hnat : s.1 * s.1 - s.1 ≤ s.1 * s.1 := Nat.sub_le _ _
      exact_mod_cast (by simp [sq, hnat] : s.1 * s.1 - s.1 ≤ s.1 ^ 2)
    nlinarith [sq_nonneg (W * M)]
  let term2 : ℕ × ((Event4 × Event4) × (ℕ → Event4)) → ℝ := fun q =>
    (g q.2.1.1 * w (natCountIn4 (openInterval q.2.1.1 x) (q.1, q.2.2) +
        (if q.2.1.2 ∈ openInterval q.2.1.1 x then 1 else 0))) *
    (g q.2.1.2 * w (natCountIn4 (openInterval q.2.1.2 x) (q.1, q.2.2) +
        (if q.2.1.1 ∈ openInterval q.2.1.2 x then 1 else 0)))
  have hterm2_meas : Measurable term2 := measurable_offDiagTerm4 x w hg
  have hterm2_int : Integrable term2
      ((poissonMeasure r).prod ((P.prod P).prod (placementLaw P))) :=
    Integrable.of_bound hterm2_meas.aestronglyMeasurable ((W * M) ^ 2)
      (Filter.Eventually.of_forall fun _ => hWM2 _ _ _ _)
  let J : ℕ → ℝ := fun m =>
    ∫ q : (Event4 × Event4) × (ℕ → Event4), term2 (m, q) ∂((P.prod P).prod (placementLaw P))
  let T : ℕ → ℝ := fun n => ∫ seq, offDiagSum4 x w g (n, seq) ∂placementLaw P
  have hJ : Integrable J (poissonMeasure r) := hterm2_int.integral_prod_left
  have hT : Integrable T (poissonMeasure r) := hS_int.integral_prod_left
  have hT0 : T 0 = 0 := by simp [T, offDiagSum4]
  have hT1 : T 1 = 0 := by simp [T, offDiagSum4]
  have hTs : ∀ m : ℕ, T (m + 2) = ((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) * J m := by
    intro m
    have hmij : ∀ ij : ℕ × ℕ, Measurable fun seq : ℕ → Event4 =>
        (g (seq ij.1) * w (natCountIn4 (openInterval (seq ij.1) x) (m + 2, seq))) *
        (g (seq ij.2) * w (natCountIn4 (openInterval (seq ij.2) x) (m + 2, seq))) := fun ij =>
      ((hg.comp (measurable_pi_apply ij.1)).mul
        ((measurable_of_countable w).comp
          (measurable_natCountIn4_openInterval_comp x (m + 2)
            (measurable_pi_apply ij.1) measurable_id))).mul
      ((hg.comp (measurable_pi_apply ij.2)).mul
        ((measurable_of_countable w).comp
          (measurable_natCountIn4_openInterval_comp x (m + 2)
            (measurable_pi_apply ij.2) measurable_id)))
    have hintij : ∀ ij : ℕ × ℕ, Integrable (fun seq : ℕ → Event4 =>
        (g (seq ij.1) * w (natCountIn4 (openInterval (seq ij.1) x) (m + 2, seq))) *
        (g (seq ij.2) * w (natCountIn4 (openInterval (seq ij.2) x) (m + 2, seq))))
        (placementLaw P) := fun ij =>
      Integrable.of_bound (hmij ij).aestronglyMeasurable ((W * M) ^ 2)
        (Filter.Eventually.of_forall fun _ => hWM2 _ _ _ _)
    dsimp only [T, offDiagSum4]
    rw [integral_finsetSum _ fun ij _ => hintij ij]
    have hsingle : ∀ ij ∈ (Finset.range (m + 2)).offDiag,
        (∫ seq, (g (seq ij.1) * w (natCountIn4 (openInterval (seq ij.1) x) (m + 2, seq))) *
              (g (seq ij.2) * w (natCountIn4 (openInterval (seq ij.2) x) (m + 2, seq)))
          ∂placementLaw P) = J m := by
      intro ⟨i, j⟩ hij
      rcases Finset.mem_offDiag.mp hij with ⟨hi, hj, hne⟩
      exact expected_offDiagSum4_single P x w W hw hg M hM m i j
        (Finset.mem_range.mp hi) (Finset.mem_range.mp hj) hne
    rw [Finset.sum_congr rfl hsingle, Finset.sum_const, Finset.offDiag_card, Finset.card_range,
      nsmul_eq_mul]
    have hcard : (((m + 2) * (m + 2) - (m + 2) : ℕ) : ℝ) =
        ((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) := by
      have hnat : (m + 2) * (m + 2) - (m + 2) = (m + 2) * (m + 1) := by
        rw [show (m + 2) * (m + 2) = (m + 2) * (m + 1) + (m + 2) by ring, Nat.add_sub_cancel]
      rw [hnat, Nat.cast_mul]
    rw [hcard]
  have sJ := (hasSum_integral_poissonMeasure hJ).mul_left ((r : ℝ) ^ 2)
  have sT := hasSum_integral_poissonMeasure hT
  have hshift : HasSum (fun m : ℕ => (Real.exp (-(r : ℝ)) * (r : ℝ) ^ (m + 2) /
      ((m + 2).factorial : ℝ)) • T (m + 2)) ((r : ℝ) ^ 2 * ∫ n, J n ∂poissonMeasure r) := by
    have hfun : (fun m : ℕ => (Real.exp (-(r : ℝ)) * (r : ℝ) ^ (m + 2) /
        ((m + 2).factorial : ℝ)) • T (m + 2)) = fun m : ℕ => (r : ℝ) ^ 2 *
          ((Real.exp (-(r : ℝ)) * (r : ℝ) ^ m / (m.factorial : ℝ)) • J m) := by
      funext m
      have h1 := PoissonCount.weighted_mass_succ r (m + 1)
      have h2 := PoissonCount.weighted_mass_succ r m
      simp only [smul_eq_mul, hTs]
      calc
        Real.exp (-(r : ℝ)) * (r : ℝ) ^ (m + 2) / ((m + 2).factorial : ℝ) *
            (((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) * J m)
            = (Real.exp (-(r : ℝ)) * (r : ℝ) ^ (m + 1 + 1) / ((m + 1 + 1).factorial : ℝ) *
                ((m + 1 + 1 : ℕ) : ℝ)) * ((m + 1 : ℕ) : ℝ) * J m := by ring
        _ = (r : ℝ) * (Real.exp (-(r : ℝ)) * (r : ℝ) ^ (m + 1) / ((m + 1).factorial : ℝ) *
              ((m + 1 : ℕ) : ℝ)) * J m := by rw [h1]; ring
        _ = (r : ℝ) ^ 2 * (Real.exp (-(r : ℝ)) * (r : ℝ) ^ m / (m.factorial : ℝ) * J m) := by
              rw [h2]; ring
    rw [hfun]
    exact sJ
  have hshift' := (hasSum_nat_add_iff (f := fun n : ℕ =>
    (Real.exp (-(r : ℝ)) * (r : ℝ) ^ n / (n.factorial : ℝ)) • T n) 2).mp hshift
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, hT0, hT1, smul_zero, add_zero]
    at hshift'
  have hTJ : ∫ n, T n ∂poissonMeasure r = (r : ℝ) ^ 2 * ∫ n, J n ∂poissonMeasure r :=
    sT.unique hshift'
  have hleft : ∫ s, offDiagSum4 x w g s ∂spatialLaw r P = ∫ n, T n ∂poissonMeasure r :=
    integral_prod _ hS_int
  rw [hleft, hTJ]
  congr 1
  have hJp : ∫ n, J n ∂poissonMeasure r =
      ∫ y : Event4 × Event4, (∫ n, (∫ seq, term2 (n, (y, seq)) ∂placementLaw P)
        ∂poissonMeasure r) ∂(P.prod P) := by
    have h1 : ∀ n, J n = ∫ y : Event4 × Event4,
        (∫ seq, term2 (n, (y, seq)) ∂placementLaw P) ∂(P.prod P) := fun n =>
      integral_prod _ (Integrable.of_bound
        ((hterm2_meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable)
        ((W * M) ^ 2) (Filter.Eventually.of_forall fun _ => hWM2 _ _ _ _))
    simp only [h1]
    refine integral_integral_swap (f := fun (n : ℕ) (y : Event4 × Event4) =>
      ∫ seq, term2 (n, (y, seq)) ∂placementLaw P) ?_
    have h2 : StronglyMeasurable fun q : (ℕ × (Event4 × Event4)) × (ℕ → Event4) =>
        term2 (q.1.1, (q.1.2, q.2)) :=
      (hterm2_meas.comp ((measurable_fst.comp measurable_fst).prodMk
        ((measurable_snd.comp measurable_fst).prodMk measurable_snd))).stronglyMeasurable
    refine Integrable.of_bound
      (h2.integral_prod_right' (ν := placementLaw P)).aestronglyMeasurable ((W * M) ^ 2)
      (Filter.Eventually.of_forall fun _ => ?_)
    refine (norm_integral_le_of_norm_le_const (Filter.Eventually.of_forall fun _ =>
      hWM2 _ _ _ _)).trans (le_of_eq ?_)
    rw [probReal_univ, mul_one]
  rw [hJp]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ⟨y₁, y₂⟩ => ?_)
  dsimp only
  have hpm2 : Measurable fun s : ℕ × (ℕ → Event4) => term2 (s.1, ((y₁, y₂), s.2)) :=
    hterm2_meas.comp (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))
  have hpint : Integrable (fun s : ℕ × (ℕ → Event4) => term2 (s.1, ((y₁, y₂), s.2)))
      ((poissonMeasure r).prod (placementLaw P)) :=
    Integrable.of_bound hpm2.aestronglyMeasurable ((W * M) ^ 2)
      (Filter.Eventually.of_forall fun _ => hWM2 _ _ _ _)
  have h3 : ∫ n, (∫ seq, term2 (n, ((y₁, y₂), seq)) ∂placementLaw P) ∂poissonMeasure r =
      ∫ s, term2 (s.1, ((y₁, y₂), s.2)) ∂spatialLaw r P :=
    (integral_prod _ hpint).symm
  rw [h3]
  set B₀ : Set Event4 := openInterval y₁ x \ openInterval y₂ x
  set B₁ : Set Event4 := openInterval y₂ x \ openInterval y₁ x
  set B₂ : Set Event4 := openInterval y₁ x ∩ openInterval y₂ x
  have hA1 : MeasurableSet (openInterval y₁ x) := (isOpen_openInterval y₁ x).measurableSet
  have hA2 : MeasurableSet (openInterval y₂ x) := (isOpen_openInterval y₂ x).measurableSet
  have h01 : Disjoint B₀ B₁ := Set.disjoint_left.mpr fun _ h1 h2 => h1.2 h2.1
  have h02 : Disjoint B₀ B₂ := Set.disjoint_left.mpr fun _ h1 h2 => h1.2 h2.2
  have h12 : Disjoint B₁ B₂ := Set.disjoint_left.mpr fun _ h1 h2 => h1.2 h2.1
  have hu1 : openInterval y₁ x = B₀ ∪ B₂ :=
    (Set.sdiff_union_inter (openInterval y₁ x) (openInterval y₂ x)).symm
  have hu2 : openInterval y₂ x = B₁ ∪ B₂ := by
    dsimp only [B₁, B₂]
    rw [Set.inter_comm]
    exact (Set.sdiff_union_inter (openInterval y₂ x) (openInterval y₁ x)).symm
  have hrew : (fun s : ℕ × (ℕ → Event4) => term2 (s.1, ((y₁, y₂), s.2))) =
      fun s => g y₁ * g y₂ *
        (w (natCountIn4 B₀ s + natCountIn4 B₂ s + (if y₂ ∈ openInterval y₁ x then 1 else 0)) *
         w (natCountIn4 B₁ s + natCountIn4 B₂ s + (if y₁ ∈ openInterval y₂ x then 1 else 0))) := by
    funext s
    dsimp only [term2]
    rw [hu1, natCountIn4_union_disjoint B₀ B₂ h02 s, ← hu1,
      hu2, natCountIn4_union_disjoint B₁ B₂ h12 s]
    ring
  rw [hrew, integral_const_mul]
  congr 1
  exact integral_three_disjoint_natCountIn4 r P B₀ B₁ B₂ (hA1.diff hA2) (hA2.diff hA1)
    (hA1.inter hA2) h01 h02 h12
    (fun a b c => w (a + c + (if y₂ ∈ openInterval y₁ x then 1 else 0)) *
      w (b + c + (if y₁ ∈ openInterval y₂ x then 1 else 0))) (W ^ 2)
    (fun a b c => by rw [abs_mul, sq]; exact mul_le_mul (hw _) (hw _) (abs_nonneg _) hW0)

private theorem expected_smearedSprinkledOperator4_eq_integral
    {H : ℝ} (hH : 0 < H) {p x : Event4} (hx : x.1 < 0)
    (hpx : p ∈ chronologicalPast x) (ρ : ℝ≥0) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    {φ : Event4 → ℝ} (hφ : Measurable φ) {M : ℝ}
    (hbound : ∀ y ∈ openInterval p x, |φ y| ≤ M) :
    letI : IsFiniteMeasure ((deSitter4Measure H).restrict (openInterval p x)) :=
      isFiniteMeasure_deSitter4Measure_openInterval hH hx
    letI : NeZero ((deSitter4Measure H).restrict (openInterval p x)) :=
      neZero_deSitter4Measure_openInterval hH hx hpx
    (∫ s, smearedSprinkledOperator4 (ρ : ℝ) ε φ x s
        ∂finiteVolumeLaw ρ ((deSitter4Measure H).restrict (openInterval p x))) =
      bdElementCoefficient 4 * Real.sqrt (ε * (ρ : ℝ)) *
        (-φ x + ε * (ρ : ℝ) * ∫ y in openInterval p x,
          φ y * layerKernel (ε * (ρ : ℝ) * deSitter4DiamondVolume H y x)
            ∂deSitter4Measure H) := by
  have hfin : IsFiniteMeasure ((deSitter4Measure H).restrict (openInterval p x)) :=
    isFiniteMeasure_deSitter4Measure_openInterval hH hx
  have hne : NeZero ((deSitter4Measure H).restrict (openInterval p x)) :=
    neZero_deSitter4Measure_openInterval hH hx hpx
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hbound _ (midpoint_mem_openInterval hpx))
  let D : Set Event4 := openInterval p x
  have hDm : MeasurableSet D := (isOpen_openInterval p x).measurableSet
  let μD : Measure Event4 := (deSitter4Measure H).restrict D
  let m : ENNReal := μD Set.univ
  have hm0 : m ≠ 0 := fun h => NeZero.ne μD (Measure.measure_univ_eq_zero.mp h)
  have hmt : m ≠ ⊤ := measure_ne_top _ _
  have hmr : m.toReal ≠ 0 := (ENNReal.toReal_pos hm0 hmt).ne'
  have hfac : ((ρ * m.toNNReal : ℝ≥0) : ℝ) * (m⁻¹).toReal = (ρ : ℝ) := by
    have hrate : ((ρ * m.toNNReal : ℝ≥0) : ℝ) = (ρ : ℝ) * m.toReal := by
      rw [NNReal.coe_mul]; rfl
    rw [hrate, ENNReal.toReal_inv, mul_assoc, mul_inv_cancel₀ hmr, mul_one]
  have hφD_bd : ∀ y, |D.indicator φ y| ≤ M := fun y => by
    by_cases hy : y ∈ D
    · simpa [Set.indicator_of_mem hy] using hbound y hy
    · simpa [Set.indicator_of_notMem hy] using hM0
  have htip_int : Integrable (smearedTipSum4 ε φ x) (finiteVolumeLaw ρ μD) :=
    ((memLp_weightedSum4 _ _ x (bd4SmearWeight ε) 16 (abs_bd4SmearWeight_le hε0 hε1)
      (hφ.indicator hDm) M hφD_bd).ae_eq
      (smearedTipSum4_ae_eq_weightedSum4 hH hx hpx ρ ε φ).symm).integrable one_le_two
  unfold smearedSprinkledOperator4
  rw [bdElementCoefficient_four, integral_const_mul,
    integral_add (integrable_const _) (htip_int.const_mul ε),
    integral_const, probReal_univ, one_smul, integral_const_mul,
    integral_congr_ae (smearedTipSum4_ae_eq_weightedSum4 hH hx hpx ρ ε φ),
    finiteVolumeLaw, expected_weightedSum4 _ _ x (bd4SmearWeight ε) 16
      (abs_bd4SmearWeight_le hε0 hε1) (hφ.indicator hDm) M hφD_bd,
    integral_smul_measure, smul_eq_mul]
  have hmul_id :
      ε * (((ρ * m.toNNReal : ℝ≥0) : ℝ) * ((m⁻¹).toReal *
        ∫ y in D, D.indicator φ y *
          (∫ n : ℕ, bd4SmearWeight ε n ∂poissonMeasure
            ((ρ * m.toNNReal) * ((m⁻¹ • μD) (openInterval y x)).toNNReal))
          ∂deSitter4Measure H)) =
      ε * (ρ : ℝ) *
        ∫ y in D, D.indicator φ y *
          (∫ n : ℕ, bd4SmearWeight ε n ∂poissonMeasure
            ((ρ * m.toNNReal) * ((m⁻¹ • μD) (openInterval y x)).toNNReal))
          ∂deSitter4Measure H := by
    rw [← mul_assoc ((ρ * m.toNNReal : ℝ≥0) : ℝ) (m⁻¹).toReal, hfac, ← mul_assoc]
  rw [hmul_id]
  congr 3
  refine setIntegral_congr_fun hDm fun y hy => ?_
  rw [Set.indicator_of_mem hy, integral_poisson_bd4SmearWeight _ hε0 hε1]
  have hsub : openInterval y x ⊆ D := openInterval_subset_of_mem hy
  have hvol : (((ρ * m.toNNReal) * ((m⁻¹ • μD) (openInterval y x)).toNNReal : ℝ≥0) : ℝ) =
      (ρ : ℝ) * deSitter4DiamondVolume H y x := by
    rw [NNReal.coe_mul]
    change ((ρ * m.toNNReal : ℝ≥0) : ℝ) * (m⁻¹ • μD).real (openInterval y x) = _
    rw [measureReal_ennreal_smul_apply, ← mul_assoc, hfac, Measure.real,
      Measure.restrict_eq_self _ hsub, deSitter4Measure_openInterval_eq hH hx hy.2]
  change φ y * layerKernel (ε * (((ρ * m.toNNReal) *
      ((m⁻¹ • μD) (openInterval y x)).toNNReal : ℝ≥0) : ℝ)) = _
  rw [hvol, mul_assoc]

theorem expected_smearedSprinkledOperator4_eq_unsmeared
    {H : ℝ} (hH : 0 < H) {p x : Event4} (hx : x.1 < 0)
    (hpx : p ∈ chronologicalPast x) (ρ ε : ℝ≥0) (hε1 : (ε : ℝ) ≤ 1)
    {φ : Event4 → ℝ} (hφ : Measurable φ) {M : ℝ}
    (hbound : ∀ y ∈ openInterval p x, |φ y| ≤ M) :
    letI : IsFiniteMeasure ((deSitter4Measure H).restrict (openInterval p x)) :=
      isFiniteMeasure_deSitter4Measure_openInterval hH hx
    letI : NeZero ((deSitter4Measure H).restrict (openInterval p x)) :=
      neZero_deSitter4Measure_openInterval hH hx hpx
    (∫ s, smearedSprinkledOperator4 (ρ : ℝ) (ε : ℝ) φ x s
        ∂finiteVolumeLaw ρ ((deSitter4Measure H).restrict (openInterval p x))) =
      ∫ s, sprinkledOperator ((ε * ρ : ℝ≥0) : ℝ) φ x s
        ∂finiteVolumeLaw (ε * ρ) ((deSitter4Measure H).restrict (openInterval p x)) := by
  have hfin : IsFiniteMeasure ((deSitter4Measure H).restrict (openInterval p x)) :=
    isFiniteMeasure_deSitter4Measure_openInterval hH hx
  have hne : NeZero ((deSitter4Measure H).restrict (openInterval p x)) :=
    neZero_deSitter4Measure_openInterval hH hx hpx
  have h1 := expected_smearedSprinkledOperator4_eq_integral hH hx hpx ρ ε.coe_nonneg hε1 hφ hbound
  have h2 := expected_smearedSprinkledOperator4_eq_integral hH hx hpx (ε * ρ) zero_le_one le_rfl
    hφ hbound
  have hrew : (fun s => sprinkledOperator ((ε * ρ : ℝ≥0) : ℝ) φ x s) =
      fun s => smearedSprinkledOperator4 ((ε * ρ : ℝ≥0) : ℝ) 1 φ x s := by
    funext s; exact (smearedSprinkledOperator4_one _ φ x s).symm
  rw [hrew, h1, h2]
  simp only [NNReal.coe_mul, one_mul]

private theorem binomWeight_succ (n k : ℕ) (ε : ℝ) :
    binomWeight (n + 1) k ε =
      (1 - ε) * binomWeight n k ε + (if k = 0 then 0 else ε * binomWeight n (k - 1) ε) := by
  rcases k with _ | k'
  · simp [binomWeight, pow_succ]
    ring
  · simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    unfold binomWeight
    by_cases h1 : k' + 1 ≤ n
    · have h2 : k' + 1 ≤ n + 1 := by omega
      have h3 : k' ≤ n := by omega
      rw [ite_eq_left h2, ite_eq_left h1, ite_eq_left h3, Nat.choose_succ_succ, Nat.cast_add]
      have hs1 : n + 1 - (k' + 1) = n - k' := by omega
      have hs2 : n - k' = (n - (k' + 1)) + 1 := by omega
      rw [hs1, hs2, pow_succ, pow_succ]
      ring
    · by_cases h2 : k' + 1 ≤ n + 1
      · have hkn : k' = n := by omega
        subst hkn
        have h3 : k' ≤ k' := le_rfl
        rw [ite_eq_left h2, ite_eq_right h1, ite_eq_left h3]
        simp [Nat.choose_self, pow_succ]
        ring
      · have h3 : ¬ k' ≤ n := by omega
        rw [ite_eq_right h2, ite_eq_right h1, ite_eq_right h3]
        ring

private def binomWeightAddSum (a c k : ℕ) (ε : ℝ) : ℝ :=
  ∑ r ∈ Finset.range (k + 1), binomWeight a (k - r) ε * binomWeight c r ε

private theorem binomWeight_add (a c k : ℕ) (ε : ℝ) :
    binomWeight (a + c) k ε = binomWeightAddSum a c k ε := by
  unfold binomWeightAddSum
  induction c generalizing k with
  | zero =>
    rw [add_zero, Finset.sum_range_succ']
    have hzero : ∑ r ∈ Finset.range k,
        binomWeight a (k - (r + 1)) ε * binomWeight 0 (r + 1) ε = 0 := by
      refine Finset.sum_eq_zero fun r _ => ?_
      simp [binomWeight]
    rw [hzero, zero_add, Nat.sub_zero]
    simp [binomWeight]
  | succ c ih =>
    rw [← Nat.add_assoc, binomWeight_succ, ih k]
    rcases k with _ | k'
    · simp [binomWeight, pow_succ]
      ring
    · simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      rw [ih k']
      have hsplit : ∑ r ∈ Finset.range (k' + 2),
          binomWeight a (k' + 1 - r) ε * binomWeight (c + 1) r ε =
          (1 - ε) * (∑ r ∈ Finset.range (k' + 2),
            binomWeight a (k' + 1 - r) ε * binomWeight c r ε) +
          ε * (∑ r ∈ Finset.range (k' + 1),
            binomWeight a (k' - r) ε * binomWeight c r ε) := by
        simp_rw [binomWeight_succ c _ ε, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
        congr 1
        · refine Finset.sum_congr rfl fun r _ => by ring
        · rw [Finset.sum_range_succ']
          simp only [↓reduceIte, mul_zero, add_zero]
          refine Finset.sum_congr rfl fun r _ => ?_
          have hsub : k' + 1 - (r + 1) = k' - r := by omega
          simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, hsub]
          ring
      rw [hsplit]

private theorem bd4SmearWeight_succ_sub (n : ℕ) (ε : ℝ) :
    bd4SmearWeight ε (n + 1) - bd4SmearWeight ε n =
      ε * (-10 * binomWeight n 0 ε + 25 * binomWeight n 1 ε -
        24 * binomWeight n 2 ε + 8 * binomWeight n 3 ε) := by
  unfold bd4SmearWeight
  rw [binomWeight_succ n 0 ε, binomWeight_succ n 1 ε,
    binomWeight_succ n 2 ε, binomWeight_succ n 3 ε]
  norm_num
  ring

private theorem descFactorial_cast_eq_prod (c p : ℕ) :
    (Nat.descFactorial c p : ℝ) = ∏ i ∈ Finset.range p, ((c : ℝ) - (i : ℝ)) := by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [Nat.descFactorial_succ, Nat.cast_mul, ih, Finset.prod_range_succ]
    by_cases hpc : p ≤ c
    · rw [Nat.cast_sub hpc, mul_comm]
    · have hlt : c < p := Nat.lt_of_not_ge hpc
      have h0 : Nat.descFactorial c p = 0 := Nat.descFactorial_eq_zero_iff_lt.mpr hlt
      have hprod0 : (∏ i ∈ Finset.range p, ((c : ℝ) - (i : ℝ))) = 0 :=
        Finset.prod_eq_zero (Finset.mem_range.mpr hlt) (sub_self _)
      rw [hprod0, mul_zero, zero_mul]

private theorem choose_cast_eq_descFactorial (c k : ℕ) :
    (Nat.choose c k : ℝ) * (k.factorial : ℝ) = (Nat.descFactorial c k : ℝ) := by
  have h : c.choose k * k.factorial = c.descFactorial k := by
    rw [mul_comm, Nat.descFactorial_eq_factorial_mul_choose]
  exact_mod_cast h

private def chooseMulDescSum (c r s : ℕ) : ℝ :=
  ∑ m ∈ Finset.range (min r s + 1),
    (Nat.descFactorial c (r + s - m) : ℝ) /
      (((r - m).factorial : ℝ) * ((s - m).factorial : ℝ) * (m.factorial : ℝ))

private theorem choose_mul_choose_eq_sum_desc (c : ℕ) {r s : ℕ} (hr : r ≤ 3) (hs : s ≤ 3) :
    (Nat.choose c r : ℝ) * (Nat.choose c s : ℝ) = chooseMulDescSum c r s := by
  unfold chooseMulDescSum
  have hch : ∀ k : ℕ, (Nat.choose c k : ℝ) =
      (Nat.descFactorial c k : ℝ) / (k.factorial : ℝ) := fun k => by
    rw [eq_div_iff (by positivity : (k.factorial : ℝ) ≠ 0)]
    exact choose_cast_eq_descFactorial c k
  rw [hch r, hch s]
  interval_cases r <;> interval_cases s <;>
    simp only [min_self,
      show min 0 1 = 0 by omega, show min 0 2 = 0 by omega, show min 0 3 = 0 by omega,
      show min 1 0 = 0 by omega, show min 1 2 = 1 by omega, show min 1 3 = 1 by omega,
      show min 2 0 = 0 by omega, show min 2 1 = 1 by omega, show min 2 3 = 2 by omega,
      show min 3 0 = 0 by omega, show min 3 1 = 1 by omega, show min 3 2 = 2 by omega,
      Finset.sum_range_succ, Finset.sum_range_zero, descFactorial_cast_eq_prod,
      Finset.prod_range_succ, Finset.prod_range_zero, Nat.factorial] <;>
    norm_num <;> ring

private def descPowTerm4 (w m : ℕ) (s : ℝ) : ℝ :=
  (Nat.descFactorial w m : ℝ) * s ^ (w - m)

private def binomMulDescSum (c r s : ℕ) (ε : ℝ) : ℝ :=
  ∑ m ∈ Finset.range (min r s + 1),
    (ε ^ (r + s) * (1 - ε) ^ (r + s - 2 * m) /
      (((r - m).factorial : ℝ) * ((s - m).factorial : ℝ) * (m.factorial : ℝ))) *
    descPowTerm4 c (r + s - m) ((1 - ε) ^ 2)

private theorem binomWeight_mul_eq_sum_desc (c : ℕ) {r s : ℕ} (hr : r ≤ 3) (hs : s ≤ 3)
    (ε : ℝ) :
    binomWeight c r ε * binomWeight c s ε = binomMulDescSum c r s ε := by
  unfold binomMulDescSum descPowTerm4
  by_cases hcr : r ≤ c
  · by_cases hcs : s ≤ c
    · unfold binomWeight
      rw [ite_eq_left hcr, ite_eq_left hcs]
      have hterm : ∀ m ∈ Finset.range (min r s + 1),
          (ε ^ (r + s) * (1 - ε) ^ (r + s - 2 * m) /
            (((r - m).factorial : ℝ) * ((s - m).factorial : ℝ) * (m.factorial : ℝ))) *
          ((Nat.descFactorial c (r + s - m) : ℝ) * ((1 - ε) ^ 2) ^ (c - (r + s - m))) =
          (ε ^ r * ε ^ s * ((1 - ε) ^ (c - r) * (1 - ε) ^ (c - s))) *
          ((Nat.descFactorial c (r + s - m) : ℝ) /
            (((r - m).factorial : ℝ) * ((s - m).factorial : ℝ) * (m.factorial : ℝ))) := by
        intro m hm
        have hm' : m ≤ min r s := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
        by_cases hp : r + s - m ≤ c
        · have hexp : (1 - ε) ^ (r + s - 2 * m) * ((1 - ε) ^ 2) ^ (c - (r + s - m)) =
              (1 - ε) ^ (c - r) * (1 - ε) ^ (c - s) := by
            rw [← pow_mul, ← pow_add, ← pow_add]
            congr 1
            omega
          rw [pow_add]
          calc
            ε ^ r * ε ^ s * (1 - ε) ^ (r + s - 2 * m) /
                (((r - m).factorial : ℝ) * ((s - m).factorial : ℝ) * (m.factorial : ℝ)) *
                ((Nat.descFactorial c (r + s - m) : ℝ) * ((1 - ε) ^ 2) ^ (c - (r + s - m)))
                = (ε ^ r * ε ^ s * ((1 - ε) ^ (r + s - 2 * m) *
                    ((1 - ε) ^ 2) ^ (c - (r + s - m)))) *
                  ((Nat.descFactorial c (r + s - m) : ℝ) /
                    (((r - m).factorial : ℝ) * ((s - m).factorial : ℝ) * (m.factorial : ℝ))) := by
                  ring
            _ = _ := by rw [hexp]
        · have h0 : Nat.descFactorial c (r + s - m) = 0 :=
            Nat.descFactorial_eq_zero_iff_lt.mpr (Nat.lt_of_not_ge hp)
          simp [h0]
      have hch := choose_mul_choose_eq_sum_desc c hr hs
      unfold chooseMulDescSum at hch
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, ← hch]
      ring
    · unfold binomWeight
      rw [ite_eq_right hcs, mul_zero]
      symm
      refine Finset.sum_eq_zero fun m hm => ?_
      have hm' : m ≤ min r s := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
      have hlt : c < r + s - m := by omega
      simp [Nat.descFactorial_eq_zero_iff_lt.mpr hlt]
  · unfold binomWeight
    rw [ite_eq_right hcr, zero_mul]
    symm
    refine Finset.sum_eq_zero fun m hm => ?_
    have hm' : m ≤ min r s := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    have hlt : c < r + s - m := by omega
    simp [Nat.descFactorial_eq_zero_iff_lt.mpr hlt]

private theorem hasSum_poisson_descPow4 (γ : ℝ≥0) (m : ℕ) (s : ℝ) :
    HasSum (fun w : ℕ =>
      (Real.exp (-(γ : ℝ)) * (γ : ℝ) ^ w / (w.factorial : ℝ)) * descPowTerm4 w m s)
      ((γ : ℝ) ^ m * Real.exp ((γ : ℝ) * (s - 1))) := by
  unfold descPowTerm4
  rw [← hasSum_nat_add_iff' m]
  have hzero : ∑ i ∈ Finset.range m,
      (Real.exp (-(γ : ℝ)) * (γ : ℝ) ^ i / (i.factorial : ℝ)) *
        ((Nat.descFactorial i m : ℝ) * s ^ (i - m)) = 0 := by
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [Nat.descFactorial_eq_zero_iff_lt.mpr (Finset.mem_range.mp hi)]
    simp
  rw [hzero, sub_zero]
  have hexp : HasSum (fun j : ℕ => ((γ : ℝ) * s) ^ j / (j.factorial : ℝ))
      (Real.exp ((γ : ℝ) * s)) := by
    simpa [Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp ((γ : ℝ) * s)
  have hscaled := hexp.mul_left (Real.exp (-(γ : ℝ)) * (γ : ℝ) ^ m)
  have hlim : Real.exp (-(γ : ℝ)) * (γ : ℝ) ^ m * Real.exp ((γ : ℝ) * s) =
      (γ : ℝ) ^ m * Real.exp ((γ : ℝ) * (s - 1)) := by
    have hmul : Real.exp (-(γ : ℝ)) * Real.exp ((γ : ℝ) * s) =
        Real.exp ((γ : ℝ) * (s - 1)) := by
      rw [← Real.exp_add]; congr 1; ring
    calc
      Real.exp (-(γ : ℝ)) * (γ : ℝ) ^ m * Real.exp ((γ : ℝ) * s)
          = (γ : ℝ) ^ m * (Real.exp (-(γ : ℝ)) * Real.exp ((γ : ℝ) * s)) := by ring
      _ = (γ : ℝ) ^ m * Real.exp ((γ : ℝ) * (s - 1)) := by rw [hmul]
  rw [hlim] at hscaled
  refine hscaled.congr_fun fun j => ?_
  have hdesc : (Nat.descFactorial (j + m) m : ℝ) * (j.factorial : ℝ) =
      ((j + m).factorial : ℝ) := by
    have hnat : Nat.descFactorial (j + m) m * j.factorial = (j + m).factorial := by
      have hch := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_left m j)
      rw [Nat.add_sub_cancel] at hch
      rw [Nat.descFactorial_eq_factorial_mul_choose]
      calc
        m.factorial * (j + m).choose m * j.factorial
            = (j + m).choose m * m.factorial * j.factorial := by ring
        _ = (j + m).factorial := hch
    exact_mod_cast hnat
  have hnej : (j.factorial : ℝ) ≠ 0 := by positivity
  have hnejm : ((j + m).factorial : ℝ) ≠ 0 := by positivity
  rw [Nat.add_sub_cancel, pow_add, mul_pow]
  have hdesc_div : (Nat.descFactorial (j + m) m : ℝ) / ((j + m).factorial : ℝ) =
      1 / (j.factorial : ℝ) := by
    rw [div_eq_div_iff hnejm hnej, one_mul, hdesc]
  symm
  calc
    Real.exp (-(γ : ℝ)) * (γ : ℝ) ^ m * ((γ : ℝ) ^ j * s ^ j / (j.factorial : ℝ))
        = Real.exp (-(γ : ℝ)) * (γ : ℝ) ^ j * (γ : ℝ) ^ m * s ^ j * (1 / (j.factorial : ℝ)) := by
          ring
    _ = Real.exp (-(γ : ℝ)) * (γ : ℝ) ^ j * (γ : ℝ) ^ m * s ^ j *
          ((Nat.descFactorial (j + m) m : ℝ) / ((j + m).factorial : ℝ)) := by rw [hdesc_div]
    _ = Real.exp (-(γ : ℝ)) * ((γ : ℝ) ^ j * (γ : ℝ) ^ m) / ((j + m).factorial : ℝ) *
          ((Nat.descFactorial (j + m) m : ℝ) * s ^ j) := by ring

private theorem integrable_poisson_descPow4 (γ : ℝ≥0) (m : ℕ) {s : ℝ} (hs0 : 0 ≤ s) :
    Integrable (fun w : ℕ => descPowTerm4 w m s) (poissonMeasure γ) := by
  unfold descPowTerm4
  have hs := hasSum_poisson_descPow4 γ m s
  unfold descPowTerm4 at hs
  have hnn : ∀ w : ℕ, 0 ≤ (Nat.descFactorial w m : ℝ) * s ^ (w - m) := fun w => by positivity
  have hnorm : HasSum (fun w : ℕ =>
      ‖(Nat.descFactorial w m : ℝ) * s ^ (w - m)‖ * (poissonMeasure γ).real {w})
      ((γ : ℝ) ^ m * Real.exp ((γ : ℝ) * (s - 1))) := by
    refine hs.congr_fun fun w => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (hnn w), poissonMeasure_real_singleton]
    ring
  refine ⟨(measurable_of_countable _).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall hnn)]
  have hsum_enn : (∫⁻ w : ℕ, ENNReal.ofReal ((Nat.descFactorial w m : ℝ) * s ^ (w - m))
        ∂poissonMeasure γ) =
      ∑' w : ℕ, ENNReal.ofReal
        (‖(Nat.descFactorial w m : ℝ) * s ^ (w - m)‖ * (poissonMeasure γ).real {w}) := by
    rw [lintegral_countable']
    refine tsum_congr fun w => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (hnn w), ENNReal.ofReal_mul (hnn w),
      measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  rw [hsum_enn, ← ENNReal.ofReal_tsum_of_nonneg
    (fun w => mul_nonneg (norm_nonneg _) measureReal_nonneg) hnorm.summable]
  exact ENNReal.ofReal_lt_top

private theorem integral_poisson_descPow4 (γ : ℝ≥0) (m : ℕ) {s : ℝ} (hs0 : 0 ≤ s) :
    (∫ w : ℕ, descPowTerm4 w m s ∂poissonMeasure γ) =
      (γ : ℝ) ^ m * Real.exp ((γ : ℝ) * (s - 1)) := by
  have h1 := hasSum_integral_poissonMeasure (integrable_poisson_descPow4 γ m hs0)
  have h2 := hasSum_poisson_descPow4 γ m s
  exact h1.unique (by simpa only [smul_eq_mul] using h2)

private def poissonBinomMulVal (γ : ℝ≥0) (r s : ℕ) (ε : ℝ) : ℝ :=
  Real.exp (-2 * ε * (γ : ℝ) + ε ^ 2 * (γ : ℝ)) *
    ∑ m ∈ Finset.range (min r s + 1),
      (ε * (γ : ℝ) * (1 - ε)) ^ (r - m) / ((r - m).factorial : ℝ) *
      ((ε * (γ : ℝ) * (1 - ε)) ^ (s - m) / ((s - m).factorial : ℝ)) *
      ((ε ^ 2 * (γ : ℝ)) ^ m / (m.factorial : ℝ))

private theorem integral_poisson_binomWeight_mul (γ : ℝ≥0) {r s : ℕ} (hr : r ≤ 3) (hs : s ≤ 3)
    (ε : ℝ) :
    (∫ c : ℕ, binomWeight c r ε * binomWeight c s ε ∂poissonMeasure γ) =
      poissonBinomMulVal γ r s ε := by
  unfold poissonBinomMulVal
  simp_rw [binomWeight_mul_eq_sum_desc _ hr hs ε]
  unfold binomMulDescSum
  rw [integral_finsetSum _ fun m _ =>
    (integrable_poisson_descPow4 γ (r + s - m) (sq_nonneg (1 - ε))).const_mul _]
  simp_rw [integral_const_mul, integral_poisson_descPow4 γ _ (sq_nonneg (1 - ε))]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hm' : m ≤ min r s := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  have hmr : m ≤ r := le_trans hm' (min_le_left _ _)
  have hms : m ≤ s := le_trans hm' (min_le_right _ _)
  have hexp : (γ : ℝ) * ((1 - ε) ^ 2 - 1) = -2 * ε * (γ : ℝ) + ε ^ 2 * (γ : ℝ) := by ring
  rw [hexp]
  have hp_ε : ε ^ (r + s) = ε ^ (r - m) * ε ^ (s - m) * (ε ^ 2) ^ m := by
    rw [← pow_mul, ← pow_add, ← pow_add]; congr 1; omega
  have hp_1m : (1 - ε) ^ (r + s - 2 * m) = (1 - ε) ^ (r - m) * (1 - ε) ^ (s - m) := by
    rw [← pow_add]; congr 1; omega
  have hp_γ : (γ : ℝ) ^ (r + s - m) = (γ : ℝ) ^ (r - m) * (γ : ℝ) ^ (s - m) * (γ : ℝ) ^ m := by
    rw [← pow_add, ← pow_add]; congr 1; omega
  rw [hp_ε, hp_1m, hp_γ]
  simp only [mul_pow]
  ring

private def threePoissonBinomVal (ξ₁ ξ₂ η : ℝ) (k j : ℕ) : ℝ :=
  Real.exp (-ξ₁ - ξ₂ + η) *
    ∑ m ∈ Finset.range (min k j + 1),
      (ξ₁ - η) ^ (k - m) / ((k - m).factorial : ℝ) *
      ((ξ₂ - η) ^ (j - m) / ((j - m).factorial : ℝ)) *
      (η ^ m / (m.factorial : ℝ))

private theorem integral_three_poisson_binomWeight (α β γ : ℝ≥0) {k j : ℕ}
    (hk : k ≤ 3) (hj : j ≤ 3) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    let ξ₁ := ε * ((α : ℝ) + (γ : ℝ))
    let ξ₂ := ε * ((β : ℝ) + (γ : ℝ))
    let η := ε ^ 2 * (γ : ℝ)
    (∫ a : ℕ, (∫ b : ℕ, (∫ c : ℕ,
        binomWeight (a + c) k ε * binomWeight (b + c) j ε
      ∂poissonMeasure γ) ∂poissonMeasure β) ∂poissonMeasure α) =
      threePoissonBinomVal ξ₁ ξ₂ η k j := by
  dsimp only
  unfold threePoissonBinomVal
  have hbw_le : ∀ (n p : ℕ), |binomWeight n p ε| ≤ 1 := fun n p => by
    rw [abs_of_nonneg (binomWeight_nonneg hε0 hε1)]
    exact binomWeight_le_one hε0 hε1
  have hinner : ∀ a b : ℕ,
      (∫ c : ℕ, binomWeight (a + c) k ε * binomWeight (b + c) j ε ∂poissonMeasure γ) =
      ∑ r ∈ Finset.range (k + 1), ∑ s ∈ Finset.range (j + 1),
        binomWeight a (k - r) ε * binomWeight b (j - s) ε *
          (∫ c : ℕ, binomWeight c r ε * binomWeight c s ε ∂poissonMeasure γ) := by
    intro a b
    have hpt : ∀ c : ℕ, binomWeight (a + c) k ε * binomWeight (b + c) j ε =
        ∑ r ∈ Finset.range (k + 1), ∑ s ∈ Finset.range (j + 1),
          (binomWeight a (k - r) ε * binomWeight b (j - s) ε) *
            (binomWeight c r ε * binomWeight c s ε) := by
      intro c
      rw [binomWeight_add a c k ε, binomWeight_add b c j ε]
      unfold binomWeightAddSum
      rw [Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => by ring
    simp_rw [hpt]
    have hint_c : ∀ r s : ℕ, Integrable (fun c : ℕ =>
        (binomWeight a (k - r) ε * binomWeight b (j - s) ε) *
          (binomWeight c r ε * binomWeight c s ε)) (poissonMeasure γ) := fun r s =>
      Integrable.of_bound (measurable_of_countable _).aestronglyMeasurable 1
        (Filter.Eventually.of_forall fun c => by
          rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul]
          have h1 : |binomWeight a (k - r) ε| * |binomWeight b (j - s) ε| ≤ 1 := by
            simpa using mul_le_mul (hbw_le a (k - r)) (hbw_le b (j - s)) (abs_nonneg _) zero_le_one
          have h2 : |binomWeight c r ε| * |binomWeight c s ε| ≤ 1 := by
            simpa using mul_le_mul (hbw_le c r) (hbw_le c s) (abs_nonneg _) zero_le_one
          simpa using mul_le_mul h1 h2 (by positivity) zero_le_one)
    rw [integral_finsetSum _ fun r _ => integrable_finsetSum _ fun s _ => hint_c r s]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [integral_finsetSum _ fun s _ => hint_c r s]
    refine Finset.sum_congr rfl fun s _ => integral_const_mul _ _
  simp_rw [hinner]
  have hint_b : ∀ (a r s : ℕ), Integrable (fun b : ℕ =>
      binomWeight a (k - r) ε * binomWeight b (j - s) ε *
        (∫ c : ℕ, binomWeight c r ε * binomWeight c s ε ∂poissonMeasure γ))
      (poissonMeasure β) := fun a r s =>
    Integrable.of_bound (measurable_of_countable _).aestronglyMeasurable
      (|binomWeight a (k - r) ε| *
        |∫ c : ℕ, binomWeight c r ε * binomWeight c s ε ∂poissonMeasure γ|)
      (Filter.Eventually.of_forall fun b => by
        rw [Real.norm_eq_abs, abs_mul, abs_mul]
        have h1 : |binomWeight a (k - r) ε| * |binomWeight b (j - s) ε| ≤
            |binomWeight a (k - r) ε| * 1 :=
          mul_le_mul_of_nonneg_left (hbw_le b (j - s)) (abs_nonneg _)
        rw [mul_one] at h1
        exact mul_le_mul_of_nonneg_right h1 (abs_nonneg _))
  have hmid : ∀ a : ℕ,
      (∫ b : ℕ, ∑ r ∈ Finset.range (k + 1), ∑ s ∈ Finset.range (j + 1),
          binomWeight a (k - r) ε * binomWeight b (j - s) ε *
            (∫ c : ℕ, binomWeight c r ε * binomWeight c s ε ∂poissonMeasure γ)
        ∂poissonMeasure β) =
      ∑ r ∈ Finset.range (k + 1), ∑ s ∈ Finset.range (j + 1),
        binomWeight a (k - r) ε *
          ((ε * (β : ℝ)) ^ (j - s) / ((j - s).factorial : ℝ) * Real.exp (-(ε * (β : ℝ)))) *
          (∫ c : ℕ, binomWeight c r ε * binomWeight c s ε ∂poissonMeasure γ) := by
    intro a
    rw [integral_finsetSum _ fun r _ => integrable_finsetSum _ fun s _ => hint_b a r s]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [integral_finsetSum _ fun s _ => hint_b a r s]
    refine Finset.sum_congr rfl fun s _ => ?_
    have hrew : (fun b : ℕ => binomWeight a (k - r) ε * binomWeight b (j - s) ε *
        (∫ c : ℕ, binomWeight c r ε * binomWeight c s ε ∂poissonMeasure γ)) =
        fun b => (binomWeight a (k - r) ε *
          (∫ c : ℕ, binomWeight c r ε * binomWeight c s ε ∂poissonMeasure γ)) *
          binomWeight b (j - s) ε := by
      funext b; ring
    rw [hrew, integral_const_mul, integral_poisson_binomWeight β (j - s) hε0 hε1]
    ring
  simp_rw [hmid]
  have hint_a : ∀ (r s : ℕ), Integrable (fun a : ℕ =>
      binomWeight a (k - r) ε *
        ((ε * (β : ℝ)) ^ (j - s) / ((j - s).factorial : ℝ) * Real.exp (-(ε * (β : ℝ)))) *
        (∫ c : ℕ, binomWeight c r ε * binomWeight c s ε ∂poissonMeasure γ))
      (poissonMeasure α) := fun r s =>
    Integrable.of_bound (measurable_of_countable _).aestronglyMeasurable
      (|((ε * (β : ℝ)) ^ (j - s) / ((j - s).factorial : ℝ) * Real.exp (-(ε * (β : ℝ)))) *
        (∫ c : ℕ, binomWeight c r ε * binomWeight c s ε ∂poissonMeasure γ)|)
      (Filter.Eventually.of_forall fun a => by
        rw [Real.norm_eq_abs, mul_assoc, abs_mul]
        exact (mul_le_mul_of_nonneg_right (hbw_le a (k - r)) (abs_nonneg _)).trans_eq (one_mul _))
  rw [integral_finsetSum _ fun r _ => integrable_finsetSum _ fun s _ => hint_a r s]
  have houter : ∀ r ∈ Finset.range (k + 1),
      (∫ a : ℕ, ∑ s ∈ Finset.range (j + 1),
          binomWeight a (k - r) ε *
            ((ε * (β : ℝ)) ^ (j - s) / ((j - s).factorial : ℝ) * Real.exp (-(ε * (β : ℝ)))) *
            (∫ c : ℕ, binomWeight c r ε * binomWeight c s ε ∂poissonMeasure γ)
        ∂poissonMeasure α) =
      ∑ s ∈ Finset.range (j + 1),
        ((ε * (α : ℝ)) ^ (k - r) / ((k - r).factorial : ℝ) * Real.exp (-(ε * (α : ℝ)))) *
        ((ε * (β : ℝ)) ^ (j - s) / ((j - s).factorial : ℝ) * Real.exp (-(ε * (β : ℝ)))) *
        (Real.exp (-2 * ε * (γ : ℝ) + ε ^ 2 * (γ : ℝ)) *
          ∑ m ∈ Finset.range (min r s + 1),
            (ε * (γ : ℝ) * (1 - ε)) ^ (r - m) / ((r - m).factorial : ℝ) *
            ((ε * (γ : ℝ) * (1 - ε)) ^ (s - m) / ((s - m).factorial : ℝ)) *
            ((ε ^ 2 * (γ : ℝ)) ^ m / (m.factorial : ℝ))) := by
    intro r hr'
    have hr3 : r ≤ 3 := by have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr'); omega
    rw [integral_finsetSum _ fun s _ => hint_a r s]
    refine Finset.sum_congr rfl fun s hs' => ?_
    have hs3 : s ≤ 3 := by have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs'); omega
    rw [integral_mul_const, integral_mul_const,
      integral_poisson_binomWeight α (k - r) hε0 hε1,
      integral_poisson_binomWeight_mul γ hr3 hs3 ε]
    unfold poissonBinomMulVal
    rfl
  rw [Finset.sum_congr rfl houter]
  have hexp_all : Real.exp (-(ε * (α : ℝ))) * Real.exp (-(ε * (β : ℝ))) *
      Real.exp (-2 * ε * (γ : ℝ) + ε ^ 2 * (γ : ℝ)) =
      Real.exp (-(ε * ((α : ℝ) + (γ : ℝ))) - ε * ((β : ℝ) + (γ : ℝ)) + ε ^ 2 * (γ : ℝ)) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have hpull : ∀ r ∈ Finset.range (k + 1), ∀ s ∈ Finset.range (j + 1),
      ((ε * (α : ℝ)) ^ (k - r) / ((k - r).factorial : ℝ) * Real.exp (-(ε * (α : ℝ)))) *
      ((ε * (β : ℝ)) ^ (j - s) / ((j - s).factorial : ℝ) * Real.exp (-(ε * (β : ℝ)))) *
      (Real.exp (-2 * ε * (γ : ℝ) + ε ^ 2 * (γ : ℝ)) *
        ∑ m ∈ Finset.range (min r s + 1),
          (ε * (γ : ℝ) * (1 - ε)) ^ (r - m) / ((r - m).factorial : ℝ) *
          ((ε * (γ : ℝ) * (1 - ε)) ^ (s - m) / ((s - m).factorial : ℝ)) *
          ((ε ^ 2 * (γ : ℝ)) ^ m / (m.factorial : ℝ))) =
      Real.exp (-(ε * ((α : ℝ) + (γ : ℝ))) - ε * ((β : ℝ) + (γ : ℝ)) + ε ^ 2 * (γ : ℝ)) *
        ((ε * (α : ℝ)) ^ (k - r) / ((k - r).factorial : ℝ) *
        ((ε * (β : ℝ)) ^ (j - s) / ((j - s).factorial : ℝ)) *
        ∑ m ∈ Finset.range (min r s + 1),
          (ε * (γ : ℝ) * (1 - ε)) ^ (r - m) / ((r - m).factorial : ℝ) *
          ((ε * (γ : ℝ) * (1 - ε)) ^ (s - m) / ((s - m).factorial : ℝ)) *
          ((ε ^ 2 * (γ : ℝ)) ^ m / (m.factorial : ℝ))) := by
    intro r _ s _
    rw [← hexp_all]
    ring
  have hsum_eq : (∑ r ∈ Finset.range (k + 1), ∑ s ∈ Finset.range (j + 1),
      ((ε * (α : ℝ)) ^ (k - r) / ((k - r).factorial : ℝ) * Real.exp (-(ε * (α : ℝ)))) *
      ((ε * (β : ℝ)) ^ (j - s) / ((j - s).factorial : ℝ) * Real.exp (-(ε * (β : ℝ)))) *
      (Real.exp (-2 * ε * (γ : ℝ) + ε ^ 2 * (γ : ℝ)) *
        ∑ m ∈ Finset.range (min r s + 1),
          (ε * (γ : ℝ) * (1 - ε)) ^ (r - m) / ((r - m).factorial : ℝ) *
          ((ε * (γ : ℝ) * (1 - ε)) ^ (s - m) / ((s - m).factorial : ℝ)) *
          ((ε ^ 2 * (γ : ℝ)) ^ m / (m.factorial : ℝ)))) =
      Real.exp (-(ε * ((α : ℝ) + (γ : ℝ))) - ε * ((β : ℝ) + (γ : ℝ)) + ε ^ 2 * (γ : ℝ)) *
        ∑ r ∈ Finset.range (k + 1), ∑ s ∈ Finset.range (j + 1),
          ((ε * (α : ℝ)) ^ (k - r) / ((k - r).factorial : ℝ) *
          ((ε * (β : ℝ)) ^ (j - s) / ((j - s).factorial : ℝ)) *
          ∑ m ∈ Finset.range (min r s + 1),
            (ε * (γ : ℝ) * (1 - ε)) ^ (r - m) / ((r - m).factorial : ℝ) *
            ((ε * (γ : ℝ) * (1 - ε)) ^ (s - m) / ((s - m).factorial : ℝ)) *
            ((ε ^ 2 * (γ : ℝ)) ^ m / (m.factorial : ℝ))) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r hr' => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun s hs' => hpull r hr' s hs'
  rw [hsum_eq]
  congr 1
  interval_cases k <;> interval_cases j <;>
    simp only [min_self,
      show min 0 1 = 0 by omega, show min 0 2 = 0 by omega, show min 0 3 = 0 by omega,
      show min 1 0 = 0 by omega, show min 1 2 = 1 by omega, show min 1 3 = 1 by omega,
      show min 2 0 = 0 by omega, show min 2 1 = 1 by omega, show min 2 3 = 2 by omega,
      show min 3 0 = 0 by omega, show min 3 1 = 1 by omega, show min 3 2 = 2 by omega,
      Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] <;>
    norm_num <;> ring

private theorem pow_div_factorial_mul_exp_neg_le {b : ℝ} (hb : 0 < b) (k : ℕ)
    {x : ℝ} (hx : 0 ≤ x) :
    x ^ k / (k.factorial : ℝ) * Real.exp (-(b * x)) ≤ b⁻¹ ^ k := by
  have h1 : (b * x) ^ k / (k.factorial : ℝ) ≤ Real.exp (b * x) :=
    Real.pow_div_factorial_le_exp (b * x) (mul_nonneg hb.le hx) k
  have hmul : (b * x) ^ k / (k.factorial : ℝ) * Real.exp (-(b * x)) ≤ 1 := by
    have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-(b * x))).le
    rwa [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h2
  have heq : x ^ k / (k.factorial : ℝ) * Real.exp (-(b * x)) =
      b⁻¹ ^ k * ((b * x) ^ k / (k.factorial : ℝ) * Real.exp (-(b * x))) := by
    rw [mul_pow, inv_pow]
    have hbk : b ^ k ≠ 0 := pow_ne_zero k hb.ne'
    field_simp [hbk]
  rw [heq]
  simpa only [mul_one] using mul_le_mul_of_nonneg_left hmul (pow_nonneg (inv_nonneg.mpr hb.le) k)

private def bd4Coeff (k : ℕ) : ℝ :=
  match k with
  | 0 => 1
  | 1 => -9
  | 2 => 16
  | 3 => -8
  | _ => 0

private def bd4DiffCoeff (k : ℕ) : ℝ :=
  match k with
  | 0 => -10
  | 1 => 25
  | 2 => -24
  | 3 => 8
  | _ => 0

private theorem bd4SmearWeight_eq_sum (ε : ℝ) (n : ℕ) :
    bd4SmearWeight ε n = ∑ k ∈ Finset.range 4, bd4Coeff k * binomWeight n k ε := by
  simp only [bd4SmearWeight, Finset.sum_range_succ, Finset.sum_range_zero, bd4Coeff]
  ring

private theorem bd4SmearWeight_succ_sub_eq_sum (n : ℕ) (ε : ℝ) :
    bd4SmearWeight ε (n + 1) - bd4SmearWeight ε n =
      ε * ∑ k ∈ Finset.range 4, bd4DiffCoeff k * binomWeight n k ε := by
  rw [bd4SmearWeight_succ_sub]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, bd4DiffCoeff]
  ring

private theorem layerKernel_eq_sum_bd4Coeff (ξ : ℝ) :
    layerKernel ξ =
      ∑ k ∈ Finset.range 4, bd4Coeff k * (ξ ^ k / (k.factorial : ℝ) * Real.exp (-ξ)) := by
  simp only [layerKernel, layerPolynomial, Finset.sum_range_succ, Finset.sum_range_zero,
    bd4Coeff, Nat.factorial]
  norm_num
  ring

private def diagBinomBoundConst (r s : ℕ) : ℝ :=
  ∑ m ∈ Finset.range (min r s + 1),
    (Nat.choose r m : ℝ) * ((8 / 3 : ℝ) ^ r * (8 / 3 : ℝ) ^ (s - m))

private theorem diag_binomWeight_mul_bound (lam : ℝ≥0) {r s : ℕ} (hr : r ≤ 3) (hs : s ≤ 3)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    |∫ c : ℕ, binomWeight c r ε * binomWeight c s ε ∂poissonMeasure lam| ≤
      diagBinomBoundConst r s * Real.exp (-(ε * (lam : ℝ) / 4)) := by
  unfold diagBinomBoundConst
  rw [integral_poisson_binomWeight_mul lam hr hs ε]
  unfold poissonBinomMulVal
  set ξ := ε * (lam : ℝ)
  have hξ0 : 0 ≤ ξ := mul_nonneg hε0 lam.coe_nonneg
  have h1m0 : 0 ≤ 1 - ε := sub_nonneg.mpr hε1
  have h1m1 : 1 - ε ≤ 1 := by linarith
  have hexp_le : Real.exp (-2 * ε * (lam : ℝ) + ε ^ 2 * (lam : ℝ)) ≤
      Real.exp (-(3 / 8 * ξ)) * Real.exp (-(3 / 8 * ξ)) * Real.exp (-(ξ / 4)) := by
    rw [← Real.exp_add, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have hε2 : ε ^ 2 * (lam : ℝ) ≤ ε * (lam : ℝ) := by
      have : ε ^ 2 ≤ ε := by nlinarith
      exact mul_le_mul_of_nonneg_right this lam.coe_nonneg
    dsimp only [ξ]
    linarith
  rw [abs_mul, abs_of_pos (Real.exp_pos _)]
  have hsum_nn : 0 ≤ ∑ m ∈ Finset.range (min r s + 1),
      (ε * (lam : ℝ) * (1 - ε)) ^ (r - m) / ((r - m).factorial : ℝ) *
      ((ε * (lam : ℝ) * (1 - ε)) ^ (s - m) / ((s - m).factorial : ℝ)) *
      ((ε ^ 2 * (lam : ℝ)) ^ m / (m.factorial : ℝ)) :=
    Finset.sum_nonneg fun m _ => by positivity
  rw [abs_of_nonneg hsum_nn]
  calc
    Real.exp (-2 * ε * (lam : ℝ) + ε ^ 2 * (lam : ℝ)) * _
        ≤ (Real.exp (-(3 / 8 * ξ)) * Real.exp (-(3 / 8 * ξ)) * Real.exp (-(ξ / 4))) * _ :=
          mul_le_mul_of_nonneg_right hexp_le hsum_nn
    _ = (∑ m ∈ Finset.range (min r s + 1),
          ((ε * (lam : ℝ) * (1 - ε)) ^ (r - m) / ((r - m).factorial : ℝ) *
            ((ε ^ 2 * (lam : ℝ)) ^ m / (m.factorial : ℝ)) * Real.exp (-(3 / 8 * ξ))) *
          ((ε * (lam : ℝ) * (1 - ε)) ^ (s - m) / ((s - m).factorial : ℝ) *
            Real.exp (-(3 / 8 * ξ)))) * Real.exp (-(ξ / 4)) := by
          rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun m _ => by ring
    _ ≤ (∑ m ∈ Finset.range (min r s + 1),
          (Nat.choose r m : ℝ) * ((8 / 3 : ℝ) ^ r * (8 / 3 : ℝ) ^ (s - m))) *
        Real.exp (-(ξ / 4)) := by
          refine mul_le_mul_of_nonneg_right (Finset.sum_le_sum fun m hm => ?_) (Real.exp_pos _).le
          have hm' : m ≤ min r s := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
          have hmr : m ≤ r := le_trans hm' (min_le_left _ _)
          have hξ1m : ε * (lam : ℝ) * (1 - ε) ≤ ξ := by
            dsimp only [ξ]; nlinarith
          have hξe : ε ^ 2 * (lam : ℝ) ≤ ξ := by
            dsimp only [ξ]; nlinarith
          have hpow1 : (ε * (lam : ℝ) * (1 - ε)) ^ (r - m) * (ε ^ 2 * (lam : ℝ)) ^ m ≤ ξ ^ r := by
            calc
              (ε * (lam : ℝ) * (1 - ε)) ^ (r - m) * (ε ^ 2 * (lam : ℝ)) ^ m
                  ≤ ξ ^ (r - m) * ξ ^ m :=
                    mul_le_mul (pow_le_pow_left₀ (by positivity) hξ1m _)
                      (pow_le_pow_left₀ (by positivity) hξe _) (by positivity) (by positivity)
              _ = ξ ^ r := by rw [← pow_add, Nat.sub_add_cancel hmr]
          have hfac_eq : (1 : ℝ) / (((r - m).factorial : ℝ) * (m.factorial : ℝ)) =
              (Nat.choose r m : ℝ) / (r.factorial : ℝ) := by
            have hnat : r.choose m * m.factorial * (r - m).factorial = r.factorial :=
              Nat.choose_mul_factorial_mul_factorial hmr
            have hcast : (r.choose m : ℝ) * (m.factorial : ℝ) * ((r - m).factorial : ℝ) =
                (r.factorial : ℝ) := by exact_mod_cast hnat
            have hne1 : ((r - m).factorial : ℝ) ≠ 0 := by positivity
            have hne2 : (m.factorial : ℝ) ≠ 0 := by positivity
            have hne3 : (r.factorial : ℝ) ≠ 0 := by positivity
            rw [div_eq_div_iff (mul_ne_zero hne1 hne2) hne3]
            linarith
          have hA : (ε * (lam : ℝ) * (1 - ε)) ^ (r - m) / ((r - m).factorial : ℝ) *
              ((ε ^ 2 * (lam : ℝ)) ^ m / (m.factorial : ℝ)) * Real.exp (-(3 / 8 * ξ)) ≤
              (Nat.choose r m : ℝ) * (8 / 3 : ℝ) ^ r := by
            have hrew : (ε * (lam : ℝ) * (1 - ε)) ^ (r - m) / ((r - m).factorial : ℝ) *
                ((ε ^ 2 * (lam : ℝ)) ^ m / (m.factorial : ℝ)) * Real.exp (-(3 / 8 * ξ)) =
                ((ε * (lam : ℝ) * (1 - ε)) ^ (r - m) * (ε ^ 2 * (lam : ℝ)) ^ m) *
                  (1 / (((r - m).factorial : ℝ) * (m.factorial : ℝ))) *
                  Real.exp (-(3 / 8 * ξ)) := by
              ring
            rw [hrew, hfac_eq]
            calc
              ((ε * (lam : ℝ) * (1 - ε)) ^ (r - m) * (ε ^ 2 * (lam : ℝ)) ^ m) *
                  ((Nat.choose r m : ℝ) / (r.factorial : ℝ)) * Real.exp (-(3 / 8 * ξ))
                  ≤ ξ ^ r * ((Nat.choose r m : ℝ) / (r.factorial : ℝ)) *
                    Real.exp (-(3 / 8 * ξ)) := by
                    refine mul_le_mul_of_nonneg_right
                      (mul_le_mul_of_nonneg_right hpow1 (by positivity)) (Real.exp_pos _).le
              _ = (Nat.choose r m : ℝ) * (ξ ^ r / (r.factorial : ℝ) * Real.exp (-(3 / 8 * ξ))) := by
                    ring
              _ ≤ (Nat.choose r m : ℝ) * (8 / 3 : ℝ) ^ r := by
                    have hb := pow_div_factorial_mul_exp_neg_le (b := 3 / 8) (by norm_num) r hξ0
                    rw [show (3 / 8 : ℝ)⁻¹ = 8 / 3 by norm_num] at hb
                    exact mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg _)
          have hB : (ε * (lam : ℝ) * (1 - ε)) ^ (s - m) / ((s - m).factorial : ℝ) *
              Real.exp (-(3 / 8 * ξ)) ≤ (8 / 3 : ℝ) ^ (s - m) := by
            have hb := pow_div_factorial_mul_exp_neg_le (b := 3 / 8) (by norm_num) (s - m) hξ0
            rw [show (3 / 8 : ℝ)⁻¹ = 8 / 3 by norm_num] at hb
            calc
              (ε * (lam : ℝ) * (1 - ε)) ^ (s - m) / ((s - m).factorial : ℝ) *
                  Real.exp (-(3 / 8 * ξ))
                  ≤ ξ ^ (s - m) / ((s - m).factorial : ℝ) * Real.exp (-(3 / 8 * ξ)) := by
                    refine mul_le_mul_of_nonneg_right
                      (div_le_div_of_nonneg_right
                        (pow_le_pow_left₀ (by positivity) hξ1m _) (by positivity))
                      (Real.exp_pos _).le
              _ ≤ (8 / 3 : ℝ) ^ (s - m) := hb
          have hmul := mul_le_mul hA hB (by positivity) (by positivity)
          linarith

private theorem diag_bd4_bound (lam : ℝ≥0) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    (∫ n : ℕ, (bd4SmearWeight ε n) ^ 2 ∂poissonMeasure lam) ≤
      200000 * Real.exp (-(ε * (lam : ℝ) / 4)) := by
  have hsq : ∀ n : ℕ, (bd4SmearWeight ε n) ^ 2 =
      ∑ r ∈ Finset.range 4, ∑ s ∈ Finset.range 4,
        (bd4Coeff r * bd4Coeff s) * (binomWeight n r ε * binomWeight n s ε) := by
    intro n
    rw [bd4SmearWeight_eq_sum, sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => by ring
  simp_rw [hsq]
  have hint : ∀ r s : ℕ, Integrable (fun n : ℕ =>
      (bd4Coeff r * bd4Coeff s) * (binomWeight n r ε * binomWeight n s ε))
      (poissonMeasure lam) := fun r s =>
    Integrable.of_bound (measurable_of_countable _).aestronglyMeasurable
      (|bd4Coeff r * bd4Coeff s|)
      (Filter.Eventually.of_forall fun n => by
        rw [Real.norm_eq_abs, abs_mul, abs_mul]
        have h1 : |binomWeight n r ε| ≤ 1 := by
          rw [abs_of_nonneg (binomWeight_nonneg hε0 hε1)]; exact binomWeight_le_one hε0 hε1
        have h2 : |binomWeight n s ε| ≤ 1 := by
          rw [abs_of_nonneg (binomWeight_nonneg hε0 hε1)]; exact binomWeight_le_one hε0 hε1
        have h12 : |binomWeight n r ε| * |binomWeight n s ε| ≤ 1 := by
          simpa using mul_le_mul h1 h2 (abs_nonneg _) zero_le_one
        simpa using mul_le_mul_of_nonneg_left h12 (abs_nonneg (bd4Coeff r * bd4Coeff s)))
  rw [integral_finsetSum _ fun r _ => integrable_finsetSum _ fun s _ => hint r s]
  refine (le_abs_self _).trans ?_
  calc
    |∑ r ∈ Finset.range 4, ∫ n : ℕ, ∑ s ∈ Finset.range 4,
        (bd4Coeff r * bd4Coeff s) * (binomWeight n r ε * binomWeight n s ε) ∂poissonMeasure lam|
        ≤ ∑ r ∈ Finset.range 4, |∫ n : ℕ, ∑ s ∈ Finset.range 4,
            (bd4Coeff r * bd4Coeff s) * (binomWeight n r ε * binomWeight n s ε)
            ∂poissonMeasure lam| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ r ∈ Finset.range 4, ∑ s ∈ Finset.range 4,
          (|bd4Coeff r| * |bd4Coeff s| *
            (∑ m ∈ Finset.range (min r s + 1),
              (Nat.choose r m : ℝ) * ((8 / 3 : ℝ) ^ r * (8 / 3 : ℝ) ^ (s - m)))) *
          Real.exp (-(ε * (lam : ℝ) / 4)) := by
          refine Finset.sum_le_sum fun r hr => ?_
          rw [integral_finsetSum _ fun s _ => hint r s]
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun s hs => ?_)
          rw [integral_const_mul, abs_mul, abs_mul]
          have hr3 : r ≤ 3 := by have := Finset.mem_range.mp hr; omega
          have hs3 : s ≤ 3 := by have := Finset.mem_range.mp hs; omega
          have hd := diag_binomWeight_mul_bound lam hr3 hs3 hε0 hε1
          unfold diagBinomBoundConst at hd
          have hmul := mul_le_mul_of_nonneg_left hd
            (mul_nonneg (abs_nonneg (bd4Coeff r)) (abs_nonneg (bd4Coeff s)))
          linarith
    _ = (∑ r ∈ Finset.range 4, ∑ s ∈ Finset.range 4,
          |bd4Coeff r| * |bd4Coeff s| *
            ∑ m ∈ Finset.range (min r s + 1),
              (Nat.choose r m : ℝ) * ((8 / 3 : ℝ) ^ r * (8 / 3 : ℝ) ^ (s - m))) *
        Real.exp (-(ε * (lam : ℝ) / 4)) := by
          simp_rw [← Finset.sum_mul]
    _ ≤ 200000 * Real.exp (-(ε * (lam : ℝ) / 4)) := by
          refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
          norm_num [Finset.sum_range_succ, bd4Coeff, Nat.choose]

private theorem sub_pow_abs_le {x y : ℝ} (hy0 : 0 ≤ y) (hyx : y ≤ x) (k' : ℕ) :
    |(x - y) ^ (k' + 1) - x ^ (k' + 1)| ≤ ((k' + 1 : ℕ) : ℝ) * y * x ^ k' := by
  have hx0 : 0 ≤ x := hy0.trans hyx
  have hxy0 : 0 ≤ x - y := sub_nonneg.mpr hyx
  have hle : (x - y) ^ (k' + 1) ≤ x ^ (k' + 1) := pow_le_pow_left₀ hxy0 (by linarith) (k' + 1)
  rw [abs_of_nonpos (sub_nonpos.mpr hle), neg_sub]
  have hgeom : x ^ (k' + 1) - (x - y) ^ (k' + 1) =
      y * ∑ i ∈ Finset.range (k' + 1), x ^ i * (x - y) ^ (k' - i) := by
    clear hle hy0 hyx hx0 hxy0
    induction k' with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one, mul_add]
      have hsum_shift : ∑ i ∈ Finset.range (n + 1), x ^ i * (x - y) ^ (n + 1 - i) =
          (x - y) * ∑ i ∈ Finset.range (n + 1), x ^ i * (x - y) ^ (n - i) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i hi => ?_
        have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        rw [show n + 1 - i = (n - i) + 1 by omega, pow_succ]; ring
      rw [hsum_shift]
      have h1 : y * ((x - y) * ∑ i ∈ Finset.range (n + 1), x ^ i * (x - y) ^ (n - i)) =
          (x - y) * (x ^ (n + 1) - (x - y) ^ (n + 1)) := by
        calc
          y * ((x - y) * ∑ i ∈ Finset.range (n + 1), x ^ i * (x - y) ^ (n - i))
              = (x - y) * (y * ∑ i ∈ Finset.range (n + 1), x ^ i * (x - y) ^ (n - i)) := by ring
          _ = (x - y) * (x ^ (n + 1) - (x - y) ^ (n + 1)) := by rw [← ih]
      rw [h1]
      ring
  rw [hgeom]
  have hsum_le : ∑ i ∈ Finset.range (k' + 1), x ^ i * (x - y) ^ (k' - i) ≤
      ((k' + 1 : ℕ) : ℝ) * x ^ k' := by
    calc
      ∑ i ∈ Finset.range (k' + 1), x ^ i * (x - y) ^ (k' - i)
          ≤ ∑ _i ∈ Finset.range (k' + 1), x ^ k' := by
            refine Finset.sum_le_sum fun i hi => ?_
            have hik : i ≤ k' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
            calc
              x ^ i * (x - y) ^ (k' - i)
                  ≤ x ^ i * x ^ (k' - i) :=
                    mul_le_mul_of_nonneg_left
                      (pow_le_pow_left₀ hxy0 (by linarith) _) (pow_nonneg hx0 _)
              _ = x ^ k' := by rw [← pow_add, Nat.add_sub_of_le hik]
      _ = ((k' + 1 : ℕ) : ℝ) * x ^ k' := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hmul := mul_le_mul_of_nonneg_left hsum_le hy0
  linarith

private theorem exp_sub_one_le_mul_exp (t : ℝ) :
    Real.exp t - 1 ≤ t * Real.exp t := by
  have h1 : 1 - t ≤ Real.exp (-t) := by
    have := Real.add_one_le_exp (-t); linarith
  have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos t).le
  rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h2
  linarith

private theorem three_poisson_binomWeight_diff_main {ξ₁ ξ₂ η ε : ℝ} (k j : ℕ)
    (hε0 : 0 ≤ ε) (hξ₁0 : 0 ≤ ξ₁) (hξ₂0 : 0 ≤ ξ₂) (hη0 : 0 ≤ η)
    (hηε1 : η ≤ ε * ξ₁) (hηε2 : η ≤ ε * ξ₂) (hη1 : η ≤ ξ₁) (hη2 : η ≤ ξ₂) :
    |Real.exp (-ξ₁ - ξ₂ + η) *
        ((ξ₁ - η) ^ k / (k.factorial : ℝ) * ((ξ₂ - η) ^ j / (j.factorial : ℝ))) -
      Real.exp (-ξ₁ - ξ₂) * (ξ₁ ^ k / (k.factorial : ℝ) * (ξ₂ ^ j / (j.factorial : ℝ)))| ≤
      ε * (((k + 1 : ℕ) : ℝ) * (4 : ℝ) ^ (k + 1) * (4 : ℝ) ^ j +
        (k : ℝ) * (4 : ℝ) ^ k * (4 : ℝ) ^ j +
        (4 : ℝ) ^ k * (j : ℝ) * (4 : ℝ) ^ j) *
      Real.exp (-(ξ₁ / 4)) * Real.exp (-(ξ₂ / 4)) := by
  have hu10 : 0 ≤ ξ₁ - η := sub_nonneg.mpr hη1
  have hu20 : 0 ≤ ξ₂ - η := sub_nonneg.mpr hη2
  have hexp_half : Real.exp (-ξ₁ - ξ₂ + η) ≤ Real.exp (-(ξ₁ / 2)) * Real.exp (-(ξ₂ / 2)) := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
  have hexp_split1 : Real.exp (-(ξ₁ / 2)) = Real.exp (-(1 / 4 * ξ₁)) * Real.exp (-(ξ₁ / 4)) := by
    rw [← Real.exp_add]; congr 1; ring
  have hexp_split2 : Real.exp (-(ξ₂ / 2)) = Real.exp (-(1 / 4 * ξ₂)) * Real.exp (-(ξ₂ / 4)) := by
    rw [← Real.exp_add]; congr 1; ring
  have hdecomp :
      Real.exp (-ξ₁ - ξ₂ + η) *
        ((ξ₁ - η) ^ k / (k.factorial : ℝ) * ((ξ₂ - η) ^ j / (j.factorial : ℝ))) -
      Real.exp (-ξ₁ - ξ₂) * (ξ₁ ^ k / (k.factorial : ℝ) * (ξ₂ ^ j / (j.factorial : ℝ))) =
      Real.exp (-ξ₁ - ξ₂) * (Real.exp η - 1) *
        ((ξ₁ - η) ^ k / (k.factorial : ℝ) * ((ξ₂ - η) ^ j / (j.factorial : ℝ))) +
      Real.exp (-ξ₁ - ξ₂) * (((ξ₁ - η) ^ k - ξ₁ ^ k) / (k.factorial : ℝ) *
        ((ξ₂ - η) ^ j / (j.factorial : ℝ))) +
      Real.exp (-ξ₁ - ξ₂) * ((ξ₁ ^ k / (k.factorial : ℝ)) *
        (((ξ₂ - η) ^ j - ξ₂ ^ j) / (j.factorial : ℝ))) := by
    rw [show -ξ₁ - ξ₂ + η = (-ξ₁ - ξ₂) + η by ring, Real.exp_add]
    ring
  have hpartA :
      |Real.exp (-ξ₁ - ξ₂) * (Real.exp η - 1) *
        ((ξ₁ - η) ^ k / (k.factorial : ℝ) * ((ξ₂ - η) ^ j / (j.factorial : ℝ)))| ≤
      ε * (((k + 1 : ℕ) : ℝ) * (4 : ℝ) ^ (k + 1) * (4 : ℝ) ^ j) *
        Real.exp (-(ξ₁ / 4)) * Real.exp (-(ξ₂ / 4)) := by
    have hnn : 0 ≤ Real.exp (-ξ₁ - ξ₂) * (Real.exp η - 1) *
        ((ξ₁ - η) ^ k / (k.factorial : ℝ) * ((ξ₂ - η) ^ j / (j.factorial : ℝ))) :=
      mul_nonneg (mul_nonneg (Real.exp_pos _).le (sub_nonneg.mpr (Real.one_le_exp hη0)))
        (by positivity)
    rw [abs_of_nonneg hnn]
    have he1 : Real.exp (-ξ₁ - ξ₂) * (Real.exp η - 1) ≤
        η * (Real.exp (-(ξ₁ / 2)) * Real.exp (-(ξ₂ / 2))) := by
      have h1 := mul_le_mul_of_nonneg_left (exp_sub_one_le_mul_exp η) (Real.exp_pos (-ξ₁ - ξ₂)).le
      have h2 : Real.exp (-ξ₁ - ξ₂) * (η * Real.exp η) = η * Real.exp (-ξ₁ - ξ₂ + η) := by
        rw [show -ξ₁ - ξ₂ + η = (-ξ₁ - ξ₂) + η by ring, Real.exp_add]; ring
      rw [h2] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left hexp_half hη0)
    have h2 : (ξ₁ - η) ^ k ≤ ξ₁ ^ k := pow_le_pow_left₀ hu10 (by linarith) k
    have h3 : (ξ₂ - η) ^ j ≤ ξ₂ ^ j := pow_le_pow_left₀ hu20 (by linarith) j
    have hb1 := pow_div_factorial_mul_exp_neg_le (b := 1 / 4) (by norm_num) (k + 1) hξ₁0
    have hb2 := pow_div_factorial_mul_exp_neg_le (b := 1 / 4) (by norm_num) j hξ₂0
    rw [show (1 / 4 : ℝ)⁻¹ = 4 by norm_num] at hb1 hb2
    calc
      Real.exp (-ξ₁ - ξ₂) * (Real.exp η - 1) *
          ((ξ₁ - η) ^ k / (k.factorial : ℝ) * ((ξ₂ - η) ^ j / (j.factorial : ℝ)))
          ≤ η * (Real.exp (-(ξ₁ / 2)) * Real.exp (-(ξ₂ / 2))) *
            (ξ₁ ^ k / (k.factorial : ℝ) * (ξ₂ ^ j / (j.factorial : ℝ))) :=
            mul_le_mul he1
              (mul_le_mul (div_le_div_of_nonneg_right h2 (by positivity))
                (div_le_div_of_nonneg_right h3 (by positivity)) (by positivity) (by positivity))
              (by positivity) (by positivity)
      _ ≤ (ε * ξ₁) * (Real.exp (-(ξ₁ / 2)) * Real.exp (-(ξ₂ / 2))) *
            (ξ₁ ^ k / (k.factorial : ℝ) * (ξ₂ ^ j / (j.factorial : ℝ))) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hηε1 (by positivity)) (by positivity)
      _ = ε * (((k + 1 : ℕ) : ℝ) *
            (ξ₁ ^ (k + 1) / ((k + 1).factorial : ℝ) * Real.exp (-(1 / 4 * ξ₁))) *
            (ξ₂ ^ j / (j.factorial : ℝ) * Real.exp (-(1 / 4 * ξ₂)))) *
            Real.exp (-(ξ₁ / 4)) * Real.exp (-(ξ₂ / 4)) := by
            rw [hexp_split1, hexp_split2, pow_succ, Nat.factorial_succ, Nat.cast_mul]
            have hne1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
            have hne2 : (k.factorial : ℝ) ≠ 0 := by positivity
            field_simp [hne1, hne2]
      _ ≤ ε * (((k + 1 : ℕ) : ℝ) * (4 : ℝ) ^ (k + 1) * (4 : ℝ) ^ j) *
            Real.exp (-(ξ₁ / 4)) * Real.exp (-(ξ₂ / 4)) := by
            refine mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left ?_ hε0) (Real.exp_pos _).le) (Real.exp_pos _).le
            exact mul_le_mul (mul_le_mul_of_nonneg_left hb1 (Nat.cast_nonneg _)) hb2
              (by positivity) (by positivity)
  have hpartB :
      |Real.exp (-ξ₁ - ξ₂) * (((ξ₁ - η) ^ k - ξ₁ ^ k) / (k.factorial : ℝ) *
        ((ξ₂ - η) ^ j / (j.factorial : ℝ)))| ≤
      ε * ((k : ℝ) * (4 : ℝ) ^ k * (4 : ℝ) ^ j) *
        Real.exp (-(ξ₁ / 4)) * Real.exp (-(ξ₂ / 4)) := by
    rw [abs_mul, abs_mul, abs_div, abs_of_pos (Real.exp_pos _),
      abs_of_pos (by positivity : 0 < (k.factorial : ℝ)),
      abs_of_nonneg (by positivity : 0 ≤ (ξ₂ - η) ^ j / (j.factorial : ℝ))]
    have hexp_le : Real.exp (-ξ₁ - ξ₂) ≤ Real.exp (-(ξ₁ / 2)) * Real.exp (-(ξ₂ / 2)) := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
    have hsub_le : |(ξ₁ - η) ^ k - ξ₁ ^ k| ≤ (k : ℝ) * ε * ξ₁ ^ k := by
      rcases k with _ | k'
      · simp
      · have hsub := sub_pow_abs_le hη0 hη1 k'
        have h1 := mul_le_mul_of_nonneg_left hηε1 (Nat.cast_nonneg (k' + 1))
        have h2 := mul_le_mul_of_nonneg_right h1 (pow_nonneg hξ₁0 k')
        exact hsub.trans (by rw [pow_succ]; linarith)
    have h3 : (ξ₂ - η) ^ j ≤ ξ₂ ^ j := pow_le_pow_left₀ hu20 (by linarith) j
    have hb1 := pow_div_factorial_mul_exp_neg_le (b := 1 / 4) (by norm_num) k hξ₁0
    have hb2 := pow_div_factorial_mul_exp_neg_le (b := 1 / 4) (by norm_num) j hξ₂0
    rw [show (1 / 4 : ℝ)⁻¹ = 4 by norm_num] at hb1 hb2
    calc
      Real.exp (-ξ₁ - ξ₂) * (|(ξ₁ - η) ^ k - ξ₁ ^ k| / (k.factorial : ℝ) *
          ((ξ₂ - η) ^ j / (j.factorial : ℝ)))
          ≤ (Real.exp (-(ξ₁ / 2)) * Real.exp (-(ξ₂ / 2))) *
            (((k : ℝ) * ε * ξ₁ ^ k) / (k.factorial : ℝ) * (ξ₂ ^ j / (j.factorial : ℝ))) :=
            mul_le_mul hexp_le
              (mul_le_mul (div_le_div_of_nonneg_right hsub_le (by positivity))
                (div_le_div_of_nonneg_right h3 (by positivity)) (by positivity) (by positivity))
              (by positivity) (by positivity)
      _ = ε * ((k : ℝ) * (ξ₁ ^ k / (k.factorial : ℝ) * Real.exp (-(1 / 4 * ξ₁))) *
            (ξ₂ ^ j / (j.factorial : ℝ) * Real.exp (-(1 / 4 * ξ₂)))) *
            Real.exp (-(ξ₁ / 4)) * Real.exp (-(ξ₂ / 4)) := by
            rw [hexp_split1, hexp_split2]; ring
      _ ≤ ε * ((k : ℝ) * (4 : ℝ) ^ k * (4 : ℝ) ^ j) *
            Real.exp (-(ξ₁ / 4)) * Real.exp (-(ξ₂ / 4)) := by
            refine mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left ?_ hε0) (Real.exp_pos _).le) (Real.exp_pos _).le
            exact mul_le_mul (mul_le_mul_of_nonneg_left hb1 (Nat.cast_nonneg _)) hb2
              (by positivity) (by positivity)
  have hpartC :
      |Real.exp (-ξ₁ - ξ₂) * ((ξ₁ ^ k / (k.factorial : ℝ)) *
        (((ξ₂ - η) ^ j - ξ₂ ^ j) / (j.factorial : ℝ)))| ≤
      ε * ((4 : ℝ) ^ k * (j : ℝ) * (4 : ℝ) ^ j) *
        Real.exp (-(ξ₁ / 4)) * Real.exp (-(ξ₂ / 4)) := by
    rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _),
      abs_of_nonneg (by positivity : 0 ≤ ξ₁ ^ k / (k.factorial : ℝ)),
      abs_div, abs_of_pos (by positivity : 0 < (j.factorial : ℝ))]
    have hexp_le : Real.exp (-ξ₁ - ξ₂) ≤ Real.exp (-(ξ₁ / 2)) * Real.exp (-(ξ₂ / 2)) := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
    have hsub_le : |(ξ₂ - η) ^ j - ξ₂ ^ j| ≤ (j : ℝ) * ε * ξ₂ ^ j := by
      rcases j with _ | j'
      · simp
      · have hsub := sub_pow_abs_le hη0 hη2 j'
        have h1 := mul_le_mul_of_nonneg_left hηε2 (Nat.cast_nonneg (j' + 1))
        have h2 := mul_le_mul_of_nonneg_right h1 (pow_nonneg hξ₂0 j')
        exact hsub.trans (by rw [pow_succ]; linarith)
    have hb1 := pow_div_factorial_mul_exp_neg_le (b := 1 / 4) (by norm_num) k hξ₁0
    have hb2 := pow_div_factorial_mul_exp_neg_le (b := 1 / 4) (by norm_num) j hξ₂0
    rw [show (1 / 4 : ℝ)⁻¹ = 4 by norm_num] at hb1 hb2
    calc
      Real.exp (-ξ₁ - ξ₂) * ((ξ₁ ^ k / (k.factorial : ℝ)) *
          (|(ξ₂ - η) ^ j - ξ₂ ^ j| / (j.factorial : ℝ)))
          ≤ (Real.exp (-(ξ₁ / 2)) * Real.exp (-(ξ₂ / 2))) *
            ((ξ₁ ^ k / (k.factorial : ℝ)) * (((j : ℝ) * ε * ξ₂ ^ j) / (j.factorial : ℝ))) :=
            mul_le_mul hexp_le
              (mul_le_mul_of_nonneg_left
                (div_le_div_of_nonneg_right hsub_le (by positivity)) (by positivity))
              (by positivity) (by positivity)
      _ = ε * ((ξ₁ ^ k / (k.factorial : ℝ) * Real.exp (-(1 / 4 * ξ₁))) *
            ((j : ℝ) * (ξ₂ ^ j / (j.factorial : ℝ) * Real.exp (-(1 / 4 * ξ₂))))) *
            Real.exp (-(ξ₁ / 4)) * Real.exp (-(ξ₂ / 4)) := by
            rw [hexp_split1, hexp_split2]; ring
      _ ≤ ε * ((4 : ℝ) ^ k * (j : ℝ) * (4 : ℝ) ^ j) *
            Real.exp (-(ξ₁ / 4)) * Real.exp (-(ξ₂ / 4)) := by
            refine mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left ?_ hε0) (Real.exp_pos _).le) (Real.exp_pos _).le
            have h12 := mul_le_mul hb1 (mul_le_mul_of_nonneg_left hb2 (Nat.cast_nonneg j))
              (by positivity) (by positivity)
            simpa only [mul_assoc] using h12
  rw [hdecomp]
  have htri1 := abs_add_le
    (Real.exp (-ξ₁ - ξ₂) * (Real.exp η - 1) *
        ((ξ₁ - η) ^ k / (k.factorial : ℝ) * ((ξ₂ - η) ^ j / (j.factorial : ℝ))) +
      Real.exp (-ξ₁ - ξ₂) * (((ξ₁ - η) ^ k - ξ₁ ^ k) / (k.factorial : ℝ) *
        ((ξ₂ - η) ^ j / (j.factorial : ℝ))))
    (Real.exp (-ξ₁ - ξ₂) * ((ξ₁ ^ k / (k.factorial : ℝ)) *
      (((ξ₂ - η) ^ j - ξ₂ ^ j) / (j.factorial : ℝ))))
  have htri2 := abs_add_le
    (Real.exp (-ξ₁ - ξ₂) * (Real.exp η - 1) *
      ((ξ₁ - η) ^ k / (k.factorial : ℝ) * ((ξ₂ - η) ^ j / (j.factorial : ℝ))))
    (Real.exp (-ξ₁ - ξ₂) * (((ξ₁ - η) ^ k - ξ₁ ^ k) / (k.factorial : ℝ) *
      ((ξ₂ - η) ^ j / (j.factorial : ℝ))))
  linarith

private def threePoissonBinomTailVal (ξ₁ ξ₂ η : ℝ) (k j : ℕ) : ℝ :=
  Real.exp (-ξ₁ - ξ₂ + η) * ∑ m ∈ Finset.Ico 1 (min k j + 1),
    (ξ₁ - η) ^ (k - m) / ((k - m).factorial : ℝ) *
    ((ξ₂ - η) ^ (j - m) / ((j - m).factorial : ℝ)) *
    (η ^ m / (m.factorial : ℝ))

private def threePoissonTailBoundConst (k j : ℕ) : ℝ :=
  ∑ m ∈ Finset.Ico 1 (min k j + 1),
    (Nat.choose k m : ℝ) * (4 : ℝ) ^ k * (4 : ℝ) ^ (j - m)

private theorem three_poisson_binomWeight_diff_tail {ξ₁ ξ₂ η ε : ℝ} (k j : ℕ)
    (hε0 : 0 ≤ ε) (hξ₁0 : 0 ≤ ξ₁) (hξ₂0 : 0 ≤ ξ₂) (hη0 : 0 ≤ η)
    (hηε1 : η ≤ ε * ξ₁) (hη1 : η ≤ ξ₁) (hη2 : η ≤ ξ₂) :
    |threePoissonBinomTailVal ξ₁ ξ₂ η k j| ≤
      ε * threePoissonTailBoundConst k j *
        Real.exp (-(ξ₁ / 4)) * Real.exp (-(ξ₂ / 4)) := by
  unfold threePoissonBinomTailVal threePoissonTailBoundConst
  have hu10 : 0 ≤ ξ₁ - η := sub_nonneg.mpr hη1
  have hu20 : 0 ≤ ξ₂ - η := sub_nonneg.mpr hη2
  have hexp_half : Real.exp (-ξ₁ - ξ₂ + η) ≤ Real.exp (-(ξ₁ / 2)) * Real.exp (-(ξ₂ / 2)) := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
  have hexp_split1 : Real.exp (-(ξ₁ / 2)) = Real.exp (-(1 / 4 * ξ₁)) * Real.exp (-(ξ₁ / 4)) := by
    rw [← Real.exp_add]; congr 1; ring
  have hexp_split2 : Real.exp (-(ξ₂ / 2)) = Real.exp (-(1 / 4 * ξ₂)) * Real.exp (-(ξ₂ / 4)) := by
    rw [← Real.exp_add]; congr 1; ring
  have hnn : 0 ≤ Real.exp (-ξ₁ - ξ₂ + η) * ∑ m ∈ Finset.Ico 1 (min k j + 1),
      (ξ₁ - η) ^ (k - m) / ((k - m).factorial : ℝ) *
      ((ξ₂ - η) ^ (j - m) / ((j - m).factorial : ℝ)) *
      (η ^ m / (m.factorial : ℝ)) :=
    mul_nonneg (Real.exp_pos _).le (Finset.sum_nonneg fun m _ => by positivity)
  rw [abs_of_nonneg hnn]
  calc
    Real.exp (-ξ₁ - ξ₂ + η) * _
        ≤ (Real.exp (-(ξ₁ / 2)) * Real.exp (-(ξ₂ / 2))) * _ :=
          mul_le_mul_of_nonneg_right hexp_half (Finset.sum_nonneg fun m _ => by positivity)
    _ = (∑ m ∈ Finset.Ico 1 (min k j + 1),
          ((ξ₁ - η) ^ (k - m) / ((k - m).factorial : ℝ) * (η ^ m / (m.factorial : ℝ)) *
            Real.exp (-(1 / 4 * ξ₁))) *
          ((ξ₂ - η) ^ (j - m) / ((j - m).factorial : ℝ) * Real.exp (-(1 / 4 * ξ₂)))) *
        Real.exp (-(ξ₁ / 4)) * Real.exp (-(ξ₂ / 4)) := by
          rw [hexp_split1, hexp_split2, Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun m _ => by ring
    _ ≤ ε * (∑ m ∈ Finset.Ico 1 (min k j + 1),
          (Nat.choose k m : ℝ) * (4 : ℝ) ^ k * (4 : ℝ) ^ (j - m)) *
        Real.exp (-(ξ₁ / 4)) * Real.exp (-(ξ₂ / 4)) := by
          rw [Finset.mul_sum]
          refine mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (Finset.sum_le_sum fun m hm => ?_)
              (Real.exp_pos _).le) (Real.exp_pos _).le
          rcases Finset.mem_Ico.mp hm with ⟨hm1, hm_lt⟩
          have hmk : m ≤ k := le_trans (Nat.lt_succ_iff.mp hm_lt) (min_le_left _ _)
          have hηm : η ^ m ≤ ε * ξ₁ ^ m := by
            obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
            rw [pow_succ, pow_succ]
            have h1 := pow_le_pow_left₀ hη0 hη1 m'
            have h2 := mul_le_mul h1 hηε1 hη0 (pow_nonneg hξ₁0 m')
            linarith
          have hpow1 : (ξ₁ - η) ^ (k - m) * η ^ m ≤ ε * ξ₁ ^ k := by
            calc
              (ξ₁ - η) ^ (k - m) * η ^ m
                  ≤ ξ₁ ^ (k - m) * (ε * ξ₁ ^ m) :=
                    mul_le_mul (pow_le_pow_left₀ hu10 (by linarith) _) hηm
                      (pow_nonneg hη0 _) (pow_nonneg hξ₁0 _)
              _ = ε * (ξ₁ ^ (k - m) * ξ₁ ^ m) := by ring
              _ = ε * ξ₁ ^ k := by rw [← pow_add, Nat.sub_add_cancel hmk]
          have hfac_eq : (1 : ℝ) / (((k - m).factorial : ℝ) * (m.factorial : ℝ)) =
              (Nat.choose k m : ℝ) / (k.factorial : ℝ) := by
            have hnat : k.choose m * m.factorial * (k - m).factorial = k.factorial :=
              Nat.choose_mul_factorial_mul_factorial hmk
            have hcast : (k.choose m : ℝ) * (m.factorial : ℝ) * ((k - m).factorial : ℝ) =
                (k.factorial : ℝ) := by exact_mod_cast hnat
            rw [div_eq_div_iff (by positivity) (by positivity)]
            linarith
          have hb1 := pow_div_factorial_mul_exp_neg_le (b := 1 / 4) (by norm_num) k hξ₁0
          have hb2 := pow_div_factorial_mul_exp_neg_le (b := 1 / 4) (by norm_num) (j - m) hξ₂0
          rw [show (1 / 4 : ℝ)⁻¹ = 4 by norm_num] at hb1 hb2
          have hA : (ξ₁ - η) ^ (k - m) / ((k - m).factorial : ℝ) * (η ^ m / (m.factorial : ℝ)) *
              Real.exp (-(1 / 4 * ξ₁)) ≤ ε * ((Nat.choose k m : ℝ) * (4 : ℝ) ^ k) := by
            have hrew : (ξ₁ - η) ^ (k - m) / ((k - m).factorial : ℝ) *
                (η ^ m / (m.factorial : ℝ)) * Real.exp (-(1 / 4 * ξ₁)) =
                ((ξ₁ - η) ^ (k - m) * η ^ m) *
                  (1 / (((k - m).factorial : ℝ) * (m.factorial : ℝ))) *
                  Real.exp (-(1 / 4 * ξ₁)) := by ring
            rw [hrew, hfac_eq]
            calc
              ((ξ₁ - η) ^ (k - m) * η ^ m) * ((Nat.choose k m : ℝ) / (k.factorial : ℝ)) *
                  Real.exp (-(1 / 4 * ξ₁))
                  ≤ (ε * ξ₁ ^ k) * ((Nat.choose k m : ℝ) / (k.factorial : ℝ)) *
                    Real.exp (-(1 / 4 * ξ₁)) :=
                    mul_le_mul_of_nonneg_right
                      (mul_le_mul_of_nonneg_right hpow1 (by positivity)) (Real.exp_pos _).le
              _ = ε * ((Nat.choose k m : ℝ) *
                    (ξ₁ ^ k / (k.factorial : ℝ) * Real.exp (-(1 / 4 * ξ₁)))) := by ring
              _ ≤ ε * ((Nat.choose k m : ℝ) * (4 : ℝ) ^ k) :=
                    mul_le_mul_of_nonneg_left
                      (mul_le_mul_of_nonneg_left hb1 (Nat.cast_nonneg _)) hε0
          have hB : (ξ₂ - η) ^ (j - m) / ((j - m).factorial : ℝ) * Real.exp (-(1 / 4 * ξ₂)) ≤
              (4 : ℝ) ^ (j - m) := by
            calc
              (ξ₂ - η) ^ (j - m) / ((j - m).factorial : ℝ) * Real.exp (-(1 / 4 * ξ₂))
                  ≤ ξ₂ ^ (j - m) / ((j - m).factorial : ℝ) * Real.exp (-(1 / 4 * ξ₂)) :=
                    mul_le_mul_of_nonneg_right
                      (div_le_div_of_nonneg_right
                        (pow_le_pow_left₀ hu20 (by linarith) _) (by positivity))
                      (Real.exp_pos _).le
              _ ≤ (4 : ℝ) ^ (j - m) := hb2
          have hmul := mul_le_mul hA hB (by positivity) (by positivity)
          linarith

private theorem three_poisson_binomWeight_diff_bound (α β γ : ℝ≥0) {k j : ℕ}
    (hk : k ≤ 3) (hj : j ≤ 3) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    let ξ₁ := ε * ((α : ℝ) + (γ : ℝ))
    let ξ₂ := ε * ((β : ℝ) + (γ : ℝ))
    |(∫ a : ℕ, (∫ b : ℕ, (∫ c : ℕ,
        binomWeight (a + c) k ε * binomWeight (b + c) j ε
      ∂poissonMeasure γ) ∂poissonMeasure β) ∂poissonMeasure α) -
      (ξ₁ ^ k / (k.factorial : ℝ) * Real.exp (-ξ₁)) *
      (ξ₂ ^ j / (j.factorial : ℝ) * Real.exp (-ξ₂))| ≤
      ε * (((k + 1 : ℕ) : ℝ) * (4 : ℝ) ^ (k + 1) * (4 : ℝ) ^ j +
        (k : ℝ) * (4 : ℝ) ^ k * (4 : ℝ) ^ j +
        (4 : ℝ) ^ k * (j : ℝ) * (4 : ℝ) ^ j +
        threePoissonTailBoundConst k j) *
      Real.exp (-(ξ₁ / 4)) * Real.exp (-(ξ₂ / 4)) := by
  dsimp only
  unfold threePoissonTailBoundConst
  rw [integral_three_poisson_binomWeight α β γ hk hj hε0 hε1]
  unfold threePoissonBinomVal
  set ξ₁ := ε * ((α : ℝ) + (γ : ℝ))
  set ξ₂ := ε * ((β : ℝ) + (γ : ℝ))
  set η := ε ^ 2 * (γ : ℝ)
  have hξ₁0 : 0 ≤ ξ₁ := by positivity
  have hξ₂0 : 0 ≤ ξ₂ := by positivity
  have hη0 : 0 ≤ η := by positivity
  have hηε1 : η ≤ ε * ξ₁ := by
    dsimp only [η, ξ₁]
    have hle : (γ : ℝ) ≤ (α : ℝ) + (γ : ℝ) := le_add_of_nonneg_left α.coe_nonneg
    nlinarith [sq_nonneg ε]
  have hηε2 : η ≤ ε * ξ₂ := by
    dsimp only [η, ξ₂]
    have hle : (γ : ℝ) ≤ (β : ℝ) + (γ : ℝ) := le_add_of_nonneg_left β.coe_nonneg
    nlinarith [sq_nonneg ε]
  have hη1 : η ≤ ξ₁ := by nlinarith
  have hη2 : η ≤ ξ₂ := by nlinarith
  have hsum_split :
      ∑ m ∈ Finset.range (min k j + 1),
        (ξ₁ - η) ^ (k - m) / ((k - m).factorial : ℝ) *
        ((ξ₂ - η) ^ (j - m) / ((j - m).factorial : ℝ)) *
        (η ^ m / (m.factorial : ℝ)) =
      ((ξ₁ - η) ^ k / (k.factorial : ℝ)) * ((ξ₂ - η) ^ j / (j.factorial : ℝ)) +
      ∑ m ∈ Finset.Ico 1 (min k j + 1),
        (ξ₁ - η) ^ (k - m) / ((k - m).factorial : ℝ) *
        ((ξ₂ - η) ^ (j - m) / ((j - m).factorial : ℝ)) *
        (η ^ m / (m.factorial : ℝ)) := by
    have hset : Finset.range (min k j + 1) = insert 0 (Finset.Ico 1 (min k j + 1)) := by
      ext m; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
    rw [hset, Finset.sum_insert (by simp)]
    simp
  rw [hsum_split, mul_add]
  have hprod_exp : (ξ₁ ^ k / (k.factorial : ℝ) * Real.exp (-ξ₁)) *
      (ξ₂ ^ j / (j.factorial : ℝ) * Real.exp (-ξ₂)) =
      Real.exp (-ξ₁ - ξ₂) * ((ξ₁ ^ k / (k.factorial : ℝ)) * (ξ₂ ^ j / (j.factorial : ℝ))) := by
    rw [show -ξ₁ - ξ₂ = -ξ₁ + -ξ₂ by ring, Real.exp_add]; ring
  rw [hprod_exp]
  have hrew_tot :
      Real.exp (-ξ₁ - ξ₂ + η) *
        ((ξ₁ - η) ^ k / (k.factorial : ℝ) * ((ξ₂ - η) ^ j / (j.factorial : ℝ))) +
      Real.exp (-ξ₁ - ξ₂ + η) * ∑ m ∈ Finset.Ico 1 (min k j + 1),
        (ξ₁ - η) ^ (k - m) / ((k - m).factorial : ℝ) *
        ((ξ₂ - η) ^ (j - m) / ((j - m).factorial : ℝ)) *
        (η ^ m / (m.factorial : ℝ)) -
      Real.exp (-ξ₁ - ξ₂) * (ξ₁ ^ k / (k.factorial : ℝ) * (ξ₂ ^ j / (j.factorial : ℝ))) =
      (Real.exp (-ξ₁ - ξ₂ + η) *
          ((ξ₁ - η) ^ k / (k.factorial : ℝ) * ((ξ₂ - η) ^ j / (j.factorial : ℝ))) -
        Real.exp (-ξ₁ - ξ₂) * (ξ₁ ^ k / (k.factorial : ℝ) * (ξ₂ ^ j / (j.factorial : ℝ)))) +
      Real.exp (-ξ₁ - ξ₂ + η) * ∑ m ∈ Finset.Ico 1 (min k j + 1),
        (ξ₁ - η) ^ (k - m) / ((k - m).factorial : ℝ) *
        ((ξ₂ - η) ^ (j - m) / ((j - m).factorial : ℝ)) *
        (η ^ m / (m.factorial : ℝ)) := by ring
  rw [hrew_tot]
  have hmain := three_poisson_binomWeight_diff_main k j hε0 hξ₁0 hξ₂0 hη0 hηε1 hηε2 hη1 hη2
  have htail := three_poisson_binomWeight_diff_tail k j hε0 hξ₁0 hξ₂0 hη0 hηε1 hη1 hη2
  unfold threePoissonBinomTailVal threePoissonTailBoundConst at htail
  have htri := abs_add_le
    (Real.exp (-ξ₁ - ξ₂ + η) *
        ((ξ₁ - η) ^ k / (k.factorial : ℝ) * ((ξ₂ - η) ^ j / (j.factorial : ℝ))) -
      Real.exp (-ξ₁ - ξ₂) * (ξ₁ ^ k / (k.factorial : ℝ) * (ξ₂ ^ j / (j.factorial : ℝ))))
    (Real.exp (-ξ₁ - ξ₂ + η) * ∑ m ∈ Finset.Ico 1 (min k j + 1),
      (ξ₁ - η) ^ (k - m) / ((k - m).factorial : ℝ) *
      ((ξ₂ - η) ^ (j - m) / ((j - m).factorial : ℝ)) *
      (η ^ m / (m.factorial : ℝ)))
  linarith

private def threePoissonAbsBoundConst (k j : ℕ) : ℝ :=
  ∑ m ∈ Finset.range (min k j + 1),
    (Nat.choose k m : ℝ) * (4 : ℝ) ^ k * (4 : ℝ) ^ (j - m)

private theorem three_poisson_binomWeight_abs_bound (α β γ : ℝ≥0) {k j : ℕ}
    (hk : k ≤ 3) (hj : j ≤ 3) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    let ξ₁ := ε * ((α : ℝ) + (γ : ℝ))
    let ξ₂ := ε * ((β : ℝ) + (γ : ℝ))
    |∫ a : ℕ, (∫ b : ℕ, (∫ c : ℕ,
        binomWeight (a + c) k ε * binomWeight (b + c) j ε
      ∂poissonMeasure γ) ∂poissonMeasure β) ∂poissonMeasure α| ≤
      threePoissonAbsBoundConst k j *
      Real.exp (-(ξ₁ / 4)) * Real.exp (-(ξ₂ / 4)) := by
  dsimp only
  unfold threePoissonAbsBoundConst
  rw [integral_three_poisson_binomWeight α β γ hk hj hε0 hε1]
  unfold threePoissonBinomVal
  set ξ₁ := ε * ((α : ℝ) + (γ : ℝ))
  set ξ₂ := ε * ((β : ℝ) + (γ : ℝ))
  set η := ε ^ 2 * (γ : ℝ)
  have hξ₁0 : 0 ≤ ξ₁ := by positivity
  have hξ₂0 : 0 ≤ ξ₂ := by positivity
  have hη0 : 0 ≤ η := by positivity
  have hη1 : η ≤ ξ₁ := by
    dsimp only [η, ξ₁]
    have hle : (γ : ℝ) ≤ (α : ℝ) + (γ : ℝ) := le_add_of_nonneg_left α.coe_nonneg
    nlinarith [sq_nonneg ε]
  have hη2 : η ≤ ξ₂ := by
    dsimp only [η, ξ₂]
    have hle : (γ : ℝ) ≤ (β : ℝ) + (γ : ℝ) := le_add_of_nonneg_left β.coe_nonneg
    nlinarith [sq_nonneg ε]
  have hu10 : 0 ≤ ξ₁ - η := sub_nonneg.mpr hη1
  have hu20 : 0 ≤ ξ₂ - η := sub_nonneg.mpr hη2
  have hexp_half : Real.exp (-ξ₁ - ξ₂ + η) ≤ Real.exp (-(ξ₁ / 2)) * Real.exp (-(ξ₂ / 2)) := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
  have hexp_split1 : Real.exp (-(ξ₁ / 2)) = Real.exp (-(1 / 4 * ξ₁)) * Real.exp (-(ξ₁ / 4)) := by
    rw [← Real.exp_add]; congr 1; ring
  have hexp_split2 : Real.exp (-(ξ₂ / 2)) = Real.exp (-(1 / 4 * ξ₂)) * Real.exp (-(ξ₂ / 4)) := by
    rw [← Real.exp_add]; congr 1; ring
  have hnn : 0 ≤ Real.exp (-ξ₁ - ξ₂ + η) * ∑ m ∈ Finset.range (min k j + 1),
      (ξ₁ - η) ^ (k - m) / ((k - m).factorial : ℝ) *
      ((ξ₂ - η) ^ (j - m) / ((j - m).factorial : ℝ)) *
      (η ^ m / (m.factorial : ℝ)) :=
    mul_nonneg (Real.exp_pos _).le (Finset.sum_nonneg fun m _ => by positivity)
  rw [abs_of_nonneg hnn]
  calc
    Real.exp (-ξ₁ - ξ₂ + η) * _
        ≤ (Real.exp (-(ξ₁ / 2)) * Real.exp (-(ξ₂ / 2))) * _ :=
          mul_le_mul_of_nonneg_right hexp_half (Finset.sum_nonneg fun m _ => by positivity)
    _ = (∑ m ∈ Finset.range (min k j + 1),
          ((ξ₁ - η) ^ (k - m) / ((k - m).factorial : ℝ) * (η ^ m / (m.factorial : ℝ)) *
            Real.exp (-(1 / 4 * ξ₁))) *
          ((ξ₂ - η) ^ (j - m) / ((j - m).factorial : ℝ) * Real.exp (-(1 / 4 * ξ₂)))) *
        Real.exp (-(ξ₁ / 4)) * Real.exp (-(ξ₂ / 4)) := by
          rw [hexp_split1, hexp_split2, Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun m _ => by ring
    _ ≤ (∑ m ∈ Finset.range (min k j + 1),
          (Nat.choose k m : ℝ) * (4 : ℝ) ^ k * (4 : ℝ) ^ (j - m)) *
        Real.exp (-(ξ₁ / 4)) * Real.exp (-(ξ₂ / 4)) := by
          refine mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (Finset.sum_le_sum fun m hm => ?_)
              (Real.exp_pos _).le) (Real.exp_pos _).le
          have hmk : m ≤ k :=
            le_trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)) (min_le_left _ _)
          have hpow1 : (ξ₁ - η) ^ (k - m) * η ^ m ≤ ξ₁ ^ k := by
            calc
              (ξ₁ - η) ^ (k - m) * η ^ m
                  ≤ ξ₁ ^ (k - m) * ξ₁ ^ m :=
                    mul_le_mul (pow_le_pow_left₀ hu10 (by linarith) _)
                      (pow_le_pow_left₀ hη0 hη1 _) (pow_nonneg hη0 _) (pow_nonneg hξ₁0 _)
              _ = ξ₁ ^ k := by rw [← pow_add, Nat.sub_add_cancel hmk]
          have hfac_eq : (1 : ℝ) / (((k - m).factorial : ℝ) * (m.factorial : ℝ)) =
              (Nat.choose k m : ℝ) / (k.factorial : ℝ) := by
            have hnat : k.choose m * m.factorial * (k - m).factorial = k.factorial :=
              Nat.choose_mul_factorial_mul_factorial hmk
            have hcast : (k.choose m : ℝ) * (m.factorial : ℝ) * ((k - m).factorial : ℝ) =
                (k.factorial : ℝ) := by exact_mod_cast hnat
            rw [div_eq_div_iff (by positivity) (by positivity)]
            linarith
          have hb1 := pow_div_factorial_mul_exp_neg_le (b := 1 / 4) (by norm_num) k hξ₁0
          have hb2 := pow_div_factorial_mul_exp_neg_le (b := 1 / 4) (by norm_num) (j - m) hξ₂0
          rw [show (1 / 4 : ℝ)⁻¹ = 4 by norm_num] at hb1 hb2
          have hA : (ξ₁ - η) ^ (k - m) / ((k - m).factorial : ℝ) * (η ^ m / (m.factorial : ℝ)) *
              Real.exp (-(1 / 4 * ξ₁)) ≤ (Nat.choose k m : ℝ) * (4 : ℝ) ^ k := by
            have hrew : (ξ₁ - η) ^ (k - m) / ((k - m).factorial : ℝ) *
                (η ^ m / (m.factorial : ℝ)) * Real.exp (-(1 / 4 * ξ₁)) =
                ((ξ₁ - η) ^ (k - m) * η ^ m) *
                  (1 / (((k - m).factorial : ℝ) * (m.factorial : ℝ))) *
                  Real.exp (-(1 / 4 * ξ₁)) := by ring
            rw [hrew, hfac_eq]
            calc
              ((ξ₁ - η) ^ (k - m) * η ^ m) * ((Nat.choose k m : ℝ) / (k.factorial : ℝ)) *
                  Real.exp (-(1 / 4 * ξ₁))
                  ≤ ξ₁ ^ k * ((Nat.choose k m : ℝ) / (k.factorial : ℝ)) *
                    Real.exp (-(1 / 4 * ξ₁)) :=
                    mul_le_mul_of_nonneg_right
                      (mul_le_mul_of_nonneg_right hpow1 (by positivity)) (Real.exp_pos _).le
              _ = (Nat.choose k m : ℝ) *
                    (ξ₁ ^ k / (k.factorial : ℝ) * Real.exp (-(1 / 4 * ξ₁))) := by ring
              _ ≤ (Nat.choose k m : ℝ) * (4 : ℝ) ^ k :=
                    mul_le_mul_of_nonneg_left hb1 (Nat.cast_nonneg _)
          have hB : (ξ₂ - η) ^ (j - m) / ((j - m).factorial : ℝ) * Real.exp (-(1 / 4 * ξ₂)) ≤
              (4 : ℝ) ^ (j - m) := by
            calc
              (ξ₂ - η) ^ (j - m) / ((j - m).factorial : ℝ) * Real.exp (-(1 / 4 * ξ₂))
                  ≤ ξ₂ ^ (j - m) / ((j - m).factorial : ℝ) * Real.exp (-(1 / 4 * ξ₂)) :=
                    mul_le_mul_of_nonneg_right
                      (div_le_div_of_nonneg_right
                        (pow_le_pow_left₀ hu20 (by linarith) _) (by positivity))
                      (Real.exp_pos _).le
              _ ≤ (4 : ℝ) ^ (j - m) := hb2
          have hmul := mul_le_mul hA hB (by positivity) (by positivity)
          linarith

private theorem integral_three_poisson_linear_combo (α β γ : ℝ≥0)
    (u v : ℕ → ℝ) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    (∫ a : ℕ, (∫ b : ℕ, (∫ c : ℕ,
        (∑ k ∈ Finset.range 4, u k * binomWeight (a + c) k ε) *
        (∑ j ∈ Finset.range 4, v j * binomWeight (b + c) j ε)
      ∂poissonMeasure γ) ∂poissonMeasure β) ∂poissonMeasure α) =
      ∑ k ∈ Finset.range 4, ∑ j ∈ Finset.range 4, (u k * v j) *
        (∫ a : ℕ, (∫ b : ℕ, (∫ c : ℕ,
          binomWeight (a + c) k ε * binomWeight (b + c) j ε
        ∂poissonMeasure γ) ∂poissonMeasure β) ∂poissonMeasure α) := by
  have hbw_le : ∀ (n p : ℕ), |binomWeight n p ε| ≤ 1 := fun n p => by
    rw [abs_of_nonneg (binomWeight_nonneg hε0 hε1)]; exact binomWeight_le_one hε0 hε1
  have hpt : ∀ a b c : ℕ,
      (∑ k ∈ Finset.range 4, u k * binomWeight (a + c) k ε) *
      (∑ j ∈ Finset.range 4, v j * binomWeight (b + c) j ε) =
      ∑ k ∈ Finset.range 4, ∑ j ∈ Finset.range 4,
        (u k * v j) * (binomWeight (a + c) k ε * binomWeight (b + c) j ε) := fun a b c => by
    rw [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => by ring
  simp_rw [hpt]
  have hint_c : ∀ (a b k j : ℕ), Integrable (fun c : ℕ =>
      (u k * v j) * (binomWeight (a + c) k ε * binomWeight (b + c) j ε))
      (poissonMeasure γ) := fun a b k j =>
    Integrable.of_bound (measurable_of_countable _).aestronglyMeasurable (|u k * v j|)
      (Filter.Eventually.of_forall fun c => by
        rw [Real.norm_eq_abs, abs_mul, abs_mul (binomWeight (a + c) k ε)]
        have h12 : |binomWeight (a + c) k ε| * |binomWeight (b + c) j ε| ≤ 1 :=
          (mul_le_mul (hbw_le _ _) (hbw_le _ _) (abs_nonneg _) zero_le_one).trans_eq (mul_one 1)
        exact (mul_le_mul_of_nonneg_left h12 (abs_nonneg (u k * v j))).trans_eq (mul_one _))
  have hc_step : ∀ a b : ℕ,
      (∫ c : ℕ, ∑ k ∈ Finset.range 4, ∑ j ∈ Finset.range 4,
          (u k * v j) * (binomWeight (a + c) k ε * binomWeight (b + c) j ε)
        ∂poissonMeasure γ) =
      ∑ k ∈ Finset.range 4, ∑ j ∈ Finset.range 4, (u k * v j) *
        ∫ c : ℕ, binomWeight (a + c) k ε * binomWeight (b + c) j ε ∂poissonMeasure γ := by
    intro a b
    rw [integral_finsetSum _ fun k _ => integrable_finsetSum _ fun j _ => hint_c a b k j]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [integral_finsetSum _ fun j _ => hint_c a b k j]
    refine Finset.sum_congr rfl fun j _ => integral_const_mul _ _
  simp_rw [hc_step]
  have hbd_c : ∀ (a b k j : ℕ),
      |∫ c : ℕ, binomWeight (a + c) k ε * binomWeight (b + c) j ε ∂poissonMeasure γ| ≤ 1 := by
    intro a b k j
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le_const (Filter.Eventually.of_forall fun c => ?_)).trans
      (by rw [probReal_univ, mul_one])
    rw [Real.norm_eq_abs, abs_mul]
    exact (mul_le_mul (hbw_le _ _) (hbw_le _ _) (abs_nonneg _) zero_le_one).trans_eq (mul_one 1)
  have hint_b : ∀ (a k j : ℕ), Integrable (fun b : ℕ =>
      (u k * v j) * ∫ c : ℕ, binomWeight (a + c) k ε * binomWeight (b + c) j ε
        ∂poissonMeasure γ) (poissonMeasure β) := fun a k j =>
    Integrable.of_bound (measurable_of_countable _).aestronglyMeasurable (|u k * v j|)
      (Filter.Eventually.of_forall fun b => by
        rw [Real.norm_eq_abs, abs_mul]
        exact (mul_le_mul_of_nonneg_left (hbd_c a b k j)
          (abs_nonneg (u k * v j))).trans_eq (mul_one _))
  have hb_step : ∀ a : ℕ,
      (∫ b : ℕ, ∑ k ∈ Finset.range 4, ∑ j ∈ Finset.range 4, (u k * v j) *
          ∫ c : ℕ, binomWeight (a + c) k ε * binomWeight (b + c) j ε ∂poissonMeasure γ
        ∂poissonMeasure β) =
      ∑ k ∈ Finset.range 4, ∑ j ∈ Finset.range 4, (u k * v j) *
        ∫ b : ℕ, ∫ c : ℕ, binomWeight (a + c) k ε * binomWeight (b + c) j ε
          ∂poissonMeasure γ ∂poissonMeasure β := by
    intro a
    rw [integral_finsetSum _ fun k _ => integrable_finsetSum _ fun j _ => hint_b a k j]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [integral_finsetSum _ fun j _ => hint_b a k j]
    refine Finset.sum_congr rfl fun j _ => integral_const_mul _ _
  simp_rw [hb_step]
  have hbd_b : ∀ (a k j : ℕ),
      |∫ b : ℕ, ∫ c : ℕ, binomWeight (a + c) k ε * binomWeight (b + c) j ε
        ∂poissonMeasure γ ∂poissonMeasure β| ≤ 1 := by
    intro a k j
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le_const (Filter.Eventually.of_forall fun b => by
      rw [Real.norm_eq_abs]; exact hbd_c a b k j)).trans (by rw [probReal_univ, mul_one])
  have hint_a : ∀ (k j : ℕ), Integrable (fun a : ℕ =>
      (u k * v j) * ∫ b : ℕ, ∫ c : ℕ, binomWeight (a + c) k ε * binomWeight (b + c) j ε
        ∂poissonMeasure γ ∂poissonMeasure β) (poissonMeasure α) := fun k j =>
    Integrable.of_bound (measurable_of_countable _).aestronglyMeasurable (|u k * v j|)
      (Filter.Eventually.of_forall fun a => by
        rw [Real.norm_eq_abs, abs_mul]
        exact (mul_le_mul_of_nonneg_left (hbd_b a k j)
          (abs_nonneg (u k * v j))).trans_eq (mul_one _))
  rw [integral_finsetSum _ fun k _ => integrable_finsetSum _ fun j _ => hint_a k j]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [integral_finsetSum _ fun j _ => hint_a k j]
  refine Finset.sum_congr rfl fun j _ => integral_const_mul _ _

private theorem cov_bd4_case0_bound (α β γ : ℝ≥0) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    let ξ₁ := ε * ((α : ℝ) + (γ : ℝ))
    let ξ₂ := ε * ((β : ℝ) + (γ : ℝ))
    |(∫ a : ℕ, (∫ b : ℕ, (∫ c : ℕ,
        bd4SmearWeight ε (a + c) * bd4SmearWeight ε (b + c)
      ∂poissonMeasure γ) ∂poissonMeasure β) ∂poissonMeasure α) -
      layerKernel ξ₁ * layerKernel ξ₂| ≤
      13200000 * ε * Real.exp (-(ξ₁ / 4)) * Real.exp (-(ξ₂ / 4)) := by
  dsimp only
  set ξ₁ := ε * ((α : ℝ) + (γ : ℝ))
  set ξ₂ := ε * ((β : ℝ) + (γ : ℝ))
  simp_rw [bd4SmearWeight_eq_sum]
  rw [integral_three_poisson_linear_combo α β γ bd4Coeff bd4Coeff hε0 hε1,
    layerKernel_eq_sum_bd4Coeff ξ₁, layerKernel_eq_sum_bd4Coeff ξ₂, Finset.sum_mul_sum]
  have hrew : (∑ k ∈ Finset.range 4, ∑ j ∈ Finset.range 4, (bd4Coeff k * bd4Coeff j) *
        (∫ a : ℕ, ∫ b : ℕ, ∫ c : ℕ,
          binomWeight (a + c) k ε * binomWeight (b + c) j ε
          ∂poissonMeasure γ ∂poissonMeasure β ∂poissonMeasure α)) -
      (∑ k ∈ Finset.range 4, ∑ j ∈ Finset.range 4,
        (bd4Coeff k * (ξ₁ ^ k / (k.factorial : ℝ) * Real.exp (-ξ₁))) *
        (bd4Coeff j * (ξ₂ ^ j / (j.factorial : ℝ) * Real.exp (-ξ₂)))) =
      ∑ k ∈ Finset.range 4, ∑ j ∈ Finset.range 4, (bd4Coeff k * bd4Coeff j) *
        ((∫ a : ℕ, ∫ b : ℕ, ∫ c : ℕ,
          binomWeight (a + c) k ε * binomWeight (b + c) j ε
          ∂poissonMeasure γ ∂poissonMeasure β ∂poissonMeasure α) -
        (ξ₁ ^ k / (k.factorial : ℝ) * Real.exp (-ξ₁)) *
        (ξ₂ ^ j / (j.factorial : ℝ) * Real.exp (-ξ₂))) := by
    simp_rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => by ring
  rw [hrew]
  calc
    |∑ k ∈ Finset.range 4, ∑ j ∈ Finset.range 4, _|
        ≤ ∑ k ∈ Finset.range 4, ∑ j ∈ Finset.range 4,
          |bd4Coeff k| * |bd4Coeff j| *
            (ε * (((k + 1 : ℕ) : ℝ) * (4 : ℝ) ^ (k + 1) * (4 : ℝ) ^ j +
              (k : ℝ) * (4 : ℝ) ^ k * (4 : ℝ) ^ j +
              (4 : ℝ) ^ k * (j : ℝ) * (4 : ℝ) ^ j +
              ∑ m ∈ Finset.Ico 1 (min k j + 1),
                (Nat.choose k m : ℝ) * (4 : ℝ) ^ k * (4 : ℝ) ^ (j - m)) *
            Real.exp (-(ξ₁ / 4)) * Real.exp (-(ξ₂ / 4))) := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k hk => ?_)
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j hj => ?_)
          rw [abs_mul, abs_mul]
          have hk3 : k ≤ 3 := by have := Finset.mem_range.mp hk; omega
          have hj3 : j ≤ 3 := by have := Finset.mem_range.mp hj; omega
          have hd := three_poisson_binomWeight_diff_bound α β γ hk3 hj3 hε0 hε1
          unfold threePoissonTailBoundConst at hd
          exact mul_le_mul_of_nonneg_left hd (mul_nonneg (abs_nonneg _) (abs_nonneg _))
    _ = (∑ k ∈ Finset.range 4, ∑ j ∈ Finset.range 4,
          |bd4Coeff k| * |bd4Coeff j| *
            (((k + 1 : ℕ) : ℝ) * (4 : ℝ) ^ (k + 1) * (4 : ℝ) ^ j +
              (k : ℝ) * (4 : ℝ) ^ k * (4 : ℝ) ^ j +
              (4 : ℝ) ^ k * (j : ℝ) * (4 : ℝ) ^ j +
              ∑ m ∈ Finset.Ico 1 (min k j + 1),
                (Nat.choose k m : ℝ) * (4 : ℝ) ^ k * (4 : ℝ) ^ (j - m))) *
        ε * Real.exp (-(ξ₁ / 4)) * Real.exp (-(ξ₂ / 4)) := by
          simp_rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => by ring
    _ ≤ 13200000 * ε * Real.exp (-(ξ₁ / 4)) * Real.exp (-(ξ₂ / 4)) := by
          refine mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right ?_ hε0) (Real.exp_pos _).le) (Real.exp_pos _).le
          norm_num [Finset.sum_range_succ, Finset.sum_Ico_succ_top, Finset.Ico_self,
            Finset.Ico_eq_empty_of_le, bd4Coeff, Nat.choose, min_def]

private theorem cov_bd4_shift_extra_bound (α β γ : ℝ≥0) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    let ξ₁ := ε * ((α : ℝ) + (γ : ℝ))
    let ξ₂ := ε * ((β : ℝ) + (γ : ℝ))
    |∫ a : ℕ, (∫ b : ℕ, (∫ c : ℕ,
        (bd4SmearWeight ε (a + c + 1) - bd4SmearWeight ε (a + c)) *
        bd4SmearWeight ε (b + c)
      ∂poissonMeasure γ) ∂poissonMeasure β) ∂poissonMeasure α| ≤
      1800000 * ε * Real.exp (-(ξ₁ / 4)) * Real.exp (-(ξ₂ / 4)) := by
  dsimp only
  set ξ₁ := ε * ((α : ℝ) + (γ : ℝ))
  set ξ₂ := ε * ((β : ℝ) + (γ : ℝ))
  simp_rw [bd4SmearWeight_succ_sub_eq_sum, bd4SmearWeight_eq_sum, mul_assoc,
    integral_const_mul]
  rw [integral_three_poisson_linear_combo α β γ bd4DiffCoeff bd4Coeff hε0 hε1,
    abs_mul, abs_of_nonneg hε0]
  calc
    ε * |∑ k ∈ Finset.range 4, ∑ j ∈ Finset.range 4, _|
        ≤ ε * ∑ k ∈ Finset.range 4, ∑ j ∈ Finset.range 4,
          |bd4DiffCoeff k| * |bd4Coeff j| *
            ((∑ m ∈ Finset.range (min k j + 1),
              (Nat.choose k m : ℝ) * (4 : ℝ) ^ k * (4 : ℝ) ^ (j - m)) *
            Real.exp (-(ξ₁ / 4)) * Real.exp (-(ξ₂ / 4))) := by
          refine mul_le_mul_of_nonneg_left ?_ hε0
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k hk => ?_)
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j hj => ?_)
          rw [abs_mul, abs_mul]
          have hk3 : k ≤ 3 := by have := Finset.mem_range.mp hk; omega
          have hj3 : j ≤ 3 := by have := Finset.mem_range.mp hj; omega
          have ha := three_poisson_binomWeight_abs_bound α β γ hk3 hj3 hε0 hε1
          unfold threePoissonAbsBoundConst at ha
          exact mul_le_mul_of_nonneg_left ha (mul_nonneg (abs_nonneg _) (abs_nonneg _))
    _ = (∑ k ∈ Finset.range 4, ∑ j ∈ Finset.range 4,
          |bd4DiffCoeff k| * |bd4Coeff j| *
            ∑ m ∈ Finset.range (min k j + 1),
              (Nat.choose k m : ℝ) * (4 : ℝ) ^ k * (4 : ℝ) ^ (j - m)) *
        ε * Real.exp (-(ξ₁ / 4)) * Real.exp (-(ξ₂ / 4)) := by
          rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ => by ring
    _ ≤ 1800000 * ε * Real.exp (-(ξ₁ / 4)) * Real.exp (-(ξ₂ / 4)) := by
          refine mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right ?_ hε0) (Real.exp_pos _).le) (Real.exp_pos _).le
          norm_num [Finset.sum_range_succ, bd4DiffCoeff, bd4Coeff, Nat.choose, min_def]
    _ = 1800000 * (ε * (Real.exp (-(ξ₁ / 4)) * Real.exp (-(ξ₂ / 4)))) := by ring

private theorem cov_bd4_case1_bound (α β γ : ℝ≥0) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    let ξ₁ := ε * ((α : ℝ) + (γ : ℝ))
    let ξ₂ := ε * ((β : ℝ) + (γ : ℝ))
    |(∫ a : ℕ, (∫ b : ℕ, (∫ c : ℕ,
        bd4SmearWeight ε (a + c + 1) * bd4SmearWeight ε (b + c)
      ∂poissonMeasure γ) ∂poissonMeasure β) ∂poissonMeasure α) -
      layerKernel ξ₁ * layerKernel ξ₂| ≤
      15000000 * ε * Real.exp (-(ξ₁ / 4)) * Real.exp (-(ξ₂ / 4)) := by
  dsimp only
  have hbw : ∀ n, |bd4SmearWeight ε n| ≤ 16 := abs_bd4SmearWeight_le hε0 hε1
  have hprod256 : ∀ n₁ n₂, |bd4SmearWeight ε n₁ * bd4SmearWeight ε n₂| ≤ 256 := fun n₁ n₂ => by
    rw [abs_mul]
    calc
      |bd4SmearWeight ε n₁| * |bd4SmearWeight ε n₂| ≤ 16 * 16 :=
        mul_le_mul (hbw n₁) (hbw n₂) (abs_nonneg _) (by norm_num)
      _ = 256 := by norm_num
  have hint_c : ∀ (a b : ℕ) (d : ℕ), Integrable (fun c : ℕ =>
      bd4SmearWeight ε (a + c + d) * bd4SmearWeight ε (b + c)) (poissonMeasure γ) := fun a b d =>
    Integrable.of_bound (measurable_of_countable _).aestronglyMeasurable 256
      (Filter.Eventually.of_forall fun c => by rw [Real.norm_eq_abs]; exact hprod256 _ _)
  have hbd_c : ∀ (a b : ℕ) (d : ℕ),
      |∫ c : ℕ, bd4SmearWeight ε (a + c + d) * bd4SmearWeight ε (b + c)
        ∂poissonMeasure γ| ≤ 256 := fun a b d => by
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le_const (Filter.Eventually.of_forall fun c => by
      rw [Real.norm_eq_abs]; exact hprod256 _ _)).trans (by rw [probReal_univ, mul_one])
  have hint_b : ∀ (a : ℕ) (d : ℕ), Integrable (fun b : ℕ =>
      ∫ c : ℕ, bd4SmearWeight ε (a + c + d) * bd4SmearWeight ε (b + c) ∂poissonMeasure γ)
      (poissonMeasure β) := fun a d =>
    Integrable.of_bound (measurable_of_countable _).aestronglyMeasurable 256
      (Filter.Eventually.of_forall fun b => by rw [Real.norm_eq_abs]; exact hbd_c a b d)
  have hbd_b : ∀ (a : ℕ) (d : ℕ),
      |∫ b : ℕ, ∫ c : ℕ, bd4SmearWeight ε (a + c + d) * bd4SmearWeight ε (b + c)
        ∂poissonMeasure γ ∂poissonMeasure β| ≤ 256 := fun a d => by
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le_const (Filter.Eventually.of_forall fun b => by
      rw [Real.norm_eq_abs]; exact hbd_c a b d)).trans (by rw [probReal_univ, mul_one])
  have hint_a : ∀ (d : ℕ), Integrable (fun a : ℕ =>
      ∫ b : ℕ, ∫ c : ℕ, bd4SmearWeight ε (a + c + d) * bd4SmearWeight ε (b + c)
        ∂poissonMeasure γ ∂poissonMeasure β) (poissonMeasure α) := fun d =>
    Integrable.of_bound (measurable_of_countable _).aestronglyMeasurable 256
      (Filter.Eventually.of_forall fun a => by rw [Real.norm_eq_abs]; exact hbd_b a d)
  have hdiff_eq :
      (∫ a : ℕ, ∫ b : ℕ, ∫ c : ℕ,
        bd4SmearWeight ε (a + c + 1) * bd4SmearWeight ε (b + c)
        ∂poissonMeasure γ ∂poissonMeasure β ∂poissonMeasure α) -
      (∫ a : ℕ, ∫ b : ℕ, ∫ c : ℕ,
        bd4SmearWeight ε (a + c) * bd4SmearWeight ε (b + c)
        ∂poissonMeasure γ ∂poissonMeasure β ∂poissonMeasure α) =
      ∫ a : ℕ, ∫ b : ℕ, ∫ c : ℕ,
        (bd4SmearWeight ε (a + c + 1) - bd4SmearWeight ε (a + c)) * bd4SmearWeight ε (b + c)
        ∂poissonMeasure γ ∂poissonMeasure β ∂poissonMeasure α := by
    have h0_eq : (fun a : ℕ => ∫ b : ℕ, ∫ c : ℕ,
        bd4SmearWeight ε (a + c) * bd4SmearWeight ε (b + c) ∂poissonMeasure γ ∂poissonMeasure β) =
        fun a : ℕ => ∫ b : ℕ, ∫ c : ℕ,
          bd4SmearWeight ε (a + c + 0) * bd4SmearWeight ε (b + c)
          ∂poissonMeasure γ ∂poissonMeasure β := rfl
    rw [h0_eq, ← integral_sub (hint_a 1) (hint_a 0)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun a => ?_)
    dsimp only
    rw [← integral_sub (hint_b a 1) (hint_b a 0)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun b => ?_)
    dsimp only
    rw [← integral_sub (hint_c a b 1) (hint_c a b 0)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun c => ?_)
    dsimp only
    simp only [add_zero]
    ring
  have h0 := cov_bd4_case0_bound α β γ hε0 hε1
  have h1 := cov_bd4_shift_extra_bound α β γ hε0 hε1
  dsimp only at h0 h1
  have htri := abs_add_le
    ((∫ a : ℕ, ∫ b : ℕ, ∫ c : ℕ,
      bd4SmearWeight ε (a + c + 1) * bd4SmearWeight ε (b + c)
      ∂poissonMeasure γ ∂poissonMeasure β ∂poissonMeasure α) -
    (∫ a : ℕ, ∫ b : ℕ, ∫ c : ℕ,
      bd4SmearWeight ε (a + c) * bd4SmearWeight ε (b + c)
      ∂poissonMeasure γ ∂poissonMeasure β ∂poissonMeasure α))
    ((∫ a : ℕ, ∫ b : ℕ, ∫ c : ℕ,
      bd4SmearWeight ε (a + c) * bd4SmearWeight ε (b + c)
      ∂poissonMeasure γ ∂poissonMeasure β ∂poissonMeasure α) -
    layerKernel (ε * ((α : ℝ) + (γ : ℝ))) * layerKernel (ε * ((β : ℝ) + (γ : ℝ))))
  rw [sub_add_sub_cancel, hdiff_eq] at htri
  linarith

private theorem ds4_log_sub_div_ge {σ σmax : ℝ} (hσ0 : 0 ≤ σ) (hσ : σ ≤ σmax) :
    σ ^ 2 / (2 * (1 + σmax) ^ 2) ≤ Real.log (1 + σ) - σ / (1 + σ) := by
  let f : ℝ → ℝ := fun t => Real.log (1 + t) - t / (1 + t)
  have hf_deriv : ∀ t ∈ Set.uIcc 0 σ, HasDerivAt f (t / (1 + t) ^ 2) t := by
    intro t ht
    rw [Set.uIcc_of_le hσ0] at ht
    have h1t : 0 < 1 + t := by linarith [ht.1]
    have hd1 : HasDerivAt (fun s : ℝ => Real.log (1 + s)) (1 / (1 + t)) t := by
      have h1 : HasDerivAt (fun s : ℝ => 1 + s) (1 : ℝ) t :=
        ((hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_id t)).congr_deriv (by ring)
      have := (Real.hasDerivAt_log h1t.ne').comp t h1
      exact this.congr_deriv (by ring)
    have hd2 : HasDerivAt (fun s : ℝ => s / (1 + s)) (1 / (1 + t) ^ 2) t := by
      have h1 : HasDerivAt (fun s : ℝ => 1 + s) (1 : ℝ) t :=
        ((hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_id t)).congr_deriv (by ring)
      have := (hasDerivAt_id t).div h1 h1t.ne'
      exact this.congr_deriv (by field_simp [h1t.ne']; simp [id])
    exact (hd1.sub hd2).congr_deriv (by field_simp [h1t.ne']; ring)
  have hf_int : IntervalIntegrable (fun t : ℝ => t / (1 + t) ^ 2) volume 0 σ := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le hσ0]
    exact continuousOn_id.div ((continuousOn_const.add continuousOn_id).pow 2)
      fun t ht => by
        have h1t : 0 < 1 + t := by linarith [ht.1]
        exact pow_ne_zero 2 h1t.ne'
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hf_deriv hf_int
  have hf0 : f 0 = 0 := by simp [f]
  rw [hf0, sub_zero] at hftc
  dsimp only [f] at hftc
  rw [← hftc]
  have hlin_int : IntervalIntegrable (fun t : ℝ => t / (1 + σmax) ^ 2) volume 0 σ :=
    (continuous_id.div_const _).intervalIntegrable 0 σ
  have hmono : (∫ t in (0 : ℝ)..σ, t / (1 + σmax) ^ 2) ≤ ∫ t in (0 : ℝ)..σ, t / (1 + t) ^ 2 := by
    refine intervalIntegral.integral_mono_on hσ0 hlin_int hf_int fun t ht => ?_
    have h1t : 0 < 1 + t := by linarith [ht.1]
    have h1m : 1 + t ≤ 1 + σmax := by linarith [ht.2, hσ]
    have hsq : (1 + t) ^ 2 ≤ (1 + σmax) ^ 2 := pow_le_pow_left₀ h1t.le h1m 2
    exact div_le_div_of_nonneg_left ht.1 (sq_pos_of_pos h1t) hsq
  have heval : (∫ t in (0 : ℝ)..σ, t / (1 + σmax) ^ 2) = σ ^ 2 / (2 * (1 + σmax) ^ 2) := by
    rw [intervalIntegral.integral_div, integral_id]
    have h1m : 1 + σmax ≠ 0 := ne_of_gt (by linarith)
    field_simp [h1m]
    ring
  linarith

private theorem ds4_vol_unit_lower_bound {T : ℝ} {dvec : Space3} {y : Event4}
    (hT : 0 < T) (hy : y ∈ openInterval (-1 - T, dvec) (-1, 0)) :
    Real.pi / (24 * (1 + T) ^ 4) * ((-1 - y.1) ^ 2 * (-1 - y.1 - ‖y.2‖) ^ 2) ≤
      deSitter4DiamondVolume 1 y (-1, 0) := by
  have hy1_gt : -1 - T < y.1 := by
    have h1 : ‖y.2 - dvec‖ < y.1 - (-1 - T) := hy.1
    linarith [norm_nonneg (y.2 - dvec)]
  have hnorm_lt : ‖y.2‖ < -1 - y.1 := by
    have h2 : ‖(0 : Space3) - y.2‖ < (-1 : ℝ) - y.1 := hy.2
    simpa only [zero_sub, norm_neg] using h2
  set τ : ℝ := -1 - y.1
  have hτ0 : 0 < τ := by linarith [norm_nonneg y.2]
  have hτT : τ < T := by dsimp only [τ]; linarith
  have hy1_neg : y.1 < -1 := by linarith
  set σ : ℝ := (τ ^ 2 - ‖y.2‖ ^ 2) / (4 * (1 + τ))
  have hσ_eq : (((-1 : ℝ) - y.1) ^ 2 - ‖(0 : Space3) - y.2‖ ^ 2) / (4 * y.1 * (-1 : ℝ)) = σ := by
    dsimp only [σ, τ]
    rw [zero_sub, norm_neg]
    congr 1
    ring
  have hσ0 : 0 ≤ σ := by
    dsimp only [σ]
    have hnum : 0 ≤ τ ^ 2 - ‖y.2‖ ^ 2 := by nlinarith [norm_nonneg y.2]
    positivity
  have hσT : σ ≤ T := by
    dsimp only [σ]
    have h1 : τ ^ 2 - ‖y.2‖ ^ 2 ≤ τ ^ 2 := by nlinarith [norm_nonneg y.2]
    have h2 : τ ^ 2 ≤ T * (4 * (1 + τ)) := by nlinarith
    exact (div_le_iff₀ (by positivity : 0 < 4 * (1 + τ))).mpr (h1.trans h2)
  have hlog := ds4_log_sub_div_ge hσ0 hσT
  have hσ_lb : τ * (τ - ‖y.2‖) / (4 * (1 + T)) ≤ σ := by
    dsimp only [σ]
    have hnum : τ * (τ - ‖y.2‖) ≤ τ ^ 2 - ‖y.2‖ ^ 2 := by
      have : τ ^ 2 - ‖y.2‖ ^ 2 = (τ + ‖y.2‖) * (τ - ‖y.2‖) := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_right (by linarith [norm_nonneg y.2]) (by linarith)
    have hden : 4 * (1 + τ) ≤ 4 * (1 + T) := by linarith
    calc
      τ * (τ - ‖y.2‖) / (4 * (1 + T))
          ≤ τ * (τ - ‖y.2‖) / (4 * (1 + τ)) :=
            div_le_div_of_nonneg_left (mul_nonneg hτ0.le (by linarith)) (by positivity) hden
      _ ≤ (τ ^ 2 - ‖y.2‖ ^ 2) / (4 * (1 + τ)) :=
            div_le_div_of_nonneg_right hnum (by positivity)
  have hσsq : (τ * (τ - ‖y.2‖) / (4 * (1 + T))) ^ 2 ≤ σ ^ 2 :=
    pow_le_pow_left₀ (by positivity) hσ_lb 2
  unfold deSitter4DiamondVolume
  simp only [one_pow, mul_one]
  rw [hσ_eq]
  have hstep1 : (4 * Real.pi / 3) * (σ ^ 2 / (2 * (1 + T) ^ 2)) ≤
      (4 * Real.pi / 3) * (Real.log (1 + σ) - σ / (1 + σ)) :=
    mul_le_mul_of_nonneg_left hlog (by positivity)
  have hstep2 : (4 * Real.pi / 3) *
      ((τ * (τ - ‖y.2‖) / (4 * (1 + T))) ^ 2 / (2 * (1 + T) ^ 2)) ≤
      (4 * Real.pi / 3) * (σ ^ 2 / (2 * (1 + T) ^ 2)) :=
    mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hσsq (by positivity)) (by positivity)
  have halg : (4 * Real.pi / 3) *
      ((τ * (τ - ‖y.2‖) / (4 * (1 + T))) ^ 2 / (2 * (1 + T) ^ 2)) =
      Real.pi / (24 * (1 + T) ^ 4) * (τ ^ 2 * (τ - ‖y.2‖) ^ 2) := by
    have h1T : 1 + T ≠ 0 := by linarith
    field_simp [h1T]
    ring
  linarith

private theorem integral_exp_ball3_le {τ b : ℝ} (hτ : 0 < τ) (hb : 0 < b) :
    Real.sqrt b * (∫ z in Metric.ball (0 : Space3) τ, Real.exp (-(b * (τ - ‖z‖) ^ 2))) ≤
      2 * Real.pi * Real.sqrt Real.pi * τ ^ 2 := by
  rw [← le_div_iff₀' (Real.sqrt_pos.mpr hb)]
  let g : Space3 → ℝ := (Metric.ball (0 : Space3) τ).indicator
    (fun z => Real.exp (-(b * (τ - ‖z‖) ^ 2)))
  have hg_int : Integrable g := by
    have hmeas : Measurable g :=
      (by fun_prop : Continuous fun z : Space3 =>
        Real.exp (-(b * (τ - ‖z‖) ^ 2))).measurable.indicator
        Metric.isOpen_ball.measurableSet
    have hball_fin : (volume : Measure Space3) (Metric.ball (0 : Space3) τ) ≠ ⊤ :=
      (measure_ball_lt_top (x := (0 : Space3)) (r := τ)).ne
    have h1int : Integrable ((Metric.ball (0 : Space3) τ).indicator (fun _ : Space3 => (1 : ℝ))) :=
      (integrableOn_const (C := (1 : ℝ)) (hs := hball_fin)).integrable_indicator
        Metric.isOpen_ball.measurableSet
    refine h1int.mono' hmeas.aestronglyMeasurable (Filter.Eventually.of_forall fun z => ?_)
    dsimp only [g]
    by_cases hz : z ∈ Metric.ball (0 : Space3) τ
    · simp only [Set.indicator_of_mem hz, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg (τ - ‖z‖)])
    · simp [Set.indicator_of_notMem hz]
  rw [← integral_indicator Metric.isOpen_ball.measurableSet]
  change (∫ z, g z) ≤ _
  rw [integral_polar hg_int]
  have hradial : ∀ u : Sphere2,
      (∫ r in Set.Ioi (0 : ℝ), r ^ 2 * g (r • (u : Space3))) ≤
        τ ^ 2 * (Real.sqrt Real.pi / (2 * Real.sqrt b)) := by
    intro u
    have hnorm_smul : ∀ r : ℝ, 0 < r → ‖r • (u : Space3)‖ = r := fun r hr => by
      rw [norm_smul, Real.norm_of_nonneg hr.le, mem_sphere_zero_iff_norm.mp u.property, mul_one]
    have hcongr : Set.EqOn (fun r : ℝ => r ^ 2 * g (r • (u : Space3)))
        ((Set.Ioo (0 : ℝ) τ).indicator (fun r => r ^ 2 * Real.exp (-(b * (τ - r) ^ 2))))
        (Set.Ioi (0 : ℝ)) := by
      intro r hr
      have hr0 : 0 < r := hr
      by_cases hlt : r < τ
      · have hm : r • (u : Space3) ∈ Metric.ball (0 : Space3) τ := by
          rw [Metric.mem_ball, dist_zero_right, hnorm_smul r hr0]; exact hlt
        simp only [g, Set.indicator_of_mem hm,
          Set.indicator_of_mem (show r ∈ Set.Ioo 0 τ from ⟨hr0, hlt⟩), hnorm_smul r hr0]
      · have hnm : r • (u : Space3) ∉ Metric.ball (0 : Space3) τ := by
          rw [Metric.mem_ball, dist_zero_right, hnorm_smul r hr0]; exact hlt
        have hni : r ∉ Set.Ioo (0 : ℝ) τ := fun h => hlt h.2
        simp only [g, Set.indicator_of_notMem hnm, Set.indicator_of_notMem hni, mul_zero]
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr,
      integral_indicator measurableSet_Ioo,
      Measure.restrict_restrict measurableSet_Ioo,
      Set.inter_eq_self_of_subset_left Set.Ioo_subset_Ioi_self]
    have hint_lhs : IntegrableOn (fun r : ℝ => r ^ 2 * Real.exp (-(b * (τ - r) ^ 2)))
        (Set.Ioo (0 : ℝ) τ) volume :=
      ((by fun_prop : Continuous fun r : ℝ =>
        r ^ 2 * Real.exp (-(b * (τ - r) ^ 2))).continuousOn.integrableOn_Icc).mono_set
        Set.Ioo_subset_Icc_self
    have hint_rhs : IntegrableOn (fun r : ℝ => τ ^ 2 * Real.exp (-(b * (τ - r) ^ 2)))
        (Set.Ioo (0 : ℝ) τ) volume :=
      ((by fun_prop : Continuous fun r : ℝ =>
        τ ^ 2 * Real.exp (-(b * (τ - r) ^ 2))).continuousOn.integrableOn_Icc).mono_set
        Set.Ioo_subset_Icc_self
    have hstep1 : (∫ r in Set.Ioo (0 : ℝ) τ, r ^ 2 * Real.exp (-(b * (τ - r) ^ 2))) ≤
        τ ^ 2 * ∫ r in Set.Ioo (0 : ℝ) τ, Real.exp (-(b * (τ - r) ^ 2)) := by
      rw [← integral_const_mul]
      refine setIntegral_mono_on hint_lhs hint_rhs measurableSet_Ioo fun r hr => ?_
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ hr.1.le hr.2.le 2) (Real.exp_pos _).le
    have hsub : (∫ r in Set.Ioo (0 : ℝ) τ, Real.exp (-(b * (τ - r) ^ 2))) =
        ∫ v in Set.Ioo (0 : ℝ) τ, Real.exp (-(b * v ^ 2)) := by
      rw [← integral_Ioc_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le hτ.le, ← intervalIntegral.integral_of_le hτ.le]
      have h := intervalIntegral.integral_comp_sub_left
        (f := fun v : ℝ => Real.exp (-(b * v ^ 2))) (a := 0) (b := τ) τ
      simpa using h
    have hsb_pos : 0 < Real.sqrt b := Real.sqrt_pos.mpr hb
    have hgauss_int : IntegrableOn (fun v : ℝ => Real.exp (-(b * v ^ 2))) (Set.Ioi (0 : ℝ)) := by
      have h := integrable_rpow_mul_exp_neg_mul_sq hb (s := (0 : ℝ)) (by norm_num)
      refine (h.integrableOn (s := Set.Ioi 0)).congr_fun (fun v _ => by simp) measurableSet_Ioi
    have hstep2 : (∫ v in Set.Ioo (0 : ℝ) τ, Real.exp (-(b * v ^ 2))) ≤
        ∫ v in Set.Ioi (0 : ℝ), Real.exp (-(b * v ^ 2)) :=
      setIntegral_mono_set hgauss_int
        (Filter.Eventually.of_forall fun _ => (Real.exp_pos _).le)
        (Filter.Eventually.of_forall Set.Ioo_subset_Ioi_self)
    have hgauss_eval : (∫ v in Set.Ioi (0 : ℝ), Real.exp (-(b * v ^ 2))) =
        Real.sqrt Real.pi / (2 * Real.sqrt b) := by
      have hsc := integral_comp_mul_left_Ioi'
        (fun w : ℝ => Real.exp (-w ^ 2)) 0 hsb_pos
      rw [mul_zero] at hsc
      have hrew : (fun v : ℝ => Real.exp (-(Real.sqrt b * v) ^ 2)) =
          fun v : ℝ => Real.exp (-(b * v ^ 2)) := by
        funext v; rw [mul_pow, Real.sq_sqrt hb.le]
      rw [hrew] at hsc
      have h0 : (∫ w in Set.Ioi (0 : ℝ), Real.exp (-w ^ 2)) = Real.sqrt Real.pi / 2 := by
        have h := gaussMoment_zero
        unfold gaussMoment at h
        simpa using h
      have hmul_eq : Real.sqrt b * (∫ v in Set.Ioi (0 : ℝ), Real.exp (-(b * v ^ 2))) =
          Real.sqrt Real.pi / 2 := by
        rw [← smul_eq_mul, hsc, h0]
      rw [eq_div_iff (by positivity : 2 * Real.sqrt b ≠ 0)]
      linarith
    rw [hsub] at hstep1
    exact hstep1.trans (mul_le_mul_of_nonneg_left (hstep2.trans hgauss_eval.le) (sq_nonneg τ))
  have hint_sph : Integrable (fun u : Sphere2 => ∫ r in Set.Ioi (0 : ℝ),
      r ^ 2 * g (r • (u : Space3))) sphereMeasure := integrable_polar_inner hg_int
  have hle_sph : (∫ u : Sphere2, (∫ r in Set.Ioi (0 : ℝ), r ^ 2 * g (r • (u : Space3)))
        ∂sphereMeasure) ≤
      ∫ _ : Sphere2, τ ^ 2 * (Real.sqrt Real.pi / (2 * Real.sqrt b)) ∂sphereMeasure :=
    integral_mono hint_sph (integrable_const _) hradial
  rw [integral_const, sphereMeasure_real_univ, smul_eq_mul] at hle_sph
  have hrew : 4 * Real.pi * (τ ^ 2 * (Real.sqrt Real.pi / (2 * Real.sqrt b))) =
      2 * Real.pi * Real.sqrt Real.pi * τ ^ 2 / Real.sqrt b := by
    field_simp [(Real.sqrt_pos.mpr hb).ne']
    ring
  linarith

private theorem integral_exp_ds4_unit_le {T : ℝ} {dvec : Space3} (hT : 0 < T) {a : ℝ} (ha : 0 < a) :
    Real.sqrt a * (∫ y in openInterval (-1 - T, dvec) (-1, 0),
        Real.exp (-(a * deSitter4DiamondVolume 1 y (-1, 0))) ∂deSitter4Measure 1) ≤
      2 * Real.sqrt 6 * Real.pi * (T ^ 2 * (1 + T) ^ 2) := by
  rw [← le_div_iff₀' (Real.sqrt_pos.mpr ha)]
  let D : Set Event4 := openInterval (-1 - T, dvec) (-1, 0)
  have hDm : MeasurableSet D := (isOpen_openInterval _ _).measurableSet
  have hfin : IsFiniteMeasure ((deSitter4Measure 1).restrict D) :=
    isFiniteMeasure_deSitter4Measure_openInterval one_pos (by norm_num)
  let c : ℝ := Real.pi / (24 * (1 + T) ^ 4)
  have hc0 : 0 < c := by dsimp only [c]; positivity
  let Cset : Set Event4 := {y : Event4 | -1 - T < y.1 ∧ y.1 < -1 ∧ ‖y.2‖ < -1 - y.1}
  have hCopen : IsOpen Cset :=
    (isOpen_lt continuous_const continuous_fst).inter
      ((isOpen_lt continuous_fst continuous_const).inter
        (isOpen_lt continuous_snd.norm (continuous_const.sub continuous_fst)))
  have hCsub_box : Cset ⊆ Set.Icc (-1 - T) (-1) ×ˢ Metric.closedBall (0 : Space3) T := by
    intro y hy
    refine ⟨⟨hy.1.le, hy.2.1.le⟩, ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    linarith [hy.1, hy.2.2]
  have hCfin : volume Cset < ⊤ :=
    (measure_mono hCsub_box).trans_lt
      (isCompact_Icc.prod (isCompact_closedBall (0 : Space3) T)).measure_lt_top
  have hDsub : D ⊆ Cset := by
    intro y hy
    have h1 : ‖y.2 - dvec‖ < y.1 - (-1 - T) := hy.1
    have h2 : ‖(0 : Space3) - y.2‖ < (-1 : ℝ) - y.1 := hy.2
    rw [zero_sub, norm_neg] at h2
    exact ⟨by linarith [norm_nonneg (y.2 - dvec)], by linarith [norm_nonneg y.2], h2⟩
  let g_dom : Event4 → ℝ := fun y =>
    Real.exp (-(a * c * ((-1 - y.1) ^ 2 * (-1 - y.1 - ‖y.2‖) ^ 2)))
  have hg_cont : Continuous g_dom := by unfold g_dom; fun_prop
  have hg_int_vol : IntegrableOn g_dom Cset volume := by
    have : IsFiniteMeasure ((volume : Measure Event4).restrict Cset) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact hCfin⟩
    refine Integrable.of_bound hg_cont.aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun y => ?_)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_one_iff.mpr (by
      have : 0 ≤ a * c * ((-1 - y.1) ^ 2 * (-1 - y.1 - ‖y.2‖) ^ 2) := by positivity
      linarith)
  have hstep1 :
      (∫ y in D, Real.exp (-(a * deSitter4DiamondVolume 1 y (-1, 0))) ∂deSitter4Measure 1) ≤
      ∫ y in Cset, g_dom y ∂volume := by
    have hV_meas : Measurable fun y : Event4 => deSitter4DiamondVolume 1 y (-1, 0) := by
      unfold deSitter4DiamondVolume; fun_prop
    have hf_meas : Measurable fun y : Event4 =>
        Real.exp (-(a * deSitter4DiamondVolume 1 y (-1, 0))) :=
      Real.continuous_exp.measurable.comp (measurable_const.mul hV_meas).neg
    have hle_pt : ∀ y ∈ D,
        Real.exp (-(a * deSitter4DiamondVolume 1 y (-1, 0))) ≤ g_dom y := fun y hy => by
      refine Real.exp_le_exp.mpr ?_
      have hv := ds4_vol_unit_lower_bound hT hy
      have := mul_le_mul_of_nonneg_left hv ha.le
      dsimp only [c] at this ⊢; linarith
    have hdens_le : ∀ y ∈ D, ((1 * y.1) ^ 4)⁻¹ ≤ (1 : ℝ) := fun y hy => by
      have hy1 : y.1 < -1 := (hDsub hy).2.1
      have hpow : (1 : ℝ) ≤ (1 * y.1) ^ 4 := by
        have h2 : (1 : ℝ) ^ 4 ≤ (-y.1) ^ 4 := pow_le_pow_left₀ zero_le_one (by linarith) 4
        linarith [show (-y.1) ^ 4 = (1 * y.1) ^ 4 by ring, show (1 : ℝ) ^ 4 = 1 by norm_num]
      exact inv_le_one_of_one_le₀ hpow
    have h_ds_eq :
        (∫ y in D, Real.exp (-(a * deSitter4DiamondVolume 1 y (-1, 0))) ∂deSitter4Measure 1) =
        ∫ y in D, ((1 * y.1) ^ 4)⁻¹ * Real.exp (-(a * deSitter4DiamondVolume 1 y (-1, 0)))
          ∂volume := by
      rw [deSitter4Measure, restrict_withDensity hDm,
        integral_withDensity_eq_integral_toReal_smul (by fun_prop)
          (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
      refine setIntegral_congr_fun hDm fun y _ => ?_
      rw [ENNReal.toReal_ofReal (inv_nonneg.mpr (by positivity)), smul_eq_mul]
    rw [h_ds_eq]
    have h_int_vol_D : IntegrableOn (fun y : Event4 =>
        ((1 * y.1) ^ 4)⁻¹ * Real.exp (-(a * deSitter4DiamondVolume 1 y (-1, 0)))) D volume := by
      refine (hg_int_vol.mono_set hDsub).mono'
        (((by fun_prop : Measurable fun y : Event4 => ((1 * y.1) ^ 4)⁻¹).mul
          hf_meas).aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem hDm] with y hy
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (inv_nonneg.mpr (by positivity))
        (Real.exp_pos _).le)]
      calc
        ((1 * y.1) ^ 4)⁻¹ * Real.exp (-(a * deSitter4DiamondVolume 1 y (-1, 0)))
            ≤ 1 * g_dom y := mul_le_mul (hdens_le y hy) (hle_pt y hy)
              (Real.exp_pos _).le zero_le_one
        _ = g_dom y := one_mul _
    calc
      (∫ y in D, ((1 * y.1) ^ 4)⁻¹ * Real.exp (-(a * deSitter4DiamondVolume 1 y (-1, 0))) ∂volume)
          ≤ ∫ y in D, g_dom y ∂volume := by
            refine setIntegral_mono_on h_int_vol_D (hg_int_vol.mono_set hDsub) hDm fun y hy => ?_
            have := mul_le_mul (hdens_le y hy) (hle_pt y hy) (Real.exp_pos _).le zero_le_one
            linarith
      _ ≤ ∫ y in Cset, g_dom y ∂volume :=
            setIntegral_mono_set hg_int_vol
              (Filter.Eventually.of_forall fun _ => (Real.exp_pos _).le)
              (Filter.Eventually.of_forall hDsub)
  refine hstep1.trans ?_
  rw [← integral_indicator hCopen.measurableSet, Measure.volume_eq_prod,
    integral_prod _ (hg_int_vol.integrable_indicator hCopen.measurableSet)]
  have hinner : ∀ t : ℝ,
      (∫ z : Space3, Cset.indicator g_dom (t, z)) =
      (Set.Ioo (-1 - T) (-1)).indicator
        (fun t => ∫ z in Metric.ball (0 : Space3) (-1 - t),
          Real.exp (-(a * c * (-1 - t) ^ 2 * (-1 - t - ‖z‖) ^ 2))) t := by
    intro t
    by_cases ht : t ∈ Set.Ioo (-1 - T) (-1)
    · rw [Set.indicator_of_mem ht]
      have hfn : (fun z : Space3 => Cset.indicator g_dom (t, z)) =
          (Metric.ball (0 : Space3) (-1 - t)).indicator
            (fun z => Real.exp (-(a * c * (-1 - t) ^ 2 * (-1 - t - ‖z‖) ^ 2))) := by
        funext z
        by_cases hz : ‖z‖ < -1 - t
        · have h1 : (t, z) ∈ Cset := ⟨ht.1, ht.2, hz⟩
          have h2 : z ∈ Metric.ball (0 : Space3) (-1 - t) := by
            rwa [Metric.mem_ball, dist_zero_right]
          rw [Set.indicator_of_mem h1, Set.indicator_of_mem h2]
          dsimp only [g_dom]; congr 1; ring
        · have h1 : (t, z) ∉ Cset := fun h => hz h.2.2
          have h2 : z ∉ Metric.ball (0 : Space3) (-1 - t) := by
            rwa [Metric.mem_ball, dist_zero_right]
          rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2]
      rw [hfn, integral_indicator Metric.isOpen_ball.measurableSet]
    · rw [Set.indicator_of_notMem ht]
      have hzero : ∀ z : Space3, Cset.indicator g_dom (t, z) = 0 := fun z =>
        Set.indicator_of_notMem (fun h : (t, z) ∈ Cset => ht ⟨h.1, h.2.1⟩) _
      simp [hzero]
  simp_rw [hinner]
  rw [integral_indicator measurableSet_Ioo]
  have houter_int : IntegrableOn (fun t : ℝ =>
      ∫ z in Metric.ball (0 : Space3) (-1 - t),
        Real.exp (-(a * c * (-1 - t) ^ 2 * (-1 - t - ‖z‖) ^ 2)))
      (Set.Ioo (-1 - T) (-1)) volume := by
    have h1 := (hg_int_vol.integrable_indicator hCopen.measurableSet).integral_prod_left
    have h2 : IntegrableOn (fun t : ℝ => ∫ z : Space3, Cset.indicator g_dom (t, z))
        (Set.Ioo (-1 - T) (-1)) volume := h1.integrableOn
    refine h2.congr_fun (fun t ht => by dsimp only; rw [hinner t, Set.indicator_of_mem ht])
      measurableSet_Ioo
  have hbound_int : IntegrableOn (fun t : ℝ =>
      (2 * Real.pi * Real.sqrt Real.pi / Real.sqrt (a * c)) * (-1 - t))
      (Set.Ioo (-1 - T) (-1)) volume :=
    ((by fun_prop : Continuous fun t : ℝ =>
      (2 * Real.pi * Real.sqrt Real.pi / Real.sqrt (a * c)) *
        (-1 - t)).continuousOn.integrableOn_Icc).mono_set
      Set.Ioo_subset_Icc_self
  have hstep2 :
      (∫ t in Set.Ioo (-1 - T) (-1),
        ∫ z in Metric.ball (0 : Space3) (-1 - t),
          Real.exp (-(a * c * (-1 - t) ^ 2 * (-1 - t - ‖z‖) ^ 2))) ≤
      ∫ t in Set.Ioo (-1 - T) (-1),
        (2 * Real.pi * Real.sqrt Real.pi / Real.sqrt (a * c)) * (-1 - t) := by
    refine setIntegral_mono_on houter_int hbound_int measurableSet_Ioo fun t ht => ?_
    have hτ : 0 < -1 - t := by linarith [ht.2]
    have hb : 0 < a * c * (-1 - t) ^ 2 := by positivity
    have hball := (le_div_iff₀' (Real.sqrt_pos.mpr hb)).mpr (integral_exp_ball3_le hτ hb)
    have hsq_b : Real.sqrt (a * c * (-1 - t) ^ 2) = Real.sqrt (a * c) * (-1 - t) := by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hτ.le]
    rw [hsq_b] at hball
    have hrew : 2 * Real.pi * Real.sqrt Real.pi * (-1 - t) ^ 2 /
        (Real.sqrt (a * c) * (-1 - t)) =
        (2 * Real.pi * Real.sqrt Real.pi / Real.sqrt (a * c)) * (-1 - t) := by
      field_simp [hτ.ne', (Real.sqrt_pos.mpr (mul_pos ha hc0)).ne']
    linarith
  refine hstep2.trans ?_
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by linarith),
    intervalIntegral.integral_const_mul]
  have hint_t : (∫ t in (-1 - T)..(-1 : ℝ), (-1 - t)) = T ^ 2 / 2 := by
    have hd : ∀ t ∈ Set.uIcc (-1 - T) (-1 : ℝ),
        HasDerivAt (fun s : ℝ => -(-1 - s) ^ 2 / 2) (-1 - t) t := fun t _ => by
      have h1 : HasDerivAt (fun s : ℝ => -1 - s) (-1 : ℝ) t :=
        ((hasDerivAt_const t (-1 : ℝ)).sub (hasDerivAt_id t)).congr_deriv (by ring)
      have h2 := ((h1.pow 2).neg).div_const 2
      exact h2.congr_deriv (by ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((by fun_prop : Continuous fun s : ℝ => -1 - s).intervalIntegrable _ _)]
    ring
  rw [hint_t]
  have hsqrt_c : Real.sqrt c = Real.sqrt Real.pi / (2 * Real.sqrt 6 * (1 + T) ^ 2) := by
    dsimp only [c]
    rw [Real.sqrt_div Real.pi_pos.le, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 24),
      show (24 : ℝ) = 2 ^ 2 * 6 by norm_num, Real.sqrt_mul (by positivity),
      Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2),
      show (1 + T) ^ 4 = ((1 + T) ^ 2) ^ 2 by ring, Real.sqrt_sq (sq_nonneg _)]
  have hsqrt_ac : Real.sqrt (a * c) = Real.sqrt a * Real.sqrt c := Real.sqrt_mul ha.le c
  rw [hsqrt_ac, hsqrt_c]
  have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hsa : Real.sqrt a ≠ 0 := (Real.sqrt_pos.mpr ha).ne'
  have hs6 : Real.sqrt 6 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have h1T : 1 + T ≠ 0 := by linarith
  have hfinal : 2 * Real.pi * Real.sqrt Real.pi /
      (Real.sqrt a * (Real.sqrt Real.pi / (2 * Real.sqrt 6 * (1 + T) ^ 2))) * (T ^ 2 / 2) =
      2 * Real.sqrt 6 * Real.pi * (T ^ 2 * (1 + T) ^ 2) / Real.sqrt a := by
    field_simp [hpi, hsa, hs6, h1T]
  exact hfinal.le

private theorem integral_exp_ds4_le
    {H : ℝ} (hH : 0 < H) {p x : Event4} (hx : x.1 < 0)
    (hpx : p ∈ chronologicalPast x) {a : ℝ} (ha : 0 < a) :
    let T := (x.1 - p.1) / (-x.1)
    H ^ 2 * Real.sqrt a * (∫ y in openInterval p x,
        Real.exp (-(a * deSitter4DiamondVolume H y x)) ∂deSitter4Measure H) ≤
      2 * Real.sqrt 6 * Real.pi * (T ^ 2 * (1 + T) ^ 2) := by
  dsimp only
  rw [← le_div_iff₀' (by positivity : 0 < H ^ 2 * Real.sqrt a)]
  let lam : ℝ := -x.1
  have hlam : 0 < lam := neg_pos.mpr hx
  let T : ℝ := (x.1 - p.1) / lam
  let dvec : Space3 := lam⁻¹ • (p.2 - x.2)
  have hT : 0 < T := by
    have h1 : ‖x.2 - p.2‖ < x.1 - p.1 := hpx
    exact div_pos (by linarith [norm_nonneg (x.2 - p.2)]) hlam
  let st : Event4 → Event4 := fun z => (lam * z.1, x.2 + lam • z.2)
  have hst_img : st '' openInterval (-1 - T, dvec) (-1, 0) = openInterval p x := by
    ext w
    constructor
    · rintro ⟨z, ⟨h1, h2⟩, rfl⟩
      have hp1 : lam * (-1 - T) = p.1 := by
        dsimp only [T, lam]; field_simp [hx.ne]; ring
      have hp2 : x.2 + lam • dvec = p.2 := by
        dsimp only [dvec]; rw [smul_smul, mul_inv_cancel₀ hlam.ne', one_smul, add_sub_cancel]
      have hx1 : lam * (-1 : ℝ) = x.1 := by dsimp only [lam]; ring
      constructor
      · change ‖(x.2 + lam • z.2) - p.2‖ < lam * z.1 - p.1
        have hs : x.2 + lam • z.2 - p.2 = lam • (z.2 - dvec) := by
          rw [← hp2, add_sub_add_left_eq_sub, ← smul_sub]
        rw [hs, norm_smul, Real.norm_of_nonneg hlam.le, ← hp1, ← mul_sub]
        exact mul_lt_mul_of_pos_left h1 hlam
      · change ‖x.2 - (x.2 + lam • z.2)‖ < x.1 - lam * z.1
        have hs : x.2 - (x.2 + lam • z.2) = lam • ((0 : Space3) - z.2) := by
          rw [sub_add_eq_sub_sub, sub_self, zero_sub, zero_sub, smul_neg]
        rw [hs, norm_smul, Real.norm_of_nonneg hlam.le, ← hx1, ← mul_sub]
        exact mul_lt_mul_of_pos_left h2 hlam
    · intro ⟨h1, h2⟩
      refine ⟨(lam⁻¹ * w.1, lam⁻¹ • (w.2 - x.2)), ⟨?_, ?_⟩, ?_⟩
      · change ‖lam⁻¹ • (w.2 - x.2) - dvec‖ < lam⁻¹ * w.1 - (-1 - T)
        have hs : lam⁻¹ • (w.2 - x.2) - dvec = lam⁻¹ • (w.2 - p.2) := by
          dsimp only [dvec]; rw [← smul_sub]; congr 1; abel
        rw [hs, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hlam.le)]
        have ht : lam⁻¹ * w.1 - (-1 - T) = lam⁻¹ * (w.1 - p.1) := by
          dsimp only [T, lam]; field_simp [hx.ne]; ring
        rw [ht]
        exact mul_lt_mul_of_pos_left h1 (inv_pos.mpr hlam)
      · change ‖(0 : Space3) - lam⁻¹ • (w.2 - x.2)‖ < (-1 : ℝ) - lam⁻¹ * w.1
        have hs : (0 : Space3) - lam⁻¹ • (w.2 - x.2) = lam⁻¹ • (x.2 - w.2) := by
          rw [zero_sub, ← smul_neg, neg_sub]
        rw [hs, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hlam.le)]
        have ht : (-1 : ℝ) - lam⁻¹ * w.1 = lam⁻¹ * (x.1 - w.1) := by
          dsimp only [lam]; field_simp [hx.ne]; ring
        rw [ht]
        exact mul_lt_mul_of_pos_left h2 (inv_pos.mpr hlam)
      · refine Prod.ext (mul_inv_cancel_left₀ hlam.ne' w.1) ?_
        change x.2 + lam • (lam⁻¹ • (w.2 - x.2)) = w.2
        rw [smul_smul, mul_inv_cancel₀ hlam.ne', one_smul, add_sub_cancel]
  have hvol_scale : ∀ z : Event4,
      deSitter4DiamondVolume H (st z) x = (H ^ 4)⁻¹ * deSitter4DiamondVolume 1 z (-1, 0) := by
    intro z
    unfold deSitter4DiamondVolume
    have hsig : ((x.1 - (st z).1) ^ 2 - ‖x.2 - (st z).2‖ ^ 2) / (4 * (st z).1 * x.1) =
        (((-1 : ℝ) - z.1) ^ 2 - ‖(0 : Space3) - z.2‖ ^ 2) / (4 * z.1 * (-1 : ℝ)) := by
      have hx1 : x.1 = lam * (-1 : ℝ) := by dsimp only [lam]; ring
      have hsub2 : x.2 - (st z).2 = lam • ((0 : Space3) - z.2) := by
        dsimp only [st]; rw [sub_add_eq_sub_sub, sub_self, zero_sub, zero_sub, smul_neg]
      rw [hsub2, norm_smul, Real.norm_of_nonneg hlam.le, mul_pow]
      dsimp only [st]
      rw [hx1, ← mul_sub, mul_pow]
      have hne : lam ^ 2 ≠ 0 := pow_ne_zero 2 hlam.ne'
      by_cases hz1 : z.1 = 0
      · simp [hz1]
      · field_simp [hlam.ne', hz1]
    rw [hsig]
    simp only [one_pow, mul_one]
    field_simp [hH.ne']
  have hS0 := (isOpen_openInterval (-1 - T, dvec) (-1, 0)).measurableSet
  have hS1 := (isOpen_openInterval p x).measurableSet
  have hst_inj : Function.Injective st := by
    intro u v huv
    have h1 : lam * u.1 = lam * v.1 := congrArg Prod.fst huv
    have h2 : x.2 + lam • u.2 = x.2 + lam • v.2 := congrArg Prod.snd huv
    exact Prod.ext (mul_left_cancel₀ hlam.ne' h1)
      (smul_right_injective Space3 hlam.ne' (add_left_cancel h2))
  have hst_deriv : ∀ z : Event4,
      HasFDerivAt st (lam • ContinuousLinearMap.id ℝ Event4) z := fun z => by
    have hfun : st = fun w : Event4 => (0, x.2) + lam • w := by
      funext w; ext <;> simp [st]
    rw [hfun]
    exact ((hasFDerivAt_id z).const_smul lam).const_add (0, x.2)
  have hst_det : LinearMap.det (lam • ContinuousLinearMap.id ℝ Event4).toLinearMap = lam ^ 4 := by
    change LinearMap.det (lam • (LinearMap.id : Event4 →ₗ[ℝ] Event4)) = lam ^ 4
    rw [LinearMap.det_smul, LinearMap.det_id, mul_one]
    have hdim : Module.finrank ℝ Event4 = 4 := by
      rw [Module.finrank_prod, Module.finrank_self, finrank_euclideanSpace_fin]
    rw [hdim]
  have hmeas_eq :
      (∫ y in openInterval p x,
        Real.exp (-(a * deSitter4DiamondVolume H y x)) ∂deSitter4Measure H) =
      (H ^ 4)⁻¹ * ∫ z in openInterval (-1 - T, dvec) (-1, 0),
        Real.exp (-((a / H ^ 4) * deSitter4DiamondVolume 1 z (-1, 0))) ∂deSitter4Measure 1 := by
    rw [deSitter4Measure, deSitter4Measure, restrict_withDensity hS1,
      restrict_withDensity hS0,
      integral_withDensity_eq_integral_toReal_smul (by fun_prop)
        (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top),
      integral_withDensity_eq_integral_toReal_smul (by fun_prop)
        (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    have := volume_event_isAddHaar
    rw [← hst_img, integral_image_eq_integral_abs_det_fderiv_smul volume hS0
      (fun z _ => (hst_deriv z).hasFDerivWithinAt) hst_inj.injOn, ← integral_const_mul]
    refine setIntegral_congr_fun hS0 fun z hz => ?_
    have hz1 : z.1 ≠ 0 := by
      have h2 : ‖(0 : Space3) - z.2‖ < (-1 : ℝ) - z.1 := hz.2
      linarith [norm_nonneg ((0 : Space3) - z.2)]
    rw [ContinuousLinearMap.det, hst_det, abs_of_pos (pow_pos hlam 4),
      ENNReal.toReal_ofReal (inv_nonneg.mpr (by positivity)),
      ENNReal.toReal_ofReal (inv_nonneg.mpr (by positivity)),
      smul_eq_mul, smul_eq_mul, smul_eq_mul, hvol_scale z]
    have harg : a * ((H ^ 4)⁻¹ * deSitter4DiamondVolume 1 z (-1, 0)) =
        (a / H ^ 4) * deSitter4DiamondVolume 1 z (-1, 0) := by ring
    rw [harg]
    dsimp only [st]
    have hfac : lam ^ 4 * ((H * (lam * z.1)) ^ 4)⁻¹ = (H ^ 4)⁻¹ * ((1 * z.1) ^ 4)⁻¹ := by
      field_simp [hH.ne', hlam.ne', hz1]
    calc
      lam ^ 4 * (((H * (lam * z.1)) ^ 4)⁻¹ *
          Real.exp (-((a / H ^ 4) * deSitter4DiamondVolume 1 z (-1, 0))))
          = (lam ^ 4 * ((H * (lam * z.1)) ^ 4)⁻¹) *
            Real.exp (-((a / H ^ 4) * deSitter4DiamondVolume 1 z (-1, 0))) := by ring
      _ = (H ^ 4)⁻¹ * (((1 * z.1) ^ 4)⁻¹ *
            Real.exp (-((a / H ^ 4) * deSitter4DiamondVolume 1 z (-1, 0)))) := by
            rw [hfac]; ring
  rw [hmeas_eq]
  have hunit := (le_div_iff₀' (Real.sqrt_pos.mpr (div_pos ha (pow_pos hH 4)))).mpr
    (integral_exp_ds4_unit_le (dvec := dvec) hT (div_pos ha (pow_pos hH 4)))
  have hmul := mul_le_mul_of_nonneg_left hunit (inv_nonneg.mpr (pow_nonneg hH.le 4))
  refine hmul.trans (le_of_eq ?_)
  have hsqH : Real.sqrt (a / H ^ 4) = Real.sqrt a / H ^ 2 := by
    rw [Real.sqrt_div ha.le, show H ^ 4 = (H ^ 2) ^ 2 by ring, Real.sqrt_sq (sq_nonneg H)]
  rw [hsqH]
  have hsa : Real.sqrt a ≠ 0 := (Real.sqrt_pos.mpr ha).ne'
  field_simp [hH.ne', hsa]
  ring

private def bd4DiagClosed (ε ξ : ℝ) : ℝ :=
  ∑ r' ∈ Finset.range 4, ∑ s' ∈ Finset.range 4,
    (bd4Coeff r' * bd4Coeff s') *
      (Real.exp (-2 * ξ + ε * ξ) *
        ∑ m' ∈ Finset.range (min r' s' + 1),
          (ξ * (1 - ε)) ^ (r' - m') / ((r' - m').factorial : ℝ) *
          ((ξ * (1 - ε)) ^ (s' - m') / ((s' - m').factorial : ℝ)) *
          ((ε * ξ) ^ m' / (m'.factorial : ℝ)))

private theorem continuous_bd4DiagClosed (ε : ℝ) : Continuous (bd4DiagClosed ε) := by
  unfold bd4DiagClosed
  fun_prop

private theorem integral_poisson_bd4SmearWeight_sq_eq (lam : ℝ≥0) {ε : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    (∫ n : ℕ, (bd4SmearWeight ε n) ^ 2 ∂poissonMeasure lam) =
      bd4DiagClosed ε (ε * (lam : ℝ)) := by
  have hsq : ∀ n : ℕ, (bd4SmearWeight ε n) ^ 2 =
      ∑ r' ∈ Finset.range 4, ∑ s' ∈ Finset.range 4,
        (bd4Coeff r' * bd4Coeff s') * (binomWeight n r' ε * binomWeight n s' ε) := fun n => by
    rw [bd4SmearWeight_eq_sum, sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun r' _ => Finset.sum_congr rfl fun s' _ => by ring
  simp_rw [hsq]
  have hint : ∀ r' s' : ℕ, Integrable (fun n : ℕ =>
      (bd4Coeff r' * bd4Coeff s') * (binomWeight n r' ε * binomWeight n s' ε))
      (poissonMeasure lam) := fun r' s' =>
    Integrable.of_bound (measurable_of_countable _).aestronglyMeasurable
      (|bd4Coeff r' * bd4Coeff s'|)
      (Filter.Eventually.of_forall fun n => by
        rw [Real.norm_eq_abs, abs_mul, abs_mul (binomWeight n r' ε)]
        have h1 : |binomWeight n r' ε| ≤ 1 := by
          rw [abs_of_nonneg (binomWeight_nonneg hε0 hε1)]; exact binomWeight_le_one hε0 hε1
        have h2 : |binomWeight n s' ε| ≤ 1 := by
          rw [abs_of_nonneg (binomWeight_nonneg hε0 hε1)]; exact binomWeight_le_one hε0 hε1
        have h12 : |binomWeight n r' ε| * |binomWeight n s' ε| ≤ 1 :=
          (mul_le_mul h1 h2 (abs_nonneg _) zero_le_one).trans_eq (mul_one 1)
        exact (mul_le_mul_of_nonneg_left h12
          (abs_nonneg (bd4Coeff r' * bd4Coeff s'))).trans_eq (mul_one _))
  rw [integral_finsetSum _ fun r' _ => integrable_finsetSum _ fun s' _ => hint r' s']
  unfold bd4DiagClosed
  refine Finset.sum_congr rfl fun r' hr' => ?_
  rw [integral_finsetSum _ fun s' _ => hint r' s']
  refine Finset.sum_congr rfl fun s' hs' => ?_
  have hr3 : r' ≤ 3 := by have := Finset.mem_range.mp hr'; omega
  have hs3 : s' ≤ 3 := by have := Finset.mem_range.mp hs'; omega
  rw [integral_const_mul, integral_poisson_binomWeight_mul lam hr3 hs3 ε]
  unfold poissonBinomMulVal
  congr 1
  have he : -2 * ε * (lam : ℝ) + ε ^ 2 * (lam : ℝ) =
      -2 * (ε * (lam : ℝ)) + ε * (ε * (lam : ℝ)) := by ring
  have hε2 : ε ^ 2 * (lam : ℝ) = ε * (ε * (lam : ℝ)) := by ring
  rw [he, hε2]

private def bd4OffDiagSum (u v : ℕ → ℝ) (ξ₁ ξ₂ η : ℝ) : ℝ :=
  ∑ k ∈ Finset.range 4, ∑ j ∈ Finset.range 4, (u k * v j) *
    (Real.exp (-ξ₁ - ξ₂ + η) *
      ∑ m' ∈ Finset.range (min k j + 1),
        (ξ₁ - η) ^ (k - m') / ((k - m').factorial : ℝ) *
        ((ξ₂ - η) ^ (j - m') / ((j - m').factorial : ℝ)) *
        (η ^ m' / (m'.factorial : ℝ)))

private theorem measurable_bd4OffDiagSum {α : Type*} [MeasurableSpace α]
    (u v : ℕ → ℝ) {f₁ f₂ f₃ : α → ℝ}
    (hf₁ : Measurable f₁) (hf₂ : Measurable f₂) (hf₃ : Measurable f₃) :
    Measurable fun a => bd4OffDiagSum u v (f₁ a) (f₂ a) (f₃ a) := by
  unfold bd4OffDiagSum
  fun_prop

private theorem bd4OffDiagSum_symm (u : ℕ → ℝ) (ξ₁ ξ₂ η : ℝ) :
    bd4OffDiagSum u u ξ₂ ξ₁ η = bd4OffDiagSum u u ξ₁ ξ₂ η := by
  unfold bd4OffDiagSum
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => ?_
  rw [min_comm j k, show -ξ₂ - ξ₁ + η = -ξ₁ - ξ₂ + η by ring, mul_comm (u j) (u k)]
  congr 1
  congr 1
  refine Finset.sum_congr rfl fun m' _ => by ring

private theorem integral_three_poisson_bd4_combo (α β γ : ℝ≥0) (u v : ℕ → ℝ)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    (∫ a : ℕ, (∫ b : ℕ, (∫ c : ℕ,
        (∑ k ∈ Finset.range 4, u k * binomWeight (a + c) k ε) *
        (∑ j ∈ Finset.range 4, v j * binomWeight (b + c) j ε)
      ∂poissonMeasure γ) ∂poissonMeasure β) ∂poissonMeasure α) =
      bd4OffDiagSum u v (ε * ((α : ℝ) + (γ : ℝ))) (ε * ((β : ℝ) + (γ : ℝ))) (ε ^ 2 * (γ : ℝ)) := by
  rw [integral_three_poisson_linear_combo α β γ u v hε0 hε1]
  unfold bd4OffDiagSum
  refine Finset.sum_congr rfl fun k hk => Finset.sum_congr rfl fun j hj => ?_
  have hk3 : k ≤ 3 := by have := Finset.mem_range.mp hk; omega
  have hj3 : j ≤ 3 := by have := Finset.mem_range.mp hj; omega
  rw [integral_three_poisson_binomWeight α β γ hk3 hj3 hε0 hε1]
  unfold threePoissonBinomVal
  rfl

private theorem integral_three_poisson_bd4_case0 (α β γ : ℝ≥0)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    (∫ a : ℕ, (∫ b : ℕ, (∫ c : ℕ,
        bd4SmearWeight ε (a + c) * bd4SmearWeight ε (b + c)
      ∂poissonMeasure γ) ∂poissonMeasure β) ∂poissonMeasure α) =
      bd4OffDiagSum bd4Coeff bd4Coeff (ε * ((α : ℝ) + (γ : ℝ))) (ε * ((β : ℝ) + (γ : ℝ)))
        (ε ^ 2 * (γ : ℝ)) := by
  simp_rw [bd4SmearWeight_eq_sum]
  exact integral_three_poisson_bd4_combo α β γ bd4Coeff bd4Coeff hε0 hε1

private theorem integral_three_poisson_bd4_case1 (α β γ : ℝ≥0)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    (∫ a : ℕ, (∫ b : ℕ, (∫ c : ℕ,
        bd4SmearWeight ε (a + c + 1) * bd4SmearWeight ε (b + c)
      ∂poissonMeasure γ) ∂poissonMeasure β) ∂poissonMeasure α) =
      bd4OffDiagSum bd4Coeff bd4Coeff (ε * ((α : ℝ) + (γ : ℝ))) (ε * ((β : ℝ) + (γ : ℝ)))
        (ε ^ 2 * (γ : ℝ)) +
      ε * bd4OffDiagSum bd4DiffCoeff bd4Coeff (ε * ((α : ℝ) + (γ : ℝ))) (ε * ((β : ℝ) + (γ : ℝ)))
        (ε ^ 2 * (γ : ℝ)) := by
  have hbw : ∀ n, |bd4SmearWeight ε n| ≤ 16 := abs_bd4SmearWeight_le hε0 hε1
  have hprod256 : ∀ n₁ n₂, |bd4SmearWeight ε n₁ * bd4SmearWeight ε n₂| ≤ 256 := fun n₁ n₂ => by
    rw [abs_mul]
    exact (mul_le_mul (hbw n₁) (hbw n₂) (abs_nonneg _) (by norm_num)).trans_eq (by norm_num)
  have hint_c : ∀ (a b d : ℕ), Integrable (fun c : ℕ =>
      bd4SmearWeight ε (a + c + d) * bd4SmearWeight ε (b + c)) (poissonMeasure γ) := fun a b d =>
    Integrable.of_bound (measurable_of_countable _).aestronglyMeasurable 256
      (Filter.Eventually.of_forall fun c => by rw [Real.norm_eq_abs]; exact hprod256 _ _)
  have hbd_c : ∀ (a b d : ℕ),
      |∫ c : ℕ, bd4SmearWeight ε (a + c + d) * bd4SmearWeight ε (b + c)
        ∂poissonMeasure γ| ≤ 256 := fun a b d => by
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le_const (Filter.Eventually.of_forall fun c => by
      rw [Real.norm_eq_abs]; exact hprod256 _ _)).trans (by rw [probReal_univ, mul_one])
  have hint_b : ∀ (a d : ℕ), Integrable (fun b : ℕ =>
      ∫ c : ℕ, bd4SmearWeight ε (a + c + d) * bd4SmearWeight ε (b + c) ∂poissonMeasure γ)
      (poissonMeasure β) := fun a d =>
    Integrable.of_bound (measurable_of_countable _).aestronglyMeasurable 256
      (Filter.Eventually.of_forall fun b => by rw [Real.norm_eq_abs]; exact hbd_c a b d)
  have hbd_b : ∀ (a d : ℕ),
      |∫ b : ℕ, ∫ c : ℕ, bd4SmearWeight ε (a + c + d) * bd4SmearWeight ε (b + c)
        ∂poissonMeasure γ ∂poissonMeasure β| ≤ 256 := fun a d => by
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le_const (Filter.Eventually.of_forall fun b => by
      rw [Real.norm_eq_abs]; exact hbd_c a b d)).trans (by rw [probReal_univ, mul_one])
  have hint_a : ∀ (d : ℕ), Integrable (fun a : ℕ =>
      ∫ b : ℕ, ∫ c : ℕ, bd4SmearWeight ε (a + c + d) * bd4SmearWeight ε (b + c)
        ∂poissonMeasure γ ∂poissonMeasure β) (poissonMeasure α) := fun d =>
    Integrable.of_bound (measurable_of_countable _).aestronglyMeasurable 256
      (Filter.Eventually.of_forall fun a => by rw [Real.norm_eq_abs]; exact hbd_b a d)
  have hdiff_eq :
      (∫ a : ℕ, ∫ b : ℕ, ∫ c : ℕ,
        bd4SmearWeight ε (a + c + 1) * bd4SmearWeight ε (b + c)
        ∂poissonMeasure γ ∂poissonMeasure β ∂poissonMeasure α) -
      (∫ a : ℕ, ∫ b : ℕ, ∫ c : ℕ,
        bd4SmearWeight ε (a + c) * bd4SmearWeight ε (b + c)
        ∂poissonMeasure γ ∂poissonMeasure β ∂poissonMeasure α) =
      ∫ a : ℕ, ∫ b : ℕ, ∫ c : ℕ,
        (bd4SmearWeight ε (a + c + 1) - bd4SmearWeight ε (a + c)) * bd4SmearWeight ε (b + c)
        ∂poissonMeasure γ ∂poissonMeasure β ∂poissonMeasure α := by
    have h0_eq : (fun a : ℕ => ∫ b : ℕ, ∫ c : ℕ,
        bd4SmearWeight ε (a + c) * bd4SmearWeight ε (b + c) ∂poissonMeasure γ ∂poissonMeasure β) =
        fun a : ℕ => ∫ b : ℕ, ∫ c : ℕ,
          bd4SmearWeight ε (a + c + 0) * bd4SmearWeight ε (b + c)
          ∂poissonMeasure γ ∂poissonMeasure β := rfl
    rw [h0_eq, ← integral_sub (hint_a 1) (hint_a 0)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun a => ?_)
    dsimp only
    rw [← integral_sub (hint_b a 1) (hint_b a 0)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun b => ?_)
    dsimp only
    rw [← integral_sub (hint_c a b 1) (hint_c a b 0)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun c => ?_)
    dsimp only
    simp only [add_zero]; ring
  have hdiff_val :
      (∫ a : ℕ, ∫ b : ℕ, ∫ c : ℕ,
        (bd4SmearWeight ε (a + c + 1) - bd4SmearWeight ε (a + c)) * bd4SmearWeight ε (b + c)
        ∂poissonMeasure γ ∂poissonMeasure β ∂poissonMeasure α) =
      ε * bd4OffDiagSum bd4DiffCoeff bd4Coeff (ε * ((α : ℝ) + (γ : ℝ)))
        (ε * ((β : ℝ) + (γ : ℝ))) (ε ^ 2 * (γ : ℝ)) := by
    simp_rw [bd4SmearWeight_succ_sub_eq_sum, bd4SmearWeight_eq_sum, mul_assoc, integral_const_mul]
    rw [integral_three_poisson_bd4_combo α β γ bd4DiffCoeff bd4Coeff hε0 hε1]
  have h0_val := integral_three_poisson_bd4_case0 α β γ hε0 hε1
  linarith

private theorem integral_three_poisson_bd4_swap (α β γ : ℝ≥0)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    (∫ a : ℕ, (∫ b : ℕ, (∫ c : ℕ,
        bd4SmearWeight ε (a + c) * bd4SmearWeight ε (b + c + 1)
      ∂poissonMeasure γ) ∂poissonMeasure β) ∂poissonMeasure α) =
      ∫ b : ℕ, (∫ a : ℕ, (∫ c : ℕ,
        bd4SmearWeight ε (b + c + 1) * bd4SmearWeight ε (a + c)
      ∂poissonMeasure γ) ∂poissonMeasure α) ∂poissonMeasure β := by
  have hbw : ∀ n, |bd4SmearWeight ε n| ≤ 16 := abs_bd4SmearWeight_le hε0 hε1
  rw [integral_integral_swap]
  · refine integral_congr_ae (Filter.Eventually.of_forall fun b =>
      integral_congr_ae (Filter.Eventually.of_forall fun a =>
        integral_congr_ae (Filter.Eventually.of_forall fun c => mul_comm _ _)))
  · refine Integrable.of_bound (measurable_of_countable _).aestronglyMeasurable 256
      (Filter.Eventually.of_forall fun ⟨a, b⟩ =>
        (norm_integral_le_of_norm_le_const (C := (256 : ℝ)) (Filter.Eventually.of_forall fun c => by
          rw [Real.norm_eq_abs, abs_mul]
          exact (mul_le_mul (hbw _) (hbw _) (abs_nonneg _) (by norm_num)).trans_eq
            (by norm_num))).trans (by rw [probReal_univ, mul_one]))

private theorem measurable_inter_measure4 (μD : Measure Event4) [IsFiniteMeasure μD] (x : Event4) :
    Measurable (fun y : Event4 × Event4 => μD.real (openInterval y.1 x ∩ openInterval y.2 x)) := by
  let pairTrip : Set ((Event4 × Event4) × Event4) :=
    {q | (‖q.2.2 - q.1.1.2‖ < q.2.1 - q.1.1.1 ∧ ‖x.2 - q.2.2‖ < x.1 - q.2.1) ∧
      (‖q.2.2 - q.1.2.2‖ < q.2.1 - q.1.2.1 ∧ ‖x.2 - q.2.2‖ < x.1 - q.2.1)}
  have h1a : IsOpen {q : (Event4 × Event4) × Event4 | ‖q.2.2 - q.1.1.2‖ < q.2.1 - q.1.1.1} :=
    isOpen_lt (by fun_prop) (by fun_prop)
  have h1b : IsOpen {q : (Event4 × Event4) × Event4 | ‖x.2 - q.2.2‖ < x.1 - q.2.1} :=
    isOpen_lt (by fun_prop) (by fun_prop)
  have h2a : IsOpen {q : (Event4 × Event4) × Event4 | ‖q.2.2 - q.1.2.2‖ < q.2.1 - q.1.2.1} :=
    isOpen_lt (by fun_prop) (by fun_prop)
  have hopen_trip : IsOpen pairTrip := (h1a.inter h1b).inter (h2a.inter h1b)
  have hsm : StronglyMeasurable (fun q : (Event4 × Event4) × Event4 =>
      pairTrip.indicator (1 : (Event4 × Event4) × Event4 → ℝ) q) :=
    (measurable_const.indicator hopen_trip.measurableSet).stronglyMeasurable
  have hint_sm : StronglyMeasurable (fun y : Event4 × Event4 =>
      ∫ z, pairTrip.indicator (1 : (Event4 × Event4) × Event4 → ℝ) (y, z) ∂μD) :=
    hsm.integral_prod_right
  have heq : (fun y : Event4 × Event4 => μD.real (openInterval y.1 x ∩ openInterval y.2 x)) =
      fun y => ∫ z, pairTrip.indicator (1 : (Event4 × Event4) × Event4 → ℝ) (y, z) ∂μD := by
    funext ⟨y₁, y₂⟩
    have hfun : (fun z : Event4 =>
        pairTrip.indicator (1 : (Event4 × Event4) × Event4 → ℝ) ((y₁, y₂), z)) =
        (openInterval y₁ x ∩ openInterval y₂ x).indicator (1 : Event4 → ℝ) := by
      funext z
      by_cases hz : z ∈ openInterval y₁ x ∩ openInterval y₂ x
      · rw [Set.indicator_of_mem hz, Set.indicator_of_mem (show ((y₁, y₂), z) ∈ pairTrip from hz)]
        rfl
      · rw [Set.indicator_of_notMem hz,
          Set.indicator_of_notMem (fun h : ((y₁, y₂), z) ∈ pairTrip => hz h)]
    rw [hfun, integral_indicator_one
      ((isOpen_openInterval y₁ x).measurableSet.inter (isOpen_openInterval y₂ x).measurableSet)]
  rw [heq]
  exact hint_sm.measurable

open Classical in
private noncomputable def bd4OffDiagKernel4 (r : ℝ≥0) (P : Measure Event4) (x : Event4)
    (ε : ℝ) (y : Event4 × Event4) : ℝ :=
  ∫ a : ℕ, (∫ b : ℕ, (∫ c : ℕ,
    bd4SmearWeight ε (a + c + (if y.2 ∈ openInterval y.1 x then 1 else 0)) *
    bd4SmearWeight ε (b + c + (if y.1 ∈ openInterval y.2 x then 1 else 0))
  ∂poissonMeasure (r * (P (openInterval y.1 x ∩ openInterval y.2 x)).toNNReal))
  ∂poissonMeasure (r * (P (openInterval y.2 x \ openInterval y.1 x)).toNNReal))
  ∂poissonMeasure (r * (P (openInterval y.1 x \ openInterval y.2 x)).toNNReal)

private theorem variance_smeared_diag_bound4 (H : ℝ) (p x : Event4) (ρ r : ℝ≥0) (m : ENNReal)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hρ_pos : 0 < (ρ : ℝ))
    [IsFiniteMeasure ((deSitter4Measure H).restrict (openInterval p x))]
    [IsProbabilityMeasure (m⁻¹ • (deSitter4Measure H).restrict (openInterval p x))]
    (hfac : (r : ℝ) * (m⁻¹).toReal = (ρ : ℝ))
    {φD : Event4 → ℝ} (hφDm : Measurable φD) {M : ℝ} (hM0 : 0 ≤ M)
    (hφD_bd : ∀ y, |φD y| ≤ M)
    (hvol_eq : ∀ y ∈ openInterval p x,
      ((r * ((m⁻¹ • (deSitter4Measure H).restrict (openInterval p x))
        (openInterval y x)).toNNReal : ℝ≥0) : ℝ) =
      (ρ : ℝ) * deSitter4DiamondVolume H y x)
    (hE_int : IntegrableOn
      (fun y => Real.exp (-(ε * (ρ : ℝ) / 4 * deSitter4DiamondVolume H y x)))
      (openInterval p x) (deSitter4Measure H)) :
    (∫ s, weightedSum4 x (fun n => (bd4SmearWeight ε n) ^ 2) (fun y => (φD y) ^ 2) s
      ∂spatialLaw r (m⁻¹ • (deSitter4Measure H).restrict (openInterval p x))) ≤
    (ρ : ℝ) * M ^ 2 * 200000 *
      ∫ y in openInterval p x,
        Real.exp (-(ε * (ρ : ℝ) / 4 * deSitter4DiamondVolume H y x))
      ∂deSitter4Measure H := by
  let D : Set Event4 := openInterval p x
  have hDm : MeasurableSet D := (isOpen_openInterval p x).measurableSet
  let μD : Measure Event4 := (deSitter4Measure H).restrict D
  let P : Measure Event4 := m⁻¹ • μD
  have hV_meas : Measurable fun y : Event4 => deSitter4DiamondVolume H y x := by
    unfold deSitter4DiamondVolume; fun_prop
  rw [expected_weightedSum4 r P x (fun n => (bd4SmearWeight ε n) ^ 2) 256
    (fun n => by
      rw [abs_of_nonneg (sq_nonneg _)]
      have hb := abs_bd4SmearWeight_le hε0 hε1 n
      have hsq := sq_le_sq' (by linarith [abs_nonneg (bd4SmearWeight ε n)]) hb
      rw [sq_abs] at hsq; linarith)
    (hφDm.pow_const 2) (M ^ 2)
    (fun y => by
      rw [abs_of_nonneg (sq_nonneg _)]
      have hsq := sq_le_sq' (by linarith [abs_nonneg (φD y)]) (hφD_bd y)
      rw [sq_abs] at hsq; exact hsq)]
  dsimp only [P]
  rw [integral_smul_measure, smul_eq_mul, ← mul_assoc, hfac]
  have hdiag_ae : (fun y : Event4 => (φD y) ^ 2 *
        (∫ n : ℕ, (bd4SmearWeight ε n) ^ 2 ∂poissonMeasure
          (r * ((m⁻¹ • μD) (openInterval y x)).toNNReal))) =ᵐ[μD]
      fun y : Event4 => (φD y) ^ 2 *
        bd4DiagClosed ε (ε * ((ρ : ℝ) * deSitter4DiamondVolume H y x)) := by
    filter_upwards [ae_restrict_mem hDm] with y hy
    rw [integral_poisson_bd4SmearWeight_sq_eq _ hε0 hε1]
    change (φD y) ^ 2 * bd4DiagClosed ε (ε * ((r * (P (openInterval y x)).toNNReal : ℝ≥0) : ℝ)) = _
    rw [hvol_eq y hy]
  have hmeas_diag : Measurable (fun y : Event4 => (φD y) ^ 2 *
      bd4DiagClosed ε (ε * ((ρ : ℝ) * deSitter4DiamondVolume H y x))) :=
    (hφDm.pow_const 2).mul ((continuous_bd4DiagClosed ε).measurable.comp
      (measurable_const.mul (measurable_const.mul hV_meas)))
  have hint_lhs : IntegrableOn (fun y : Event4 =>
      (φD y) ^ 2 * (∫ n : ℕ, (bd4SmearWeight ε n) ^ 2 ∂poissonMeasure
        (r * ((m⁻¹ • μD) (openInterval y x)).toNNReal))) D (deSitter4Measure H) := by
    refine Integrable.of_bound (hmeas_diag.aestronglyMeasurable.congr hdiag_ae.symm)
      (M ^ 2 * 256) (Filter.Eventually.of_forall fun y => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _),
      abs_of_nonneg (integral_nonneg fun _ => sq_nonneg _)]
    have h1 : (φD y) ^ 2 ≤ M ^ 2 := by
      have hsq := sq_le_sq' (by linarith [abs_nonneg (φD y)]) (hφD_bd y)
      rwa [sq_abs] at hsq
    have h2 : (∫ n : ℕ, (bd4SmearWeight ε n) ^ 2 ∂poissonMeasure
        (r * ((m⁻¹ • μD) (openInterval y x)).toNNReal)) ≤ 256 := by
      calc
        _ ≤ ‖∫ n : ℕ, (bd4SmearWeight ε n) ^ 2 ∂poissonMeasure _‖ := le_abs_self _
        _ ≤ 256 := (norm_integral_le_of_norm_le_const (C := (256 : ℝ))
            (Filter.Eventually.of_forall fun n => by
              rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
              have hb := abs_bd4SmearWeight_le hε0 hε1 n
              have hsq := sq_le_sq' (by linarith [abs_nonneg (bd4SmearWeight ε n)]) hb
              rw [sq_abs] at hsq; linarith)).trans (by rw [probReal_univ, mul_one])
    exact mul_le_mul h1 h2 (integral_nonneg fun _ => sq_nonneg _) (sq_nonneg M)
  have hmono_diag :
      (∫ y in D, (φD y) ^ 2 * (∫ n : ℕ, (bd4SmearWeight ε n) ^ 2 ∂poissonMeasure
          (r * ((m⁻¹ • μD) (openInterval y x)).toNNReal)) ∂deSitter4Measure H) ≤
      M ^ 2 * 200000 * ∫ y in D,
        Real.exp (-(ε * (ρ : ℝ) / 4 * deSitter4DiamondVolume H y x)) ∂deSitter4Measure H := by
    rw [← integral_const_mul]
    refine setIntegral_mono_on hint_lhs (hE_int.const_mul (M ^ 2 * 200000)) hDm fun y hy => ?_
    have h1 : (φD y) ^ 2 ≤ M ^ 2 := by
      have hsq := sq_le_sq' (by linarith [abs_nonneg (φD y)]) (hφD_bd y)
      rwa [sq_abs] at hsq
    have h2 := diag_bd4_bound (r * (P (openInterval y x)).toNNReal) hε0 hε1
    rw [hvol_eq y hy] at h2
    have harg : ε * ((ρ : ℝ) * deSitter4DiamondVolume H y x) / 4 =
        ε * (ρ : ℝ) / 4 * deSitter4DiamondVolume H y x := by ring
    rw [harg] at h2
    have hmul := mul_le_mul h1 h2 (integral_nonneg fun _ => sq_nonneg _) (sq_nonneg M)
    linarith
  have := mul_le_mul_of_nonneg_left hmono_diag hρ_pos.le
  linarith

private theorem variance_smeared_offDiag_integrable4 (H : ℝ) (p x : Event4) (ρ r : ℝ≥0)
    (m : ENNReal) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    [IsFiniteMeasure ((deSitter4Measure H).restrict (openInterval p x))]
    [IsProbabilityMeasure (m⁻¹ • (deSitter4Measure H).restrict (openInterval p x))]
    (hfac : (r : ℝ) * (m⁻¹).toReal = (ρ : ℝ))
    {φD : Event4 → ℝ} (hφDm : Measurable φD) {M : ℝ} (hM0 : 0 ≤ M)
    (hφD_bd : ∀ y, |φD y| ≤ M)
    (hdisj_sum : ∀ y₁ y₂ : Event4, y₁ ∈ openInterval p x →
      ((r * ((m⁻¹ • (deSitter4Measure H).restrict (openInterval p x))
        (openInterval y₁ x \ openInterval y₂ x)).toNNReal : ℝ≥0) : ℝ) +
      ((r * ((m⁻¹ • (deSitter4Measure H).restrict (openInterval p x))
        (openInterval y₁ x ∩ openInterval y₂ x)).toNNReal : ℝ≥0) : ℝ) =
      (ρ : ℝ) * deSitter4DiamondVolume H y₁ x) :
    let μD := (deSitter4Measure H).restrict (openInterval p x)
    Integrable
      (fun y : Event4 × Event4 => φD y.1 * φD y.2 * bd4OffDiagKernel4 r (m⁻¹ • μD) x ε y)
      (μD.prod μD) := by
  dsimp only
  let D : Set Event4 := openInterval p x
  have hDm : MeasurableSet D := (isOpen_openInterval p x).measurableSet
  let μD : Measure Event4 := (deSitter4Measure H).restrict D
  let P : Measure Event4 := m⁻¹ • μD
  have hV_meas : Measurable fun y : Event4 => deSitter4DiamondVolume H y x := by
    unfold deSitter4DiamondVolume; fun_prop
  have hmem_prod : ∀ᵐ y : Event4 × Event4 ∂(μD.prod μD), y.1 ∈ D ∧ y.2 ∈ D :=
    (Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem hDm)).and
      (Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem hDm))
  let ξ1 : Event4 × Event4 → ℝ := fun y => ε * ((ρ : ℝ) * deSitter4DiamondVolume H y.1 x)
  let ξ2 : Event4 × Event4 → ℝ := fun y => ε * ((ρ : ℝ) * deSitter4DiamondVolume H y.2 x)
  let ηf : Event4 × Event4 → ℝ := fun y =>
    ε ^ 2 * ((ρ : ℝ) * μD.real (openInterval y.1 x ∩ openInterval y.2 x))
  let S12 : Set (Event4 × Event4) := {y | y.2 ∈ openInterval y.1 x}
  let S21 : Set (Event4 × Event4) := {y | y.1 ∈ openInterval y.2 x}
  let K_rhs : Event4 × Event4 → ℝ := fun y =>
    bd4OffDiagSum bd4Coeff bd4Coeff (ξ1 y) (ξ2 y) (ηf y) +
    S12.indicator (fun y => ε * bd4OffDiagSum bd4DiffCoeff bd4Coeff (ξ1 y) (ξ2 y) (ηf y)) y +
    S21.indicator (fun y => ε * bd4OffDiagSum bd4DiffCoeff bd4Coeff (ξ2 y) (ξ1 y) (ηf y)) y
  have hK_ae : bd4OffDiagKernel4 r P x ε =ᵐ[μD.prod μD] K_rhs := by
    filter_upwards [hmem_prod] with ⟨y₁, y₂⟩ ⟨hy₁, hy₂⟩
    set α := r * (P (openInterval y₁ x \ openInterval y₂ x)).toNNReal
    set β := r * (P (openInterval y₂ x \ openInterval y₁ x)).toNNReal
    set γ := r * (P (openInterval y₁ x ∩ openInterval y₂ x)).toNNReal
    have hαγ : (α : ℝ) + (γ : ℝ) = (ρ : ℝ) * deSitter4DiamondVolume H y₁ x :=
      hdisj_sum y₁ y₂ hy₁
    have hβγ : (β : ℝ) + (γ : ℝ) = (ρ : ℝ) * deSitter4DiamondVolume H y₂ x := by
      have h := hdisj_sum y₂ y₁ hy₂
      rwa [Set.inter_comm] at h
    have hγ_eq : (γ : ℝ) = (ρ : ℝ) * μD.real (openInterval y₁ x ∩ openInterval y₂ x) := by
      dsimp only [γ, P]; rw [NNReal.coe_mul]
      change (r : ℝ) * (m⁻¹ • μD).real _ = _
      rw [measureReal_ennreal_smul_apply, ← mul_assoc, hfac]
    dsimp only [bd4OffDiagKernel4, K_rhs, ξ1, ξ2, ηf]
    by_cases h12 : y₂ ∈ openInterval y₁ x
    · have h21 : y₁ ∉ openInterval y₂ x := fun h => by
        have ht1 : y₁.1 < y₂.1 := by linarith [norm_nonneg (y₂.2 - y₁.2), h12.1]
        have ht2 : y₂.1 < y₁.1 := by linarith [norm_nonneg (y₁.2 - y₂.2), h.1]
        exact lt_asymm ht1 ht2
      have hm12 : (y₁, y₂) ∈ S12 := h12
      have hm21 : (y₁, y₂) ∉ S21 := h21
      rw [Set.indicator_of_mem hm12, Set.indicator_of_notMem hm21, add_zero]
      simp only [h12, h21, ↓reduceIte, add_zero]
      rw [integral_three_poisson_bd4_case1 α β γ hε0 hε1, hαγ, hβγ, hγ_eq]
    · by_cases h21 : y₁ ∈ openInterval y₂ x
      · have hm12 : (y₁, y₂) ∉ S12 := h12
        have hm21 : (y₁, y₂) ∈ S21 := h21
        rw [Set.indicator_of_notMem hm12, Set.indicator_of_mem hm21, add_zero]
        simp only [h12, h21, ↓reduceIte, add_zero]
        rw [integral_three_poisson_bd4_swap α β γ hε0 hε1,
          integral_three_poisson_bd4_case1 β α γ hε0 hε1, hαγ, hβγ, hγ_eq,
          bd4OffDiagSum_symm]
      · have hm12 : (y₁, y₂) ∉ S12 := h12
        have hm21 : (y₁, y₂) ∉ S21 := h21
        rw [Set.indicator_of_notMem hm12, Set.indicator_of_notMem hm21, add_zero, add_zero]
        simp only [h12, h21, ↓reduceIte, add_zero]
        rw [integral_three_poisson_bd4_case0 α β γ hε0 hε1, hαγ, hβγ, hγ_eq]
  have hK_aem : AEStronglyMeasurable (bd4OffDiagKernel4 r P x ε) (μD.prod μD) := by
    have hξ1m : Measurable ξ1 :=
      measurable_const.mul (measurable_const.mul (hV_meas.comp measurable_fst))
    have hξ2m : Measurable ξ2 :=
      measurable_const.mul (measurable_const.mul (hV_meas.comp measurable_snd))
    have hηm : Measurable ηf :=
      measurable_const.mul (measurable_const.mul (measurable_inter_measure4 μD x))
    have hM1 : Measurable fun y : Event4 × Event4 =>
        bd4OffDiagSum bd4Coeff bd4Coeff (ξ1 y) (ξ2 y) (ηf y) :=
      measurable_bd4OffDiagSum bd4Coeff bd4Coeff hξ1m hξ2m hηm
    have hM2 : Measurable fun y : Event4 × Event4 =>
        ε * bd4OffDiagSum bd4DiffCoeff bd4Coeff (ξ1 y) (ξ2 y) (ηf y) :=
      measurable_const.mul (measurable_bd4OffDiagSum bd4DiffCoeff bd4Coeff hξ1m hξ2m hηm)
    have hM3 : Measurable fun y : Event4 × Event4 =>
        ε * bd4OffDiagSum bd4DiffCoeff bd4Coeff (ξ2 y) (ξ1 y) (ηf y) :=
      measurable_const.mul (measurable_bd4OffDiagSum bd4DiffCoeff bd4Coeff hξ2m hξ1m hηm)
    have hS12 : MeasurableSet S12 := measurableSet_openInterval_pair x
    have hS21 : MeasurableSet S21 := by
      have heq : S21 = Prod.swap ⁻¹' {y : Event4 × Event4 | y.2 ∈ openInterval y.1 x} := by
        ext ⟨y₁, y₂⟩; rfl
      rw [heq]
      exact (measurableSet_openInterval_pair x).preimage measurable_swap
    exact ((hM1.add (hM2.indicator hS12)).add (hM3.indicator hS21)).aestronglyMeasurable.congr
      hK_ae.symm
  refine Integrable.of_bound
    ((((hφDm.comp measurable_fst).mul (hφDm.comp measurable_snd)).aestronglyMeasurable).mul
      hK_aem) (M ^ 2 * 256) (Filter.Eventually.of_forall fun y => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_mul]
  have hK256 : |bd4OffDiagKernel4 r P x ε y| ≤ 256 := by
    dsimp only [bd4OffDiagKernel4]; rw [← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le_const (C := (256 : ℝ))
      (Filter.Eventually.of_forall fun a => ?_)).trans (by rw [probReal_univ, mul_one])
    refine (norm_integral_le_of_norm_le_const (C := (256 : ℝ))
      (Filter.Eventually.of_forall fun b => ?_)).trans (by rw [probReal_univ, mul_one])
    refine (norm_integral_le_of_norm_le_const (C := (256 : ℝ))
      (Filter.Eventually.of_forall fun c => ?_)).trans (by rw [probReal_univ, mul_one])
    rw [Real.norm_eq_abs, abs_mul]
    exact (mul_le_mul (abs_bd4SmearWeight_le hε0 hε1 _)
      (abs_bd4SmearWeight_le hε0 hε1 _) (abs_nonneg _) (by norm_num)).trans_eq (by norm_num)
  have hgg : |φD y.1| * |φD y.2| ≤ M ^ 2 := by
    rw [sq]; exact mul_le_mul (hφD_bd y.1) (hφD_bd y.2) (abs_nonneg _) hM0
  exact mul_le_mul hgg hK256 (abs_nonneg _) (sq_nonneg M)

private theorem variance_smeared_offDiag_bound4 (H : ℝ) (p x : Event4) (ρ r : ℝ≥0)
    (m : ENNReal) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    [IsFiniteMeasure ((deSitter4Measure H).restrict (openInterval p x))]
    [IsProbabilityMeasure (m⁻¹ • (deSitter4Measure H).restrict (openInterval p x))]
    (hfac : (r : ℝ) * (m⁻¹).toReal = (ρ : ℝ))
    {φD : Event4 → ℝ} (hφDm : Measurable φD) {M : ℝ} (hM0 : 0 ≤ M)
    (hφD_bd : ∀ y, |φD y| ≤ M)
    (hvol_eq : ∀ y ∈ openInterval p x,
      ((r * ((m⁻¹ • (deSitter4Measure H).restrict (openInterval p x))
        (openInterval y x)).toNNReal : ℝ≥0) : ℝ) =
      (ρ : ℝ) * deSitter4DiamondVolume H y x)
    (hE_int : IntegrableOn
      (fun y => Real.exp (-(ε * (ρ : ℝ) / 4 * deSitter4DiamondVolume H y x)))
      (openInterval p x) (deSitter4Measure H)) :
    (∫ s, offDiagSum4 x (bd4SmearWeight ε) φD s
      ∂spatialLaw r (m⁻¹ • (deSitter4Measure H).restrict (openInterval p x))) -
    (∫ s, weightedSum4 x (bd4SmearWeight ε) φD s
      ∂spatialLaw r (m⁻¹ • (deSitter4Measure H).restrict (openInterval p x))) ^ 2 ≤
    (ρ : ℝ) ^ 2 * M ^ 2 * 15000000 * ε *
      (∫ y in openInterval p x,
        Real.exp (-(ε * (ρ : ℝ) / 4 * deSitter4DiamondVolume H y x))
      ∂deSitter4Measure H) ^ 2 := by
  classical
  let D : Set Event4 := openInterval p x
  have hDm : MeasurableSet D := (isOpen_openInterval p x).measurableSet
  let μD : Measure Event4 := (deSitter4Measure H).restrict D
  let P : Measure Event4 := m⁻¹ • μD
  let E_exp : Event4 → ℝ := fun y => Real.exp (-(ε * (ρ : ℝ) / 4 * deSitter4DiamondVolume H y x))
  have hV_meas : Measurable fun y : Event4 => deSitter4DiamondVolume H y x := by
    unfold deSitter4DiamondVolume; fun_prop
  rw [expected_offDiagSum4 r P x (bd4SmearWeight ε) 16 (abs_bd4SmearWeight_le hε0 hε1)
      hφDm M hφD_bd,
    expected_weightedSum4 r P x (bd4SmearWeight ε) 16 (abs_bd4SmearWeight_le hε0 hε1)
      hφDm M hφD_bd]
  let m1 : Event4 → ℝ := fun y =>
    φD y * layerKernel (ε * ((ρ : ℝ) * deSitter4DiamondVolume H y x))
  have hm1_mean :
      (r : ℝ) * (∫ y : Event4, φD y * (∫ n : ℕ, bd4SmearWeight ε n ∂poissonMeasure
          (r * (P (openInterval y x)).toNNReal)) ∂P) =
      (ρ : ℝ) * ∫ y in D, m1 y ∂deSitter4Measure H := by
    dsimp only [P]
    rw [integral_smul_measure, smul_eq_mul, ← mul_assoc, hfac]
    congr 1
    refine setIntegral_congr_fun hDm fun y hy => ?_
    dsimp only [m1]
    rw [integral_poisson_bd4SmearWeight _ hε0 hε1, hvol_eq y hy]
  have hm1_int : IntegrableOn m1 D (deSitter4Measure H) := by
    have hm1_meas : Measurable m1 :=
      hφDm.mul (continuous_cubicKernel.measurable.comp
        (measurable_const.mul (measurable_const.mul hV_meas)))
    refine Integrable.of_bound hm1_meas.aestronglyMeasurable (M * 16) ?_
    filter_upwards [ae_restrict_mem hDm] with y hy
    rw [Real.norm_eq_abs, abs_mul]
    have hker : |layerKernel (ε * ((ρ : ℝ) * deSitter4DiamondVolume H y x))| ≤ 16 := by
      rw [← hvol_eq y hy, ← integral_poisson_bd4SmearWeight _ hε0 hε1, ← Real.norm_eq_abs]
      refine (norm_integral_le_of_norm_le_const (C := (16 : ℝ))
        (Filter.Eventually.of_forall fun n => by
          rw [Real.norm_eq_abs]; exact abs_bd4SmearWeight_le hε0 hε1 n)).trans
        (by rw [probReal_univ, mul_one])
    exact mul_le_mul (hφD_bd y) hker (abs_nonneg _) hM0
  have hoff_scale :
      (r : ℝ) ^ 2 * (∫ y : Event4 × Event4, φD y.1 * φD y.2 * bd4OffDiagKernel4 r P x ε y
        ∂(P.prod P)) =
      (ρ : ℝ) ^ 2 * ∫ y : Event4 × Event4, φD y.1 * φD y.2 * bd4OffDiagKernel4 r P x ε y
        ∂(μD.prod μD) := by
    dsimp only [P]
    rw [Measure.prod_smul_left, Measure.prod_smul_right, smul_smul, integral_smul_measure,
      smul_eq_mul, ENNReal.toReal_mul, ← mul_assoc]
    have hfac2 : (r : ℝ) ^ 2 * ((m⁻¹).toReal * (m⁻¹).toReal) = (ρ : ℝ) ^ 2 := by
      have : (r : ℝ) ^ 2 * ((m⁻¹).toReal * (m⁻¹).toReal) = ((r : ℝ) * (m⁻¹).toReal) ^ 2 := by
        ring
      rw [this, hfac]
    rw [hfac2]
  change (r : ℝ) ^ 2 * (∫ y : Event4 × Event4, φD y.1 * φD y.2 * bd4OffDiagKernel4 r P x ε y
      ∂(P.prod P)) - _ ≤ _
  rw [hm1_mean, hoff_scale, mul_pow]
  have hsq_prod : (∫ y in D, m1 y ∂deSitter4Measure H) ^ 2 =
      ∫ y : Event4 × Event4, m1 y.1 * m1 y.2 ∂(μD.prod μD) := by
    rw [sq, ← integral_prod_mul]
  rw [hsq_prod, ← mul_sub]
  have hmem_prod : ∀ᵐ y : Event4 × Event4 ∂(μD.prod μD), y.1 ∈ D ∧ y.2 ∈ D :=
    (Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem hDm)).and
      (Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem hDm))
  have hdisj_sum : ∀ y₁ y₂ : Event4, y₁ ∈ D →
      ((r * (P (openInterval y₁ x \ openInterval y₂ x)).toNNReal : ℝ≥0) : ℝ) +
      ((r * (P (openInterval y₁ x ∩ openInterval y₂ x)).toNNReal : ℝ≥0) : ℝ) =
      (ρ : ℝ) * deSitter4DiamondVolume H y₁ x := fun y₁ y₂ hy₁ => by
    have hA1 := (isOpen_openInterval y₁ x).measurableSet
    have hA2 := (isOpen_openInterval y₂ x).measurableSet
    have hdisj : Disjoint (openInterval y₁ x \ openInterval y₂ x)
        (openInterval y₁ x ∩ openInterval y₂ x) :=
      Set.disjoint_left.mpr fun _ h1 h2 => h1.2 h2.2
    have hPsum : P (openInterval y₁ x \ openInterval y₂ x) +
        P (openInterval y₁ x ∩ openInterval y₂ x) = P (openInterval y₁ x) := by
      rw [← measure_union hdisj (hA1.inter hA2), Set.sdiff_union_inter]
    have htoReal : P.real (openInterval y₁ x \ openInterval y₂ x) +
        P.real (openInterval y₁ x ∩ openInterval y₂ x) = P.real (openInterval y₁ x) := by
      rw [Measure.real, Measure.real, Measure.real,
        ← ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), hPsum]
    have h1 : ((r * (P (openInterval y₁ x \ openInterval y₂ x)).toNNReal : ℝ≥0) : ℝ) +
        ((r * (P (openInterval y₁ x ∩ openInterval y₂ x)).toNNReal : ℝ≥0) : ℝ) =
        (r : ℝ) * P.real (openInterval y₁ x) := by
      simp only [NNReal.coe_mul]
      change (r : ℝ) * P.real _ + (r : ℝ) * P.real _ = _
      rw [← mul_add, htoReal]
    rw [h1]
    have hv := hvol_eq y₁ hy₁
    rw [NNReal.coe_mul] at hv
    exact hv
  have hK_int := variance_smeared_offDiag_integrable4 H p x ρ r m hε0 hε1 hfac hφDm hM0 hφD_bd
    hdisj_sum
  have hm12_int : Integrable (fun y : Event4 × Event4 => m1 y.1 * m1 y.2) (μD.prod μD) :=
    hm1_int.mul_prod hm1_int
  rw [← integral_sub hK_int hm12_int]
  have hcov_ae : ∀ᵐ y : Event4 × Event4 ∂(μD.prod μD),
      φD y.1 * φD y.2 * bd4OffDiagKernel4 r P x ε y - m1 y.1 * m1 y.2 ≤
        M ^ 2 * 15000000 * ε * (E_exp y.1 * E_exp y.2) := by
    filter_upwards [hmem_prod] with ⟨y₁, y₂⟩ ⟨hy₁, hy₂⟩
    set α := r * (P (openInterval y₁ x \ openInterval y₂ x)).toNNReal
    set β := r * (P (openInterval y₂ x \ openInterval y₁ x)).toNNReal
    set γ := r * (P (openInterval y₁ x ∩ openInterval y₂ x)).toNNReal
    have hαγ : (α : ℝ) + (γ : ℝ) = (ρ : ℝ) * deSitter4DiamondVolume H y₁ x :=
      hdisj_sum y₁ y₂ hy₁
    have hβγ : (β : ℝ) + (γ : ℝ) = (ρ : ℝ) * deSitter4DiamondVolume H y₂ x := by
      have h := hdisj_sum y₂ y₁ hy₂
      rwa [Set.inter_comm] at h
    have hE1 : Real.exp (-(ε * ((α : ℝ) + (γ : ℝ)) / 4)) = E_exp y₁ := by
      rw [hαγ]; dsimp only [E_exp]; congr 1; ring
    have hE2 : Real.exp (-(ε * ((β : ℝ) + (γ : ℝ)) / 4)) = E_exp y₂ := by
      rw [hβγ]; dsimp only [E_exp]; congr 1; ring
    have hK_bd : |bd4OffDiagKernel4 r P x ε (y₁, y₂) -
        layerKernel (ε * ((ρ : ℝ) * deSitter4DiamondVolume H y₁ x)) *
        layerKernel (ε * ((ρ : ℝ) * deSitter4DiamondVolume H y₂ x))| ≤
        15000000 * ε * E_exp y₁ * E_exp y₂ := by
      rw [← hαγ, ← hβγ, ← hE1, ← hE2]
      dsimp only [bd4OffDiagKernel4]
      by_cases h12 : y₂ ∈ openInterval y₁ x
      · have h21 : y₁ ∉ openInterval y₂ x := fun h => by
          have ht1 : y₁.1 < y₂.1 := by linarith [norm_nonneg (y₂.2 - y₁.2), h12.1]
          have ht2 : y₂.1 < y₁.1 := by linarith [norm_nonneg (y₁.2 - y₂.2), h.1]
          exact lt_asymm ht1 ht2
        simp only [h12, h21, ↓reduceIte, add_zero]
        exact cov_bd4_case1_bound α β γ hε0 hε1
      · by_cases h21 : y₁ ∈ openInterval y₂ x
        · simp only [h12, h21, ↓reduceIte, add_zero]
          rw [integral_three_poisson_bd4_swap α β γ hε0 hε1,
            mul_comm (layerKernel (ε * ((α : ℝ) + (γ : ℝ))))]
          have h1 := cov_bd4_case1_bound β α γ hε0 hε1
          dsimp only at h1
          linarith
        · simp only [h12, h21, ↓reduceIte, add_zero]
          have h0 := cov_bd4_case0_bound α β γ hε0 hε1
          dsimp only at h0
          have hnn : 0 ≤ ε * Real.exp (-(ε * ((α : ℝ) + (γ : ℝ)) / 4)) *
              Real.exp (-(ε * ((β : ℝ) + (γ : ℝ)) / 4)) := by positivity
          linarith
    have hfac_sub : φD y₁ * φD y₂ * bd4OffDiagKernel4 r P x ε (y₁, y₂) - m1 y₁ * m1 y₂ =
        φD y₁ * φD y₂ * (bd4OffDiagKernel4 r P x ε (y₁, y₂) -
          layerKernel (ε * ((ρ : ℝ) * deSitter4DiamondVolume H y₁ x)) *
          layerKernel (ε * ((ρ : ℝ) * deSitter4DiamondVolume H y₂ x))) := by
      dsimp only [m1]; ring
    rw [hfac_sub]
    refine (le_abs_self _).trans ?_
    rw [abs_mul, abs_mul]
    have hgg : |φD y₁| * |φD y₂| ≤ M ^ 2 := by
      rw [sq]; exact mul_le_mul (hφD_bd y₁) (hφD_bd y₂) (abs_nonneg _) hM0
    have hmul := mul_le_mul hgg hK_bd (abs_nonneg _) (sq_nonneg M)
    linarith
  have hprod_int : Integrable (fun y : Event4 × Event4 =>
      M ^ 2 * 15000000 * ε * (E_exp y.1 * E_exp y.2)) (μD.prod μD) :=
    (hE_int.mul_prod hE_int).const_mul _
  have hdiff_le : (∫ y : Event4 × Event4,
      (φD y.1 * φD y.2 * bd4OffDiagKernel4 r P x ε y - m1 y.1 * m1 y.2) ∂(μD.prod μD)) ≤
      M ^ 2 * 15000000 * ε * (∫ y in D, E_exp y ∂deSitter4Measure H) ^ 2 := by
    calc
      _ ≤ ∫ y : Event4 × Event4, M ^ 2 * 15000000 * ε * (E_exp y.1 * E_exp y.2) ∂(μD.prod μD) :=
            integral_mono_ae (hK_int.sub hm12_int) hprod_int hcov_ae
      _ = M ^ 2 * 15000000 * ε * ((∫ y in D, E_exp y ∂deSitter4Measure H) *
            (∫ y in D, E_exp y ∂deSitter4Measure H)) := by
            rw [integral_const_mul, integral_prod_mul]
      _ = M ^ 2 * 15000000 * ε * (∫ y in D, E_exp y ∂deSitter4Measure H) ^ 2 := by ring
  have := mul_le_mul_of_nonneg_left hdiff_le (sq_nonneg (ρ : ℝ))
  linarith

private noncomputable def smearedVarBound4Raw (H : ℝ) (p x : Event4) (M ρ ε : ℝ) : ℝ :=
  let T := (x.1 - p.1) / (-x.1)
  let G := T ^ 2 * (1 + T) ^ 2
  (8 / 3 * ρ * ε ^ 3) *
    (ρ * M ^ 2 * 200000 * (4 * Real.sqrt 6 * Real.pi * G / (H ^ 2 * Real.sqrt (ε * ρ))) +
     ρ ^ 2 * M ^ 2 * 15000000 * ε *
       (4 * Real.sqrt 6 * Real.pi * G / (H ^ 2 * Real.sqrt (ε * ρ))) ^ 2)

private theorem smearedVarBound4_algebra_eq {H : ℝ} (hH : 0 < H) (p x : Event4)
    {M ρ ε : ℝ} (hρ : 0 < ρ) (hε : 0 < ε) :
    smearedVarBound4Raw H p x M ρ ε = smearedVarBound4 H p x M ρ ε := by
  unfold smearedVarBound4Raw smearedVarBound4
  dsimp only
  set T := (x.1 - p.1) / (-x.1)
  set G := T ^ 2 * (1 + T) ^ 2
  have hερ : 0 < ε * ρ := mul_pos hε hρ
  have hsa : Real.sqrt (ε * ρ) ≠ 0 := (Real.sqrt_pos.mpr hερ).ne'
  have hsq_ερ : Real.sqrt (ε * ρ) ^ 2 = ε * ρ := Real.sq_sqrt hερ.le
  have hsq6 : (Real.sqrt 6) ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  have hdiv : ρ * ε / Real.sqrt (ε * ρ) = Real.sqrt (ε * ρ) := by
    rw [div_eq_iff hsa, ← sq, hsq_ερ]; ring
  have ht1 : (8 / 3 * ρ * ε ^ 3) *
      (ρ * M ^ 2 * 200000 * (4 * Real.sqrt 6 * Real.pi * G / (H ^ 2 * Real.sqrt (ε * ρ)))) =
      (6400000 * Real.sqrt 6 * Real.pi / 3) * (M ^ 2 * G / H ^ 2) *
        (ρ * ε ^ 2 * Real.sqrt (ε * ρ)) := by
    calc
      (8 / 3 * ρ * ε ^ 3) *
          (ρ * M ^ 2 * 200000 * (4 * Real.sqrt 6 * Real.pi * G / (H ^ 2 * Real.sqrt (ε * ρ))))
          = (6400000 * Real.sqrt 6 * Real.pi / 3) * (M ^ 2 * G / H ^ 2) *
            (ρ * ε ^ 2 * (ρ * ε / Real.sqrt (ε * ρ))) := by
            field_simp [hH.ne', hsa]; ring
      _ = (6400000 * Real.sqrt 6 * Real.pi / 3) * (M ^ 2 * G / H ^ 2) *
            (ρ * ε ^ 2 * Real.sqrt (ε * ρ)) := by rw [hdiv]
  have ht2 : (8 / 3 * ρ * ε ^ 3) *
      (ρ ^ 2 * M ^ 2 * 15000000 * ε *
        (4 * Real.sqrt 6 * Real.pi * G / (H ^ 2 * Real.sqrt (ε * ρ))) ^ 2) =
      (3840000000 * Real.pi ^ 2) * (M ^ 2 * G ^ 2 / H ^ 4) * (ρ ^ 2 * ε ^ 3) := by
    simp only [div_pow, mul_pow, hsq6, hsq_ερ]
    field_simp [hH.ne', hε.ne', hρ.ne']
    ring
  rw [mul_add, ht1, ht2]

theorem variance_smearedSprinkledOperator4_le
    {H : ℝ} (hH : 0 < H) {p x : Event4} (hx : x.1 < 0)
    (hpx : p ∈ chronologicalPast x) (ρ : ℝ≥0) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    {φ : Event4 → ℝ} (hφ : Measurable φ) {M : ℝ}
    (hbound : ∀ y ∈ openInterval p x, |φ y| ≤ M) :
    letI : IsFiniteMeasure ((deSitter4Measure H).restrict (openInterval p x)) :=
      isFiniteMeasure_deSitter4Measure_openInterval hH hx
    letI : NeZero ((deSitter4Measure H).restrict (openInterval p x)) :=
      neZero_deSitter4Measure_openInterval hH hx hpx
    Var[smearedSprinkledOperator4 (ρ : ℝ) ε φ x;
      finiteVolumeLaw ρ ((deSitter4Measure H).restrict (openInterval p x))] ≤
      smearedVarBound4 H p x M (ρ : ℝ) ε := by
  have hfin : IsFiniteMeasure ((deSitter4Measure H).restrict (openInterval p x)) :=
    isFiniteMeasure_deSitter4Measure_openInterval hH hx
  have hne : NeZero ((deSitter4Measure H).restrict (openInterval p x)) :=
    neZero_deSitter4Measure_openInterval hH hx hpx
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hbound _ (midpoint_mem_openInterval hpx))
  by_cases hερ : ε * (ρ : ℝ) = 0
  · have hzero : smearedSprinkledOperator4 (ρ : ℝ) ε φ x = fun _ => 0 := by
      funext s; unfold smearedSprinkledOperator4; rw [hερ, Real.sqrt_zero, mul_zero, zero_mul]
    have hvar0 : Var[fun _ : ℕ × (ℕ → Event4) => (0 : ℝ);
        finiteVolumeLaw ρ ((deSitter4Measure H).restrict (openInterval p x))] = 0 := by
      rw [variance_eq_sub (memLp_const _)]; simp
    rw [hzero, hvar0]
    unfold smearedVarBound4
    positivity
  · have hερ_pos : 0 < ε * (ρ : ℝ) := lt_of_le_of_ne (mul_nonneg hε0 ρ.coe_nonneg) (Ne.symm hερ)
    have hε_pos : 0 < ε := by
      by_contra hle; have h0 : ε = 0 := le_antisymm (not_lt.mp hle) hε0
      rw [h0, zero_mul] at hερ_pos; exact lt_irrefl 0 hερ_pos
    have hρ_pos : 0 < (ρ : ℝ) := by
      by_contra hle; have h0 : (ρ : ℝ) = 0 := le_antisymm (not_lt.mp hle) ρ.coe_nonneg
      rw [h0, mul_zero] at hερ_pos; exact lt_irrefl 0 hερ_pos
    let D : Set Event4 := openInterval p x
    have hDm : MeasurableSet D := (isOpen_openInterval p x).measurableSet
    let μD : Measure Event4 := (deSitter4Measure H).restrict D
    let m : ENNReal := μD Set.univ
    have hm0 : m ≠ 0 := fun h => NeZero.ne μD (Measure.measure_univ_eq_zero.mp h)
    have hmt : m ≠ ⊤ := measure_ne_top _ _
    have hmr : m.toReal ≠ 0 := (ENNReal.toReal_pos hm0 hmt).ne'
    let P : Measure Event4 := m⁻¹ • μD
    have hPprob : IsProbabilityMeasure P := by
      refine ⟨?_⟩
      simp only [P, smul_apply, smul_eq_mul]
      exact ENNReal.inv_mul_cancel hm0 hmt
    let r : ℝ≥0 := ρ * m.toNNReal
    have hfac : (r : ℝ) * (m⁻¹).toReal = (ρ : ℝ) := by
      have hrate : (r : ℝ) = (ρ : ℝ) * m.toReal := by dsimp only [r]; rw [NNReal.coe_mul]; rfl
      rw [hrate, ENNReal.toReal_inv, mul_assoc, mul_inv_cancel₀ hmr, mul_one]
    let φD : Event4 → ℝ := D.indicator φ
    have hφDm : Measurable φD := hφ.indicator hDm
    have hφD_bd : ∀ y, |φD y| ≤ M := fun y => by
      by_cases hy : y ∈ D
      · simpa [φD, Set.indicator_of_mem hy] using hbound y hy
      · simpa [φD, Set.indicator_of_notMem hy] using hM0
    have hmem_w : MemLp (weightedSum4 x (bd4SmearWeight ε) φD) 2 (spatialLaw r P) :=
      memLp_weightedSum4 r P x (bd4SmearWeight ε) 16 (abs_bd4SmearWeight_le hε0 hε1)
        hφDm M hφD_bd
    have hvar_lin :
        Var[smearedSprinkledOperator4 (ρ : ℝ) ε φ x; finiteVolumeLaw ρ μD] =
        (8 / 3 * (ρ : ℝ) * ε ^ 3) * Var[weightedSum4 x (bd4SmearWeight ε) φD; spatialLaw r P] := by
      have hrew : smearedSprinkledOperator4 (ρ : ℝ) ε φ x =
          fun s => (-(4 / Real.sqrt 6) * Real.sqrt (ε * (ρ : ℝ)) * φ x) +
            ((4 / Real.sqrt 6) * Real.sqrt (ε * (ρ : ℝ)) * ε) * smearedTipSum4 ε φ x s := by
        funext s; unfold smearedSprinkledOperator4; ring
      have hmem_tip : MemLp (smearedTipSum4 ε φ x) 2 (finiteVolumeLaw ρ μD) :=
        hmem_w.ae_eq (smearedTipSum4_ae_eq_weightedSum4 hH hx hpx ρ ε φ).symm
      rw [hrew, variance_const_add (hmem_tip.const_mul _).aestronglyMeasurable, variance_const_mul,
        variance_congr (smearedTipSum4_ae_eq_weightedSum4 hH hx hpx ρ ε φ)]
      have hpref : ((4 / Real.sqrt 6) * Real.sqrt (ε * (ρ : ℝ)) * ε) ^ 2 =
          8 / 3 * (ρ : ℝ) * ε ^ 3 := by
        rw [mul_pow, mul_pow, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 6),
          Real.sq_sqrt hερ_pos.le]
        ring
      rw [hpref]; rfl
    rw [hvar_lin]
    set a_shell : ℝ := ε * (ρ : ℝ) / 4
    have ha_pos : 0 < a_shell := by positivity
    let E_exp : Event4 → ℝ := fun y => Real.exp (-(a_shell * deSitter4DiamondVolume H y x))
    have hV_meas : Measurable fun y : Event4 => deSitter4DiamondVolume H y x := by
      unfold deSitter4DiamondVolume; fun_prop
    have hV_nn : ∀ y ∈ D, 0 ≤ deSitter4DiamondVolume H y x := fun y hy => by
      rw [← deSitter4Measure_openInterval_eq hH hx hy.2]; exact ENNReal.toReal_nonneg
    have hE_meas : Measurable E_exp :=
      Real.continuous_exp.measurable.comp (measurable_const.mul hV_meas).neg
    have hE_int : IntegrableOn E_exp D (deSitter4Measure H) := by
      refine Integrable.of_bound hE_meas.aestronglyMeasurable 1 ?_
      filter_upwards [ae_restrict_mem hDm] with y hy
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_one_iff.mpr (by nlinarith [hV_nn y hy])
    have hE_bound : (∫ y in D, E_exp y ∂deSitter4Measure H) ≤
        4 * Real.sqrt 6 * Real.pi *
          (((x.1 - p.1) / (-x.1)) ^ 2 * (1 + (x.1 - p.1) / (-x.1)) ^ 2) /
        (H ^ 2 * Real.sqrt (ε * (ρ : ℝ))) := by
      have h1 := (le_div_iff₀' (by positivity : 0 < H ^ 2 * Real.sqrt a_shell)).mpr
        (integral_exp_ds4_le hH hx hpx ha_pos)
      have hsq : Real.sqrt a_shell = Real.sqrt (ε * (ρ : ℝ)) / 2 := by
        dsimp only [a_shell]
        rw [Real.sqrt_div hερ_pos.le, show Real.sqrt 4 = 2 by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      rw [hsq] at h1
      refine h1.trans (le_of_eq ?_)
      have hsa : Real.sqrt (ε * (ρ : ℝ)) ≠ 0 := (Real.sqrt_pos.mpr hερ_pos).ne'
      field_simp [hH.ne', hsa]; ring
    have hvol_eq : ∀ y ∈ D,
        ((r * (P (openInterval y x)).toNNReal : ℝ≥0) : ℝ) =
          (ρ : ℝ) * deSitter4DiamondVolume H y x := by
      intro y hy
      rw [NNReal.coe_mul]
      change (r : ℝ) * P.real (openInterval y x) = _
      dsimp only [P]
      rw [measureReal_ennreal_smul_apply, ← mul_assoc, hfac, Measure.real,
        Measure.restrict_eq_self _ (openInterval_subset_of_mem hy),
        deSitter4Measure_openInterval_eq hH hx hy.2]
    have hdiag_int : Integrable
        (weightedSum4 x (fun n => (bd4SmearWeight ε n) ^ 2) (fun y => (φD y) ^ 2))
        (spatialLaw r P) := by
      refine (memLp_weightedSum4 r P x (fun n => (bd4SmearWeight ε n) ^ 2) 256
        (fun n => by
          rw [abs_of_nonneg (sq_nonneg _)]
          have hb := abs_bd4SmearWeight_le hε0 hε1 n
          have hsq := sq_le_sq' (by linarith [abs_nonneg (bd4SmearWeight ε n)]) hb
          rw [sq_abs] at hsq; linarith)
        (hφDm.pow_const 2) (M ^ 2)
        (fun y => by
          rw [abs_of_nonneg (sq_nonneg _)]
          have hsq := sq_le_sq' (by linarith [abs_nonneg (φD y)]) (hφD_bd y)
          rw [sq_abs] at hsq; exact hsq)).integrable one_le_two
    have hoff_int : Integrable (offDiagSum4 x (bd4SmearWeight ε) φD) (spatialLaw r P) := by
      have hdiff : offDiagSum4 x (bd4SmearWeight ε) φD =
          (fun s => (weightedSum4 x (bd4SmearWeight ε) φD s) ^ 2) -
          weightedSum4 x (fun n => (bd4SmearWeight ε n) ^ 2) (fun y => (φD y) ^ 2) := by
        funext s; dsimp only [Pi.sub_apply]; linarith [weightedSum4_sq_eq x (bd4SmearWeight ε) φD s]
      rw [hdiff]
      exact hmem_w.integrable_sq.sub hdiag_int
    have hvar_split :
        Var[weightedSum4 x (bd4SmearWeight ε) φD; spatialLaw r P] =
        (∫ s, weightedSum4 x (fun n => (bd4SmearWeight ε n) ^ 2) (fun y => (φD y) ^ 2) s
          ∂spatialLaw r P) +
        ((∫ s, offDiagSum4 x (bd4SmearWeight ε) φD s ∂spatialLaw r P) -
          (∫ s, weightedSum4 x (bd4SmearWeight ε) φD s ∂spatialLaw r P) ^ 2) := by
      rw [variance_eq_sub hmem_w]
      simp only [Pi.pow_apply]
      have hsq_int : (∫ s, (weightedSum4 x (bd4SmearWeight ε) φD s) ^ 2 ∂spatialLaw r P) =
          (∫ s, weightedSum4 x (fun n => (bd4SmearWeight ε n) ^ 2) (fun y => (φD y) ^ 2) s
            ∂spatialLaw r P) +
          (∫ s, offDiagSum4 x (bd4SmearWeight ε) φD s ∂spatialLaw r P) := by
        simp_rw [weightedSum4_sq_eq]
        exact integral_add hdiag_int hoff_int
      linarith
    have hdiag_le := variance_smeared_diag_bound4 H p x ρ r m hε0 hε1 hρ_pos hfac
      hφDm hM0 hφD_bd hvol_eq hE_int
    have hoff_cov_le := variance_smeared_offDiag_bound4 H p x ρ r m hε0 hε1 hfac
      hφDm hM0 hφD_bd hvol_eq hE_int
    have hE_nn : 0 ≤ ∫ y in D, E_exp y ∂deSitter4Measure H :=
      setIntegral_nonneg hDm fun _ _ => (Real.exp_pos _).le
    have hE_sq_le : (∫ y in D, E_exp y ∂deSitter4Measure H) ^ 2 ≤
        (4 * Real.sqrt 6 * Real.pi *
          (((x.1 - p.1) / (-x.1)) ^ 2 * (1 + (x.1 - p.1) / (-x.1)) ^ 2) /
        (H ^ 2 * Real.sqrt (ε * (ρ : ℝ)))) ^ 2 :=
      pow_le_pow_left₀ hE_nn hE_bound 2
    have hvar_sum_le : Var[weightedSum4 x (bd4SmearWeight ε) φD; spatialLaw r P] ≤
        (ρ : ℝ) * M ^ 2 * 200000 *
          (4 * Real.sqrt 6 * Real.pi *
            (((x.1 - p.1) / (-x.1)) ^ 2 * (1 + (x.1 - p.1) / (-x.1)) ^ 2) /
          (H ^ 2 * Real.sqrt (ε * (ρ : ℝ)))) +
        (ρ : ℝ) ^ 2 * M ^ 2 * 15000000 * ε *
          (4 * Real.sqrt 6 * Real.pi *
            (((x.1 - p.1) / (-x.1)) ^ 2 * (1 + (x.1 - p.1) / (-x.1)) ^ 2) /
          (H ^ 2 * Real.sqrt (ε * (ρ : ℝ)))) ^ 2 := by
      have h1 := mul_le_mul_of_nonneg_left hE_bound (by positivity : 0 ≤ (ρ : ℝ) * M ^ 2 * 200000)
      have h2 := mul_le_mul_of_nonneg_left hE_sq_le
        (by positivity : 0 ≤ (ρ : ℝ) ^ 2 * M ^ 2 * 15000000 * ε)
      linarith
    have hmul_final := mul_le_mul_of_nonneg_left hvar_sum_le
      (by positivity : 0 ≤ 8 / 3 * (ρ : ℝ) * ε ^ 3)
    have halg := smearedVarBound4_algebra_eq hH p x hρ_pos hε_pos (M := M)
    unfold smearedVarBound4Raw at halg
    exact hmul_final.trans (le_of_eq halg)

theorem smearedSprinkledOperator4_prob_dev_mean_le
    {H : ℝ} (hH : 0 < H) {p x : Event4} (hx : x.1 < 0)
    (hpx : p ∈ chronologicalPast x) (ρ ε : ℝ≥0) (hε1 : (ε : ℝ) ≤ 1)
    {φ : Event4 → ℝ} (hφ : Measurable φ) {M : ℝ}
    (hbound : ∀ y ∈ openInterval p x, |φ y| ≤ M) {δ : ℝ} (hδ : 0 < δ) :
    letI : IsFiniteMeasure ((deSitter4Measure H).restrict (openInterval p x)) :=
      isFiniteMeasure_deSitter4Measure_openInterval hH hx
    letI : NeZero ((deSitter4Measure H).restrict (openInterval p x)) :=
      neZero_deSitter4Measure_openInterval hH hx hpx
    (finiteVolumeLaw ρ ((deSitter4Measure H).restrict (openInterval p x))).real
      {s | δ ≤ |smearedSprinkledOperator4 (ρ : ℝ) (ε : ℝ) φ x s -
        ∫ s', sprinkledOperator ((ε * ρ : ℝ≥0) : ℝ) φ x s'
          ∂finiteVolumeLaw (ε * ρ) ((deSitter4Measure H).restrict (openInterval p x))|} ≤
      smearedVarBound4 H p x M (ρ : ℝ) (ε : ℝ) / δ ^ 2 := by
  have hfin : IsFiniteMeasure ((deSitter4Measure H).restrict (openInterval p x)) :=
    isFiniteMeasure_deSitter4Measure_openInterval hH hx
  have hne : NeZero ((deSitter4Measure H).restrict (openInterval p x)) :=
    neZero_deSitter4Measure_openInterval hH hx hpx
  have hmem := memLp_smearedSprinkledOperator4 hH hx hpx ρ ε.coe_nonneg hε1 hφ hbound
  have hcheb := meas_ge_le_variance_div_sq hmem hδ
  rw [expected_smearedSprinkledOperator4_eq_unsmeared hH hx hpx ρ ε hε1 hφ hbound] at hcheb
  calc
    (finiteVolumeLaw ρ ((deSitter4Measure H).restrict (openInterval p x))).real
        {s | δ ≤ |smearedSprinkledOperator4 (ρ : ℝ) (ε : ℝ) φ x s -
          ∫ s', sprinkledOperator ((ε * ρ : ℝ≥0) : ℝ) φ x s'
            ∂finiteVolumeLaw (ε * ρ) ((deSitter4Measure H).restrict (openInterval p x))|}
        ≤ (ENNReal.ofReal (Var[smearedSprinkledOperator4 (ρ : ℝ) (ε : ℝ) φ x;
            finiteVolumeLaw ρ ((deSitter4Measure H).restrict (openInterval p x))] /
            δ ^ 2)).toReal :=
          ENNReal.toReal_mono ENNReal.ofReal_ne_top hcheb
    _ = Var[smearedSprinkledOperator4 (ρ : ℝ) (ε : ℝ) φ x;
          finiteVolumeLaw ρ ((deSitter4Measure H).restrict (openInterval p x))] / δ ^ 2 :=
          ENNReal.toReal_ofReal (div_nonneg (variance_nonneg _ _) (sq_nonneg _))
    _ ≤ smearedVarBound4 H p x M (ρ : ℝ) (ε : ℝ) / δ ^ 2 :=
          div_le_div_of_nonneg_right
            (variance_smearedSprinkledOperator4_le hH hx hpx ρ ε.coe_nonneg hε1 hφ hbound)
            (sq_nonneg _)

private theorem continuous_bound_on_openInterval (p x : Event4) {φ : Event4 → ℝ}
    (hφ : Continuous φ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ y ∈ openInterval p x, |φ y| ≤ M := by
  let K : Set Event4 := Set.Icc p.1 x.1 ×ˢ Metric.closedBall p.2 (x.1 - p.1)
  have hK : IsCompact K := isCompact_Icc.prod (isCompact_closedBall _ _)
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hφ.continuousOn
  refine ⟨max C 0, le_max_right _ _, fun y hy => ?_⟩
  have hyK : y ∈ K := openInterval_subset_box hy
  have h1 : ‖φ y‖ ≤ C := hC y hyK
  rw [Real.norm_eq_abs] at h1
  exact h1.trans (le_max_left _ _)

private theorem coe_nnreal_tendsto_atTop :
    Tendsto (fun ρ : ℝ≥0 => (ρ : ℝ)) atTop atTop :=
  tendsto_atTop_atTop.mpr fun b =>
    ⟨⟨max b 0, le_max_right _ _⟩, fun _ hx => le_trans (le_max_left _ _) hx⟩

private theorem rpow_neg_tendsto_zero {c : ℝ} (hc : 0 < c) :
    Tendsto (fun ρ : ℝ≥0 => (ρ : ℝ) ^ (-c)) atTop (𝓝 0) := by
  have hdiv : Tendsto (fun ρ : ℝ≥0 => (1 : ℝ) / (ρ : ℝ) ^ c) atTop (𝓝 0) :=
    (tendsto_const_nhds (x := (1 : ℝ))).div_atTop
      ((tendsto_rpow_atTop hc).comp coe_nnreal_tendsto_atTop)
  refine hdiv.congr' ?_
  filter_upwards [coe_nnreal_tendsto_atTop.eventually (eventually_ge_atTop (1 : ℝ))] with ρ hρ1
  have hρ0 : 0 ≤ (ρ : ℝ) := by linarith
  rw [Real.rpow_neg hρ0, one_div]

private theorem power_diag_rpow_eq {ρ : ℝ} (hρ : 0 < ρ) (α : ℝ) :
    ρ * (ρ ^ (-α)) ^ 2 * Real.sqrt (ρ ^ (-α) * ρ) = ρ ^ (-(5 * α / 2 - 3 / 2)) := by
  have hsq : (ρ ^ (-α)) ^ 2 = ρ ^ (-2 * α) := by
    rw [← Real.rpow_natCast (ρ ^ (-α)) 2, ← Real.rpow_mul hρ.le]
    congr 1; norm_num; ring
  have hprod : ρ ^ (-α) * ρ = ρ ^ (1 - α) := by
    have h1 : ρ ^ (-α) * ρ = ρ ^ (-α) * ρ ^ (1 : ℝ) := by rw [Real.rpow_one]
    rw [h1, ← Real.rpow_add hρ]
    congr 1; ring
  have hrt : Real.sqrt (ρ ^ (-α) * ρ) = ρ ^ ((1 - α) / 2) := by
    rw [hprod, Real.sqrt_eq_rpow, ← Real.rpow_mul hρ.le]
    congr 1; ring
  rw [hsq, hrt]
  have h1 : ρ * ρ ^ (-2 * α) = ρ ^ (1 : ℝ) * ρ ^ (-2 * α) := by rw [Real.rpow_one]
  rw [h1, ← Real.rpow_add hρ, ← Real.rpow_add hρ]
  congr 1; ring

private theorem power_offDiag_rpow_eq {ρ : ℝ} (hρ : 0 < ρ) (α : ℝ) :
    ρ ^ 2 * (ρ ^ (-α)) ^ 3 = ρ ^ (-(3 * α - 2)) := by
  have h2 : ρ ^ 2 = ρ ^ (2 : ℝ) := by rw [← Real.rpow_natCast]; norm_num
  have h3 : (ρ ^ (-α)) ^ 3 = ρ ^ (-3 * α) := by
    rw [← Real.rpow_natCast (ρ ^ (-α)) 3, ← Real.rpow_mul hρ.le]
    congr 1; norm_num; ring
  rw [h2, h3, ← Real.rpow_add hρ]
  congr 1; ring

theorem variance_smearedSprinkledOperator4_power_tendsto_zero
    {H : ℝ} (hH : 0 < H) {p x : Event4} (hx : x.1 < 0)
    (hpx : p ∈ chronologicalPast x) {φ : Event4 → ℝ} (hφ : Continuous φ)
    {α : ℝ} (hα_lo : 2 / 3 < α) :
    letI : IsFiniteMeasure ((deSitter4Measure H).restrict (openInterval p x)) :=
      isFiniteMeasure_deSitter4Measure_openInterval hH hx
    letI : NeZero ((deSitter4Measure H).restrict (openInterval p x)) :=
      neZero_deSitter4Measure_openInterval hH hx hpx
    Tendsto
      (fun ρ : ℝ≥0 =>
        Var[smearedSprinkledOperator4 (ρ : ℝ) ((ρ : ℝ) ^ (-α)) φ x;
          finiteVolumeLaw ρ ((deSitter4Measure H).restrict (openInterval p x))])
      atTop (𝓝 0) := by
  have hfin : IsFiniteMeasure ((deSitter4Measure H).restrict (openInterval p x)) :=
    isFiniteMeasure_deSitter4Measure_openInterval hH hx
  have hne : NeZero ((deSitter4Measure H).restrict (openInterval p x)) :=
    neZero_deSitter4Measure_openInterval hH hx hpx
  obtain ⟨M, _, hbound⟩ := continuous_bound_on_openInterval p x hφ
  set T := (x.1 - p.1) / (-x.1)
  set G := T ^ 2 * (1 + T) ^ 2
  set C₁ := (6400000 * Real.sqrt 6 * Real.pi / 3) * (M ^ 2 * G / H ^ 2)
  set C₂ := (3840000000 * Real.pi ^ 2) * (M ^ 2 * G ^ 2 / H ^ 4)
  have hlim1 : Tendsto (fun ρ : ℝ≥0 => C₁ * (ρ : ℝ) ^ (-(5 * α / 2 - 3 / 2))) atTop (𝓝 0) := by
    simpa using (rpow_neg_tendsto_zero (by linarith : 0 < 5 * α / 2 - 3 / 2)).const_mul C₁
  have hlim2 : Tendsto (fun ρ : ℝ≥0 => C₂ * (ρ : ℝ) ^ (-(3 * α - 2))) atTop (𝓝 0) := by
    simpa using (rpow_neg_tendsto_zero (by linarith : 0 < 3 * α - 2)).const_mul C₂
  have hlim : Tendsto (fun ρ : ℝ≥0 =>
      C₁ * (ρ : ℝ) ^ (-(5 * α / 2 - 3 / 2)) + C₂ * (ρ : ℝ) ^ (-(3 * α - 2))) atTop (𝓝 0) := by
    simpa using hlim1.add hlim2
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ => variance_nonneg _ _) ?_ hlim
  filter_upwards [coe_nnreal_tendsto_atTop.eventually (eventually_ge_atTop (1 : ℝ))] with ρ hρ1
  have hρ0 : 0 < (ρ : ℝ) := lt_of_lt_of_le zero_lt_one hρ1
  have hε0 : 0 ≤ (ρ : ℝ) ^ (-α) := Real.rpow_nonneg hρ0.le _
  have hε1 : (ρ : ℝ) ^ (-α) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hρ1 (by linarith)
  have hvar := variance_smearedSprinkledOperator4_le hH hx hpx ρ hε0 hε1 hφ.measurable hbound
  refine hvar.trans (le_of_eq ?_)
  unfold smearedVarBound4
  dsimp only [C₁, C₂, G, T]
  rw [power_diag_rpow_eq hρ0 α, power_offDiag_rpow_eq hρ0 α]

private theorem expected_sprinkledOperator_deSitter4_tendsto_comp
    {H : ℝ} (hH : 0 < H) {p x : Event4} (hx : x.1 < 0)
    (hpx : p ∈ chronologicalPast x) {φ : Event4 → ℝ} (hφ : ContDiff ℝ ∞ φ)
    {eff : ℝ≥0 → ℝ≥0} (heff : Tendsto eff atTop atTop) :
    letI : IsFiniteMeasure ((deSitter4Measure H).restrict (openInterval p x)) :=
      isFiniteMeasure_deSitter4Measure_openInterval hH hx
    letI : NeZero ((deSitter4Measure H).restrict (openInterval p x)) :=
      neZero_deSitter4Measure_openInterval hH hx hpx
    Tendsto
      (fun ρ : ℝ≥0 =>
        ∫ s, sprinkledOperator ((eff ρ : ℝ≥0) : ℝ) φ x s
          ∂finiteVolumeLaw (eff ρ) ((deSitter4Measure H).restrict (openInterval p x)))
      atTop
      (𝓝 (PhysProof.CurvedFieldConservation.covariantDalembertian (deSitter4Metric H)
            (fun q => φ (event4ToCoordinates.symm q)) (event4ToCoordinates x) -
          PhysProof.CoordinateCurvature.scalarCurvature (deSitter4Metric H)
            (event4ToCoordinates x) / 2 * φ x)) :=
  (expected_sprinkledOperator_deSitter4_tendsto hH hx hpx hφ).comp heff

theorem expected_smearedSprinkledOperator4_power_tendsto
    {H : ℝ} (hH : 0 < H) {p x : Event4} (hx : x.1 < 0)
    (hpx : p ∈ chronologicalPast x) {φ : Event4 → ℝ} (hφ : ContDiff ℝ ∞ φ)
    {α : ℝ} (hα0 : 0 ≤ α) (hα_hi : α < 1) :
    letI : IsFiniteMeasure ((deSitter4Measure H).restrict (openInterval p x)) :=
      isFiniteMeasure_deSitter4Measure_openInterval hH hx
    letI : NeZero ((deSitter4Measure H).restrict (openInterval p x)) :=
      neZero_deSitter4Measure_openInterval hH hx hpx
    Tendsto
      (fun ρ : ℝ≥0 =>
        ∫ s, smearedSprinkledOperator4 (ρ : ℝ) ((ρ : ℝ) ^ (-α)) φ x s
          ∂finiteVolumeLaw ρ ((deSitter4Measure H).restrict (openInterval p x)))
      atTop
      (𝓝 (PhysProof.CurvedFieldConservation.covariantDalembertian (deSitter4Metric H)
            (fun q => φ (event4ToCoordinates.symm q)) (event4ToCoordinates x) -
          PhysProof.CoordinateCurvature.scalarCurvature (deSitter4Metric H)
            (event4ToCoordinates x) / 2 * φ x)) := by
  have hfin : IsFiniteMeasure ((deSitter4Measure H).restrict (openInterval p x)) :=
    isFiniteMeasure_deSitter4Measure_openInterval hH hx
  have hne : NeZero ((deSitter4Measure H).restrict (openInterval p x)) :=
    neZero_deSitter4Measure_openInterval hH hx hpx
  obtain ⟨M, _, hbound⟩ := continuous_bound_on_openInterval p x hφ.continuous
  let εNN : ℝ≥0 → ℝ≥0 := fun ρ => ⟨(ρ : ℝ) ^ (-α), Real.rpow_nonneg ρ.coe_nonneg _⟩
  let eff : ℝ≥0 → ℝ≥0 := fun ρ => εNN ρ * ρ
  have heff_atTop : Tendsto eff atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro b
    have hpow : Tendsto (fun t : ℝ => t ^ (1 - α)) atTop atTop :=
      tendsto_rpow_atTop (sub_pos.mpr hα_hi)
    obtain ⟨B, hB⟩ := Filter.eventually_atTop.mp (hpow.eventually (eventually_ge_atTop (b : ℝ)))
    refine ⟨⟨max B 1, by positivity⟩, fun ρ hρ => ?_⟩
    have hρB : B ≤ (ρ : ℝ) := le_trans (le_max_left B 1) hρ
    have hρ1 : 1 ≤ (ρ : ℝ) := le_trans (le_max_right B 1) hρ
    have hρ0 : 0 < (ρ : ℝ) := lt_of_lt_of_le zero_lt_one hρ1
    change (b : ℝ) ≤ (eff ρ : ℝ)
    have heq : (eff ρ : ℝ) = (ρ : ℝ) ^ (1 - α) := by
      change (ρ : ℝ) ^ (-α) * (ρ : ℝ) = (ρ : ℝ) ^ (1 - α)
      have h1 : (ρ : ℝ) ^ (-α) * (ρ : ℝ) = (ρ : ℝ) ^ (-α) * (ρ : ℝ) ^ (1 : ℝ) := by
        rw [Real.rpow_one]
      rw [h1, ← Real.rpow_add hρ0]
      congr 1; ring
    rw [heq]
    exact hB (ρ : ℝ) hρB
  have hcomp := expected_sprinkledOperator_deSitter4_tendsto_comp hH hx hpx hφ heff_atTop
  refine hcomp.congr' ?_
  filter_upwards [coe_nnreal_tendsto_atTop.eventually (eventually_ge_atTop (1 : ℝ))] with ρ hρ1
  have hε1 : (εNN ρ : ℝ) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hρ1 (neg_nonpos.mpr hα0)
  exact (expected_smearedSprinkledOperator4_eq_unsmeared hH hx hpx ρ (εNN ρ) hε1
    hφ.continuous.measurable hbound).symm

private theorem l2_error_eq_variance_add_bias_sq4 {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → ℝ} (hX : MemLp X 2 μ) (a : ℝ) :
    (∫ s, (X s - a) ^ 2 ∂μ) = Var[X; μ] + ((∫ s, X s ∂μ) - a) ^ 2 := by
  have hX1 : Integrable X μ := hX.integrable one_le_two
  have hX2 : Integrable (fun s => (X s) ^ 2) μ := hX.integrable_sq
  have hsub_int : Integrable (fun s => (X s) ^ 2 - (2 * a) * X s) μ :=
    hX2.sub (hX1.const_mul (2 * a))
  have hexp : (fun s => (X s - a) ^ 2) = fun s => (X s) ^ 2 - (2 * a) * X s + a ^ 2 := by
    funext s; ring
  rw [hexp, integral_add hsub_int (integrable_const (a ^ 2)),
    integral_sub hX2 (hX1.const_mul (2 * a)), integral_const_mul, integral_const,
    probReal_univ, one_smul, variance_eq_sub hX]
  simp only [Pi.pow_apply]
  ring

private theorem markov_l2_prob_le4 {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → ℝ} (hX : MemLp X 2 μ)
    (a : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    μ.real {s | δ ≤ |X s - a|} ≤ (∫ s, (X s - a) ^ 2 ∂μ) / δ ^ 2 := by
  have hint : Integrable (fun s => (X s - a) ^ 2) μ :=
    (hX.sub (memLp_const a)).integrable_sq
  have hsub : {s | δ ≤ |X s - a|} ⊆ {s | δ ^ 2 ≤ (X s - a) ^ 2} := by
    intro s hs
    have hs' : δ ≤ |X s - a| := hs
    change δ ^ 2 ≤ (X s - a) ^ 2
    have h1 : δ ^ 2 ≤ |X s - a| ^ 2 := by
      rw [sq, sq]; exact mul_self_le_mul_self hδ.le hs'
    rwa [sq_abs] at h1
  have hmono : μ.real {s | δ ≤ |X s - a|} ≤ μ.real {s | δ ^ 2 ≤ (X s - a) ^ 2} :=
    measureReal_mono hsub
  have hmarkov := mul_meas_ge_le_integral_of_nonneg (ae_of_all μ fun s => sq_nonneg (X s - a))
    hint (δ ^ 2)
  have hdiv : μ.real {s | δ ^ 2 ≤ (X s - a) ^ 2} ≤ (∫ s, (X s - a) ^ 2 ∂μ) / δ ^ 2 := by
    rw [le_div_iff₀ (sq_pos_of_pos hδ), mul_comm]
    exact hmarkov
  exact hmono.trans hdiv

theorem smearedSprinkledOperator4_power_L2_tendsto
    {H : ℝ} (hH : 0 < H) {p x : Event4} (hx : x.1 < 0)
    (hpx : p ∈ chronologicalPast x) {φ : Event4 → ℝ} (hφ : ContDiff ℝ ∞ φ)
    {α : ℝ} (hα_lo : 2 / 3 < α) (hα_hi : α < 1) :
    letI : IsFiniteMeasure ((deSitter4Measure H).restrict (openInterval p x)) :=
      isFiniteMeasure_deSitter4Measure_openInterval hH hx
    letI : NeZero ((deSitter4Measure H).restrict (openInterval p x)) :=
      neZero_deSitter4Measure_openInterval hH hx hpx
    Tendsto
      (fun ρ : ℝ≥0 =>
        ∫ s, (smearedSprinkledOperator4 (ρ : ℝ) ((ρ : ℝ) ^ (-α)) φ x s -
          (PhysProof.CurvedFieldConservation.covariantDalembertian (deSitter4Metric H)
              (fun q => φ (event4ToCoordinates.symm q)) (event4ToCoordinates x) -
            PhysProof.CoordinateCurvature.scalarCurvature (deSitter4Metric H)
              (event4ToCoordinates x) / 2 * φ x)) ^ 2
          ∂finiteVolumeLaw ρ ((deSitter4Measure H).restrict (openInterval p x)))
      atTop (𝓝 0) := by
  have hfin : IsFiniteMeasure ((deSitter4Measure H).restrict (openInterval p x)) :=
    isFiniteMeasure_deSitter4Measure_openInterval hH hx
  have hne : NeZero ((deSitter4Measure H).restrict (openInterval p x)) :=
    neZero_deSitter4Measure_openInterval hH hx hpx
  obtain ⟨M, _, hbound⟩ := continuous_bound_on_openInterval p x hφ.continuous
  set L := PhysProof.CurvedFieldConservation.covariantDalembertian (deSitter4Metric H)
      (fun q => φ (event4ToCoordinates.symm q)) (event4ToCoordinates x) -
    PhysProof.CoordinateCurvature.scalarCurvature (deSitter4Metric H)
      (event4ToCoordinates x) / 2 * φ x
  have hvar := variance_smearedSprinkledOperator4_power_tendsto_zero hH hx hpx hφ.continuous hα_lo
  have hmean := expected_smearedSprinkledOperator4_power_tendsto hH hx hpx hφ
    (by linarith : 0 ≤ α) hα_hi
  have hbias_sq : Tendsto (fun ρ : ℝ≥0 =>
      ((∫ s, smearedSprinkledOperator4 (ρ : ℝ) ((ρ : ℝ) ^ (-α)) φ x s
        ∂finiteVolumeLaw ρ ((deSitter4Measure H).restrict (openInterval p x))) - L) ^ 2)
      atTop (𝓝 0) := by
    have hsub := hmean.sub (tendsto_const_nhds (x := L))
    rw [sub_self] at hsub
    simpa using hsub.pow 2
  have hsum : Tendsto (fun ρ : ℝ≥0 =>
      Var[smearedSprinkledOperator4 (ρ : ℝ) ((ρ : ℝ) ^ (-α)) φ x;
        finiteVolumeLaw ρ ((deSitter4Measure H).restrict (openInterval p x))] +
      ((∫ s, smearedSprinkledOperator4 (ρ : ℝ) ((ρ : ℝ) ^ (-α)) φ x s
        ∂finiteVolumeLaw ρ ((deSitter4Measure H).restrict (openInterval p x))) - L) ^ 2)
      atTop (𝓝 0) := by
    simpa using hvar.add hbias_sq
  refine hsum.congr' ?_
  filter_upwards [coe_nnreal_tendsto_atTop.eventually (eventually_ge_atTop (1 : ℝ))] with ρ hρ1
  have hε0 : 0 ≤ (ρ : ℝ) ^ (-α) := Real.rpow_nonneg ρ.coe_nonneg _
  have hε1 : (ρ : ℝ) ^ (-α) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hρ1 (by linarith)
  have hmem := memLp_smearedSprinkledOperator4 hH hx hpx ρ hε0 hε1 hφ.continuous.measurable hbound
  exact (l2_error_eq_variance_add_bias_sq4 hmem L).symm

theorem smearedSprinkledOperator4_power_tendsto_in_prob
    {H : ℝ} (hH : 0 < H) {p x : Event4} (hx : x.1 < 0)
    (hpx : p ∈ chronologicalPast x) {φ : Event4 → ℝ} (hφ : ContDiff ℝ ∞ φ)
    {α : ℝ} (hα_lo : 2 / 3 < α) (hα_hi : α < 1) {δ : ℝ} (hδ : 0 < δ) :
    letI : IsFiniteMeasure ((deSitter4Measure H).restrict (openInterval p x)) :=
      isFiniteMeasure_deSitter4Measure_openInterval hH hx
    letI : NeZero ((deSitter4Measure H).restrict (openInterval p x)) :=
      neZero_deSitter4Measure_openInterval hH hx hpx
    Tendsto
      (fun ρ : ℝ≥0 =>
        (finiteVolumeLaw ρ ((deSitter4Measure H).restrict (openInterval p x))).real
          {s | δ ≤ |smearedSprinkledOperator4 (ρ : ℝ) ((ρ : ℝ) ^ (-α)) φ x s -
            (PhysProof.CurvedFieldConservation.covariantDalembertian (deSitter4Metric H)
                (fun q => φ (event4ToCoordinates.symm q)) (event4ToCoordinates x) -
              PhysProof.CoordinateCurvature.scalarCurvature (deSitter4Metric H)
                (event4ToCoordinates x) / 2 * φ x)|})
      atTop (𝓝 0) := by
  have hfin : IsFiniteMeasure ((deSitter4Measure H).restrict (openInterval p x)) :=
    isFiniteMeasure_deSitter4Measure_openInterval hH hx
  have hne : NeZero ((deSitter4Measure H).restrict (openInterval p x)) :=
    neZero_deSitter4Measure_openInterval hH hx hpx
  obtain ⟨M, _, hbound⟩ := continuous_bound_on_openInterval p x hφ.continuous
  set L := PhysProof.CurvedFieldConservation.covariantDalembertian (deSitter4Metric H)
      (fun q => φ (event4ToCoordinates.symm q)) (event4ToCoordinates x) -
    PhysProof.CoordinateCurvature.scalarCurvature (deSitter4Metric H)
      (event4ToCoordinates x) / 2 * φ x
  have hl2 := smearedSprinkledOperator4_power_L2_tendsto hH hx hpx hφ hα_lo hα_hi
  have hdiv : Tendsto (fun ρ : ℝ≥0 =>
      (∫ s, (smearedSprinkledOperator4 (ρ : ℝ) ((ρ : ℝ) ^ (-α)) φ x s - L) ^ 2
        ∂finiteVolumeLaw ρ ((deSitter4Measure H).restrict (openInterval p x))) / δ ^ 2)
      atTop (𝓝 0) := by
    simpa using hl2.div_const (δ ^ 2)
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ => measureReal_nonneg) ?_ hdiv
  filter_upwards [coe_nnreal_tendsto_atTop.eventually (eventually_ge_atTop (1 : ℝ))] with ρ hρ1
  have hε0 : 0 ≤ (ρ : ℝ) ^ (-α) := Real.rpow_nonneg ρ.coe_nonneg _
  have hε1 : (ρ : ℝ) ^ (-α) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hρ1 (by linarith)
  have hmem := memLp_smearedSprinkledOperator4 hH hx hpx ρ hε0 hε1 hφ.continuous.measurable hbound
  exact markov_l2_prob_le4 hmem L hδ

theorem smearedSprinkledOperator4_threeQuarters_L2_tendsto
    {H : ℝ} (hH : 0 < H) {p x : Event4} (hx : x.1 < 0)
    (hpx : p ∈ chronologicalPast x) {φ : Event4 → ℝ} (hφ : ContDiff ℝ ∞ φ) :
    letI : IsFiniteMeasure ((deSitter4Measure H).restrict (openInterval p x)) :=
      isFiniteMeasure_deSitter4Measure_openInterval hH hx
    letI : NeZero ((deSitter4Measure H).restrict (openInterval p x)) :=
      neZero_deSitter4Measure_openInterval hH hx hpx
    Tendsto
      (fun ρ : ℝ≥0 =>
        ∫ s, (smearedSprinkledOperator4 (ρ : ℝ) ((ρ : ℝ) ^ (-(3 / 4 : ℝ))) φ x s -
          (PhysProof.CurvedFieldConservation.covariantDalembertian (deSitter4Metric H)
              (fun q => φ (event4ToCoordinates.symm q)) (event4ToCoordinates x) -
            PhysProof.CoordinateCurvature.scalarCurvature (deSitter4Metric H)
              (event4ToCoordinates x) / 2 * φ x)) ^ 2
          ∂finiteVolumeLaw ρ ((deSitter4Measure H).restrict (openInterval p x)))
      atTop (𝓝 0) :=
  smearedSprinkledOperator4_power_L2_tendsto hH hx hpx hφ (α := 3 / 4) (by norm_num) (by norm_num)

theorem smearedSprinkledOperator4_threeQuarters_tendsto_in_prob
    {H : ℝ} (hH : 0 < H) {p x : Event4} (hx : x.1 < 0)
    (hpx : p ∈ chronologicalPast x) {φ : Event4 → ℝ} (hφ : ContDiff ℝ ∞ φ)
    {δ : ℝ} (hδ : 0 < δ) :
    letI : IsFiniteMeasure ((deSitter4Measure H).restrict (openInterval p x)) :=
      isFiniteMeasure_deSitter4Measure_openInterval hH hx
    letI : NeZero ((deSitter4Measure H).restrict (openInterval p x)) :=
      neZero_deSitter4Measure_openInterval hH hx hpx
    Tendsto
      (fun ρ : ℝ≥0 =>
        (finiteVolumeLaw ρ ((deSitter4Measure H).restrict (openInterval p x))).real
          {s | δ ≤ |smearedSprinkledOperator4 (ρ : ℝ) ((ρ : ℝ) ^ (-(3 / 4 : ℝ))) φ x s -
            (PhysProof.CurvedFieldConservation.covariantDalembertian (deSitter4Metric H)
                (fun q => φ (event4ToCoordinates.symm q)) (event4ToCoordinates x) -
              PhysProof.CoordinateCurvature.scalarCurvature (deSitter4Metric H)
                (event4ToCoordinates x) / 2 * φ x)|})
      atTop (𝓝 0) :=
  smearedSprinkledOperator4_power_tendsto_in_prob hH hx hpx hφ (α := 3 / 4)
    (by norm_num) (by norm_num) hδ

private theorem pd_const_zero (c : Fin 4) (C : ℝ) (q : PhysProof.EinsteinFromClausius.Coordinates) :
    PhysProof.CoordinateCurvature.pd c (fun _ => C) q = 0 := by
  unfold PhysProof.CoordinateCurvature.pd
  simp

private theorem covariantDalembertian_deSitter4_const_one
    {H : ℝ} (hH : 0 < H) {x : Event4} (hx : x.1 < 0) :
    PhysProof.CurvedFieldConservation.covariantDalembertian (deSitter4Metric H)
      (fun _ => (1 : ℝ)) (event4ToCoordinates x) = 0 := by
  rw [covariantDalembertian_deSitter4Metric hH _ (by rwa [event4ToCoordinates_zero])]
  have h1 : ∀ c : Fin 4, PhysProof.CoordinateCurvature.pd c (fun _ => (1 : ℝ)) = fun _ => 0 :=
    fun c => funext fun q => pd_const_zero c 1 q
  simp [h1, pd_const_zero]

theorem smearedSprinkledOperator4_threeQuarters_const_one_tendsto_in_prob
    {H : ℝ} (hH : 0 < H) {p x : Event4} (hx : x.1 < 0)
    (hpx : p ∈ chronologicalPast x) {δ : ℝ} (hδ : 0 < δ) :
    letI : IsFiniteMeasure ((deSitter4Measure H).restrict (openInterval p x)) :=
      isFiniteMeasure_deSitter4Measure_openInterval hH hx
    letI : NeZero ((deSitter4Measure H).restrict (openInterval p x)) :=
      neZero_deSitter4Measure_openInterval hH hx hpx
    Tendsto
      (fun ρ : ℝ≥0 =>
        (finiteVolumeLaw ρ ((deSitter4Measure H).restrict (openInterval p x))).real
          {s | δ ≤ |smearedSprinkledOperator4 (ρ : ℝ) ((ρ : ℝ) ^ (-(3 / 4 : ℝ)))
              (fun _ => (1 : ℝ)) x s -
            (-(PhysProof.CoordinateCurvature.scalarCurvature (deSitter4Metric H)
                (event4ToCoordinates x) / 2))|})
      atTop (𝓝 0) := by
  have h := smearedSprinkledOperator4_threeQuarters_tendsto_in_prob hH hx hpx
    (φ := fun _ => (1 : ℝ)) contDiff_const hδ
  have hbox := covariantDalembertian_deSitter4_const_one hH hx
  simpa only [hbox, mul_one, zero_sub] using h

theorem smearedSprinkledOperator4_threeQuarters_const_one_tendsto_in_prob_neg_six_mul_sq
    {H : ℝ} (hH : 0 < H) {p x : Event4} (hx : x.1 < 0)
    (hpx : p ∈ chronologicalPast x) {δ : ℝ} (hδ : 0 < δ) :
    letI : IsFiniteMeasure ((deSitter4Measure H).restrict (openInterval p x)) :=
      isFiniteMeasure_deSitter4Measure_openInterval hH hx
    letI : NeZero ((deSitter4Measure H).restrict (openInterval p x)) :=
      neZero_deSitter4Measure_openInterval hH hx hpx
    Tendsto
      (fun ρ : ℝ≥0 =>
        (finiteVolumeLaw ρ ((deSitter4Measure H).restrict (openInterval p x))).real
          {s | δ ≤ |smearedSprinkledOperator4 (ρ : ℝ) ((ρ : ℝ) ^ (-(3 / 4 : ℝ)))
              (fun _ => (1 : ℝ)) x s - (-(6 * H ^ 2))|})
      atTop (𝓝 0) := by
  have h := smearedSprinkledOperator4_threeQuarters_const_one_tendsto_in_prob hH hx hpx hδ
  have hR : PhysProof.CoordinateCurvature.scalarCurvature (deSitter4Metric H)
      (event4ToCoordinates x) = 12 * H ^ 2 :=
    scalarCurvature_deSitter4Metric hH (by rwa [event4ToCoordinates_zero])
  rw [hR, show -(12 * H ^ 2 / 2) = -(6 * H ^ 2) by ring] at h
  exact h

private theorem dyadic_borel_cantelli_ae
    {Ω : Type*} [MeasurableSpace Ω] (ν : ℕ → Measure Ω) [∀ m, IsProbabilityMeasure (ν m)]
    (X : ℕ → Ω → ℝ) (hXm : ∀ m, Measurable (X m)) (hX2 : ∀ m, MemLp (X m) 2 (ν m))
    (L : ℝ) (hmean : Tendsto (fun m : ℕ => ∫ s, X m s ∂ν m) atTop (𝓝 L))
    (B : ℕ → ℝ) (hB_nn : ∀ m, 0 ≤ B m) (hB_sum : Summable B)
    (hvar : ∀ m, Var[X m; ν m] ≤ B m) :
    ∀ᵐ seq ∂(Measure.infinitePi ν), Tendsto (fun m : ℕ => X m (seq m)) atTop (𝓝 L) := by
  let μ_seq : Measure (ℕ → Ω) := Measure.infinitePi ν
  have hae_k : ∀ k : ℕ, ∀ᵐ seq ∂μ_seq, ∀ᶠ m in atTop,
      |X m (seq m) - L| < 1 / ((k : ℝ) + 1) := by
    intro k
    set δ : ℝ := 1 / ((k : ℝ) + 1)
    have hδ : 0 < δ := by positivity
    obtain ⟨m₀, hm₀⟩ := Metric.tendsto_atTop.mp hmean (δ / 2) (half_pos hδ)
    let E : ℕ → Set (ℕ → Ω) := fun m => {seq | δ ≤ |X m (seq m) - L|}
    let u : ℕ → ℝ := fun m => (if m < m₀ then (1 : ℝ) else 0) + B m / (δ / 2) ^ 2
    have hu_nn : ∀ m : ℕ, 0 ≤ u m := fun m => by
      dsimp only [u]; split_ifs <;> linarith [div_nonneg (hB_nn m) (sq_nonneg (δ / 2))]
    have hu_sum : Summable u := by
      have hhead : Summable (fun m : ℕ => if m < m₀ then (1 : ℝ) else 0) :=
        summable_of_ne_finset_zero (s := Finset.range m₀) fun m hm => by
          have : ¬ m < m₀ := by simpa [Finset.mem_range] using hm
          simp [this]
      exact hhead.add (hB_sum.div_const _)
    have hEm_le : ∀ m : ℕ, μ_seq (E m) ≤ ENNReal.ofReal (u m) := by
      intro m
      by_cases hlt : m < m₀
      · have hle1 : μ_seq (E m) ≤ 1 := by
          calc
            μ_seq (E m) ≤ μ_seq Set.univ := measure_mono (Set.subset_univ _)
            _ = 1 := measure_univ
        have hu1 : (1 : ℝ) ≤ u m := by
          dsimp only [u]; rw [ite_eq_left hlt]
          linarith [div_nonneg (hB_nn m) (sq_nonneg (δ / 2))]
        calc
          μ_seq (E m) ≤ ENNReal.ofReal 1 := by simpa using hle1
          _ ≤ ENNReal.ofReal (u m) := ENNReal.ofReal_le_ofReal hu1
      · have hge : m₀ ≤ m := Nat.le_of_not_lt hlt
        have hbias : |(∫ s, X m s ∂ν m) - L| < δ / 2 := by
          have h := hm₀ m hge
          rwa [Real.dist_eq] at h
        let Am : Set Ω := {s | δ / 2 ≤ |X m s - ∫ s', X m s' ∂ν m|}
        have hAm_meas : MeasurableSet Am :=
          measurableSet_le measurable_const ((hXm m).sub measurable_const).abs
        have hsub : E m ⊆ (fun seq : ℕ → Ω => seq m) ⁻¹' Am := by
          intro seq hseq
          have h1 : δ ≤ |X m (seq m) - L| := hseq
          have htri := abs_add_le (X m (seq m) - ∫ s', X m s' ∂ν m)
            ((∫ s', X m s' ∂ν m) - L)
          rw [sub_add_sub_cancel] at htri
          change δ / 2 ≤ |X m (seq m) - ∫ s', X m s' ∂ν m|
          linarith
        have hmp := (measurePreserving_eval_infinitePi ν m).measure_preimage
          hAm_meas.nullMeasurableSet
        have hcheb := meas_ge_le_variance_div_sq (hX2 m) (half_pos hδ)
        have hu_eq : u m = B m / (δ / 2) ^ 2 := by dsimp only [u]; rw [ite_eq_right hlt, zero_add]
        rw [hu_eq]
        calc
          μ_seq (E m) ≤ μ_seq ((fun seq : ℕ → Ω => seq m) ⁻¹' Am) := measure_mono hsub
          _ = ν m Am := hmp
          _ ≤ ENNReal.ofReal (Var[X m; ν m] / (δ / 2) ^ 2) := hcheb
          _ ≤ ENNReal.ofReal (B m / (δ / 2) ^ 2) :=
                ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right (hvar m) (sq_nonneg _))
    have htsum_ne_top : (∑' m : ℕ, μ_seq (E m)) ≠ ⊤ := by
      have hle : (∑' m : ℕ, μ_seq (E m)) ≤ ∑' m : ℕ, ENNReal.ofReal (u m) :=
        tsum_le_tsum hEm_le
      rw [← ENNReal.ofReal_tsum_of_nonneg hu_nn hu_sum] at hle
      exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle
    filter_upwards [ae_eventually_notMem htsum_ne_top] with seq hseq
    filter_upwards [hseq] with m hm
    exact not_le.mp (show ¬ (δ ≤ |X m (seq m) - L|) from hm)
  filter_upwards [ae_all_iff.mpr hae_k] with seq hseq
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hseq k)
  refine ⟨N, fun m hm => ?_⟩
  rw [Real.dist_eq]
  exact (hN m hm).trans hk

theorem smearedSprinkledOperator4_power_ae_tendsto_dyadic
    {H : ℝ} (hH : 0 < H) {p x : Event4} (hx : x.1 < 0)
    (hpx : p ∈ chronologicalPast x) {φ : Event4 → ℝ} (hφ : ContDiff ℝ ∞ φ)
    {α : ℝ} (hα_lo : 2 / 3 < α) (hα_hi : α < 1) :
    letI : IsFiniteMeasure ((deSitter4Measure H).restrict (openInterval p x)) :=
      isFiniteMeasure_deSitter4Measure_openInterval hH hx
    letI : NeZero ((deSitter4Measure H).restrict (openInterval p x)) :=
      neZero_deSitter4Measure_openInterval hH hx hpx
    ∀ᵐ seq ∂(Measure.infinitePi (fun m : ℕ =>
        finiteVolumeLaw ((2 : ℝ≥0) ^ m) ((deSitter4Measure H).restrict (openInterval p x)))),
      Tendsto
        (fun m : ℕ =>
          smearedSprinkledOperator4 (((2 : ℝ≥0) ^ m : ℝ≥0) : ℝ)
            ((((2 : ℝ≥0) ^ m : ℝ≥0) : ℝ) ^ (-α)) φ x (seq m))
        atTop
        (𝓝 (PhysProof.CurvedFieldConservation.covariantDalembertian (deSitter4Metric H)
              (fun q => φ (event4ToCoordinates.symm q)) (event4ToCoordinates x) -
            PhysProof.CoordinateCurvature.scalarCurvature (deSitter4Metric H)
              (event4ToCoordinates x) / 2 * φ x)) := by
  let : IsFiniteMeasure ((deSitter4Measure H).restrict (openInterval p x)) :=
    isFiniteMeasure_deSitter4Measure_openInterval hH hx
  let : NeZero ((deSitter4Measure H).restrict (openInterval p x)) :=
    neZero_deSitter4Measure_openInterval hH hx hpx
  obtain ⟨M, _, hbound⟩ := continuous_bound_on_openInterval p x hφ.continuous
  have hdyad_atTop : Tendsto (fun m : ℕ => (2 : ℝ≥0) ^ m) atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro b
    have hpow : Tendsto (fun m : ℕ => (2 : ℝ) ^ m) atTop atTop :=
      tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hpow.eventually (eventually_ge_atTop (b : ℝ)))
    exact ⟨N, fun m hm => by
      change (b : ℝ) ≤ (((2 : ℝ≥0) ^ m : ℝ≥0) : ℝ)
      simpa using hN m hm⟩
  have hmean := (expected_smearedSprinkledOperator4_power_tendsto hH hx hpx hφ
    (by linarith : 0 ≤ α) hα_hi).comp hdyad_atTop
  set T := (x.1 - p.1) / (-x.1)
  set G := T ^ 2 * (1 + T) ^ 2
  set C₁ := (6400000 * Real.sqrt 6 * Real.pi / 3) * (M ^ 2 * G / H ^ 2)
  set C₂ := (3840000000 * Real.pi ^ 2) * (M ^ 2 * G ^ 2 / H ^ 4)
  set r₁ : ℝ := (2 : ℝ) ^ (-(5 * α / 2 - 3 / 2))
  set r₂ : ℝ := (2 : ℝ) ^ (-(3 * α - 2))
  have hr₁_nn : 0 ≤ r₁ := Real.rpow_nonneg (by norm_num) _
  have hr₂_nn : 0 ≤ r₂ := Real.rpow_nonneg (by norm_num) _
  have hr₁_lt : r₁ < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num : (1 : ℝ) < 2) (by linarith)
  have hr₂_lt : r₂ < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num : (1 : ℝ) < 2) (by linarith)
  have hρ1 : ∀ m : ℕ, 1 ≤ (((2 : ℝ≥0) ^ m : ℝ≥0) : ℝ) := fun m => by
    have : (1 : ℝ) ≤ (2 : ℝ) ^ m := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
    simpa using this
  have hε0 : ∀ m : ℕ, 0 ≤ ((((2 : ℝ≥0) ^ m : ℝ≥0) : ℝ) ^ (-α)) := fun _ =>
    Real.rpow_nonneg (by positivity) _
  have hε1 : ∀ m : ℕ, ((((2 : ℝ≥0) ^ m : ℝ≥0) : ℝ) ^ (-α)) ≤ 1 := fun m =>
    Real.rpow_le_one_of_one_le_of_nonpos (hρ1 m) (by linarith)
  refine dyadic_borel_cantelli_ae
    (fun m : ℕ =>
      finiteVolumeLaw ((2 : ℝ≥0) ^ m) ((deSitter4Measure H).restrict (openInterval p x)))
    (fun m s =>
      smearedSprinkledOperator4 (((2 : ℝ≥0) ^ m : ℝ≥0) : ℝ)
        ((((2 : ℝ≥0) ^ m : ℝ≥0) : ℝ) ^ (-α)) φ x s)
    (fun m => measurable_smearedSprinkledOperator4 _ _ hφ.continuous.measurable x)
    (fun m => memLp_smearedSprinkledOperator4 hH hx hpx ((2 : ℝ≥0) ^ m) (hε0 m) (hε1 m)
      hφ.continuous.measurable hbound)
    _ hmean (fun m => C₁ * r₁ ^ m + C₂ * r₂ ^ m)
    (fun m => by dsimp only [C₁, C₂, G]; positivity)
    (((hasSum_geometric_of_lt_one hr₁_nn hr₁_lt).summable.mul_left C₁).add
      ((hasSum_geometric_of_lt_one hr₂_nn hr₂_lt).summable.mul_left C₂))
    (fun m => ?_)
  have hvar := variance_smearedSprinkledOperator4_le hH hx hpx ((2 : ℝ≥0) ^ m) (hε0 m) (hε1 m)
    hφ.continuous.measurable hbound
  refine hvar.trans (le_of_eq ?_)
  have hρm : (((2 : ℝ≥0) ^ m : ℝ≥0) : ℝ) = (2 : ℝ) ^ m := by push_cast; rfl
  have hρ0 : 0 < (2 : ℝ) ^ m := by positivity
  unfold smearedVarBound4
  dsimp only [C₁, C₂, G, T]
  rw [hρm, power_diag_rpow_eq hρ0 α, power_offDiag_rpow_eq hρ0 α]
  have hp1 : ((2 : ℝ) ^ m) ^ (-(5 * α / 2 - 3 / 2)) = r₁ ^ m := by
    dsimp only [r₁]
    rw [← Real.rpow_natCast (2 : ℝ) m, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
      mul_comm (m : ℝ), Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast]
  have hp2 : ((2 : ℝ) ^ m) ^ (-(3 * α - 2)) = r₂ ^ m := by
    dsimp only [r₂]
    rw [← Real.rpow_natCast (2 : ℝ) m, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
      mul_comm (m : ℝ), Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast]
  rw [hp1, hp2]

theorem smearedSprinkledOperator4_threeQuarters_const_one_ae_tendsto_dyadic
    {H : ℝ} (hH : 0 < H) {p x : Event4} (hx : x.1 < 0)
    (hpx : p ∈ chronologicalPast x) :
    letI : IsFiniteMeasure ((deSitter4Measure H).restrict (openInterval p x)) :=
      isFiniteMeasure_deSitter4Measure_openInterval hH hx
    letI : NeZero ((deSitter4Measure H).restrict (openInterval p x)) :=
      neZero_deSitter4Measure_openInterval hH hx hpx
    ∀ᵐ seq ∂(Measure.infinitePi (fun m : ℕ =>
        finiteVolumeLaw ((2 : ℝ≥0) ^ m) ((deSitter4Measure H).restrict (openInterval p x)))),
      Tendsto
        (fun m : ℕ =>
          smearedSprinkledOperator4 (((2 : ℝ≥0) ^ m : ℝ≥0) : ℝ)
            ((((2 : ℝ≥0) ^ m : ℝ≥0) : ℝ) ^ (-(3 / 4 : ℝ))) (fun _ => (1 : ℝ)) x (seq m))
        atTop (𝓝 (-(6 * H ^ 2))) := by
  have h := smearedSprinkledOperator4_power_ae_tendsto_dyadic hH hx hpx
    (φ := fun _ => (1 : ℝ)) contDiff_const (α := 3 / 4) (by norm_num) (by norm_num)
  have hbox := covariantDalembertian_deSitter4_const_one hH hx
  have hR : PhysProof.CoordinateCurvature.scalarCurvature (deSitter4Metric H)
      (event4ToCoordinates x) = 12 * H ^ 2 :=
    scalarCurvature_deSitter4Metric hH (by rwa [event4ToCoordinates_zero])
  have hlim : PhysProof.CurvedFieldConservation.covariantDalembertian (deSitter4Metric H)
        (fun _ => (1 : ℝ)) (event4ToCoordinates x) -
      PhysProof.CoordinateCurvature.scalarCurvature (deSitter4Metric H)
        (event4ToCoordinates x) / 2 * 1 = -(6 * H ^ 2) := by
    rw [hbox, hR]; ring
  simpa only [hlim] using h

theorem unsmeared_sprinkledOperator_const_one_abs_sub_ge
    {H : ℝ} (hH : 0 < H) {ρ : ℝ≥0} (hρ : 54 * H ^ 4 ≤ (ρ : ℝ))
    (x : Event4) (s : ℕ × (ℕ → Event4)) :
    6 * H ^ 2 ≤ |sprinkledOperator (ρ : ℝ) (fun _ => (1 : ℝ)) x s - (-(6 * H ^ 2))| := by
  have hH2 : 0 < H ^ 2 := sq_pos_of_pos hH
  have hstep : 12 * H ^ 2 ≤ (4 / Real.sqrt 6) * Real.sqrt (ρ : ℝ) := by
    have hsq6 : (Real.sqrt 6) ^ 2 = 6 := Real.sq_sqrt (by norm_num)
    have h6pos : 0 < Real.sqrt 6 := Real.sqrt_pos.mpr (by norm_num)
    have hmul : (12 * H ^ 2) ^ 2 ≤ ((4 / Real.sqrt 6) * Real.sqrt (ρ : ℝ)) ^ 2 := by
      rw [mul_pow, mul_pow, div_pow, hsq6, Real.sq_sqrt ρ.coe_nonneg]
      nlinarith
    have h1 : 0 ≤ 12 * H ^ 2 := by positivity
    have h2 : 0 ≤ (4 / Real.sqrt 6) * Real.sqrt (ρ : ℝ) := by positivity
    nlinarith
  have hlayer_nat : ∀ k : ℕ, ∃ n : ℕ,
      sprinkledLayerSum (fun y => openInterval y x) k
        ((chronologicalPast x).indicator (fun _ => (1 : ℝ))) s = (n : ℝ) := by
    intro k
    classical
    refine ⟨((Finset.range s.1).filter fun i =>
      s.2 i ∈ chronologicalPast x ∧
        countIn (openInterval (s.2 i) x) s = (k : ℝ)).card, ?_⟩
    rw [Finset.card_filter, Nat.cast_sum, sprinkledLayerSum]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold layerWeight
    by_cases hp : s.2 i ∈ chronologicalPast x
    · by_cases hk : countIn (openInterval (s.2 i) x) s = (k : ℝ)
      · simp [hp, hk]
      · simp [hp, hk]
    · simp [hp]
  obtain ⟨n₀, hn₀⟩ := hlayer_nat 0
  obtain ⟨n₁, hn₁⟩ := hlayer_nat 1
  obtain ⟨n₂, hn₂⟩ := hlayer_nat 2
  obtain ⟨n₃, hn₃⟩ := hlayer_nat 3
  obtain ⟨c0, c1, c2, c3, -⟩ := bdCoefficient_four_values
  let m : ℤ := -1 + (n₀ : ℤ) - 9 * (n₁ : ℤ) + 16 * (n₂ : ℤ) - 8 * (n₃ : ℤ)
  have hop : sprinkledOperator (ρ : ℝ) (fun _ => (1 : ℝ)) x s =
      ((4 / Real.sqrt 6) * Real.sqrt (ρ : ℝ)) * (m : ℝ) := by
    unfold sprinkledOperator
    rw [bdElementCoefficient_four, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_one, c0, c1, c2, c3, hn₀, hn₁, hn₂, hn₃]
    dsimp only [m]
    push_cast
    ring
  rw [hop, sub_neg_eq_add]
  rcases lt_trichotomy m 0 with hm | hm0 | hm
  · have hm1 : (m : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hm
    have hneg : ((4 / Real.sqrt 6) * Real.sqrt (ρ : ℝ)) * (m : ℝ) + 6 * H ^ 2 ≤ -(6 * H ^ 2) := by
      nlinarith
    rw [abs_of_nonpos (by linarith)]
    linarith
  · rw [hm0]
    simp [abs_of_pos hH2]
  · have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast Int.add_one_le_of_lt hm
    have hpos : 6 * H ^ 2 ≤ ((4 / Real.sqrt 6) * Real.sqrt (ρ : ℝ)) * (m : ℝ) + 6 * H ^ 2 := by
      nlinarith
    rw [abs_of_nonneg (by linarith)]
    exact hpos

theorem unsmeared_sprinkledOperator_const_one_prob_dev_eq_one
    {H : ℝ} (hH : 0 < H) {p x : Event4} (hx : x.1 < 0)
    (hpx : p ∈ chronologicalPast x) {ρ : ℝ≥0} (hρ : 54 * H ^ 4 ≤ (ρ : ℝ))
    {δ : ℝ} (hδ : δ ≤ 6 * H ^ 2) :
    letI : IsFiniteMeasure ((deSitter4Measure H).restrict (openInterval p x)) :=
      isFiniteMeasure_deSitter4Measure_openInterval hH hx
    letI : NeZero ((deSitter4Measure H).restrict (openInterval p x)) :=
      neZero_deSitter4Measure_openInterval hH hx hpx
    (finiteVolumeLaw ρ ((deSitter4Measure H).restrict (openInterval p x))).real
      {s | δ ≤ |sprinkledOperator (ρ : ℝ) (fun _ => (1 : ℝ)) x s -
        (-(PhysProof.CoordinateCurvature.scalarCurvature (deSitter4Metric H)
            (event4ToCoordinates x) / 2))|} = 1 := by
  have hfin : IsFiniteMeasure ((deSitter4Measure H).restrict (openInterval p x)) :=
    isFiniteMeasure_deSitter4Measure_openInterval hH hx
  have hne : NeZero ((deSitter4Measure H).restrict (openInterval p x)) :=
    neZero_deSitter4Measure_openInterval hH hx hpx
  have hR : PhysProof.CoordinateCurvature.scalarCurvature (deSitter4Metric H)
      (event4ToCoordinates x) = 12 * H ^ 2 :=
    scalarCurvature_deSitter4Metric hH (by rwa [event4ToCoordinates_zero])
  have huniv : {s : ℕ × (ℕ → Event4) | δ ≤ |sprinkledOperator (ρ : ℝ) (fun _ => (1 : ℝ)) x s -
      (-(PhysProof.CoordinateCurvature.scalarCurvature (deSitter4Metric H)
          (event4ToCoordinates x) / 2))|} = Set.univ := by
    ext s
    simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true, hR,
      show -(12 * H ^ 2 / 2) = -(6 * H ^ 2) by ring]
    exact hδ.trans (unsmeared_sprinkledOperator_const_one_abs_sub_ge hH hρ x s)
  rw [huniv, probReal_univ]

theorem oversmeared_inv_density_biased_prob_dev_tendsto_one :
    letI : IsFiniteMeasure
        ((deSitter4Measure 1).restrict (openInterval witnessUprightPast witnessTip)) :=
      isFiniteMeasure_deSitter4Measure_openInterval one_pos (by norm_num [witnessTip])
    letI : NeZero
        ((deSitter4Measure 1).restrict (openInterval witnessUprightPast witnessTip)) :=
      neZero_deSitter4Measure_openInterval one_pos (by norm_num [witnessTip])
        witness_upright_hypotheses.2.2
    Tendsto
      (fun ρ : ℝ≥0 =>
        Var[smearedSprinkledOperator4 (ρ : ℝ) ((ρ : ℝ) ^ (-(1 : ℝ)))
          (fun _ => (1 : ℝ)) witnessTip;
          finiteVolumeLaw ρ
            ((deSitter4Measure 1).restrict (openInterval witnessUprightPast witnessTip))])
      atTop (𝓝 0) ∧
    (∀ ρ : ℝ≥0, (1 : ℝ) ≤ (ρ : ℝ) →
      -bdElementCoefficient 4 ≤ ∫ s,
        smearedSprinkledOperator4 (ρ : ℝ) ((ρ : ℝ) ^ (-(1 : ℝ)))
          (fun _ => (1 : ℝ)) witnessTip s
        ∂finiteVolumeLaw ρ
          ((deSitter4Measure 1).restrict (openInterval witnessUprightPast witnessTip))) ∧
    Tendsto
      (fun ρ : ℝ≥0 =>
        (finiteVolumeLaw ρ
          ((deSitter4Measure 1).restrict (openInterval witnessUprightPast witnessTip))).real
          {s | (3 : ℝ) ≤ |smearedSprinkledOperator4 (ρ : ℝ) ((ρ : ℝ) ^ (-(1 : ℝ)))
            (fun _ => (1 : ℝ)) witnessTip s - (-(6 : ℝ))|})
      atTop (𝓝 1) := by
  have hx : witnessTip.1 < 0 := by norm_num [witnessTip]
  have hpx : witnessUprightPast ∈ chronologicalPast witnessTip := witness_upright_hypotheses.2.2
  have hfin : IsFiniteMeasure
      ((deSitter4Measure 1).restrict (openInterval witnessUprightPast witnessTip)) :=
    isFiniteMeasure_deSitter4Measure_openInterval one_pos hx
  have hne : NeZero
      ((deSitter4Measure 1).restrict (openInterval witnessUprightPast witnessTip)) :=
    neZero_deSitter4Measure_openInterval one_pos hx hpx
  have hvar : Tendsto
      (fun ρ : ℝ≥0 =>
        Var[smearedSprinkledOperator4 (ρ : ℝ) ((ρ : ℝ) ^ (-(1 : ℝ)))
          (fun _ => (1 : ℝ)) witnessTip;
          finiteVolumeLaw ρ
            ((deSitter4Measure 1).restrict (openInterval witnessUprightPast witnessTip))])
      atTop (𝓝 0) :=
    variance_smearedSprinkledOperator4_power_tendsto_zero one_pos hx hpx continuous_const
      (α := 1) (by norm_num)
  have hvol_le : deSitter4DiamondVolume 1 witnessUprightPast witnessTip ≤ 1 / 10 := by
    unfold deSitter4DiamondVolume witnessUprightPast witnessTip
    simp only [sub_zero, norm_zero, one_pow, mul_one]
    have hsig : (((-1 : ℝ) - (-2 : ℝ)) ^ 2 - 0 ^ 2) / (4 * (-2 : ℝ) * (-1 : ℝ)) = 1 / 8 := by
      norm_num
    rw [hsig]
    have hlog : Real.log (1 + 1 / 8 : ℝ) ≤ 1 / 8 := by
      have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1 + 1 / 8)
      linarith
    have hdiv : (1 / 8 : ℝ) / (1 + 1 / 8 : ℝ) = 1 / 9 := by norm_num
    rw [hdiv]
    have hdiff : Real.log (1 + 1 / 8 : ℝ) - 1 / 9 ≤ 1 / 72 := by linarith
    have hpi : Real.pi < 4 := Real.pi_lt_four
    have h1 : (4 * Real.pi / 3) * (Real.log (1 + 1 / 8 : ℝ) - 1 / 9) ≤
        (4 * Real.pi / 3) * (1 / 72) :=
      mul_le_mul_of_nonneg_left hdiff (by positivity)
    linarith
  have hmean_ge : ∀ ρ : ℝ≥0, (1 : ℝ) ≤ (ρ : ℝ) →
      -bdElementCoefficient 4 ≤ ∫ s,
        smearedSprinkledOperator4 (ρ : ℝ) ((ρ : ℝ) ^ (-(1 : ℝ)))
          (fun _ => (1 : ℝ)) witnessTip s
        ∂finiteVolumeLaw ρ
          ((deSitter4Measure 1).restrict (openInterval witnessUprightPast witnessTip)) := by
    intro ρ hρ1
    have hρ0 : 0 < (ρ : ℝ) := lt_of_lt_of_le zero_lt_one hρ1
    have hε0 : 0 ≤ (ρ : ℝ) ^ (-(1 : ℝ)) := Real.rpow_nonneg hρ0.le _
    have hε1 : (ρ : ℝ) ^ (-(1 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hρ1 (by norm_num)
    have hprod1 : (ρ : ℝ) ^ (-(1 : ℝ)) * (ρ : ℝ) = 1 := by
      rw [Real.rpow_neg_one, inv_mul_cancel₀ hρ0.ne']
    rw [expected_smearedSprinkledOperator4_eq_integral one_pos hx hpx ρ hε0 hε1
      measurable_const (M := 1) (fun _ _ => by norm_num), hprod1, Real.sqrt_one, mul_one]
    simp only [one_mul]
    have hint_nn : 0 ≤ ∫ y in openInterval witnessUprightPast witnessTip,
        layerKernel (deSitter4DiamondVolume 1 y witnessTip)
        ∂deSitter4Measure 1 := by
      refine setIntegral_nonneg (isOpen_openInterval _ _).measurableSet fun y hy => ?_
      have hV0 : 0 ≤ deSitter4DiamondVolume 1 y witnessTip := by
        rw [← deSitter4Measure_openInterval_eq one_pos hx hy.2]
        exact ENNReal.toReal_nonneg
      have hVle : deSitter4DiamondVolume 1 y witnessTip ≤ 1 / 10 := by
        have hmono : deSitter4DiamondVolume 1 y witnessTip ≤
            deSitter4DiamondVolume 1 witnessUprightPast witnessTip := by
          rw [← deSitter4Measure_openInterval_eq one_pos hx hy.2,
            ← deSitter4Measure_openInterval_eq one_pos hx hpx]
          have hfin_u : deSitter4Measure 1 (openInterval witnessUprightPast witnessTip) ≠ ⊤ := by
            have := measure_ne_top ((deSitter4Measure 1).restrict
              (openInterval witnessUprightPast witnessTip)) Set.univ
            rwa [Measure.restrict_apply_univ] at this
          exact ENNReal.toReal_mono hfin_u (measure_mono (openInterval_subset_of_mem hy))
        exact hmono.trans hvol_le
      unfold layerKernel layerPolynomial
      refine mul_nonneg ?_ (Real.exp_pos _).le
      set ξ := deSitter4DiamondVolume 1 y witnessTip
      have h1 : 0 ≤ 1 - 9 * ξ := by linarith
      have h2 : 0 ≤ ξ ^ 2 * (8 - 4 / 3 * ξ) := mul_nonneg (sq_nonneg ξ) (by linarith)
      linarith
    have hcoeff_pos : 0 < bdElementCoefficient 4 := by
      rw [bdElementCoefficient_four]; positivity
    nlinarith
  have hprob : Tendsto
      (fun ρ : ℝ≥0 =>
        (finiteVolumeLaw ρ
          ((deSitter4Measure 1).restrict (openInterval witnessUprightPast witnessTip))).real
          {s | (3 : ℝ) ≤ |smearedSprinkledOperator4 (ρ : ℝ) ((ρ : ℝ) ^ (-(1 : ℝ)))
            (fun _ => (1 : ℝ)) witnessTip s - (-(6 : ℝ))|})
      atTop (𝓝 1) := by
    have hbd_lt : bdElementCoefficient 4 < 2 := by
      rw [bdElementCoefficient_four]
      have hs6 : 0 < Real.sqrt 6 := Real.sqrt_pos.mpr (by norm_num)
      rw [div_lt_iff₀ hs6]
      have hsq : (4 : ℝ) ^ 2 < (2 * Real.sqrt 6) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 6)]; norm_num
      nlinarith
    have hlow : Tendsto (fun ρ : ℝ≥0 =>
        1 - Var[smearedSprinkledOperator4 (ρ : ℝ) ((ρ : ℝ) ^ (-(1 : ℝ)))
          (fun _ => (1 : ℝ)) witnessTip;
          finiteVolumeLaw ρ
            ((deSitter4Measure 1).restrict (openInterval witnessUprightPast witnessTip))])
        atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hvar
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow (tendsto_const_nhds (x := (1 : ℝ))) ?_
      (Filter.Eventually.of_forall fun _ => by
        rw [Measure.real]
        exact (ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one).trans_eq ENNReal.toReal_one)
    filter_upwards [coe_nnreal_tendsto_atTop.eventually (eventually_ge_atTop (1 : ℝ))] with ρ hρ1
    have hε0 : 0 ≤ (ρ : ℝ) ^ (-(1 : ℝ)) := Real.rpow_nonneg ρ.coe_nonneg _
    have hε1 : (ρ : ℝ) ^ (-(1 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hρ1 (by norm_num)
    let law := finiteVolumeLaw ρ
      ((deSitter4Measure 1).restrict (openInterval witnessUprightPast witnessTip))
    let X : ℕ × (ℕ → Event4) → ℝ :=
      smearedSprinkledOperator4 (ρ : ℝ) ((ρ : ℝ) ^ (-(1 : ℝ))) (fun _ => (1 : ℝ)) witnessTip
    let A : Set (ℕ × (ℕ → Event4)) := {s | (3 : ℝ) ≤ |X s - (-(6 : ℝ))|}
    let C : Set (ℕ × (ℕ → Event4)) := {s | (1 : ℝ) ≤ |X s - ∫ s', X s' ∂law|}
    have hX_meas : Measurable X :=
      measurable_smearedSprinkledOperator4 (ρ : ℝ) ((ρ : ℝ) ^ (-(1 : ℝ))) measurable_const
        witnessTip
    have hA_meas : MeasurableSet A :=
      measurableSet_le measurable_const (hX_meas.sub measurable_const).abs
    have hcompl : law.real A + law.real Aᶜ = 1 := by
      rw [Measure.real, Measure.real,
        ← ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
        measure_add_measure_compl hA_meas, measure_univ, ENNReal.toReal_one]
    have hmean := hmean_ge ρ hρ1
    have hsub : Aᶜ ⊆ C := by
      intro s hs
      have hlt : |X s - (-(6 : ℝ))| < 3 := not_le.mp hs
      have hlt' : X s + 6 < 3 := by
        have := (abs_lt.mp hlt).2
        linarith
      change 1 ≤ |X s - ∫ s', X s' ∂law|
      have hdiff : 1 ≤ (∫ s', X s' ∂law) - X s := by linarith
      rw [abs_sub_comm]
      exact hdiff.trans (le_abs_self _)
    have hmem := memLp_smearedSprinkledOperator4 one_pos hx hpx ρ hε0 hε1
      (φ := fun _ => (1 : ℝ)) measurable_const (M := 1) (fun _ _ => by norm_num)
    have hcheb := meas_ge_le_variance_div_sq hmem one_pos
    have hC_le : law.real C ≤ Var[X; law] := by
      calc
        law.real C ≤ (ENNReal.ofReal (Var[X; law] / 1 ^ 2)).toReal :=
              ENNReal.toReal_mono ENNReal.ofReal_ne_top hcheb
        _ = Var[X; law] := by
              rw [one_pow, div_one, ENNReal.toReal_ofReal (variance_nonneg _ _)]
    have hAc_le : law.real Aᶜ ≤ Var[X; law] := (measureReal_mono hsub).trans hC_le
    change 1 - Var[X; law] ≤ law.real A
    linarith
  exact ⟨hvar, hmean_ge, hprob⟩

theorem witnessNonzeroField_contDiff : ContDiff ℝ ∞ witnessNonzeroField := by
  unfold witnessNonzeroField
  have h0 : ContDiff ℝ ∞ (fun y : Event4 => y.2 0) :=
    ((EuclideanSpace.proj (0 : Fin 3) : Space3 →L[ℝ] ℝ).contDiff).comp contDiff_snd
  exact contDiff_const.add (h0.pow 2)

private theorem pd_coord_linear (j c : Fin 4) (a : ℝ)
    (q : PhysProof.EinsteinFromClausius.Coordinates) :
    PhysProof.CoordinateCurvature.pd c (fun y => a * y j) q = if c = j then a else 0 := by
  let L : PhysProof.EinsteinFromClausius.Coordinates →L[ℝ] ℝ :=
    ContinuousLinearMap.proj (R := ℝ) j
  have hderiv : HasFDerivAt (fun y : PhysProof.EinsteinFromClausius.Coordinates => a * y j)
      (a • L) q := (L.hasFDerivAt (x := q)).const_mul a
  unfold PhysProof.CoordinateCurvature.pd
  rw [hderiv.fderiv]
  change a * ((Pi.single c (1 : ℝ) : PhysProof.EinsteinFromClausius.Coordinates) j) =
    if c = j then a else 0
  by_cases hcj : c = j
  · subst hcj; simp
  · simp [hcj]

private theorem pd_one_add_coord_sq (j c : Fin 4)
    (q : PhysProof.EinsteinFromClausius.Coordinates) :
    PhysProof.CoordinateCurvature.pd c (fun y => 1 + (y j) ^ 2) q =
      if c = j then 2 * q j else 0 := by
  let L : PhysProof.EinsteinFromClausius.Coordinates →L[ℝ] ℝ :=
    ContinuousLinearMap.proj (R := ℝ) j
  have hd : HasDerivAt (fun t : ℝ => 1 + t ^ 2) (2 * q j) (L q) := by
    have h := (hasDerivAt_const (q j) (1 : ℝ)).add (hasDerivAt_pow 2 (q j))
    exact h.congr_deriv (by ring)
  have hcomp : HasFDerivAt ((fun t : ℝ => 1 + t ^ 2) ∘ L)
      ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (2 * q j)).comp L) q :=
    hd.hasFDerivAt.comp q L.hasFDerivAt
  unfold PhysProof.CoordinateCurvature.pd
  rw [show (fun y : PhysProof.EinsteinFromClausius.Coordinates => 1 + (y j) ^ 2) =
      (fun t : ℝ => 1 + t ^ 2) ∘ L from rfl, hcomp.fderiv]
  change ((Pi.single c (1 : ℝ) : PhysProof.EinsteinFromClausius.Coordinates) j) * (2 * q j) =
    if c = j then 2 * q j else 0
  by_cases hcj : c = j
  · subst hcj; simp
  · simp [hcj]

theorem witness_upright_threeQuarters_nonzeroField_tendsto_in_prob
    {δ : ℝ} (hδ : 0 < δ) :
    letI : IsFiniteMeasure
        ((deSitter4Measure 1).restrict (openInterval witnessUprightPast witnessTip)) :=
      isFiniteMeasure_deSitter4Measure_openInterval one_pos (by norm_num [witnessTip])
    letI : NeZero
        ((deSitter4Measure 1).restrict (openInterval witnessUprightPast witnessTip)) :=
      neZero_deSitter4Measure_openInterval one_pos (by norm_num [witnessTip])
        witness_upright_hypotheses.2.2
    Tendsto
      (fun ρ : ℝ≥0 =>
        (finiteVolumeLaw ρ
          ((deSitter4Measure 1).restrict (openInterval witnessUprightPast witnessTip))).real
          {s | δ ≤ |smearedSprinkledOperator4 (ρ : ℝ) ((ρ : ℝ) ^ (-(3 / 4 : ℝ)))
            witnessNonzeroField witnessTip s - (-(4 : ℝ))|})
      atTop (𝓝 0) := by
  have hx : witnessTip.1 < 0 := by norm_num [witnessTip]
  have hpx : witnessUprightPast ∈ chronologicalPast witnessTip := witness_upright_hypotheses.2.2
  have h := smearedSprinkledOperator4_threeQuarters_tendsto_in_prob one_pos hx hpx
    witnessNonzeroField_contDiff hδ
  have hψ : (fun q : PhysProof.EinsteinFromClausius.Coordinates =>
      witnessNonzeroField (event4ToCoordinates.symm q)) = fun q => 1 + (q 1) ^ 2 := by
    funext q
    unfold witnessNonzeroField
    have hsucc := event4ToCoordinates_succ (event4ToCoordinates.symm q) (0 : Fin 3)
    rw [event4ToCoordinates.apply_symm_apply] at hsucc
    change 1 + ((event4ToCoordinates.symm q).2 0) ^ 2 = 1 + (q (Fin.succ (0 : Fin 3))) ^ 2
    rw [← hsucc]
  have hbox : PhysProof.CurvedFieldConservation.covariantDalembertian (deSitter4Metric 1)
      (fun q => witnessNonzeroField (event4ToCoordinates.symm q))
      (event4ToCoordinates witnessTip) = 2 := by
    rw [hψ, covariantDalembertian_deSitter4Metric one_pos _ (by rwa [event4ToCoordinates_zero])]
    have h0 : PhysProof.CoordinateCurvature.pd (0 : Fin 4)
        (fun y : Fin 4 → ℝ => 1 + (y 1) ^ 2) = fun _ => 0 :=
      funext fun q => by rw [pd_one_add_coord_sq 1 0 q]; norm_num
    have h1 : PhysProof.CoordinateCurvature.pd (1 : Fin 4)
        (fun y : Fin 4 → ℝ => 1 + (y 1) ^ 2) = fun y : Fin 4 → ℝ => 2 * y 1 :=
      funext fun q => by rw [pd_one_add_coord_sq 1 1 q]; simp
    have h2 : PhysProof.CoordinateCurvature.pd (2 : Fin 4)
        (fun y : Fin 4 → ℝ => 1 + (y 1) ^ 2) = fun _ => 0 :=
      funext fun q => by rw [pd_one_add_coord_sq 1 2 q]; norm_num
    have h3 : PhysProof.CoordinateCurvature.pd (3 : Fin 4)
        (fun y : Fin 4 → ℝ => 1 + (y 1) ^ 2) = fun _ => 0 :=
      funext fun q => by rw [pd_one_add_coord_sq 1 3 q]; norm_num
    rw [Fin.sum_univ_three]
    change (1 * event4ToCoordinates witnessTip 0) ^ 2 *
        (-PhysProof.CoordinateCurvature.pd (0 : Fin 4)
            (PhysProof.CoordinateCurvature.pd (0 : Fin 4) (fun y : Fin 4 → ℝ => 1 + (y 1) ^ 2))
            (event4ToCoordinates witnessTip) +
          (PhysProof.CoordinateCurvature.pd (1 : Fin 4)
              (PhysProof.CoordinateCurvature.pd (1 : Fin 4) (fun y : Fin 4 → ℝ => 1 + (y 1) ^ 2))
              (event4ToCoordinates witnessTip) +
            PhysProof.CoordinateCurvature.pd (2 : Fin 4)
              (PhysProof.CoordinateCurvature.pd (2 : Fin 4) (fun y : Fin 4 → ℝ => 1 + (y 1) ^ 2))
              (event4ToCoordinates witnessTip) +
            PhysProof.CoordinateCurvature.pd (3 : Fin 4)
              (PhysProof.CoordinateCurvature.pd (3 : Fin 4) (fun y : Fin 4 → ℝ => 1 + (y 1) ^ 2))
              (event4ToCoordinates witnessTip))) +
        2 * 1 ^ 2 * event4ToCoordinates witnessTip 0 *
          PhysProof.CoordinateCurvature.pd (0 : Fin 4) (fun y : Fin 4 → ℝ => 1 + (y 1) ^ 2)
            (event4ToCoordinates witnessTip) = 2
    rw [h0, h1, h2, h3, pd_const_zero, pd_coord_linear, pd_const_zero, pd_const_zero,
      event4ToCoordinates_zero]
    simp [witnessTip]
  have hR : PhysProof.CoordinateCurvature.scalarCurvature (deSitter4Metric 1)
      (event4ToCoordinates witnessTip) = 12 * 1 ^ 2 :=
    scalarCurvature_deSitter4Metric one_pos (by rwa [event4ToCoordinates_zero])
  have hφx : witnessNonzeroField witnessTip = 1 := by
    simp [witnessNonzeroField, witnessTip]
  have hlim : PhysProof.CurvedFieldConservation.covariantDalembertian (deSitter4Metric 1)
        (fun q => witnessNonzeroField (event4ToCoordinates.symm q))
        (event4ToCoordinates witnessTip) -
      PhysProof.CoordinateCurvature.scalarCurvature (deSitter4Metric 1)
        (event4ToCoordinates witnessTip) / 2 * witnessNonzeroField witnessTip = -(4 : ℝ) := by
    rw [hbox, hR, hφx]; norm_num
  simpa only [hlim] using h

theorem witness_tilted_threeQuarters_const_one_tendsto_in_prob
    {δ : ℝ} (hδ : 0 < δ) :
    letI : IsFiniteMeasure
        ((deSitter4Measure 2).restrict (openInterval witnessTiltedPast witnessTip)) :=
      isFiniteMeasure_deSitter4Measure_openInterval (by norm_num) (by norm_num [witnessTip])
    letI : NeZero
        ((deSitter4Measure 2).restrict (openInterval witnessTiltedPast witnessTip)) :=
      neZero_deSitter4Measure_openInterval (by norm_num) (by norm_num [witnessTip])
        witness_tilted_hypotheses.2.2.1
    Tendsto
      (fun ρ : ℝ≥0 =>
        (finiteVolumeLaw ρ
          ((deSitter4Measure 2).restrict (openInterval witnessTiltedPast witnessTip))).real
          {s | δ ≤ |smearedSprinkledOperator4 (ρ : ℝ) ((ρ : ℝ) ^ (-(3 / 4 : ℝ)))
            (fun _ => (1 : ℝ)) witnessTip s - (-(24 : ℝ))|})
      atTop (𝓝 0) := by
  have h := smearedSprinkledOperator4_threeQuarters_const_one_tendsto_in_prob_neg_six_mul_sq
    (H := 2) (by norm_num) (by norm_num [witnessTip]) witness_tilted_hypotheses.2.2.1 hδ
  rw [show -(6 * (2 : ℝ) ^ 2) = -(24 : ℝ) by norm_num] at h
  exact h

assert_pure_kernel bd4SmearWeight
assert_pure_kernel natCountIn4
assert_pure_kernel smearedTipSum4
assert_pure_kernel smearedSprinkledOperator4
assert_pure_kernel smearedVarBound4
assert_pure_kernel witnessNonzeroField

assert_no_sorry bd4SmearWeight_one_values
assert_pure_kernel bd4SmearWeight_one_values
assert_statement_coupled bd4SmearWeight_one_values [bd4SmearWeight]

assert_no_sorry abs_bd4SmearWeight_le
assert_pure_kernel abs_bd4SmearWeight_le
assert_statement_coupled abs_bd4SmearWeight_le [bd4SmearWeight]

assert_no_sorry smearedSprinkledOperator4_one
assert_pure_kernel smearedSprinkledOperator4_one
assert_statement_coupled smearedSprinkledOperator4_one
  [smearedSprinkledOperator4, sprinkledOperator]

assert_no_sorry integral_poisson_bd4SmearWeight
assert_pure_kernel integral_poisson_bd4SmearWeight
assert_statement_coupled integral_poisson_bd4SmearWeight
  [bd4SmearWeight, poissonMeasure, layerKernel]

assert_no_sorry measurable_smearedSprinkledOperator4
assert_pure_kernel measurable_smearedSprinkledOperator4
assert_statement_coupled measurable_smearedSprinkledOperator4 [smearedSprinkledOperator4]

assert_no_sorry memLp_smearedSprinkledOperator4
assert_pure_kernel memLp_smearedSprinkledOperator4
assert_statement_coupled memLp_smearedSprinkledOperator4
  [smearedSprinkledOperator4, finiteVolumeLaw, deSitter4Measure, openInterval]

assert_no_sorry expected_smearedSprinkledOperator4_eq_unsmeared
assert_pure_kernel expected_smearedSprinkledOperator4_eq_unsmeared
assert_statement_coupled expected_smearedSprinkledOperator4_eq_unsmeared
  [smearedSprinkledOperator4, sprinkledOperator, finiteVolumeLaw, deSitter4Measure, openInterval]

assert_no_sorry variance_smearedSprinkledOperator4_le
assert_pure_kernel variance_smearedSprinkledOperator4_le
assert_statement_coupled variance_smearedSprinkledOperator4_le
  [smearedSprinkledOperator4, finiteVolumeLaw, deSitter4Measure, openInterval, smearedVarBound4]

assert_no_sorry smearedSprinkledOperator4_prob_dev_mean_le
assert_pure_kernel smearedSprinkledOperator4_prob_dev_mean_le
assert_statement_coupled smearedSprinkledOperator4_prob_dev_mean_le
  [smearedSprinkledOperator4, sprinkledOperator, finiteVolumeLaw, deSitter4Measure,
    openInterval, smearedVarBound4]

assert_no_sorry variance_smearedSprinkledOperator4_power_tendsto_zero
assert_pure_kernel variance_smearedSprinkledOperator4_power_tendsto_zero
assert_statement_coupled variance_smearedSprinkledOperator4_power_tendsto_zero
  [smearedSprinkledOperator4, finiteVolumeLaw, deSitter4Measure, openInterval]

assert_no_sorry expected_smearedSprinkledOperator4_power_tendsto
assert_pure_kernel expected_smearedSprinkledOperator4_power_tendsto
assert_statement_coupled expected_smearedSprinkledOperator4_power_tendsto
  [smearedSprinkledOperator4, finiteVolumeLaw, deSitter4Measure, openInterval,
    PhysProof.CurvedFieldConservation.covariantDalembertian,
    PhysProof.CoordinateCurvature.scalarCurvature, deSitter4Metric]

assert_no_sorry smearedSprinkledOperator4_power_L2_tendsto
assert_pure_kernel smearedSprinkledOperator4_power_L2_tendsto
assert_statement_coupled smearedSprinkledOperator4_power_L2_tendsto
  [smearedSprinkledOperator4, finiteVolumeLaw, deSitter4Measure, openInterval,
    PhysProof.CurvedFieldConservation.covariantDalembertian,
    PhysProof.CoordinateCurvature.scalarCurvature, deSitter4Metric]

assert_no_sorry smearedSprinkledOperator4_power_tendsto_in_prob
assert_pure_kernel smearedSprinkledOperator4_power_tendsto_in_prob
assert_statement_coupled smearedSprinkledOperator4_power_tendsto_in_prob
  [smearedSprinkledOperator4, finiteVolumeLaw, deSitter4Measure, openInterval,
    PhysProof.CurvedFieldConservation.covariantDalembertian,
    PhysProof.CoordinateCurvature.scalarCurvature, deSitter4Metric]

assert_no_sorry smearedSprinkledOperator4_threeQuarters_L2_tendsto
assert_pure_kernel smearedSprinkledOperator4_threeQuarters_L2_tendsto
assert_statement_coupled smearedSprinkledOperator4_threeQuarters_L2_tendsto
  [smearedSprinkledOperator4, finiteVolumeLaw, deSitter4Measure, openInterval,
    PhysProof.CurvedFieldConservation.covariantDalembertian,
    PhysProof.CoordinateCurvature.scalarCurvature, deSitter4Metric]

assert_no_sorry smearedSprinkledOperator4_threeQuarters_tendsto_in_prob
assert_pure_kernel smearedSprinkledOperator4_threeQuarters_tendsto_in_prob
assert_statement_coupled smearedSprinkledOperator4_threeQuarters_tendsto_in_prob
  [smearedSprinkledOperator4, finiteVolumeLaw, deSitter4Measure, openInterval,
    PhysProof.CurvedFieldConservation.covariantDalembertian,
    PhysProof.CoordinateCurvature.scalarCurvature, deSitter4Metric]

assert_no_sorry smearedSprinkledOperator4_threeQuarters_const_one_tendsto_in_prob
assert_pure_kernel smearedSprinkledOperator4_threeQuarters_const_one_tendsto_in_prob
assert_statement_coupled smearedSprinkledOperator4_threeQuarters_const_one_tendsto_in_prob
  [smearedSprinkledOperator4, finiteVolumeLaw, deSitter4Measure, openInterval,
    PhysProof.CoordinateCurvature.scalarCurvature, deSitter4Metric]

assert_no_sorry smearedSprinkledOperator4_threeQuarters_const_one_tendsto_in_prob_neg_six_mul_sq
assert_pure_kernel smearedSprinkledOperator4_threeQuarters_const_one_tendsto_in_prob_neg_six_mul_sq
assert_statement_coupled
  smearedSprinkledOperator4_threeQuarters_const_one_tendsto_in_prob_neg_six_mul_sq
  [smearedSprinkledOperator4, finiteVolumeLaw, deSitter4Measure, openInterval]

assert_no_sorry smearedSprinkledOperator4_power_ae_tendsto_dyadic
assert_pure_kernel smearedSprinkledOperator4_power_ae_tendsto_dyadic
assert_statement_coupled smearedSprinkledOperator4_power_ae_tendsto_dyadic
  [smearedSprinkledOperator4, finiteVolumeLaw, deSitter4Measure, openInterval,
    PhysProof.CurvedFieldConservation.covariantDalembertian,
    PhysProof.CoordinateCurvature.scalarCurvature, deSitter4Metric]

assert_no_sorry smearedSprinkledOperator4_threeQuarters_const_one_ae_tendsto_dyadic
assert_pure_kernel smearedSprinkledOperator4_threeQuarters_const_one_ae_tendsto_dyadic
assert_statement_coupled smearedSprinkledOperator4_threeQuarters_const_one_ae_tendsto_dyadic
  [smearedSprinkledOperator4, finiteVolumeLaw, deSitter4Measure, openInterval]

assert_no_sorry unsmeared_sprinkledOperator_const_one_abs_sub_ge
assert_pure_kernel unsmeared_sprinkledOperator_const_one_abs_sub_ge
assert_statement_coupled unsmeared_sprinkledOperator_const_one_abs_sub_ge [sprinkledOperator]

assert_no_sorry unsmeared_sprinkledOperator_const_one_prob_dev_eq_one
assert_pure_kernel unsmeared_sprinkledOperator_const_one_prob_dev_eq_one
assert_statement_coupled unsmeared_sprinkledOperator_const_one_prob_dev_eq_one
  [sprinkledOperator, finiteVolumeLaw, deSitter4Measure, openInterval,
    PhysProof.CoordinateCurvature.scalarCurvature, deSitter4Metric]

assert_no_sorry oversmeared_inv_density_biased_prob_dev_tendsto_one
assert_pure_kernel oversmeared_inv_density_biased_prob_dev_tendsto_one
assert_statement_coupled oversmeared_inv_density_biased_prob_dev_tendsto_one
  [smearedSprinkledOperator4, finiteVolumeLaw, deSitter4Measure, openInterval,
    witnessUprightPast, witnessTip, bdElementCoefficient]

assert_no_sorry witnessNonzeroField_contDiff
assert_pure_kernel witnessNonzeroField_contDiff
assert_statement_coupled witnessNonzeroField_contDiff [witnessNonzeroField]

assert_no_sorry witness_upright_threeQuarters_nonzeroField_tendsto_in_prob
assert_pure_kernel witness_upright_threeQuarters_nonzeroField_tendsto_in_prob
assert_statement_coupled witness_upright_threeQuarters_nonzeroField_tendsto_in_prob
  [smearedSprinkledOperator4, finiteVolumeLaw, deSitter4Measure, openInterval,
    witnessUprightPast, witnessTip, witnessNonzeroField]

assert_no_sorry witness_tilted_threeQuarters_const_one_tendsto_in_prob
assert_pure_kernel witness_tilted_threeQuarters_const_one_tendsto_in_prob
assert_statement_coupled witness_tilted_threeQuarters_const_one_tendsto_in_prob
  [smearedSprinkledOperator4, finiteVolumeLaw, deSitter4Measure, openInterval,
    witnessTiltedPast, witnessTip]

end PhysProof.Pregeometry.DeSitterFourDimensionalSingleSet
