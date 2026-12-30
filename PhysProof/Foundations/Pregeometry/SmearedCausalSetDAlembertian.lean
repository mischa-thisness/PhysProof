import PhysProof.Foundations.Pregeometry.BenincasaDowkerTwoDimensionalDAlembertian
import PhysProof.Foundations.Pregeometry.PoissonSpatialFiniteIndependence
import PhysProof.Foundations.Pregeometry.BenincasaDowkerFourDimensionalSprinkling
import Mathlib.Probability.Moments.Variance
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Util.AssertNoSorry
import PhysProof.Util.AssertPureKernel

/-! Sorkin smeared 2D d'Alembertian — Blow-up, invariance, and single-set convergence. -/

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped unitInterval ENNReal NNReal Nat Topology

namespace PhysProof.Pregeometry.SmearedCausalSetDAlembertian

open MyrheimMeyerTwoDimensional MyrheimMeyerDiamondTransport
open MyrheimMeyerDiamondTransport.Diamond
open MyrheimMeyerPoisson
open BenincasaDowkerTwoDimensionalIntegrals
open BenincasaDowkerTwoDimensionalLimit
open BenincasaDowkerTwoDimensionalDAlembertian
open BenincasaDowkerFourDimensional
open PoissonSpatial

def sorkinWeight (ε : ℝ) (n : ℕ) : ℝ :=
  binomWeight n 0 ε - 2 * binomWeight n 1 ε + binomWeight n 2 ε

def smearingParam (density : ℝ≥0) (scale : ℝ) : ℝ :=
  ((density : ℝ) * scale ^ 2)⁻¹

def effectiveDensity (scale : ℝ) : ℝ≥0 :=
  ⟨(scale ^ 2)⁻¹, by positivity⟩

def sorkinScale (α : ℝ) (density : ℝ≥0) : ℝ :=
  (density : ℝ) ^ (-α)

def weightedTipSum (D : Diamond) (w : ℕ → ℝ) (phi : Event → ℝ) (S : Finset Event) : ℝ :=
  let S' := insert D.future S
  letI : CausalSet (SprinkledPoint S') := sprinkledPointCausalSet S'
  letI : DecidableEq (SprinkledPoint S') := Classical.decEq _
  letI : Fintype (SprinkledPoint S') := sprinkledPointFintype S'
  letI : DecidableLE (SprinkledPoint S') := Classical.decRel _
  let q : SprinkledPoint S' := ⟨D.future, Finset.mem_insert_self _ _⟩
  Finset.univ.sum fun y : SprinkledPoint S' =>
    if y ≤ q ∧ y ≠ q then w (openCausalInterval y q).card * phi y.val else 0

def smearedTipSum (D : Diamond) (ε : ℝ) (phi : Event → ℝ)
    (ω : ℕ × (ℕ → Event)) : ℝ :=
  weightedTipSum D (sorkinWeight ε) phi (sprinkledFinset ω)

def smearedDAlembertian2d (D : Diamond) (density : ℝ≥0) (scale : ℝ) (phi : Event → ℝ)
    (ω : ℕ × (ℕ → Event)) : ℝ :=
  (2 / scale ^ 2) * (-phi D.future +
    2 * smearingParam density scale *
      smearedTipSum D (smearingParam density scale) phi ω)

def smearedVarBound (V M scale : ℝ) (density : ℝ≥0) : ℝ :=
  12845056 * M ^ 2 * (1 + Real.log (1 + V / (4 * scale ^ 2))) ^ 2 /
    ((density : ℝ) * scale ^ 6)

private theorem choose_two_succ_mul_two (n : ℕ) : Nat.choose (n + 1) 2 * 2 = (n + 1) * n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [Nat.choose_succ_succ, Nat.choose_one_right, add_mul, ih]
    ring

private theorem descFactorial_mul_fact (j m : ℕ) :
    Nat.descFactorial (j + m) m * j.factorial = (j + m).factorial := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show j + (m + 1) = (j + m) + 1 by omega, Nat.succ_descFactorial_succ, mul_assoc, ih,
      Nat.factorial_succ]

theorem sorkinWeight_one_zero : sorkinWeight 1 0 = 1 := by
  simp [sorkinWeight, binomWeight]

theorem sorkinWeight_one_one : sorkinWeight 1 1 = -2 := by
  norm_num [sorkinWeight, binomWeight]

theorem sorkinWeight_one_two : sorkinWeight 1 2 = 1 := by
  norm_num [sorkinWeight, binomWeight]

theorem sorkinWeight_one_ge_three (n : ℕ) : sorkinWeight 1 (n + 3) = 0 := by
  unfold sorkinWeight binomWeight
  have h0 : 0 ≤ n + 3 := Nat.zero_le _
  have h1 : 1 ≤ n + 3 := by omega
  have h2 : 2 ≤ n + 3 := by omega
  rw [ite_eq_left h0, ite_eq_left h1, ite_eq_left h2]
  simp only [sub_self, zero_pow (by omega : n + 3 - 0 ≠ 0),
    zero_pow (by omega : n + 3 - 1 ≠ 0), zero_pow (by omega : n + 3 - 2 ≠ 0), mul_zero]
  ring

theorem sorkinWeight_eq_sorkin_form {ε : ℝ} (hε : 1 - ε ≠ 0) (n : ℕ) :
    sorkinWeight ε n = (1 - ε) ^ n *
      (1 - 2 * (n : ℝ) * (ε / (1 - ε)) +
        ((n : ℝ) * ((n : ℝ) - 1) / 2) * (ε / (1 - ε)) ^ 2) := by
  rcases n with _ | _ | k
  · simp [sorkinWeight, binomWeight]
  · simp only [sorkinWeight, binomWeight, Nat.zero_le, ↓reduceIte, le_refl,
      show ¬ (2 : ℕ) ≤ 1 by omega, Nat.choose_zero_right, Nat.choose_one_right,
      Nat.cast_one, pow_zero, pow_one, Nat.sub_zero, Nat.sub_self, one_mul, mul_one, add_zero]
    field_simp [hε]
    ring
  · unfold sorkinWeight binomWeight
    have h0 : 0 ≤ k + 2 := Nat.zero_le _
    have h1 : 1 ≤ k + 2 := by omega
    have h2 : 2 ≤ k + 2 := by omega
    rw [ite_eq_left h0, ite_eq_left h1, ite_eq_left h2]
    have hchoose2 : (Nat.choose (k + 2) 2 : ℝ) =
        ((k + 2 : ℕ) : ℝ) * (((k + 2 : ℕ) : ℝ) - 1) / 2 := by
      have hcast : (Nat.choose (k + 2) 2 : ℝ) * 2 = ((k + 2 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) := by
        exact_mod_cast choose_two_succ_mul_two (k + 1)
      push_cast at hcast ⊢
      linarith
    have hs1 : k + 1 + 1 - 1 = k + 1 := by omega
    have hs2 : k + 1 + 1 - 2 = k := by omega
    have hpow1 : (1 - ε) ^ (k + 1) = (1 - ε) * (1 - ε) ^ k := by ring
    have hpow2 : (1 - ε) ^ (k + 1 + 1) = (1 - ε) ^ 2 * (1 - ε) ^ k := by ring
    simp only [Nat.choose_zero_right, Nat.choose_one_right, Nat.cast_one, pow_zero, pow_one,
      one_mul, Nat.sub_zero, hs1, hs2]
    rw [hchoose2, hpow2, hpow1]
    field_simp [hε]

theorem abs_sorkinWeight_le {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (n : ℕ) :
    |sorkinWeight ε n| ≤ 2 := by
  have hb0 := binomWeight_nonneg (m := n) (k := 0) hε0 hε1
  have hb1 := binomWeight_nonneg (m := n) (k := 1) hε0 hε1
  have hb2 := binomWeight_nonneg (m := n) (k := 2) hε0 hε1
  have hsum : binomWeight n 0 ε + binomWeight n 1 ε + binomWeight n 2 ε ≤ 1 := by
    have hbin : ∑ j ∈ Finset.range (n + 1), binomWeight n j ε = 1 := by
      have h1 := add_pow ε (1 - ε) n
      rw [add_sub_cancel, one_pow] at h1
      rw [h1]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      unfold binomWeight
      rw [ite_eq_left hjn]
      ring
    have hsub : (Finset.range 3 ∩ Finset.range (n + 1)) ⊆ Finset.range (n + 1) :=
      Finset.inter_subset_right
    have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := fun j => binomWeight n j ε) hsub
      fun j _ _ => binomWeight_nonneg hε0 hε1
    rw [hbin] at hle
    have h3 : ∑ j ∈ Finset.range 3, binomWeight n j ε =
        ∑ j ∈ Finset.range 3 ∩ Finset.range (n + 1), binomWeight n j ε := by
      symm
      refine Finset.sum_subset Finset.inter_subset_left fun j hj hnot => ?_
      have hgt : n < j := by
        simp only [Finset.mem_inter, Finset.mem_range] at hj hnot
        omega
      simp [binomWeight, not_le.mpr hgt]
    rw [← h3, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at hle
    exact hle
  unfold sorkinWeight
  rw [abs_le]
  constructor <;> linarith

theorem weightedTipSum_eq_finset_sum [DecidableRel Precedes]
    (D : Diamond) (w : ℕ → ℝ) (phi : Event → ℝ) (S : Finset Event) :
    weightedTipSum D w phi S =
      ∑ y ∈ insert D.future S,
        if Precedes y D.future ∧ y ≠ D.future then
          w ((insert D.future S).filter
            (fun z => z ≠ y ∧ z ≠ D.future ∧ Precedes y z ∧ Precedes z D.future)).card * phi y
        else 0 := by
  let S' := insert D.future S
  let : CausalSet (SprinkledPoint S') := sprinkledPointCausalSet S'
  let : DecidableEq (SprinkledPoint S') := Classical.decEq _
  let : Fintype (SprinkledPoint S') := sprinkledPointFintype S'
  let : DecidableLE (SprinkledPoint S') := Classical.decRel _
  let q : SprinkledPoint S' := ⟨D.future, Finset.mem_insert_self _ _⟩
  unfold weightedTipSum
  have hopen : ∀ y : SprinkledPoint S',
      (openCausalInterval y q).card =
        (S'.filter (fun z => z ≠ y.val ∧ z ≠ D.future ∧
          Precedes y.val z ∧ Precedes z D.future)).card := by
    intro y
    apply Finset.card_bij (fun z _ => z.val)
    · intro z hz
      simp only [openCausalInterval, causalInterval, Finset.mem_filter, Finset.mem_Icc] at hz
      rcases hz with ⟨⟨hyz, hzq⟩, hzy, hzqne⟩
      refine Finset.mem_filter.mpr ⟨z.mem, ?_, ?_, hyz, hzq⟩
      · intro h; exact hzy (SprinkledPoint.ext h)
      · intro h; exact hzqne (SprinkledPoint.ext h)
    · intro z₁ _ z₂ _ h; exact SprinkledPoint.ext h
    · intro e he
      rcases Finset.mem_filter.mp he with ⟨heS, hey, heq, hye, heq'⟩
      refine ⟨⟨e, heS⟩, ?_, rfl⟩
      simp only [openCausalInterval, causalInterval, Finset.mem_filter, Finset.mem_Icc]
      refine ⟨⟨hye, heq'⟩, ?_, ?_⟩
      · intro h; exact hey (congrArg SprinkledPoint.val h)
      · intro h; exact heq (congrArg SprinkledPoint.val h)
  have hterm : ∀ y : SprinkledPoint S',
      (if y ≤ q ∧ y ≠ q then w (openCausalInterval y q).card * phi y.val else 0) =
      (if Precedes y.val D.future ∧ y.val ≠ D.future then
        w (S'.filter (fun z => z ≠ y.val ∧ z ≠ D.future ∧
          Precedes y.val z ∧ Precedes z D.future)).card * phi y.val
      else 0) := by
    intro y
    have hle_iff : y ≤ q ↔ Precedes y.val D.future := Iff.rfl
    have hne_iff : y ≠ q ↔ y.val ≠ D.future :=
      ⟨fun h he => h (SprinkledPoint.ext he), fun h he => h (congrArg SprinkledPoint.val he)⟩
    by_cases hyq : Precedes y.val D.future ∧ y.val ≠ D.future
    · have hyq' : y ≤ q ∧ y ≠ q := ⟨hle_iff.mpr hyq.1, hne_iff.mpr hyq.2⟩
      rw [ite_eq_left hyq', ite_eq_left hyq, hopen y]
    · have hyq' : ¬ (y ≤ q ∧ y ≠ q) := fun h => hyq ⟨hle_iff.mp h.1, hne_iff.mp h.2⟩
      rw [ite_eq_right hyq', ite_eq_right hyq]
  have hsum :
      (∑ y : SprinkledPoint S',
        if y ≤ q ∧ y ≠ q then w (openCausalInterval y q).card * phi y.val else 0) =
      ∑ y : SprinkledPoint S',
        (fun e =>
          if Precedes e D.future ∧ e ≠ D.future then
            w (S'.filter (fun z => z ≠ e ∧ z ≠ D.future ∧
              Precedes e z ∧ Precedes z D.future)).card * phi e
          else 0) y.val := by
    apply Finset.sum_congr rfl
    intro y _
    convert hterm y
  rw [hsum]
  apply Finset.sum_bij (fun y _ => y.val)
  · intro y _; exact y.mem
  · intro y₁ _ y₂ _ h; exact SprinkledPoint.ext h
  · intro e he; exact ⟨⟨e, he⟩, Finset.mem_univ _, rfl⟩
  · intro _ _; rfl

theorem weightedTipSum_sorkinWeight_one (D : Diamond) (phi : Event → ℝ) (S : Finset Event) :
    2 * weightedTipSum D (sorkinWeight 1) phi S =
      2 * tipLayerSum D 0 phi S - 4 * tipLayerSum D 1 phi S + 2 * tipLayerSum D 2 phi S := by
  classical
  rw [weightedTipSum_eq_finset_sum, tipLayerSum_eq_finset_sum, tipLayerSum_eq_finset_sum,
    tipLayerSum_eq_finset_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  by_cases hy : Precedes y D.future ∧ y ≠ D.future
  · rcases hy with ⟨hprec, hne⟩
    simp only [hprec, hne, ne_eq, not_false_eq_true, and_self, ↓reduceIte]
    set k := ((insert D.future S).filter
      (fun z => z ≠ y ∧ z ≠ D.future ∧ Precedes y z ∧ Precedes z D.future)).card
    rcases k with _ | _ | _ | m
    · simp [sorkinWeight_one_zero]
    · simp [sorkinWeight_one_one]; ring
    · simp [sorkinWeight_one_two]
    · rw [sorkinWeight_one_ge_three m]
      have h0 : m + 3 ≠ 0 := by omega
      have h1 : m + 3 ≠ 1 := by omega
      have h2 : m + 3 ≠ 2 := by omega
      simp only [h0, h1, h2, ↓reduceIte, zero_mul, mul_zero, sub_zero, add_zero]
  · simp [hy]

theorem smearedDAlembertian2d_eq_unsmeared_at_cutoff (D : Diamond) (density : ℝ≥0)
    {scale : ℝ} (hscale : 0 < scale) (hcut : (density : ℝ) * scale ^ 2 = 1)
    (phi : Event → ℝ) (ω : ℕ × (ℕ → Event)) :
    smearedDAlembertian2d D density scale phi ω = discreteDAlembertian2d D density phi ω := by
  unfold smearedDAlembertian2d smearedTipSum smearingParam discreteDAlembertian2d
    dalembertianLayerSum
  rw [hcut, inv_one, mul_one, weightedTipSum_sorkinWeight_one]
  have hsne : scale ^ 2 ≠ 0 := by positivity
  have hρ : 2 / scale ^ 2 = 2 * (density : ℝ) := by
    rw [div_eq_iff hsne]
    linarith
  rw [hρ]
  ring

private theorem tipLayerSum_const_eq_nat (D : Diamond) (k : ℕ) (c : ℝ) (S : Finset Event) :
    ∃ n : ℕ, tipLayerSum D k (fun _ => c) S = (n : ℝ) * c := by
  classical
  rw [tipLayerSum_eq_finset_sum]
  refine ⟨((insert D.future S).filter (fun y =>
    Precedes y D.future ∧ y ≠ D.future ∧
      ((insert D.future S).filter
        (fun z => z ≠ y ∧ z ≠ D.future ∧ Precedes y z ∧ Precedes z D.future)).card = k)).card, ?_⟩
  rw [Finset.card_filter, Nat.cast_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun y _ => ?_
  by_cases h1 : Precedes y D.future ∧ y ≠ D.future
  · by_cases h2 : ((insert D.future S).filter
        (fun z => z ≠ y ∧ z ≠ D.future ∧ Precedes y z ∧ Precedes z D.future)).card = k
    · simp [h1, h2]
    · simp [h1, h2]
  · have h1' : ¬ (Precedes y D.future ∧ y ≠ D.future ∧
        ((insert D.future S).filter
          (fun z => z ≠ y ∧ z ≠ D.future ∧ Precedes y z ∧ Precedes z D.future)).card = k) :=
      fun h => h1 ⟨h.1, h.2.1⟩
    simp [h1, h1']

theorem discreteDAlembertian2d_const_parity (D : Diamond) (density : ℝ≥0) (c : ℝ)
    (ω : ℕ × (ℕ → Event)) :
    ∃ m : ℤ, discreteDAlembertian2d D density (fun _ => c) ω =
      2 * (density : ℝ) * c * ((2 * m - 1 : ℤ) : ℝ) := by
  obtain ⟨n₀, hn₀⟩ := tipLayerSum_const_eq_nat D 0 c (sprinkledFinset ω)
  obtain ⟨n₁, hn₁⟩ := tipLayerSum_const_eq_nat D 1 c (sprinkledFinset ω)
  obtain ⟨n₂, hn₂⟩ := tipLayerSum_const_eq_nat D 2 c (sprinkledFinset ω)
  refine ⟨(n₀ : ℤ) - 2 * (n₁ : ℤ) + (n₂ : ℤ), ?_⟩
  unfold discreteDAlembertian2d dalembertianLayerSum
  rw [hn₀, hn₁, hn₂]
  push_cast
  ring

theorem abs_discreteDAlembertian2d_const_ge (D : Diamond) (density : ℝ≥0) (c : ℝ)
    (ω : ℕ × (ℕ → Event)) :
    2 * (density : ℝ) * |c| ≤ |discreteDAlembertian2d D density (fun _ => c) ω| := by
  obtain ⟨m, hm⟩ := discreteDAlembertian2d_const_parity D density c ω
  rw [hm, abs_mul, abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2),
    abs_of_nonneg density.coe_nonneg]
  have hodd : 2 * m - 1 ≠ 0 := by omega
  have habs_int : (1 : ℤ) ≤ |2 * m - 1| := Int.one_le_abs hodd
  have habs_real : (1 : ℝ) ≤ |((2 * m - 1 : ℤ) : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast habs_int
  have hnn : 0 ≤ 2 * (density : ℝ) * |c| := by positivity
  nlinarith

private theorem continuous_bound_on_diamond_abs (D : Diamond)
    {phi : Event → ℝ} (hphi : Continuous phi) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ p ∈ D.region, |phi p| ≤ M := by
  have hcont : Continuous (fun p : NullPoint => phi (D.event p)) :=
    hphi.comp ((continuous_const.add D.linearPart.toContinuousLinearEquiv.continuous).comp
      ((continuous_subtypeVal.comp continuous_fst).prodMk
        (continuous_subtypeVal.comp continuous_snd)))
  obtain ⟨C, hC⟩ := (isCompact_univ (X := NullPoint)).exists_bound_of_continuousOn
    hcont.continuousOn
  refine ⟨max C 0, le_max_right _ _, fun p hp => ?_⟩
  rw [← D.range_event] at hp
  rcases hp with ⟨q, rfl⟩
  have hq : |phi (D.event q)| ≤ C := by
    simpa [Real.norm_eq_abs] using hC q (Set.mem_univ q)
  exact hq.trans (le_max_left C 0)

private theorem norm_weightedTipSum_le (D : Diamond) (w : ℕ → ℝ) (W : ℝ) (hW : 0 ≤ W)
    (hw : ∀ n, |w n| ≤ W) (phi : Event → ℝ) (M : ℝ) (hM : 0 ≤ M)
    (hbound : ∀ p ∈ D.region, |phi p| ≤ M) (S : Finset Event)
    (hS : ∀ p ∈ S, p ∈ D.region) :
    ‖weightedTipSum D w phi S‖ ≤ W * M * (S.card : ℝ) := by
  classical
  rw [weightedTipSum_eq_finset_sum]
  have hdecomp : insert D.future S = insert D.future (S.erase D.future) := by
    ext z; by_cases hz : z = D.future <;> simp [hz]
  rw [hdecomp, Finset.sum_insert (Finset.notMem_erase D.future S)]
  simp only [ne_eq, not_true_eq_false, and_false, ↓reduceIte, zero_add]
  calc
    ‖∑ y ∈ S.erase D.future,
        if Precedes y D.future ∧ y ≠ D.future then
          w ((insert D.future (S.erase D.future)).filter
            (fun z => z ≠ y ∧ z ≠ D.future ∧ Precedes y z ∧ Precedes z D.future)).card * phi y
        else 0‖
        ≤ ∑ y ∈ S.erase D.future,
            ‖if Precedes y D.future ∧ y ≠ D.future then
              w ((insert D.future (S.erase D.future)).filter
                (fun z => z ≠ y ∧ z ≠ D.future ∧ Precedes y z ∧ Precedes z D.future)).card * phi y
            else 0‖ := norm_sum_le _ _
    _ ≤ ∑ _y ∈ S.erase D.future, W * M := by
          apply Finset.sum_le_sum
          intro y hy
          have hyS : y ∈ S := Finset.mem_of_mem_erase hy
          split_ifs
          · rw [Real.norm_eq_abs, abs_mul]
            exact mul_le_mul (hw _) (hbound y (hS y hyS)) (abs_nonneg _) hW
          · rw [norm_zero]; positivity
    _ = ((S.erase D.future).card : ℝ) * (W * M) := by simp [nsmul_eq_mul]
    _ ≤ (S.card : ℝ) * (W * M) := by
          have hcard : ((S.erase D.future).card : ℝ) ≤ (S.card : ℝ) := by
            exact_mod_cast Finset.card_erase_le
          exact mul_le_mul_of_nonneg_right hcard (mul_nonneg hW hM)
    _ = W * M * (S.card : ℝ) := by ring

private theorem memLp_two_of_linear_count_bound (D : Diamond) (r : ℝ≥0)
    {f : ℕ × (ℕ → Event) → ℝ} (hf : Measurable f) (A B : ℝ)
    (hbd : ∀ᵐ ω ∂poissonLaw D r, |f ω| ≤ A + B * (ω.1 : ℝ)) :
    MemLp f 2 (poissonLaw D r) := by
  rw [memLp_two_iff_integrable_sq hf.aestronglyMeasurable]
  have hdom : Integrable (fun ω : ℕ × (ℕ → Event) => 2 * A ^ 2 + 2 * B ^ 2 * (ω.1 : ℝ) ^ 2)
      (poissonLaw D r) :=
    (integrable_const (2 * A ^ 2)).add
      (((integrable_size_square r).const_mul (2 * B ^ 2)).comp_fst
        (PoissonSpatial.placementLaw D.law))
  refine hdom.mono' (hf.pow_const 2).aestronglyMeasurable ?_
  filter_upwards [hbd] with ω hω
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  have h1 : (f ω) ^ 2 ≤ (A + B * (ω.1 : ℝ)) ^ 2 := by
    rw [← sq_abs (f ω)]
    exact sq_le_sq' (by linarith [abs_nonneg (f ω)]) hω
  have h2 : (A + B * (ω.1 : ℝ)) ^ 2 ≤ 2 * A ^ 2 + 2 * B ^ 2 * (ω.1 : ℝ) ^ 2 := by
    nlinarith [sq_nonneg (A - B * (ω.1 : ℝ))]
  exact h1.trans h2

theorem memLp_discreteDAlembertian2d (D : Diamond) (density : ℝ≥0)
    {phi : Event → ℝ} (hphi : Continuous phi) :
    MemLp (discreteDAlembertian2d D density phi) 2 (poissonLaw D (intensity D density)) := by
  obtain ⟨M, hM, hbound⟩ := continuous_bound_on_diamond_abs D hphi
  have htip : ∀ (k : ℕ) (S : Finset Event), (∀ p ∈ S, p ∈ D.region) →
      |tipLayerSum D k phi S| ≤ M * (S.card : ℝ) := by
    intro k S hS
    have hweq : tipLayerSum D k phi S =
        weightedTipSum D (fun n => if n = k then 1 else 0) phi S := by
      classical
      rw [tipLayerSum_eq_finset_sum, weightedTipSum_eq_finset_sum]
    rw [hweq]
    have hw : ∀ n : ℕ, |(if n = k then (1 : ℝ) else 0)| ≤ 1 := fun n => by
      split_ifs <;> norm_num
    simpa [Real.norm_eq_abs] using norm_weightedTipSum_le D _ 1 zero_le_one hw phi M hM hbound S hS
  refine memLp_two_of_linear_count_bound D (intensity D density)
    (measurable_discreteDAlembertian2d D density hphi)
    (2 * (density : ℝ) * |phi D.future|) (16 * (density : ℝ) * M) ?_
  filter_upwards [sprinkledFinset_subset_region_ae D (intensity D density)] with ω hω
  have hS : ∀ p ∈ sprinkledFinset ω, p ∈ D.region := fun p hp => hω ⟨p, hp⟩
  have hcard : ((sprinkledFinset ω).card : ℝ) ≤ (ω.1 : ℝ) := by
    exact_mod_cast sprinkledFinset_card_le ω
  have h0 : |dalembertianLayerSum D 0 phi ω| ≤ M * (ω.1 : ℝ) :=
    (htip 0 _ hS).trans (mul_le_mul_of_nonneg_left hcard hM)
  have h1 : |dalembertianLayerSum D 1 phi ω| ≤ M * (ω.1 : ℝ) :=
    (htip 1 _ hS).trans (mul_le_mul_of_nonneg_left hcard hM)
  have h2 : |dalembertianLayerSum D 2 phi ω| ≤ M * (ω.1 : ℝ) :=
    (htip 2 _ hS).trans (mul_le_mul_of_nonneg_left hcard hM)
  unfold discreteDAlembertian2d
  rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * (density : ℝ))]
  have htri : |-phi D.future + 2 * dalembertianLayerSum D 0 phi ω -
      4 * dalembertianLayerSum D 1 phi ω + 2 * dalembertianLayerSum D 2 phi ω| ≤
      |phi D.future| + 8 * M * (ω.1 : ℝ) := by
    have hsub := abs_add_le (-phi D.future + 2 * dalembertianLayerSum D 0 phi ω -
      4 * dalembertianLayerSum D 1 phi ω) (2 * dalembertianLayerSum D 2 phi ω)
    have hsub2 := abs_sub (-phi D.future + 2 * dalembertianLayerSum D 0 phi ω)
      (4 * dalembertianLayerSum D 1 phi ω)
    have hsub3 := abs_add_le (-phi D.future) (2 * dalembertianLayerSum D 0 phi ω)
    rw [abs_neg, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at hsub3
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)] at hsub2
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at hsub
    linarith
  have := mul_le_mul_of_nonneg_left htri (by positivity : (0 : ℝ) ≤ 2 * (density : ℝ))
  linarith

theorem variance_discreteDAlembertian2d_const_ge_sq (D : Diamond) {density : ℝ≥0}
    (hρV : 1 ≤ (density : ℝ) * (volume : Measure Event).real D.region) (c : ℝ) :
    (32 / 9 : ℝ) * c ^ 2 * (density : ℝ) ^ 2 ≤
      Var[discreteDAlembertian2d D density (fun _ => c);
        poissonLaw D (intensity D density)] := by
  have hmem := memLp_discreteDAlembertian2d D density (phi := fun _ => c) continuous_const
  rw [variance_eq_sub hmem]
  simp only [Pi.pow_apply]
  have hsq_ge : 4 * c ^ 2 * (density : ℝ) ^ 2 ≤
      ∫ ω, (discreteDAlembertian2d D density (fun _ => c) ω) ^ 2
        ∂poissonLaw D (intensity D density) := by
    calc
      4 * c ^ 2 * (density : ℝ) ^ 2
          = ∫ _ω, (4 * c ^ 2 * (density : ℝ) ^ 2) ∂poissonLaw D (intensity D density) := by
            simp [integral_const]
      _ ≤ ∫ ω, (discreteDAlembertian2d D density (fun _ => c) ω) ^ 2
            ∂poissonLaw D (intensity D density) := by
            refine integral_mono (integrable_const _) (hmem.integrable_sq) fun ω => ?_
            have habs := abs_discreteDAlembertian2d_const_ge D density c ω
            have h1 : (2 * (density : ℝ) * |c|) ^ 2 ≤
                |discreteDAlembertian2d D density (fun _ => c) ω| ^ 2 := by
              rw [sq, sq]
              exact mul_self_le_mul_self (by positivity) habs
            rw [sq_abs] at h1
            have h2 : (2 * (density : ℝ) * |c|) ^ 2 = 4 * c ^ 2 * (density : ℝ) ^ 2 := by
              rw [mul_pow, mul_pow, sq_abs]; ring
            linarith
  rw [expected_discreteDAlembertian2d_const D density c]
  set r : ℝ := (density : ℝ) * (volume : Measure Event).real D.region
  have hrm1_nn : 0 ≤ (r - 1) * Real.exp (-r) :=
    mul_nonneg (sub_nonneg.mpr hρV) (Real.exp_pos _).le
  have hrm1_le : (r - 1) * Real.exp (-r) ≤ 1 / 3 := by
    have h1 : r - 1 ≤ Real.exp (r - 2) := by linarith [Real.add_one_le_exp (r - 2)]
    have h2 : (r - 1) * Real.exp (-r) ≤ Real.exp (-2) := by
      have hmul := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-r)).le
      have hexp : Real.exp (r - 2) * Real.exp (-r) = Real.exp (-2) := by
        rw [← Real.exp_add]; congr 1; ring
      linarith
    have h3 : (3 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
    have h4 : Real.exp (-2) ≤ 1 / 3 := by
      rw [Real.exp_neg, ← one_div]
      exact one_div_le_one_div_of_le (by norm_num) h3
    exact h2.trans h4
  have hsq_mean : (2 * (density : ℝ) * c * ((r - 1) * Real.exp (-r))) ^ 2 ≤
      (4 / 9 : ℝ) * c ^ 2 * (density : ℝ) ^ 2 := by
    have hfac : ((r - 1) * Real.exp (-r)) ^ 2 ≤ 1 / 9 := by nlinarith
    have hrew : (2 * (density : ℝ) * c * ((r - 1) * Real.exp (-r))) ^ 2 =
        4 * c ^ 2 * (density : ℝ) ^ 2 * ((r - 1) * Real.exp (-r)) ^ 2 := by ring
    rw [hrew]
    have hnn : 0 ≤ 4 * c ^ 2 * (density : ℝ) ^ 2 := by positivity
    nlinarith
  linarith

theorem variance_discreteDAlembertian2d_const_ge_linear (D : Diamond) {density : ℝ≥0}
    (hρV : 1 ≤ (density : ℝ) * (volume : Measure Event).real D.region) (c : ℝ) :
    (32 / 9 : ℝ) * c ^ 2 * (density : ℝ) ≤
      (volume : Measure Event).real D.region *
        Var[discreteDAlembertian2d D density (fun _ => c);
          poissonLaw D (intensity D density)] := by
  have hV : 0 < (volume : Measure Event).real D.region := region_volume_real_pos D
  have hsq := variance_discreteDAlembertian2d_const_ge_sq D hρV c
  have hmul := mul_le_mul_of_nonneg_left hsq hV.le
  have hlin : (32 / 9 : ℝ) * c ^ 2 * (density : ℝ) ≤
      (volume : Measure Event).real D.region * ((32 / 9 : ℝ) * c ^ 2 * (density : ℝ) ^ 2) := by
    have h1 : 1 * ((32 / 9 : ℝ) * c ^ 2 * (density : ℝ)) ≤
        ((density : ℝ) * (volume : Measure Event).real D.region) *
          ((32 / 9 : ℝ) * c ^ 2 * (density : ℝ)) :=
      mul_le_mul_of_nonneg_right hρV (by positivity)
    linarith
  exact hlin.trans hmul

theorem variance_discreteDAlembertian2d_const_tendsto_atTop (D : Diamond)
    {c : ℝ} (hc : c ≠ 0) :
    Tendsto
      (fun density : ℝ≥0 =>
        Var[discreteDAlembertian2d D density (fun _ => c);
          poissonLaw D (intensity D density)])
      atTop atTop := by
  have hV : 0 < (volume : Measure Event).real D.region := region_volume_real_pos D
  have hcoe : Tendsto (fun density : ℝ≥0 => (density : ℝ)) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b =>
      ⟨⟨max b 0, le_max_right _ _⟩, fun x hx => le_trans (le_max_left _ _) hx⟩
  have hρV_ev : ∀ᶠ density : ℝ≥0 in atTop,
      1 ≤ (density : ℝ) * (volume : Measure Event).real D.region :=
    (hcoe.atTop_mul_const hV).eventually (eventually_ge_atTop 1)
  have hquad : Tendsto (fun density : ℝ≥0 => (32 / 9 : ℝ) * c ^ 2 * (density : ℝ) ^ 2)
      atTop atTop := by
    have hpos : 0 < (32 / 9 : ℝ) * c ^ 2 := by positivity
    have hsq : Tendsto (fun density : ℝ≥0 => (density : ℝ) ^ 2) atTop atTop :=
      (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp hcoe
    exact hsq.const_mul_atTop hpos
  refine tendsto_atTop_mono' atTop ?_ hquad
  filter_upwards [hρV_ev] with density hρV
  exact variance_discreteDAlembertian2d_const_ge_sq D hρV c

theorem discreteDAlembertian2d_const_prob_dev_eq_one (D : Diamond)
    {c δ : ℝ} {density : ℝ≥0} (hρ : δ ≤ 2 * (density : ℝ) * |c|) :
    (poissonLaw D (intensity D density)).real
      {ω | δ ≤ |discreteDAlembertian2d D density (fun _ => c) ω - 0|} = 1 := by
  have hall : {ω : ℕ × (ℕ → Event) |
      δ ≤ |discreteDAlembertian2d D density (fun _ => c) ω - 0|} = Set.univ := by
    ext ω
    simp only [Set.mem_ofPred_eq, sub_zero, Set.mem_univ, iff_true]
    exact hρ.trans (abs_discreteDAlembertian2d_const_ge D density c ω)
  rw [hall, probReal_univ]

def upperBox (p : NullPoint) : Set NullPoint :=
  Set.Ioi p.1 ×ˢ Set.Ioi p.2

def natCountIn (B : Set NullPoint) (ω : ℕ × (ℕ → NullPoint)) : ℕ :=
  ∑ i ∈ Finset.range ω.1, B.indicator (fun _ => (1 : ℕ)) (ω.2 i)

def nullWeightedSum (w : ℕ → ℝ) (g : NullPoint → ℝ)
    (ω : ℕ × (ℕ → NullPoint)) : ℝ :=
  ∑ i ∈ Finset.range ω.1, w (natCountIn (upperBox (ω.2 i)) ω) * g (ω.2 i)

def nullOffDiagSum (w : ℕ → ℝ) (g : NullPoint → ℝ)
    (ω : ℕ × (ℕ → NullPoint)) : ℝ :=
  ∑ ij ∈ (Finset.range ω.1).offDiag,
    (w (natCountIn (upperBox (ω.2 ij.1)) ω) * g (ω.2 ij.1)) *
    (w (natCountIn (upperBox (ω.2 ij.2)) ω) * g (ω.2 ij.2))

def nullMap (D : Diamond) (ω : ℕ × (ℕ → NullPoint)) : ℕ × (ℕ → Event) :=
  (ω.1, fun i => D.event (ω.2 i))

private theorem measurable_diamond_event (D : Diamond) : Measurable D.event :=
  ((continuous_const.add D.linearPart.toContinuousLinearEquiv.continuous).comp
    ((continuous_subtypeVal.comp continuous_fst).prodMk
      (continuous_subtypeVal.comp continuous_snd))).measurable

private theorem measurableSet_upperBox_rel :
    MeasurableSet {p : NullPoint × NullPoint | p.2 ∈ upperBox p.1} := by
  have heq : {p : NullPoint × NullPoint | p.2 ∈ upperBox p.1} =
      {p : NullPoint × NullPoint | p.1.1 < p.2.1} ∩
      {p : NullPoint × NullPoint | p.1.2 < p.2.2} := by
    ext ⟨p, q⟩; rfl
  rw [heq]
  exact (measurableSet_lt (by fun_prop) (by fun_prop)).inter
    (measurableSet_lt (by fun_prop) (by fun_prop))

private theorem notMem_upperBox_self (p : NullPoint) : p ∉ upperBox p := fun h =>
  lt_irrefl p.1 h.1

private theorem natCountIn_cast_eq_countIn (B : Set NullPoint) (ω : ℕ × (ℕ → NullPoint)) :
    (natCountIn B ω : ℝ) = countIn B ω := by
  unfold natCountIn countIn
  push_cast
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : ω.2 i ∈ B <;> simp [h]

private theorem natCountIn_eq_floor_countIn (B : Set NullPoint) (ω : ℕ × (ℕ → NullPoint)) :
    natCountIn B ω = Nat.floor (countIn B ω) := by
  rw [← natCountIn_cast_eq_countIn, Nat.floor_natCast]

private theorem upperBox_measure_real' (p : NullPoint) :
    (volume : Measure NullPoint).real (upperBox p) = (1 - (p.1 : ℝ)) * (1 - (p.2 : ℝ)) := by
  have hvol_Ioi : ∀ a : I, (volume : Measure I) (Set.Ioi a) = ENNReal.ofReal (1 - (a : ℝ)) := by
    intro a
    have hpre : ((↑) : I → ℝ) ⁻¹' Set.Ioi (a : ℝ) = Set.Ioi a := by ext x; rfl
    rw [← hpre, unitInterval.measurePreserving_subtypeVal.measure_preimage
      measurableSet_Ioi.nullMeasurableSet, Measure.restrict_apply measurableSet_Ioi]
    have hinter : Set.Ioi (a : ℝ) ∩ (I : Set ℝ) = Set.Ioc (a : ℝ) 1 := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_Ioi, Set.mem_Icc, Set.mem_Ioc]
      constructor
      · rintro ⟨h1, _, h3⟩; exact ⟨h1, h3⟩
      · rintro ⟨h1, h2⟩; exact ⟨h1, le_trans a.property.1 h1.le, h2⟩
    rw [hinter, Real.volume_Ioc]
  have h1 : 0 ≤ 1 - (p.1 : ℝ) := sub_nonneg.mpr p.1.property.2
  have h2 : 0 ≤ 1 - (p.2 : ℝ) := sub_nonneg.mpr p.2.property.2
  rw [upperBox, measureReal_def, Measure.volume_eq_prod, Measure.prod_prod,
    hvol_Ioi p.1, hvol_Ioi p.2, ← ENNReal.ofReal_mul h1,
    ENNReal.toReal_ofReal (mul_nonneg h1 h2)]

private theorem placementMap_preserving (D : Diamond) :
    MeasurePreserving (fun (x : ℕ → NullPoint) (i : ℕ) => D.event (x i))
      (placementLaw (volume : Measure NullPoint)) (placementLaw D.law) where
  measurable := Measurable.of_eval fun i =>
    (measurable_diamond_event D).comp (measurable_pi_apply i)
  map_eq := by
    refine Measure.eq_infinitePi _ fun s t ht => ?_
    have hm : MeasurableSet (Set.pi (s : Set ℕ) t) :=
      MeasurableSet.pi s.countable_toSet fun i hi => ht i hi
    have hf : Measurable (fun (x : ℕ → NullPoint) (i : ℕ) => D.event (x i)) :=
      Measurable.of_eval fun i => (measurable_diamond_event D).comp (measurable_pi_apply i)
    rw [Measure.map_apply hf hm]
    have hpre : (fun (x : ℕ → NullPoint) (i : ℕ) => D.event (x i)) ⁻¹' Set.pi (s : Set ℕ) t =
        Set.pi (s : Set ℕ) (fun i => D.event ⁻¹' t i) := by
      ext x; simp [Set.mem_pi]
    have hpre_meas : ∀ i ∈ s, MeasurableSet (D.event ⁻¹' t i) := fun i hi =>
      (measurable_diamond_event D) (ht i hi)
    rw [hpre, placementLaw, Measure.infinitePi_pi _ hpre_meas]
    refine Finset.prod_congr rfl fun i hi => ?_
    rw [Diamond.law, Measure.map_apply (measurable_diamond_event D) (ht i hi)]

theorem nullMap_measurePreserving (D : Diamond) (r : ℝ≥0) :
    MeasurePreserving (nullMap D)
      (spatialLaw r (volume : Measure NullPoint)) (poissonLaw D r) :=
  MeasurePreserving.prod (MeasurePreserving.id (poissonMeasure r)) (placementMap_preserving D)

private theorem measurable_natCountIn_upperBox_comp {α : Type*} [MeasurableSpace α]
    (n : ℕ) {f : α → NullPoint} (hf : Measurable f)
    {g : α → ℕ → NullPoint} (hg : Measurable g) :
    Measurable fun a => natCountIn (upperBox (f a)) (n, g a) := by
  have heq : (fun a => natCountIn (upperBox (f a)) (n, g a)) =
      fun a => ∑ i ∈ Finset.range n,
        {q : NullPoint × NullPoint | q.2 ∈ upperBox q.1}.indicator (fun _ => (1 : ℕ))
          (f a, g a i) := by
    funext a; rfl
  rw [heq]
  exact Finset.measurable_sum _ fun i _ =>
    (measurable_const.indicator measurableSet_upperBox_rel).comp
      (hf.prodMk ((measurable_pi_apply i).comp hg))

private theorem measurable_natCountIn_upperBox (n : ℕ) :
    Measurable fun p : NullPoint × (ℕ → NullPoint) =>
      natCountIn (upperBox p.1) (n, p.2) :=
  measurable_natCountIn_upperBox_comp n measurable_fst measurable_snd

private theorem measurable_nullWeightedSum (w : ℕ → ℝ) {g : NullPoint → ℝ} (hg : Measurable g) :
    Measurable (nullWeightedSum w g) := by
  refine measurable_from_prod_countable_right fun n => ?_
  unfold nullWeightedSum
  refine Finset.measurable_sum (Finset.range n) fun i _ => ?_
  have hp : Measurable fun x : ℕ → NullPoint => (x i, x) :=
    (measurable_pi_apply i).prodMk measurable_id
  exact ((measurable_of_countable w).comp ((measurable_natCountIn_upperBox n).comp hp)).mul
    (hg.comp (measurable_pi_apply i))

private theorem measurable_nullOffDiagSum (w : ℕ → ℝ) {g : NullPoint → ℝ} (hg : Measurable g) :
    Measurable (nullOffDiagSum w g) := by
  refine measurable_from_prod_countable_right fun n => ?_
  unfold nullOffDiagSum
  refine Finset.measurable_sum (Finset.range n).offDiag fun ij _ => ?_
  have hp1 : Measurable fun x : ℕ → NullPoint => (x ij.1, x) :=
    (measurable_pi_apply ij.1).prodMk measurable_id
  have hp2 : Measurable fun x : ℕ → NullPoint => (x ij.2, x) :=
    (measurable_pi_apply ij.2).prodMk measurable_id
  exact (((measurable_of_countable w).comp ((measurable_natCountIn_upperBox n).comp hp1)).mul
    (hg.comp (measurable_pi_apply ij.1))).mul
    (((measurable_of_countable w).comp ((measurable_natCountIn_upperBox n).comp hp2)).mul
      (hg.comp (measurable_pi_apply ij.2)))

private theorem measurable_weightedTipSum_fixed (D : Diamond) (w : ℕ → ℝ) (n : ℕ)
    {phi : Event → ℝ} (hphi : Continuous phi) :
    Measurable fun x : Fin n → Event =>
      weightedTipSum D w phi ((Finset.univ : Finset (Fin n)).image x) := by
  classical
  let isFirst : (Fin n → Event) → Fin n → Prop := fun x i =>
    x i ≠ D.future ∧ ∀ j : Fin n, j < i → x j ≠ x i
  have hfirst_meas : ∀ i : Fin n, MeasurableSet {x : Fin n → Event | isFirst x i} := by
    intro i
    have heq : {x : Fin n → Event | isFirst x i} =
        {x : Fin n → Event | x i = D.future}ᶜ ∩
          ⋂ j ∈ (Finset.univ : Finset (Fin n)).filter (fun j => j < i),
            {x : Fin n → Event | x j = x i}ᶜ := by
      ext x; simp [isFirst]
    rw [heq]
    refine (measurableSet_eq_fun (measurable_pi_apply i) measurable_const).compl.inter ?_
    exact Finset.measurableSet_biInter _ fun j _ =>
      (measurableSet_eq_fun (measurable_pi_apply j) (measurable_pi_apply i)).compl
  have hprec_pair : ∀ i l : Fin n, MeasurableSet {x : Fin n → Event | Precedes (x i) (x l)} := by
    intro i l
    exact measurableSet_le (f := fun x : Fin n → Event => |(x l).2 - (x i).2|)
      (g := fun x : Fin n → Event => (x l).1 - (x i).1) (by fun_prop) (by fun_prop)
  have hprec_tip : ∀ i : Fin n, MeasurableSet {x : Fin n → Event | Precedes (x i) D.future} := by
    intro i
    exact measurableSet_le (f := fun x : Fin n → Event => |D.future.2 - (x i).2|)
      (g := fun x : Fin n → Event => D.future.1 - (x i).1) (by fun_prop) (by fun_prop)
  have heq : (fun x : Fin n → Event =>
        weightedTipSum D w phi ((Finset.univ : Finset (Fin n)).image x)) =
      fun x => ∑ i : Fin n,
        if isFirst x i ∧ Precedes (x i) D.future then
          w (∑ l : Fin n,
            if isFirst x l ∧ x l ≠ x i ∧
                Precedes (x i) (x l) ∧ Precedes (x l) D.future then (1 : ℕ) else 0) * phi (x i)
        else 0 := by
    ext x
    rw [weightedTipSum_eq_finset_sum]
    set S : Finset Event := (Finset.univ : Finset (Fin n)).image x
    set F : Finset (Fin n) := Finset.univ.filter (fun i => isFirst x i)
    have hFinj : Set.InjOn x F := by
      intro i hi j hj hxy
      have hi' : isFirst x i := (Finset.mem_filter.mp hi).2
      have hj' : isFirst x j := (Finset.mem_filter.mp hj).2
      rcases lt_trichotomy i j with hlt | rfl | hgt
      · exact (hj'.2 i hlt hxy).elim
      · rfl
      · exact (hi'.2 j hgt hxy.symm).elim
    have hFimg : F.image x = S.erase D.future := by
      ext e
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_erase, S, F]
      constructor
      · rintro ⟨i, hi, rfl⟩; exact ⟨hi.1, i, rfl⟩
      · rintro ⟨hne, i, rfl⟩
        let T : Finset (Fin n) := Finset.univ.filter (fun j => x j = x i)
        have hTne : T.Nonempty := ⟨i, by simp [T]⟩
        let m := T.min' hTne
        have hm_eq : x m = x i := (Finset.mem_filter.mp (Finset.min'_mem T hTne)).2
        refine ⟨m, ⟨by rwa [hm_eq], fun j hj hjm => ?_⟩, hm_eq⟩
        have hjT : j ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hjm.trans hm_eq⟩
        exact (not_le_of_gt hj) (Finset.min'_le T j hjT)
    have hcard : ∀ i : Fin n,
        ((insert D.future S).filter
            (fun z => z ≠ x i ∧ z ≠ D.future ∧ Precedes (x i) z ∧ Precedes z D.future)).card =
          ∑ l : Fin n,
            if isFirst x l ∧ x l ≠ x i ∧
                Precedes (x i) (x l) ∧ Precedes (x l) D.future then (1 : ℕ) else 0 := by
      intro i
      have hf : (insert D.future S).filter
          (fun z => z ≠ x i ∧ z ≠ D.future ∧ Precedes (x i) z ∧ Precedes z D.future) =
          (F.image x).filter (fun z => z ≠ x i ∧ Precedes (x i) z ∧ Precedes z D.future) := by
        rw [hFimg]
        ext z
        simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_erase]
        constructor
        · rintro ⟨rfl | hzS, h1, h2, h3, h4⟩
          · exact (h2 rfl).elim
          · exact ⟨⟨h2, hzS⟩, h1, h3, h4⟩
        · rintro ⟨⟨h2, hzS⟩, h1, h3, h4⟩
          exact ⟨Or.inr hzS, h1, h2, h3, h4⟩
      rw [hf, Finset.filter_image,
        Finset.card_image_of_injOn (hFinj.mono (Finset.filter_subset _ _))]
      simp only [Finset.sum_boole, Nat.cast_id]
      congr 1; ext l; simp [F]
    have hdecomp : insert D.future S = insert D.future (S.erase D.future) := by
      ext z; by_cases hz : z = D.future <;> simp [hz]
    have hsum_erase :
        (∑ y ∈ insert D.future S,
          if Precedes y D.future ∧ y ≠ D.future then
            w ((insert D.future S).filter
              (fun z => z ≠ y ∧ z ≠ D.future ∧ Precedes y z ∧ Precedes z D.future)).card * phi y
          else 0) =
        ∑ y ∈ F.image x,
          if Precedes y D.future ∧ y ≠ D.future then
            w ((insert D.future S).filter
              (fun z => z ≠ y ∧ z ≠ D.future ∧ Precedes y z ∧ Precedes z D.future)).card * phi y
          else 0 := by
      rw [hFimg]
      conv_lhs => rw [hdecomp]
      rw [Finset.sum_insert (Finset.notMem_erase D.future S)]
      simp only [ne_eq, not_true_eq_false, and_false, ↓reduceIte, zero_add]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [← hdecomp]
    rw [hsum_erase, Finset.sum_image hFinj]
    have hcongr :
        (∑ i ∈ F,
          if Precedes (x i) D.future ∧ x i ≠ D.future then
            w ((insert D.future S).filter
              (fun z => z ≠ x i ∧ z ≠ D.future ∧ Precedes (x i) z ∧ Precedes z D.future)).card *
              phi (x i)
          else 0) =
        ∑ i ∈ F,
          if Precedes (x i) D.future then
            w (∑ l : Fin n,
              if isFirst x l ∧ x l ≠ x i ∧
                  Precedes (x i) (x l) ∧ Precedes (x l) D.future then (1 : ℕ) else 0) * phi (x i)
          else 0 := by
      refine Finset.sum_congr rfl fun i hi => ?_
      have hne : x i ≠ D.future := (Finset.mem_filter.mp hi).2.1
      rw [hcard i]
      by_cases hp : Precedes (x i) D.future <;> simp [hne, hp]
    rw [hcongr, Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : isFirst x i <;> simp [hi]
  rw [heq]
  refine Finset.measurable_sum _ fun i _ => ?_
  have hcount : Measurable (fun x : Fin n → Event =>
      ∑ l : Fin n,
        if isFirst x l ∧ x l ≠ x i ∧
            Precedes (x i) (x l) ∧ Precedes (x l) D.future then (1 : ℕ) else 0) := by
    refine Finset.measurable_sum _ fun l _ => ?_
    have hP : MeasurableSet {x : Fin n → Event |
        isFirst x l ∧ x l ≠ x i ∧ Precedes (x i) (x l) ∧ Precedes (x l) D.future} :=
      (hfirst_meas l).inter
        ((measurableSet_eq_fun (measurable_pi_apply l) (measurable_pi_apply i)).compl.inter
          ((hprec_pair i l).inter (hprec_tip l)))
    exact Measurable.ite hP measurable_const measurable_const
  have hcond : MeasurableSet {x : Fin n → Event | isFirst x i ∧ Precedes (x i) D.future} :=
    (hfirst_meas i).inter (hprec_tip i)
  exact Measurable.ite hcond
    (((measurable_of_countable w).comp hcount).mul (hphi.measurable.comp (measurable_pi_apply i)))
    measurable_const

theorem measurable_smearedTipSum (D : Diamond) (ε : ℝ)
    {phi : Event → ℝ} (hphi : Continuous phi) :
    Measurable (smearedTipSum D ε phi) := by
  refine measurable_from_prod_countable_right fun n => ?_
  exact (measurable_weightedTipSum_fixed D (sorkinWeight ε) n hphi).comp
    (measurable_samplePrefix n)

theorem measurable_smearedDAlembertian2d (D : Diamond) (density : ℝ≥0) (scale : ℝ)
    {phi : Event → ℝ} (hphi : Continuous phi) :
    Measurable (smearedDAlembertian2d D density scale phi) := by
  unfold smearedDAlembertian2d
  exact measurable_const.mul
    (measurable_const.add
      (measurable_const.mul (measurable_smearedTipSum D (smearingParam density scale) hphi)))

theorem memLp_smearedTipSum (D : Diamond) (r : ℝ≥0) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    {phi : Event → ℝ} (hphi : Continuous phi) :
    MemLp (smearedTipSum D ε phi) 2 (poissonLaw D r) := by
  obtain ⟨M, hM, hbound⟩ := continuous_bound_on_diamond_abs D hphi
  refine memLp_two_of_linear_count_bound D r (measurable_smearedTipSum D ε hphi)
    0 (2 * M) ?_
  filter_upwards [sprinkledFinset_subset_region_ae D r] with ω hω
  have hS : ∀ p ∈ sprinkledFinset ω, p ∈ D.region := fun p hp => hω ⟨p, hp⟩
  have h1 := norm_weightedTipSum_le D (sorkinWeight ε) 2 (by norm_num)
    (abs_sorkinWeight_le hε0 hε1) phi M hM hbound (sprinkledFinset ω) hS
  have hcard : ((sprinkledFinset ω).card : ℝ) ≤ (ω.1 : ℝ) := by
    exact_mod_cast sprinkledFinset_card_le ω
  have h2 := h1.trans (mul_le_mul_of_nonneg_left hcard (by positivity))
  rw [Real.norm_eq_abs] at h2
  change |weightedTipSum D (sorkinWeight ε) phi (sprinkledFinset ω)| ≤ 0 + 2 * M * (ω.1 : ℝ)
  linarith

theorem memLp_smearedDAlembertian2d (D : Diamond) (density : ℝ≥0) {scale : ℝ}
    (hreg : 1 ≤ (density : ℝ) * scale ^ 2)
    {phi : Event → ℝ} (hphi : Continuous phi) :
    MemLp (smearedDAlembertian2d D density scale phi) 2 (poissonLaw D (intensity D density)) := by
  have hε0 : 0 ≤ smearingParam density scale := by
    unfold smearingParam; positivity
  have hε1 : smearingParam density scale ≤ 1 := by
    unfold smearingParam
    exact inv_le_one_of_one_le₀ hreg
  unfold smearedDAlembertian2d
  exact ((memLp_const (-phi D.future)).add
    ((memLp_smearedTipSum D (intensity D density) hε0 hε1 hphi).const_mul _)).const_mul _

private theorem null_placement_generic_ae :
    ∀ᵐ x : ℕ → NullPoint ∂placementLaw (volume : Measure NullPoint),
      (∀ i j : ℕ, i ≠ j → (x i).1 ≠ (x j).1 ∧ (x i).2 ≠ (x j).2) ∧
      (∀ i : ℕ, (x i).1 < 1 ∧ (x i).2 < 1) := by
  have hpair : ∀ i j : ℕ, i ≠ j →
      ∀ᵐ x : ℕ → NullPoint ∂placementLaw (volume : Measure NullPoint),
        (x i).1 ≠ (x j).1 ∧ (x i).2 ≠ (x j).2 := by
    intro i j hij
    have hmp : MeasurePreserving (fun x : ℕ → NullPoint => (x i, x j))
        (placementLaw (volume : Measure NullPoint))
        ((volume : Measure NullPoint).prod (volume : Measure NullPoint)) := by
      have hi := (positions_independent (volume : Measure NullPoint)).indepFun hij
      refine ⟨(measurable_pi_apply i).prodMk (measurable_pi_apply j), ?_⟩
      rw [(indepFun_iff_map_prod_eq_prod_map_map (measurable_pi_apply i).aemeasurable
        (measurable_pi_apply j).aemeasurable).mp hi]
      rw [placementLaw, Measure.infinitePi_map_eval, Measure.infinitePi_map_eval]
    have hzero :
        ((volume : Measure NullPoint).prod (volume : Measure NullPoint)) nullBoundary = 0 := by
      simpa [Measure.volume_eq_prod] using nullBoundary_probability
    have hae : ∀ᵐ p : NullPoint × NullPoint ∂(volume.prod volume), p ∉ nullBoundary :=
      measure_eq_zero_iff_ae_notMem.mp hzero
    filter_upwards [hmp.quasiMeasurePreserving.ae hae] with x hx
    simpa [nullBoundary, not_or] using hx
  have hint : ∀ i : ℕ,
      ∀ᵐ x : ℕ → NullPoint ∂placementLaw (volume : Measure NullPoint),
        (x i).1 < 1 ∧ (x i).2 < 1 := by
    intro i
    have h1 : (volume : Measure I) {1} = 0 := by simp
    have hlt1 : ∀ᵐ u : I ∂volume, u < 1 := by
      filter_upwards [measure_eq_zero_iff_ae_notMem.mp h1] with u hu
      exact lt_of_le_of_ne u.property.2 hu
    have hnull : ∀ᵐ p : NullPoint ∂volume, p.1 < 1 ∧ p.2 < 1 := by
      have hfst := (Measure.quasiMeasurePreserving_fst (μ := (volume : Measure I))
        (ν := (volume : Measure I))).ae hlt1
      have hsnd := (Measure.quasiMeasurePreserving_snd (μ := (volume : Measure I))
        (ν := (volume : Measure I))).ae hlt1
      filter_upwards [hfst, hsnd] with p hp1 hp2
      exact ⟨hp1, hp2⟩
    have hmp : MeasurePreserving (fun x : ℕ → NullPoint => x i)
        (placementLaw (volume : Measure NullPoint)) (volume : Measure NullPoint) :=
      measurePreserving_eval_infinitePi (fun _ : ℕ => (volume : Measure NullPoint)) i
    exact hmp.quasiMeasurePreserving.ae hnull
  have hall1 : ∀ᵐ x : ℕ → NullPoint ∂placementLaw (volume : Measure NullPoint),
      ∀ i j : ℕ, i ≠ j → (x i).1 ≠ (x j).1 ∧ (x i).2 ≠ (x j).2 := by
    rw [ae_all_iff]
    intro i
    rw [ae_all_iff]
    intro j
    by_cases hij : i = j
    · exact Filter.Eventually.of_forall fun _ h => (h hij).elim
    · filter_upwards [hpair i j hij] with x hx _
      exact hx
  have hall2 : ∀ᵐ x : ℕ → NullPoint ∂placementLaw (volume : Measure NullPoint),
      ∀ i : ℕ, (x i).1 < 1 ∧ (x i).2 < 1 := ae_all_iff.mpr hint
  filter_upwards [hall1, hall2] with x hx1 hx2
  exact ⟨hx1, hx2⟩

private theorem weightedTipSum_nullMap_ae (D : Diamond) (r : ℝ≥0) (w : ℕ → ℝ) (phi : Event → ℝ) :
    (fun ω : ℕ × (ℕ → NullPoint) =>
        weightedTipSum D w phi (sprinkledFinset (nullMap D ω))) =ᵐ[spatialLaw r volume]
      nullWeightedSum w (fun p => phi (D.event p)) := by
  classical
  have hae : ∀ᵐ ω : ℕ × (ℕ → NullPoint) ∂spatialLaw r volume,
      (∀ i j : ℕ, i ≠ j → (ω.2 i).1 ≠ (ω.2 j).1 ∧ (ω.2 i).2 ≠ (ω.2 j).2) ∧
      (∀ i : ℕ, (ω.2 i).1 < 1 ∧ (ω.2 i).2 < 1) :=
    (Measure.quasiMeasurePreserving_snd (μ := poissonMeasure r)
      (ν := placementLaw (volume : Measure NullPoint))).ae null_placement_generic_ae
  filter_upwards [hae] with ω ⟨hdist, hint⟩
  rcases ω with ⟨n, x⟩
  rw [weightedTipSum_eq_finset_sum]
  have hS_eq : sprinkledFinset (nullMap D (n, x)) =
      (Finset.range n).image (fun i => D.event (x i)) := by
    ext e
    simp only [sprinkledFinset, nullMap, samplePrefix, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨i, _, rfl⟩; exact ⟨i.val, i.isLt, rfl⟩
    · rintro ⟨i, hi, rfl⟩; exact ⟨⟨i, hi⟩, Finset.mem_univ _, rfl⟩
  rw [hS_eq]
  have hinj : Function.Injective (fun i : ℕ => D.event (x i)) := by
    intro i j hij
    by_contra hne
    exact (hdist i j hne).1 (congrArg Prod.fst (D.event_injective hij))
  have hnotmem : D.future ∉ (Finset.range n).image (fun i => D.event (x i)) := by
    intro hm
    rcases Finset.mem_image.mp hm with ⟨i, _, hi⟩
    have h1 : D.place ((x i).1, (x i).2) = D.place (1, 1) := by
      simpa only [Diamond.event, D.place_one] using hi
    have hfst : ((x i).1 : ℝ) = 1 := congrArg Prod.fst (D.place_injective h1)
    exact ne_of_lt (hint i).1 (Subtype.ext hfst)
  rw [Finset.sum_insert hnotmem]
  simp only [ne_eq, not_true_eq_false, and_false, ↓reduceIte, zero_add]
  rw [Finset.sum_image (fun a _ b _ h => hinj h)]
  unfold nullWeightedSum
  refine Finset.sum_congr rfl fun i hi => ?_
  have hne_q : D.event (x i) ≠ D.future := fun h =>
    hnotmem (Finset.mem_image.mpr ⟨i, hi, h⟩)
  have hprec_q : Precedes (D.event (x i)) D.future := by
    have hmem : D.event (x i) ∈ D.region := by
      rw [← D.range_event]; exact Set.mem_range_self _
    exact hmem.2
  rw [ite_eq_left ⟨hprec_q, hne_q⟩]
  have hcard :
      ((insert D.future ((Finset.range n).image (fun j => D.event (x j)))).filter
        (fun z => z ≠ D.event (x i) ∧ z ≠ D.future ∧
          Precedes (D.event (x i)) z ∧ Precedes z D.future)).card =
      natCountIn (upperBox (x i)) (n, x) := by
    have hf : (insert D.future ((Finset.range n).image (fun j => D.event (x j)))).filter
        (fun z => z ≠ D.event (x i) ∧ z ≠ D.future ∧
          Precedes (D.event (x i)) z ∧ Precedes z D.future) =
        ((Finset.range n).image (fun j => D.event (x j))).filter
          (fun z => z ≠ D.event (x i) ∧ Precedes (D.event (x i)) z) := by
      ext z
      simp only [Finset.mem_filter, Finset.mem_insert]
      constructor
      · rintro ⟨rfl | hz, h1, h2, h3, _⟩
        · exact (h2 rfl).elim
        · exact ⟨hz, h1, h3⟩
      · rintro ⟨hz, h1, h3⟩
        refine ⟨Or.inr hz, h1, fun h => hnotmem (h ▸ hz), h3, ?_⟩
        rcases Finset.mem_image.mp hz with ⟨j, _, rfl⟩
        have hmem : D.event (x j) ∈ D.region := by
          rw [← D.range_event]; exact Set.mem_range_self _
        exact hmem.2
    rw [hf, Finset.filter_image, Finset.card_image_of_injOn (fun a _ b _ h => hinj h)]
    unfold natCountIn
    rw [Finset.card_filter]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hji : j = i
    · subst hji
      simp [notMem_upperBox_self]
    · have hne_ev : D.event (x j) ≠ D.event (x i) := fun h => hji (hinj h)
      have hc := hdist i j (Ne.symm hji)
      have hiff : (D.event (x j) ≠ D.event (x i) ∧ Precedes (D.event (x i)) (D.event (x j))) ↔
          x j ∈ upperBox (x i) := by
        simp only [hne_ev, ne_eq, not_false_eq_true, true_and, D.event_precedes_iff,
          le_iff_lt_or_eq, hc.1, hc.2, or_false]
        rfl
      by_cases hm : x j ∈ upperBox (x i)
      · rw [Set.indicator_of_mem hm, ite_eq_left (hiff.mpr hm)]
      · rw [Set.indicator_of_notMem hm, ite_eq_right (fun h => hm (hiff.mp h))]
  rw [hcard]

private theorem measurable_natFloor : Measurable (Nat.floor : ℝ → ℕ) := by
  intro s _
  rw [← Set.biUnion_of_singleton s, Set.preimage_iUnion₂]
  refine MeasurableSet.biUnion (Set.to_countable s) fun n _ => ?_
  have hpre : (Nat.floor : ℝ → ℕ) ⁻¹' ({n} : Set ℕ) =
      if n = 0 then Set.Iio (1 : ℝ) else Set.Ico (n : ℝ) ((n : ℝ) + 1) := by
    ext x
    split_ifs with hn
    · subst hn
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_Iio, Nat.floor_eq_zero]
    · simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_Ico]
      rcases lt_or_ge x 0 with hx | hx
      · have h0 : Nat.floor x = 0 := Nat.floor_of_nonpos hx.le
        have hpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
        exact ⟨fun h => (hn (h0 ▸ h).symm).elim, fun h => by linarith⟩
      · exact Nat.floor_eq_iff hx
  rw [hpre]
  split_ifs
  · exact measurableSet_Iio
  · exact measurableSet_Ico

private theorem integral_natCountIn_eq_poisson (r : ℝ≥0) (B : Set NullPoint)
    (hB : MeasurableSet B) (f : ℕ → ℝ) :
    (∫ ω, f (natCountIn B ω) ∂spatialLaw r (volume : Measure NullPoint)) =
      ∫ n : ℕ, f n ∂poissonMeasure (r * ((volume : Measure NullPoint) B).toNNReal) := by
  let F : ℝ → ℝ := fun t => f (Nat.floor t)
  have hF_meas : Measurable F := (measurable_of_countable f).comp measurable_natFloor
  have h1 : (∫ ω, f (natCountIn B ω) ∂spatialLaw r (volume : Measure NullPoint)) =
      ∫ ω, F (countIn B ω) ∂spatialLaw r (volume : Measure NullPoint) := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
    simp only [F, natCountIn_eq_floor_countIn]
  have h2 : (∫ ω, F (countIn B ω) ∂spatialLaw r (volume : Measure NullPoint)) =
      ∫ t, F t ∂((spatialLaw r (volume : Measure NullPoint)).map (countIn B)) :=
    (integral_map (countIn_measurable B hB).aemeasurable hF_meas.aestronglyMeasurable).symm
  rw [h1, h2, countIn_law r (volume : Measure NullPoint) B hB,
    integral_map (measurable_of_countable _).aemeasurable hF_meas.aestronglyMeasurable]
  refine integral_congr_ae (Filter.Eventually.of_forall fun n => ?_)
  simp [F]

private theorem expected_nullWeightedSum (r : ℝ≥0) (w : ℕ → ℝ) (W : ℝ) (hw : ∀ n, |w n| ≤ W)
    {g : NullPoint → ℝ} (hg : Measurable g) (M : ℝ) (hM : ∀ p, |g p| ≤ M) :
    (∫ ω, nullWeightedSum w g ω ∂spatialLaw r (volume : Measure NullPoint)) =
      (r : ℝ) * ∫ p : NullPoint,
        g p * (∫ n : ℕ, w n ∂poissonMeasure
          (r * ((volume : Measure NullPoint) (upperBox p)).toNNReal)) ∂volume := by
  have hW0 : 0 ≤ W := (abs_nonneg _).trans (hw 0)
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM (0, 0))
  have hWM : ∀ (n : ℕ) (p : NullPoint), ‖w n * g p‖ ≤ W * M := fun n p => by
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (hw n) (hM p) (abs_nonneg _) hW0
  have hS_int : Integrable (nullWeightedSum w g) (spatialLaw r (volume : Measure NullPoint)) := by
    refine (((PoissonCount.integrable_count r).comp_fst
      (placementLaw (volume : Measure NullPoint))).const_mul (W * M)).mono'
      (measurable_nullWeightedSum w hg).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω => ?_)
    refine (norm_sum_le _ _).trans ?_
    refine (Finset.sum_le_sum fun i _ => hWM _ _).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_comm]
  let term : ℕ × (NullPoint × (ℕ → NullPoint)) → ℝ := fun q =>
    w (natCountIn (upperBox q.2.1) (q.1, q.2.2)) * g q.2.1
  have hterm_meas : Measurable term := by
    refine measurable_from_prod_countable_right fun n => ?_
    exact ((measurable_of_countable w).comp (measurable_natCountIn_upperBox n)).mul
      (hg.comp measurable_fst)
  have hterm_int : Integrable term
      ((poissonMeasure r).prod ((volume : Measure NullPoint).prod
        (placementLaw (volume : Measure NullPoint)))) :=
    Integrable.of_bound hterm_meas.aestronglyMeasurable (W * M)
      (Filter.Eventually.of_forall fun q => hWM _ _)
  let J : ℕ → ℝ := fun m =>
    ∫ q : NullPoint × (ℕ → NullPoint), term (m, q)
      ∂((volume : Measure NullPoint).prod (placementLaw (volume : Measure NullPoint)))
  let T : ℕ → ℝ := fun n =>
    ∫ x, nullWeightedSum w g (n, x) ∂placementLaw (volume : Measure NullPoint)
  have hJ : Integrable J (poissonMeasure r) := hterm_int.integral_prod_left
  have hT : Integrable T (poissonMeasure r) := hS_int.integral_prod_left
  have hT0 : T 0 = 0 := by simp [T, nullWeightedSum]
  have hTs : ∀ m : ℕ, T (m + 1) = ((m + 1 : ℕ) : ℝ) * J m := by
    intro m
    have hmi : ∀ i : ℕ, Measurable fun x : ℕ → NullPoint =>
        w (natCountIn (upperBox (x i)) (m + 1, x)) * g (x i) := fun i =>
      have hp : Measurable fun x : ℕ → NullPoint => (x i, x) :=
        (measurable_pi_apply i).prodMk measurable_id
      ((measurable_of_countable w).comp ((measurable_natCountIn_upperBox (m + 1)).comp hp)).mul
        (hg.comp (measurable_pi_apply i))
    have hinti : ∀ i : ℕ, Integrable (fun x : ℕ → NullPoint =>
        w (natCountIn (upperBox (x i)) (m + 1, x)) * g (x i))
        (placementLaw (volume : Measure NullPoint)) := fun i =>
      Integrable.of_bound (hmi i).aestronglyMeasurable (W * M)
        (Filter.Eventually.of_forall fun _ => hWM _ _)
    dsimp only [T, nullWeightedSum]
    rw [integral_finsetSum _ fun i _ => hinti i]
    have hsingle : ∀ i ∈ Finset.range (m + 1),
        (∫ x, w (natCountIn (upperBox (x i)) (m + 1, x)) * g (x i)
          ∂placementLaw (volume : Measure NullPoint)) = J m := by
      intro i hi
      have hi' : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      conv_lhs => rw [← map_insertPoint (volume : Measure NullPoint) i]
      rw [integral_map (measurable_insertPoint i).aemeasurable (hmi i).aestronglyMeasurable]
      refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
      have hcnt : natCountIn (upperBox p.1) (m + 1, insertPoint i p) =
          natCountIn (upperBox p.1) (m, p.2) := by
        have h := sum_insertPoint ((upperBox p.1).indicator fun _ => (1 : ℝ)) hi' p
        rw [Set.indicator_of_notMem (notMem_upperBox_self p.1), zero_add] at h
        have h' : (natCountIn (upperBox p.1) (m + 1, insertPoint i p) : ℝ) =
            (natCountIn (upperBox p.1) (m, p.2) : ℝ) := by
          simpa [natCountIn_cast_eq_countIn, countIn] using h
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
  have hleft : ∫ ω, nullWeightedSum w g ω ∂spatialLaw r (volume : Measure NullPoint) =
      ∫ n, T n ∂poissonMeasure r := integral_prod _ hS_int
  rw [hleft, hTJ]
  congr 1
  have hJy : ∫ n, J n ∂poissonMeasure r =
      ∫ p : NullPoint, (∫ n, (∫ x, term (n, (p, x))
        ∂placementLaw (volume : Measure NullPoint)) ∂poissonMeasure r) ∂volume := by
    have h1 : ∀ n, J n = ∫ p : NullPoint, (∫ x, term (n, (p, x))
        ∂placementLaw (volume : Measure NullPoint)) ∂volume := fun n =>
      integral_prod _ (Integrable.of_bound
        ((hterm_meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable) (W * M)
        (Filter.Eventually.of_forall fun _ => hWM _ _))
    simp only [h1]
    refine integral_integral_swap (f := fun (n : ℕ) (p : NullPoint) =>
      ∫ x, term (n, (p, x)) ∂placementLaw (volume : Measure NullPoint)) ?_
    have h2 : StronglyMeasurable fun q : (ℕ × NullPoint) × (ℕ → NullPoint) =>
        term (q.1.1, (q.1.2, q.2)) :=
      (hterm_meas.comp ((measurable_fst.comp measurable_fst).prodMk
        ((measurable_snd.comp measurable_fst).prodMk measurable_snd))).stronglyMeasurable
    refine Integrable.of_bound
      ((h2.integral_prod_right'
        (ν := placementLaw (volume : Measure NullPoint))).aestronglyMeasurable)
      (W * M) (Filter.Eventually.of_forall fun _ => ?_)
    refine (norm_integral_le_of_norm_le_const (Filter.Eventually.of_forall fun _ =>
      hWM _ _)).trans (le_of_eq ?_)
    rw [probReal_univ, mul_one]
  rw [hJy]
  refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
  dsimp only
  have hpm : Measurable fun ω : ℕ × (ℕ → NullPoint) => term (ω.1, (p, ω.2)) :=
    hterm_meas.comp (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))
  have hpint : Integrable (fun ω : ℕ × (ℕ → NullPoint) => term (ω.1, (p, ω.2)))
      ((poissonMeasure r).prod (placementLaw (volume : Measure NullPoint))) :=
    Integrable.of_bound hpm.aestronglyMeasurable (W * M)
      (Filter.Eventually.of_forall fun _ => hWM _ _)
  have h3 : ∫ n, (∫ x, term (n, (p, x)) ∂placementLaw (volume : Measure NullPoint))
      ∂poissonMeasure r =
      ∫ ω, term (ω.1, (p, ω.2)) ∂spatialLaw r (volume : Measure NullPoint) :=
    (integral_prod _ hpint).symm
  rw [h3]
  have hmul : (fun ω : ℕ × (ℕ → NullPoint) => term (ω.1, (p, ω.2))) =
      fun ω => g p * w (natCountIn (upperBox p) ω) := by
    funext ω; simp [term, mul_comm]
  rw [hmul, integral_const_mul,
    integral_natCountIn_eq_poisson r (upperBox p) (measurableSet_Ioi.prod measurableSet_Ioi) w]

private theorem integral_fin3_poisson_map (r₀ r₁ r₂ : ℝ≥0)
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
    have hpre : g ⁻¹' Set.univ.pi s = Set.univ.pi (fun i => (fun n : ℕ => (n : ℝ)) ⁻¹' s i) := by
      ext v; simp [g, Set.mem_pi]
    rw [hpre, Measure.pi_pi]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Measure.map_apply (measurable_of_countable _) (hs i)]
  let F : (Fin 3 → ℝ) → ℝ := fun v => f (Nat.floor (v 0)) (Nat.floor (v 1)) (Nat.floor (v 2))
  have hF_meas : Measurable F := by
    let h0 : Measurable fun v : Fin 3 → ℝ => (Nat.floor (v 0), Nat.floor (v 1), Nat.floor (v 2)) :=
      (measurable_natFloor.comp (measurable_pi_apply 0)).prodMk
        ((measurable_natFloor.comp (measurable_pi_apply 1)).prodMk
          (measurable_natFloor.comp (measurable_pi_apply 2)))
    exact (measurable_of_countable (fun t : ℕ × ℕ × ℕ => f t.1 t.2.1 t.2.2)).comp h0
  change ∫ v, F v ∂_ = _
  rw [← hmap_pi, integral_map hg_meas.aemeasurable hF_meas.aestronglyMeasurable]
  have hcomp : ∀ v : Fin 3 → ℕ, F (g v) = f (v 0) (v 1) (v 2) := fun v => by
    simp [F, g]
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

private theorem integral_three_disjoint_natCountIn (r : ℝ≥0)
    (B₀ B₁ B₂ : Set NullPoint) (h₀ : MeasurableSet B₀) (h₁ : MeasurableSet B₁)
    (h₂ : MeasurableSet B₂) (h01 : Disjoint B₀ B₁) (h02 : Disjoint B₀ B₂)
    (h12 : Disjoint B₁ B₂) (f : ℕ → ℕ → ℕ → ℝ) (C : ℝ) (hf : ∀ a b c, |f a b c| ≤ C) :
    (∫ ω, f (natCountIn B₀ ω) (natCountIn B₁ ω) (natCountIn B₂ ω)
        ∂spatialLaw r (volume : Measure NullPoint)) =
      ∫ a : ℕ, (∫ b : ℕ, (∫ c : ℕ, f a b c
        ∂poissonMeasure (r * ((volume : Measure NullPoint) B₂).toNNReal))
        ∂poissonMeasure (r * ((volume : Measure NullPoint) B₁).toNNReal))
        ∂poissonMeasure (r * ((volume : Measure NullPoint) B₀).toNNReal) := by
  let A : Fin 3 → Set NullPoint := ![B₀, B₁, B₂]
  have hA : ∀ i : Fin 3, MeasurableSet (A i) := fun i => by fin_cases i <;> assumption
  have hdisj : Pairwise fun i j : Fin 3 => Disjoint (A i) (A j) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [A, Disjoint.symm]
  have hlaw := countIn_family_law_of_pairwise_disjoint r (volume : Measure NullPoint) A hA hdisj
  let F : (Fin 3 → ℝ) → ℝ := fun v => f (Nat.floor (v 0)) (Nat.floor (v 1)) (Nat.floor (v 2))
  have hF_meas : Measurable F := by
    let h0 : Measurable fun v : Fin 3 → ℝ => (Nat.floor (v 0), Nat.floor (v 1), Nat.floor (v 2)) :=
      (measurable_natFloor.comp (measurable_pi_apply 0)).prodMk
        ((measurable_natFloor.comp (measurable_pi_apply 1)).prodMk
          (measurable_natFloor.comp (measurable_pi_apply 2)))
    exact (measurable_of_countable (fun t : ℕ × ℕ × ℕ => f t.1 t.2.1 t.2.2)).comp h0
  have hm : Measurable (fun ω (i : Fin 3) => countIn (A i) ω) :=
    Measurable.of_eval fun i => countIn_measurable (A i) (hA i)
  have h1 : (∫ ω, f (natCountIn B₀ ω) (natCountIn B₁ ω) (natCountIn B₂ ω)
        ∂spatialLaw r (volume : Measure NullPoint)) =
      ∫ ω, F (fun i => countIn (A i) ω) ∂spatialLaw r (volume : Measure NullPoint) := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
    have hA0 : A 0 = B₀ := rfl
    have hA1 : A 1 = B₁ := rfl
    have hA2 : A 2 = B₂ := rfl
    dsimp only [F]
    rw [hA0, hA1, hA2, natCountIn_eq_floor_countIn, natCountIn_eq_floor_countIn,
      natCountIn_eq_floor_countIn]
  rw [h1, ← integral_map hm.aemeasurable hF_meas.aestronglyMeasurable, hlaw]
  have hvec : ∀ i : Fin 3, r * ((volume : Measure NullPoint) (A i)).toNNReal =
      ![r * ((volume : Measure NullPoint) B₀).toNNReal,
        r * ((volume : Measure NullPoint) B₁).toNNReal,
        r * ((volume : Measure NullPoint) B₂).toNNReal] i := fun i => by
    fin_cases i <;> rfl
  simp_rw [hvec]
  exact integral_fin3_poisson_map _ _ _ f C hf

private theorem natCountIn_union_disjoint (B₁ B₂ : Set NullPoint) (hdisj : Disjoint B₁ B₂)
    (ω : ℕ × (ℕ → NullPoint)) :
    natCountIn (B₁ ∪ B₂) ω = natCountIn B₁ ω + natCountIn B₂ ω := by
  unfold natCountIn
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h1 : ω.2 i ∈ B₁
  · have h2 : ω.2 i ∉ B₂ := Set.disjoint_left.mp hdisj h1
    simp [h1, h2]
  · by_cases h2 : ω.2 i ∈ B₂
    · simp [h1, h2]
    · simp [h1, h2]

open Classical in
private theorem measurable_offDiagTerm2 (w : ℕ → ℝ) {g : NullPoint → ℝ} (hg : Measurable g) :
    Measurable fun q : ℕ × ((NullPoint × NullPoint) × (ℕ → NullPoint)) =>
      (w (natCountIn (upperBox q.2.1.1) (q.1, q.2.2) +
          (if q.2.1.2 ∈ upperBox q.2.1.1 then 1 else 0)) * g q.2.1.1) *
      (w (natCountIn (upperBox q.2.1.2) (q.1, q.2.2) +
          (if q.2.1.1 ∈ upperBox q.2.1.2 then 1 else 0)) * g q.2.1.2) := by
  refine measurable_from_prod_countable_right fun n => ?_
  have h1 : Measurable fun q : (NullPoint × NullPoint) × (ℕ → NullPoint) =>
      natCountIn (upperBox q.1.1) (n, q.2) :=
    measurable_natCountIn_upperBox_comp n (measurable_fst.comp measurable_fst) measurable_snd
  have h2 : Measurable fun q : (NullPoint × NullPoint) × (ℕ → NullPoint) =>
      natCountIn (upperBox q.1.2) (n, q.2) :=
    measurable_natCountIn_upperBox_comp n (measurable_snd.comp measurable_fst) measurable_snd
  have hi1 : Measurable fun q : (NullPoint × NullPoint) × (ℕ → NullPoint) =>
      if q.1.2 ∈ upperBox q.1.1 then (1 : ℕ) else 0 :=
    Measurable.ite (measurableSet_upperBox_rel.preimage measurable_fst)
      measurable_const measurable_const
  have hi2 : Measurable fun q : (NullPoint × NullPoint) × (ℕ → NullPoint) =>
      if q.1.1 ∈ upperBox q.1.2 then (1 : ℕ) else 0 :=
    Measurable.ite (measurableSet_upperBox_rel.preimage (measurable_swap.comp measurable_fst))
      measurable_const measurable_const
  exact (((measurable_of_countable w).comp (h1.add hi1)).mul
    (hg.comp (measurable_fst.comp measurable_fst))).mul
    (((measurable_of_countable w).comp (h2.add hi2)).mul
      (hg.comp (measurable_snd.comp measurable_fst)))

open Classical in
private theorem expected_nullOffDiagSum_single (w : ℕ → ℝ) (W : ℝ) (hw : ∀ n, |w n| ≤ W)
    {g : NullPoint → ℝ} (hg : Measurable g) (M : ℝ) (hM : ∀ p, |g p| ≤ M)
    (m i j : ℕ) (hi_lt : i < m + 2) (hj_lt : j < m + 2) (hne : i ≠ j) :
    (∫ x, (w (natCountIn (upperBox (x i)) (m + 2, x)) * g (x i)) *
          (w (natCountIn (upperBox (x j)) (m + 2, x)) * g (x j))
      ∂placementLaw (volume : Measure NullPoint)) =
      ∫ q : (NullPoint × NullPoint) × (ℕ → NullPoint),
        (w (natCountIn (upperBox q.1.1) (m, q.2) +
            (if q.1.2 ∈ upperBox q.1.1 then 1 else 0)) * g q.1.1) *
        (w (natCountIn (upperBox q.1.2) (m, q.2) +
            (if q.1.1 ∈ upperBox q.1.2 then 1 else 0)) * g q.1.2)
      ∂(((volume : Measure NullPoint).prod (volume : Measure NullPoint)).prod
        (placementLaw (volume : Measure NullPoint))) := by
  let μ : Measure NullPoint := volume
  have hW0 : 0 ≤ W := (abs_nonneg _).trans (hw 0)
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM (0, 0))
  have hWM2 : ∀ (n₁ n₂ : ℕ) (p₁ p₂ : NullPoint),
      ‖(w n₁ * g p₁) * (w n₂ * g p₂)‖ ≤ (W * M) ^ 2 := fun n₁ n₂ p₁ p₂ => by
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, sq]
    have h1 : |w n₁| * |g p₁| ≤ W * M := mul_le_mul (hw n₁) (hM p₁) (abs_nonneg _) hW0
    have h2 : |w n₂| * |g p₂| ≤ W * M := mul_le_mul (hw n₂) (hM p₂) (abs_nonneg _) hW0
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
  let ins2 : (NullPoint × NullPoint) × (ℕ → NullPoint) → (ℕ → NullPoint) :=
    fun q => insertPoint i (q.1.1, insertPoint j' (q.1.2, q.2))
  let F : (ℕ → NullPoint) → ℝ := fun x =>
    (w (natCountIn (upperBox (x i)) (m + 2, x)) * g (x i)) *
    (w (natCountIn (upperBox (x j)) (m + 2, x)) * g (x j))
  let term2m : (NullPoint × NullPoint) × (ℕ → NullPoint) → ℝ := fun q =>
    (w (natCountIn (upperBox q.1.1) (m, q.2) +
        (if q.1.2 ∈ upperBox q.1.1 then 1 else 0)) * g q.1.1) *
    (w (natCountIn (upperBox q.1.2) (m, q.2) +
        (if q.1.1 ∈ upperBox q.1.2 then 1 else 0)) * g q.1.2)
  have hF_meas : Measurable F :=
    (((measurable_of_countable w).comp
        (measurable_natCountIn_upperBox_comp (m + 2)
          (measurable_pi_apply i) measurable_id)).mul
      (hg.comp (measurable_pi_apply i))).mul
    (((measurable_of_countable w).comp
        (measurable_natCountIn_upperBox_comp (m + 2)
          (measurable_pi_apply j) measurable_id)).mul
      (hg.comp (measurable_pi_apply j)))
  have hpt : ∀ (p₁ p₂ : NullPoint) (x : ℕ → NullPoint),
      F (ins2 ((p₁, p₂), x)) = term2m ((p₁, p₂), x) := by
    intro p₁ p₂ x
    have hev1 : ins2 ((p₁, p₂), x) i = p₁ := insertPoint_self i _
    have hev2 : ins2 ((p₁, p₂), x) j = p₂ := by
      dsimp only [ins2]
      rw [← hskip, insertPoint_skip]
      dsimp only
      exact insertPoint_self j' (p₂, x)
    have hsum_ins2 : ∀ B : Set NullPoint,
        natCountIn B (m + 2, ins2 ((p₁, p₂), x)) =
          (if p₁ ∈ B then 1 else 0) + (if p₂ ∈ B then 1 else 0) + natCountIn B (m, x) := by
      intro B
      have h1 := sum_insertPoint (B.indicator fun _ => (1 : ℝ)) hi_le
        (p₁, insertPoint j' (p₂, x))
      have h2 := sum_insertPoint (B.indicator fun _ => (1 : ℝ)) hj'_le (p₂, x)
      rw [h2] at h1
      have hcast : (natCountIn B (m + 2, ins2 ((p₁, p₂), x)) : ℝ) =
          ((if p₁ ∈ B then (1 : ℕ) else 0) + (if p₂ ∈ B then (1 : ℕ) else 0) +
            natCountIn B (m, x) : ℕ) := by
        rw [natCountIn_cast_eq_countIn, countIn]
        push_cast
        rw [natCountIn_cast_eq_countIn, countIn]
        have hi1 : B.indicator (fun _ => (1 : ℝ)) p₁ = if p₁ ∈ B then 1 else 0 := by
          by_cases hp : p₁ ∈ B <;> simp [hp]
        have hi2 : B.indicator (fun _ => (1 : ℝ)) p₂ = if p₂ ∈ B then 1 else 0 := by
          by_cases hp : p₂ ∈ B <;> simp [hp]
        linarith
      exact_mod_cast hcast
    have hc1 : natCountIn (upperBox p₁) (m + 2, ins2 ((p₁, p₂), x)) =
        natCountIn (upperBox p₁) (m, x) + (if p₂ ∈ upperBox p₁ then 1 else 0) := by
      rw [hsum_ins2, ite_eq_right (fun h => (notMem_upperBox_self p₁ h).elim),
        zero_add, add_comm]
    have hc2 : natCountIn (upperBox p₂) (m + 2, ins2 ((p₁, p₂), x)) =
        natCountIn (upperBox p₂) (m, x) + (if p₁ ∈ upperBox p₂ then 1 else 0) := by
      rw [hsum_ins2, ite_eq_right (fun h => (notMem_upperBox_self p₂ h).elim),
        add_zero, add_comm]
    dsimp only [F, term2m]
    rw [hev1, hev2, hc1, hc2]
  have hstep1 : (∫ x, F x ∂placementLaw μ) =
      ∫ p₁ : NullPoint, (∫ y, F (insertPoint i (p₁, y)) ∂placementLaw μ) ∂μ := by
    conv_lhs => rw [← map_insertPoint μ i]
    rw [integral_map (measurable_insertPoint i).aemeasurable hF_meas.aestronglyMeasurable]
    exact integral_prod _ (Integrable.of_bound
      (hF_meas.comp (measurable_insertPoint i)).aestronglyMeasurable ((W * M) ^ 2)
      (Filter.Eventually.of_forall fun _ => hWM2 _ _ _ _))
  have hstep2 : ∀ p₁ : NullPoint,
      (∫ y, F (insertPoint i (p₁, y)) ∂placementLaw μ) =
        ∫ p₂ : NullPoint, (∫ x, term2m ((p₁, p₂), x) ∂placementLaw μ) ∂μ := by
    intro p₁
    have hFm : Measurable fun y : ℕ → NullPoint => F (insertPoint i (p₁, y)) :=
      hF_meas.comp ((measurable_insertPoint i).comp (measurable_const.prodMk measurable_id))
    have hFm2 : Measurable fun x : NullPoint × (ℕ → NullPoint) =>
        F (insertPoint i (p₁, insertPoint j' x)) :=
      hFm.comp (measurable_insertPoint j')
    conv_lhs => rw [← map_insertPoint μ j']
    rw [integral_map (measurable_insertPoint j').aemeasurable hFm.aestronglyMeasurable]
    rw [integral_prod (fun x : NullPoint × (ℕ → NullPoint) =>
        F (insertPoint i (p₁, insertPoint j' x)))
      (Integrable.of_bound hFm2.aestronglyMeasurable ((W * M) ^ 2)
        (Filter.Eventually.of_forall fun _ => hWM2 _ _ _ _))]
    refine integral_congr_ae (Filter.Eventually.of_forall fun p₂ => ?_)
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    exact hpt p₁ p₂ x
  have ht_int_m : Integrable term2m ((μ.prod μ).prod (placementLaw μ)) :=
    Integrable.of_bound
      ((measurable_offDiagTerm2 w hg).comp
        (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      ((W * M) ^ 2) (Filter.Eventually.of_forall fun _ => hWM2 _ _ _ _)
  change (∫ x, F x ∂placementLaw μ) = ∫ q, term2m q ∂((μ.prod μ).prod (placementLaw μ))
  rw [hstep1]
  simp_rw [hstep2]
  rw [integral_prod _ ht_int_m]
  exact (integral_prod _ ht_int_m.integral_prod_left).symm

open Classical in
private theorem expected_nullOffDiagSum (r : ℝ≥0) (w : ℕ → ℝ) (W : ℝ) (hw : ∀ n, |w n| ≤ W)
    {g : NullPoint → ℝ} (hg : Measurable g) (M : ℝ) (hM : ∀ p, |g p| ≤ M) :
    (∫ ω, nullOffDiagSum w g ω ∂spatialLaw r (volume : Measure NullPoint)) =
      (r : ℝ) ^ 2 * ∫ p : NullPoint × NullPoint,
        g p.1 * g p.2 *
          (∫ a : ℕ, (∫ b : ℕ, (∫ c : ℕ,
              w (a + c + (if p.2 ∈ upperBox p.1 then 1 else 0)) *
              w (b + c + (if p.1 ∈ upperBox p.2 then 1 else 0))
            ∂poissonMeasure (r * ((volume : Measure NullPoint)
              (upperBox p.1 ∩ upperBox p.2)).toNNReal))
            ∂poissonMeasure (r * ((volume : Measure NullPoint)
              (upperBox p.2 \ upperBox p.1)).toNNReal))
            ∂poissonMeasure (r * ((volume : Measure NullPoint)
              (upperBox p.1 \ upperBox p.2)).toNNReal))
        ∂((volume : Measure NullPoint).prod (volume : Measure NullPoint)) := by
  have hW0 : 0 ≤ W := (abs_nonneg _).trans (hw 0)
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM (0, 0))
  have hWM2 : ∀ (n₁ n₂ : ℕ) (p₁ p₂ : NullPoint),
      ‖(w n₁ * g p₁) * (w n₂ * g p₂)‖ ≤ (W * M) ^ 2 := fun n₁ n₂ p₁ p₂ => by
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, sq]
    have h1 : |w n₁| * |g p₁| ≤ W * M := mul_le_mul (hw n₁) (hM p₁) (abs_nonneg _) hW0
    have h2 : |w n₂| * |g p₂| ≤ W * M := mul_le_mul (hw n₂) (hM p₂) (abs_nonneg _) hW0
    exact mul_le_mul h1 h2 (by positivity) (by positivity)
  have hS_int : Integrable (nullOffDiagSum w g) (spatialLaw r (volume : Measure NullPoint)) := by
    refine (((integrable_size_square r).comp_fst
      (placementLaw (volume : Measure NullPoint))).const_mul ((W * M) ^ 2)).mono'
      (measurable_nullOffDiagSum w hg).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω => ?_)
    refine (norm_sum_le _ _).trans ?_
    refine (Finset.sum_le_sum fun ij _ => hWM2 _ _ _ _).trans ?_
    rw [Finset.sum_const, Finset.offDiag_card, Finset.card_range, nsmul_eq_mul]
    have hle : ((ω.1 * ω.1 - ω.1 : ℕ) : ℝ) ≤ (ω.1 : ℝ) ^ 2 := by
      have hnat : ω.1 * ω.1 - ω.1 ≤ ω.1 * ω.1 := Nat.sub_le _ _
      exact_mod_cast (by simp [sq, hnat] : ω.1 * ω.1 - ω.1 ≤ ω.1 ^ 2)
    nlinarith [sq_nonneg (W * M)]
  let μ : Measure NullPoint := volume
  let term2 : ℕ × ((NullPoint × NullPoint) × (ℕ → NullPoint)) → ℝ := fun q =>
    (w (natCountIn (upperBox q.2.1.1) (q.1, q.2.2) +
        (if q.2.1.2 ∈ upperBox q.2.1.1 then 1 else 0)) * g q.2.1.1) *
    (w (natCountIn (upperBox q.2.1.2) (q.1, q.2.2) +
        (if q.2.1.1 ∈ upperBox q.2.1.2 then 1 else 0)) * g q.2.1.2)
  have hterm2_meas : Measurable term2 := measurable_offDiagTerm2 w hg
  have hterm2_int : Integrable term2
      ((poissonMeasure r).prod ((μ.prod μ).prod (placementLaw μ))) :=
    Integrable.of_bound hterm2_meas.aestronglyMeasurable ((W * M) ^ 2)
      (Filter.Eventually.of_forall fun _ => hWM2 _ _ _ _)
  let J : ℕ → ℝ := fun m =>
    ∫ q : (NullPoint × NullPoint) × (ℕ → NullPoint), term2 (m, q)
      ∂((μ.prod μ).prod (placementLaw μ))
  let T : ℕ → ℝ := fun n => ∫ x, nullOffDiagSum w g (n, x) ∂placementLaw μ
  have hJ : Integrable J (poissonMeasure r) := hterm2_int.integral_prod_left
  have hT : Integrable T (poissonMeasure r) := hS_int.integral_prod_left
  have hT0 : T 0 = 0 := by simp [T, nullOffDiagSum]
  have hT1 : T 1 = 0 := by simp [T, nullOffDiagSum]
  have hTs : ∀ m : ℕ, T (m + 2) = ((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) * J m := by
    intro m
    have hmij : ∀ ij : ℕ × ℕ, Measurable fun x : ℕ → NullPoint =>
        (w (natCountIn (upperBox (x ij.1)) (m + 2, x)) * g (x ij.1)) *
        (w (natCountIn (upperBox (x ij.2)) (m + 2, x)) * g (x ij.2)) := fun ij =>
      (((measurable_of_countable w).comp
          (measurable_natCountIn_upperBox_comp (m + 2)
            (measurable_pi_apply ij.1) measurable_id)).mul
        (hg.comp (measurable_pi_apply ij.1))).mul
      (((measurable_of_countable w).comp
          (measurable_natCountIn_upperBox_comp (m + 2)
            (measurable_pi_apply ij.2) measurable_id)).mul
        (hg.comp (measurable_pi_apply ij.2)))
    have hintij : ∀ ij : ℕ × ℕ, Integrable (fun x : ℕ → NullPoint =>
        (w (natCountIn (upperBox (x ij.1)) (m + 2, x)) * g (x ij.1)) *
        (w (natCountIn (upperBox (x ij.2)) (m + 2, x)) * g (x ij.2)))
        (placementLaw μ) := fun ij =>
      Integrable.of_bound (hmij ij).aestronglyMeasurable ((W * M) ^ 2)
        (Filter.Eventually.of_forall fun _ => hWM2 _ _ _ _)
    dsimp only [T, nullOffDiagSum]
    rw [integral_finsetSum _ fun ij _ => hintij ij]
    have hsingle : ∀ ij ∈ (Finset.range (m + 2)).offDiag,
        (∫ x, (w (natCountIn (upperBox (x ij.1)) (m + 2, x)) * g (x ij.1)) *
              (w (natCountIn (upperBox (x ij.2)) (m + 2, x)) * g (x ij.2))
          ∂placementLaw μ) = J m := by
      intro ⟨i, j⟩ hij
      rcases Finset.mem_offDiag.mp hij with ⟨hi, hj, hne⟩
      exact expected_nullOffDiagSum_single w W hw hg M hM m i j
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
  have hleft : ∫ ω, nullOffDiagSum w g ω ∂spatialLaw r μ = ∫ n, T n ∂poissonMeasure r :=
    integral_prod _ hS_int
  rw [hleft, hTJ]
  congr 1
  have hJp : ∫ n, J n ∂poissonMeasure r =
      ∫ p : NullPoint × NullPoint, (∫ n, (∫ x, term2 (n, (p, x)) ∂placementLaw μ)
        ∂poissonMeasure r) ∂(μ.prod μ) := by
    have h1 : ∀ n, J n = ∫ p : NullPoint × NullPoint,
        (∫ x, term2 (n, (p, x)) ∂placementLaw μ) ∂(μ.prod μ) := fun n =>
      integral_prod _ (Integrable.of_bound
        ((hterm2_meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable)
        ((W * M) ^ 2) (Filter.Eventually.of_forall fun _ => hWM2 _ _ _ _))
    simp only [h1]
    refine integral_integral_swap (f := fun (n : ℕ) (p : NullPoint × NullPoint) =>
      ∫ x, term2 (n, (p, x)) ∂placementLaw μ) ?_
    have h2 : StronglyMeasurable fun q : (ℕ × (NullPoint × NullPoint)) × (ℕ → NullPoint) =>
        term2 (q.1.1, (q.1.2, q.2)) :=
      (hterm2_meas.comp ((measurable_fst.comp measurable_fst).prodMk
        ((measurable_snd.comp measurable_fst).prodMk measurable_snd))).stronglyMeasurable
    refine Integrable.of_bound
      (h2.integral_prod_right' (ν := placementLaw μ)).aestronglyMeasurable ((W * M) ^ 2)
      (Filter.Eventually.of_forall fun _ => ?_)
    refine (norm_integral_le_of_norm_le_const (Filter.Eventually.of_forall fun _ =>
      hWM2 _ _ _ _)).trans (le_of_eq ?_)
    rw [probReal_univ, mul_one]
  rw [hJp]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ⟨p₁, p₂⟩ => ?_)
  dsimp only
  have hpm2 : Measurable fun ω : ℕ × (ℕ → NullPoint) => term2 (ω.1, ((p₁, p₂), ω.2)) :=
    hterm2_meas.comp (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))
  have hpint : Integrable (fun ω : ℕ × (ℕ → NullPoint) => term2 (ω.1, ((p₁, p₂), ω.2)))
      ((poissonMeasure r).prod (placementLaw μ)) :=
    Integrable.of_bound hpm2.aestronglyMeasurable ((W * M) ^ 2)
      (Filter.Eventually.of_forall fun _ => hWM2 _ _ _ _)
  have h3 : ∫ n, (∫ x, term2 (n, ((p₁, p₂), x)) ∂placementLaw μ) ∂poissonMeasure r =
      ∫ ω, term2 (ω.1, ((p₁, p₂), ω.2)) ∂spatialLaw r μ :=
    (integral_prod _ hpint).symm
  rw [h3]
  set B₀ : Set NullPoint := upperBox p₁ \ upperBox p₂
  set B₁ : Set NullPoint := upperBox p₂ \ upperBox p₁
  set B₂ : Set NullPoint := upperBox p₁ ∩ upperBox p₂
  have hA1 : MeasurableSet (upperBox p₁) := measurableSet_Ioi.prod measurableSet_Ioi
  have hA2 : MeasurableSet (upperBox p₂) := measurableSet_Ioi.prod measurableSet_Ioi
  have h01 : Disjoint B₀ B₁ := Set.disjoint_left.mpr fun _ h1 h2 => h1.2 h2.1
  have h02 : Disjoint B₀ B₂ := Set.disjoint_left.mpr fun _ h1 h2 => h1.2 h2.2
  have h12 : Disjoint B₁ B₂ := Set.disjoint_left.mpr fun _ h1 h2 => h1.2 h2.1
  have hu1 : upperBox p₁ = B₀ ∪ B₂ := (Set.sdiff_union_inter (upperBox p₁) (upperBox p₂)).symm
  have hu2 : upperBox p₂ = B₁ ∪ B₂ := by
    dsimp only [B₁, B₂]
    rw [Set.inter_comm]
    exact (Set.sdiff_union_inter (upperBox p₂) (upperBox p₁)).symm
  have hrew : (fun ω : ℕ × (ℕ → NullPoint) => term2 (ω.1, ((p₁, p₂), ω.2))) =
      fun ω => g p₁ * g p₂ *
        (w (natCountIn B₀ ω + natCountIn B₂ ω + (if p₂ ∈ upperBox p₁ then 1 else 0)) *
         w (natCountIn B₁ ω + natCountIn B₂ ω + (if p₁ ∈ upperBox p₂ then 1 else 0))) := by
    funext ω
    dsimp only [term2]
    rw [hu1, natCountIn_union_disjoint B₀ B₂ h02 ω, ← hu1,
      hu2, natCountIn_union_disjoint B₁ B₂ h12 ω]
    ring
  rw [hrew, integral_const_mul]
  congr 1
  exact integral_three_disjoint_natCountIn r B₀ B₁ B₂ (hA1.diff hA2) (hA2.diff hA1)
    (hA1.inter hA2) h01 h02 h12
    (fun a b c => w (a + c + (if p₂ ∈ upperBox p₁ then 1 else 0)) *
      w (b + c + (if p₁ ∈ upperBox p₂ then 1 else 0))) (W ^ 2)
    (fun a b c => by rw [abs_mul, sq]; exact mul_le_mul (hw _) (hw _) (abs_nonneg _) hW0)

private theorem nullWeightedSum_sq_eq (w : ℕ → ℝ) (g : NullPoint → ℝ)
    (ω : ℕ × (ℕ → NullPoint)) :
    (nullWeightedSum w g ω) ^ 2 =
      nullWeightedSum (fun n => (w n) ^ 2) (fun p => (g p) ^ 2) ω +
      nullOffDiagSum w g ω := by
  unfold nullWeightedSum nullOffDiagSum
  rw [sq, Finset.sum_mul_sum, ← Finset.sum_product']
  have hpart : (Finset.range ω.1 ×ˢ Finset.range ω.1) =
      (Finset.range ω.1).diag ∪ (Finset.range ω.1).offDiag :=
    (Finset.diag_union_offDiag (Finset.range ω.1)).symm
  rw [hpart, Finset.sum_union (Finset.disjoint_diag_offDiag _)]
  congr 1
  rw [Finset.sum_diag]
  refine Finset.sum_congr rfl fun i _ => by ring

theorem integral_poisson_binomWeight (lam : ℝ≥0) (k : ℕ)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    (∫ n : ℕ, binomWeight n k ε ∂poissonMeasure lam) =
      (ε * (lam : ℝ)) ^ k / (k.factorial : ℝ) * Real.exp (-(ε * (lam : ℝ))) := by
  have hint : Integrable (fun n : ℕ => binomWeight n k ε) (poissonMeasure lam) :=
    Integrable.of_bound (measurable_of_countable _).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun n => by
        rw [Real.norm_eq_abs, abs_of_nonneg (binomWeight_nonneg hε0 hε1)]
        exact binomWeight_le_one hε0 hε1)
  have hs := hasSum_integral_poissonMeasure hint
  let f : ℕ → ℝ := fun n =>
    (Real.exp (-(lam : ℝ)) * (lam : ℝ) ^ n / (n.factorial : ℝ)) * binomWeight n k ε
  have hf_sum : HasSum f (∫ n : ℕ, binomWeight n k ε ∂poissonMeasure lam) := by
    simpa only [smul_eq_mul] using hs
  have htarget : HasSum f
      ((ε * (lam : ℝ)) ^ k / (k.factorial : ℝ) * Real.exp (-(ε * (lam : ℝ)))) := by
    rw [← hasSum_nat_add_iff' k]
    have hzero : ∑ i ∈ Finset.range k, f i = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      have hlt : ¬ k ≤ i := not_le.mpr (Finset.mem_range.mp hi)
      simp [f, binomWeight, hlt]
    rw [hzero, sub_zero]
    have hexp : HasSum (fun j : ℕ => ((lam : ℝ) * (1 - ε)) ^ j / (j.factorial : ℝ))
        (Real.exp ((lam : ℝ) * (1 - ε))) := by
      simpa [Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp ((lam : ℝ) * (1 - ε))
    have hscaled := hexp.mul_left
      (Real.exp (-(lam : ℝ)) * ((ε * (lam : ℝ)) ^ k / (k.factorial : ℝ)))
    have hlim : Real.exp (-(lam : ℝ)) * ((ε * (lam : ℝ)) ^ k / (k.factorial : ℝ)) *
        Real.exp ((lam : ℝ) * (1 - ε)) =
        (ε * (lam : ℝ)) ^ k / (k.factorial : ℝ) * Real.exp (-(ε * (lam : ℝ))) := by
      have hexp_mul : Real.exp (-(lam : ℝ)) * Real.exp ((lam : ℝ) * (1 - ε)) =
          Real.exp (-(ε * (lam : ℝ))) := by
        rw [← Real.exp_add]; congr 1; ring
      calc
        Real.exp (-(lam : ℝ)) * ((ε * (lam : ℝ)) ^ k / (k.factorial : ℝ)) *
            Real.exp ((lam : ℝ) * (1 - ε))
            = (ε * (lam : ℝ)) ^ k / (k.factorial : ℝ) *
                (Real.exp (-(lam : ℝ)) * Real.exp ((lam : ℝ) * (1 - ε))) := by ring
        _ = (ε * (lam : ℝ)) ^ k / (k.factorial : ℝ) * Real.exp (-(ε * (lam : ℝ))) := by
              rw [hexp_mul]
    rw [hlim] at hscaled
    refine hscaled.congr_fun fun j => ?_
    dsimp only [f, binomWeight]
    have hle : k ≤ j + k := Nat.le_add_left k j
    rw [ite_eq_left hle, Nat.add_sub_cancel]
    have hchoose : (Nat.choose (j + k) k : ℝ) * (k.factorial : ℝ) * (j.factorial : ℝ) =
        ((j + k).factorial : ℝ) := by
      have hnat : Nat.choose (j + k) k * k.factorial * j.factorial = (j + k).factorial := by
        simpa [Nat.add_sub_cancel] using Nat.choose_mul_factorial_mul_factorial hle
      exact_mod_cast hnat
    have hnek : (k.factorial : ℝ) ≠ 0 := by positivity
    have hnej : (j.factorial : ℝ) ≠ 0 := by positivity
    have hnejk : ((j + k).factorial : ℝ) ≠ 0 := by positivity
    have hchoose_eq : (Nat.choose (j + k) k : ℝ) =
        ((j + k).factorial : ℝ) / ((k.factorial : ℝ) * (j.factorial : ℝ)) := by
      rw [eq_div_iff (mul_ne_zero hnek hnej)]; linarith
    rw [hchoose_eq, pow_add, mul_pow, mul_pow]
    field_simp [hnek, hnej, hnejk]
  exact hf_sum.unique htarget

theorem integral_poisson_sorkinWeight (lam : ℝ≥0) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    (∫ n : ℕ, sorkinWeight ε n ∂poissonMeasure lam) = bdsExpKernel (ε * (lam : ℝ)) := by
  have hint : ∀ k : ℕ, Integrable (fun n : ℕ => binomWeight n k ε) (poissonMeasure lam) := fun k =>
    Integrable.of_bound (measurable_of_countable _).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun n => by
        rw [Real.norm_eq_abs, abs_of_nonneg (binomWeight_nonneg hε0 hε1)]
        exact binomWeight_le_one hε0 hε1)
  have h01 : Integrable (fun n : ℕ => binomWeight n 0 ε - 2 * binomWeight n 1 ε)
      (poissonMeasure lam) := (hint 0).sub ((hint 1).const_mul 2)
  unfold sorkinWeight
  rw [integral_add h01 (hint 2), integral_sub (hint 0) ((hint 1).const_mul 2), integral_const_mul,
    integral_poisson_binomWeight lam 0 hε0 hε1,
    integral_poisson_binomWeight lam 1 hε0 hε1,
    integral_poisson_binomWeight lam 2 hε0 hε1]
  unfold bdsExpKernel
  have h2 : ((2 : ℕ).factorial : ℝ) = 2 := by norm_num
  rw [h2]
  simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_mul, pow_one,
    Nat.factorial_one]
  ring

theorem expected_smearedTipSum (D : Diamond) (r : ℝ≥0) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    {phi : Event → ℝ} (hphi : Continuous phi) :
    (∫ ω, smearedTipSum D ε phi ω ∂poissonLaw D r) =
      (r : ℝ) * ∫ t in (0 : ℝ)..1, ∫ s in (0 : ℝ)..1,
        phi (D.place (1 - s, 1 - t)) * bdsExpKernel (ε * (r : ℝ) * s * t) := by
  have hmp := nullMap_measurePreserving D r
  rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable
    (measurable_smearedTipSum D ε hphi).aestronglyMeasurable]
  unfold smearedTipSum
  rw [integral_congr_ae (weightedTipSum_nullMap_ae D r (sorkinWeight ε) phi)]
  obtain ⟨M, _, hbound⟩ := continuous_bound_on_diamond_abs D hphi
  have hg_bound : ∀ p : NullPoint, |phi (D.event p)| ≤ M := fun p =>
    hbound (D.event p) (by rw [← D.range_event]; exact Set.mem_range_self _)
  have hg_meas : Measurable (fun p : NullPoint => phi (D.event p)) :=
    hphi.measurable.comp (measurable_diamond_event D)
  rw [expected_nullWeightedSum r (sorkinWeight ε) 2 (abs_sorkinWeight_le hε0 hε1)
    hg_meas M hg_bound]
  congr 1
  have hinner : ∀ p : NullPoint,
      phi (D.event p) * (∫ n : ℕ, sorkinWeight ε n ∂poissonMeasure
        (r * ((volume : Measure NullPoint) (upperBox p)).toNNReal)) =
      phi (D.place ((p.1 : ℝ), (p.2 : ℝ))) *
        bdsExpKernel (ε * (r : ℝ) * ((1 - (p.1 : ℝ)) * (1 - (p.2 : ℝ)))) := by
    intro p
    rw [integral_poisson_sorkinWeight _ hε0 hε1]
    have hcoe : ((r * ((volume : Measure NullPoint) (upperBox p)).toNNReal : ℝ≥0) : ℝ) =
        (r : ℝ) * ((1 - (p.1 : ℝ)) * (1 - (p.2 : ℝ))) := by
      rw [NNReal.coe_mul, ← upperBox_measure_real' p]
      rfl
    rw [hcoe, Diamond.event]
    ring_nf
  simp_rw [hinner]
  let F : ℝ × ℝ → ℝ := fun p =>
    phi (D.place (p.1, p.2)) * bdsExpKernel (ε * (r : ℝ) * ((1 - p.1) * (1 - p.2)))
  have hF : Continuous F :=
    (hphi.comp (continuous_const.add D.linearPart.toContinuousLinearEquiv.continuous)).mul
      (continuous_bdsExpKernel.comp
        (continuous_const.mul ((continuous_const.sub continuous_fst).mul
          (continuous_const.sub continuous_snd))))
  change (∫ p : I × I, F ((p.1 : ℝ), (p.2 : ℝ))) = _
  rw [integral_unitSquare_eq_double hF]
  have hsubX : ∀ y : ℝ,
      (∫ x in (0 : ℝ)..1, F (x, y)) =
        ∫ s in (0 : ℝ)..1, phi (D.place (1 - s, y)) *
          bdsExpKernel (ε * (r : ℝ) * (s * (1 - y))) := by
    intro y
    have hcomp := intervalIntegral.integral_comp_sub_left
      (f := fun x : ℝ => F (x, y)) (a := (0 : ℝ)) (b := 1) (1 : ℝ)
    simpa [F] using hcomp.symm
  simp_rw [hsubX]
  have hcompY := intervalIntegral.integral_comp_sub_left
    (f := fun y : ℝ => ∫ s in (0 : ℝ)..1, phi (D.place (1 - s, y)) *
      bdsExpKernel (ε * (r : ℝ) * (s * (1 - y))))
    (a := (0 : ℝ)) (b := 1) (1 : ℝ)
  have hcompY' : (∫ y in (0 : ℝ)..1, ∫ s in (0 : ℝ)..1,
      phi (D.place (1 - s, y)) * bdsExpKernel (ε * (r : ℝ) * (s * (1 - y)))) =
      ∫ t in (0 : ℝ)..1, ∫ s in (0 : ℝ)..1,
        phi (D.place (1 - s, 1 - t)) * bdsExpKernel (ε * (r : ℝ) * (s * t)) := by
    simpa using hcompY.symm
  rw [hcompY']
  refine intervalIntegral.integral_congr fun t _ => ?_
  refine intervalIntegral.integral_congr fun s _ => ?_
  congr 2; ring

theorem expected_smearedDAlembertian2d_eq_unsmeared (D : Diamond) (density : ℝ≥0)
    {scale : ℝ} (hscale : 0 < scale) (hreg : 1 ≤ (density : ℝ) * scale ^ 2)
    {phi : Event → ℝ} (hphi : Continuous phi) :
    (∫ ω, smearedDAlembertian2d D density scale phi ω
        ∂poissonLaw D (intensity D density)) =
      ∫ ω, discreteDAlembertian2d D (effectiveDensity scale) phi ω
        ∂poissonLaw D (intensity D (effectiveDensity scale)) := by
  have hε0 : 0 ≤ smearingParam density scale := by unfold smearingParam; positivity
  have hε1 : smearingParam density scale ≤ 1 := by
    unfold smearingParam; exact inv_le_one_of_one_le₀ hreg
  have htip_int := (memLp_smearedTipSum D (intensity D density) hε0 hε1 hphi).integrable one_le_two
  unfold smearedDAlembertian2d
  rw [integral_const_mul, integral_add (integrable_const _) (htip_int.const_mul _),
    integral_const, probReal_univ, one_smul, integral_const_mul,
    expected_smearedTipSum D (intensity D density) hε0 hε1 hphi,
    expected_discreteDAlembertian2d_integral D (effectiveDensity scale) hphi]
  have hρ_pos : 0 < (density : ℝ) := by
    by_contra hle
    have h0 : (density : ℝ) = 0 := le_antisymm (not_lt.mp hle) density.coe_nonneg
    rw [h0, zero_mul] at hreg
    linarith
  have hsne : scale ^ 2 ≠ 0 := by positivity
  have hρne : (density : ℝ) ≠ 0 := hρ_pos.ne'
  have heff : (effectiveDensity scale : ℝ) = 1 / scale ^ 2 := by
    change (scale ^ 2)⁻¹ = 1 / scale ^ 2
    rw [one_div]
  set r₁ : ℝ := smearingParam density scale * ((intensity D density : ℝ≥0) : ℝ)
  set r₂ : ℝ := (effectiveDensity scale : ℝ) * (volume : Measure Event).real D.region
  have hεr : r₁ = r₂ := by
    dsimp only [r₁, r₂]
    have hr : ((intensity D density : ℝ≥0) : ℝ) =
        (density : ℝ) * (volume : Measure Event).real D.region := rfl
    rw [hr, smearingParam, heff]
    field_simp [hρne, hsne]
  have hpref : 2 / scale ^ 2 = 2 * (effectiveDensity scale : ℝ) := by
    rw [heff]; ring
  rw [hpref]
  congr 1
  congr 1
  calc
    2 * smearingParam density scale *
        (((intensity D density : ℝ≥0) : ℝ) *
          ∫ t in (0 : ℝ)..1, ∫ s in (0 : ℝ)..1,
            phi (D.place (1 - s, 1 - t)) * bdsExpKernel (r₁ * s * t))
        = 2 * r₁ * ∫ t in (0 : ℝ)..1, ∫ s in (0 : ℝ)..1,
            phi (D.place (1 - s, 1 - t)) * bdsExpKernel (r₁ * s * t) := by
          dsimp only [r₁]; ring
    _ = 2 * r₂ * ∫ t in (0 : ℝ)..1, ∫ s in (0 : ℝ)..1,
          phi (D.place (1 - s, 1 - t)) * bdsExpKernel (r₂ * s * t) := by
          rw [hεr]

theorem expected_smearedDAlembertian2d_const (D : Diamond) (density : ℝ≥0)
    {scale : ℝ} (hscale : 0 < scale) (hreg : 1 ≤ (density : ℝ) * scale ^ 2) (c : ℝ) :
    (∫ ω, smearedDAlembertian2d D density scale (fun _ => c) ω
        ∂poissonLaw D (intensity D density)) =
      2 * (effectiveDensity scale : ℝ) * c *
        (((effectiveDensity scale : ℝ) * (volume : Measure Event).real D.region - 1) *
          Real.exp (-((effectiveDensity scale : ℝ) * (volume : Measure Event).real D.region))) := by
  rw [expected_smearedDAlembertian2d_eq_unsmeared D density hscale hreg continuous_const]
  exact expected_discreteDAlembertian2d_const D (effectiveDensity scale) c

private def descPow (m : ℕ) (s : ℝ) (w : ℕ) : ℝ :=
  (Nat.descFactorial w m : ℝ) * s ^ (w - m)

private theorem hasSum_poisson_descPow (γ : ℝ≥0) (m : ℕ) (s : ℝ) :
    HasSum (fun w : ℕ =>
      (Real.exp (-(γ : ℝ)) * (γ : ℝ) ^ w / (w.factorial : ℝ)) * descPow m s w)
      ((γ : ℝ) ^ m * Real.exp ((γ : ℝ) * (s - 1))) := by
  dsimp only [descPow]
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
    have hm : Real.exp (-(γ : ℝ)) * Real.exp ((γ : ℝ) * s) = Real.exp ((γ : ℝ) * (s - 1)) := by
      rw [← Real.exp_add]; congr 1; ring
    calc
      Real.exp (-(γ : ℝ)) * (γ : ℝ) ^ m * Real.exp ((γ : ℝ) * s)
          = (γ : ℝ) ^ m * (Real.exp (-(γ : ℝ)) * Real.exp ((γ : ℝ) * s)) := by ring
      _ = (γ : ℝ) ^ m * Real.exp ((γ : ℝ) * (s - 1)) := by rw [hm]
  rw [hlim] at hscaled
  refine hscaled.congr_fun fun j => ?_
  rw [Nat.add_sub_cancel]
  have hdf : (Nat.descFactorial (j + m) m : ℝ) * (j.factorial : ℝ) = ((j + m).factorial : ℝ) := by
    exact_mod_cast descFactorial_mul_fact j m
  have hnej : (j.factorial : ℝ) ≠ 0 := by positivity
  have hnejm : ((j + m).factorial : ℝ) ≠ 0 := by positivity
  have hdf_eq : (Nat.descFactorial (j + m) m : ℝ) =
      ((j + m).factorial : ℝ) / (j.factorial : ℝ) := by
    rw [eq_div_iff hnej]; exact hdf
  rw [hdf_eq, pow_add, mul_pow]
  field_simp [hnej, hnejm]

private theorem integrable_poisson_descPow (γ : ℝ≥0) (m : ℕ) {s : ℝ} (hs0 : 0 ≤ s) :
    Integrable (descPow m s) (poissonMeasure γ) := by
  rw [integrable_poissonMeasure_iff]
  refine (hasSum_poisson_descPow γ m s).summable.congr fun w => ?_
  dsimp only [descPow]
  have hnn : 0 ≤ (Nat.descFactorial w m : ℝ) * s ^ (w - m) := by positivity
  rw [Real.norm_of_nonneg hnn]

private theorem integral_poisson_descPow (γ : ℝ≥0) (m : ℕ) {s : ℝ} (hs0 : 0 ≤ s) :
    (∫ w : ℕ, descPow m s w ∂poissonMeasure γ) =
      (γ : ℝ) ^ m * Real.exp ((γ : ℝ) * (s - 1)) := by
  have hs := hasSum_integral_poissonMeasure (integrable_poisson_descPow γ m hs0)
  have hhas : HasSum (fun w : ℕ =>
      (Real.exp (-(γ : ℝ)) * (γ : ℝ) ^ w / (w.factorial : ℝ)) • descPow m s w)
      ((γ : ℝ) ^ m * Real.exp ((γ : ℝ) * (s - 1))) := by
    simpa only [smul_eq_mul] using hasSum_poisson_descPow γ m s
  exact hs.unique hhas

private theorem binomWeight_mul_00 (ε : ℝ) (w : ℕ) :
    binomWeight w 0 ε * binomWeight w 0 ε = descPow 0 ((1 - ε) ^ 2) w := by
  unfold binomWeight descPow
  simp only [Nat.zero_le, ↓reduceIte, Nat.choose_zero_right, Nat.cast_one, pow_zero, one_mul,
    Nat.sub_zero, Nat.descFactorial_zero]
  rw [← pow_add, show w + w = 2 * w by omega, pow_mul]

private theorem binomWeight_mul_01 (ε : ℝ) (w : ℕ) :
    binomWeight w 0 ε * binomWeight w 1 ε =
      ε * (1 - ε) * descPow 1 ((1 - ε) ^ 2) w := by
  rcases w with _ | k
  · simp [binomWeight, descPow]
  · unfold binomWeight descPow
    simp only [Nat.zero_le, ↓reduceIte, show 1 ≤ k + 1 by omega, Nat.choose_zero_right,
      Nat.choose_one_right, Nat.cast_one, pow_zero, pow_one, one_mul, Nat.sub_zero,
      Nat.add_sub_cancel, Nat.descFactorial_one]
    rw [← pow_mul, show 2 * k = k + k by omega, pow_add]
    ring

private theorem binomWeight_mul_02 (ε : ℝ) (w : ℕ) :
    binomWeight w 0 ε * binomWeight w 2 ε =
      (ε ^ 2 * (1 - ε) ^ 2 / 2) * descPow 2 ((1 - ε) ^ 2) w := by
  rcases w with _ | _ | k
  · simp [binomWeight, descPow]
  · simp [binomWeight, descPow]
  · unfold binomWeight descPow
    have hs2 : k + 1 + 1 - 2 = k := by omega
    simp only [Nat.zero_le, ↓reduceIte, show 2 ≤ k + 1 + 1 by omega, Nat.choose_zero_right,
      Nat.cast_one, pow_zero, one_mul, Nat.sub_zero, hs2]
    have hchoose : (Nat.choose (k + 2) 2 : ℝ) * 2 = ((k + 2 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) := by
      exact_mod_cast choose_two_succ_mul_two (k + 1)
    have hdf2 : (Nat.descFactorial (k + 2) 2 : ℝ) = ((k + 2 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) := by
      have hnat : Nat.descFactorial (k + 2) 2 = (k + 2) * (k + 1) := by
        simp [Nat.descFactorial_succ]; ring
      exact_mod_cast hnat
    have hpow : ((1 - ε) ^ 2) ^ k = (1 - ε) ^ k * (1 - ε) ^ k := by
      rw [← pow_mul, show 2 * k = k + k by omega, pow_add]
    have hpow2 : (1 - ε) ^ (k + 1 + 1) = (1 - ε) ^ 2 * (1 - ε) ^ k := by ring
    change (1 - ε) ^ (k + 1 + 1) * ((Nat.choose (k + 2) 2 : ℝ) * ε ^ 2 * (1 - ε) ^ k) =
      ε ^ 2 * (1 - ε) ^ 2 / 2 * ((Nat.descFactorial (k + 2) 2 : ℝ) * ((1 - ε) ^ 2) ^ k)
    rw [hdf2, ← hchoose, hpow, hpow2]
    ring

private theorem binomWeight_mul_11 (ε : ℝ) (w : ℕ) :
    binomWeight w 1 ε * binomWeight w 1 ε =
      ε ^ 2 * (1 - ε) ^ 2 * descPow 2 ((1 - ε) ^ 2) w +
      ε ^ 2 * descPow 1 ((1 - ε) ^ 2) w := by
  rcases w with _ | _ | k
  · simp [binomWeight, descPow]
  · simp [binomWeight, descPow]; ring
  · unfold binomWeight descPow
    have hs1 : k + 1 + 1 - 1 = k + 1 := by omega
    have hs2 : k + 1 + 1 - 2 = k := by omega
    simp only [show 1 ≤ k + 1 + 1 by omega, ↓reduceIte, Nat.choose_one_right, pow_one,
      hs1, hs2, Nat.descFactorial_one]
    have hdf2 : (Nat.descFactorial (k + 2) 2 : ℝ) = ((k + 2 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) := by
      have hnat : Nat.descFactorial (k + 2) 2 = (k + 2) * (k + 1) := by
        simp [Nat.descFactorial_succ]; ring
      exact_mod_cast hnat
    have hp1 : ((1 - ε) ^ 2) ^ (k + 1) = (1 - ε) ^ (k + 1) * (1 - ε) ^ (k + 1) := by
      rw [← pow_mul, show 2 * (k + 1) = (k + 1) + (k + 1) by omega, pow_add]
    have hp2 : ((1 - ε) ^ 2) ^ k = (1 - ε) ^ k * (1 - ε) ^ k := by
      rw [← pow_mul, show 2 * k = k + k by omega, pow_add]
    have hp3 : (1 - ε) ^ (k + 1) = (1 - ε) * (1 - ε) ^ k := by ring
    change (((k + 2 : ℕ) : ℝ) * ε * (1 - ε) ^ (k + 1)) *
        (((k + 2 : ℕ) : ℝ) * ε * (1 - ε) ^ (k + 1)) =
      ε ^ 2 * (1 - ε) ^ 2 * ((Nat.descFactorial (k + 2) 2 : ℝ) * ((1 - ε) ^ 2) ^ k) +
      ε ^ 2 * (((k + 2 : ℕ) : ℝ) * ((1 - ε) ^ 2) ^ (k + 1))
    rw [hdf2, hp1, hp2, hp3]
    push_cast
    ring

private theorem binomWeight_mul_12 (ε : ℝ) (w : ℕ) :
    binomWeight w 1 ε * binomWeight w 2 ε =
      (ε ^ 3 * (1 - ε) ^ 3 / 2) * descPow 3 ((1 - ε) ^ 2) w +
      (ε ^ 3 * (1 - ε)) * descPow 2 ((1 - ε) ^ 2) w := by
  rcases w with _ | _ | _ | k
  · simp [binomWeight, descPow]
  · simp [binomWeight, descPow]
  · norm_num [binomWeight, descPow, Nat.descFactorial_succ]
    ring
  · unfold binomWeight descPow
    have hs1 : k + 1 + 1 + 1 - 1 = k + 2 := by omega
    have hs2 : k + 1 + 1 + 1 - 2 = k + 1 := by omega
    have hs3 : k + 1 + 1 + 1 - 3 = k := by omega
    simp only [show 1 ≤ k + 1 + 1 + 1 by omega, show 2 ≤ k + 1 + 1 + 1 by omega, ↓reduceIte,
      Nat.choose_one_right, pow_one, hs1, hs2, hs3]
    have hchoose : (Nat.choose (k + 3) 2 : ℝ) = ((k + 3 : ℕ) : ℝ) * ((k + 2 : ℕ) : ℝ) / 2 := by
      have hc : (Nat.choose (k + 3) 2 : ℝ) * 2 = ((k + 3 : ℕ) : ℝ) * ((k + 2 : ℕ) : ℝ) := by
        exact_mod_cast choose_two_succ_mul_two (k + 2)
      linarith
    have hdf2 : (Nat.descFactorial (k + 3) 2 : ℝ) = ((k + 3 : ℕ) : ℝ) * ((k + 2 : ℕ) : ℝ) := by
      have hnat : Nat.descFactorial (k + 3) 2 = (k + 3) * (k + 2) := by
        simp [Nat.descFactorial_succ]; ring
      exact_mod_cast hnat
    have hdf3 : (Nat.descFactorial (k + 3) 3 : ℝ) =
        ((k + 3 : ℕ) : ℝ) * ((k + 2 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) := by
      have hnat : Nat.descFactorial (k + 3) 3 = (k + 3) * (k + 2) * (k + 1) := by
        simp [Nat.descFactorial_succ]; ring
      exact_mod_cast hnat
    have hp1 : ((1 - ε) ^ 2) ^ (k + 1) = (1 - ε) ^ (k + 1) * (1 - ε) ^ (k + 1) := by
      rw [← pow_mul, show 2 * (k + 1) = (k + 1) + (k + 1) by omega, pow_add]
    have hp2 : ((1 - ε) ^ 2) ^ k = (1 - ε) ^ k * (1 - ε) ^ k := by
      rw [← pow_mul, show 2 * k = k + k by omega, pow_add]
    have hq1 : (1 - ε) ^ (k + 1) = (1 - ε) * (1 - ε) ^ k := by ring
    have hq2 : (1 - ε) ^ (k + 2) = (1 - ε) ^ 2 * (1 - ε) ^ k := by ring
    change (((k + 3 : ℕ) : ℝ) * ε * (1 - ε) ^ (k + 2)) *
        ((Nat.choose (k + 3) 2 : ℝ) * ε ^ 2 * (1 - ε) ^ (k + 1)) =
      ε ^ 3 * (1 - ε) ^ 3 / 2 * ((Nat.descFactorial (k + 3) 3 : ℝ) * ((1 - ε) ^ 2) ^ k) +
      ε ^ 3 * (1 - ε) * ((Nat.descFactorial (k + 3) 2 : ℝ) * ((1 - ε) ^ 2) ^ (k + 1))
    rw [hchoose, hdf2, hdf3, hp1, hp2, hq1, hq2]
    push_cast
    ring

private theorem binomWeight_mul_22 (ε : ℝ) (w : ℕ) :
    binomWeight w 2 ε * binomWeight w 2 ε =
      (ε ^ 4 * (1 - ε) ^ 4 / 4) * descPow 4 ((1 - ε) ^ 2) w +
      (ε ^ 4 * (1 - ε) ^ 2) * descPow 3 ((1 - ε) ^ 2) w +
      (ε ^ 4 / 2) * descPow 2 ((1 - ε) ^ 2) w := by
  rcases w with _ | _ | _ | _ | k
  · simp [binomWeight, descPow]
  · simp [binomWeight, descPow]
  · norm_num [binomWeight, descPow, Nat.descFactorial_succ]; ring
  · norm_num [binomWeight, descPow, Nat.descFactorial_succ]; ring
  · unfold binomWeight descPow
    have hs2 : k + 1 + 1 + 1 + 1 - 2 = k + 2 := by omega
    have hs3 : k + 1 + 1 + 1 + 1 - 3 = k + 1 := by omega
    have hs4 : k + 1 + 1 + 1 + 1 - 4 = k := by omega
    simp only [show 2 ≤ k + 1 + 1 + 1 + 1 by omega, ↓reduceIte, hs2, hs3, hs4]
    have hchoose : (Nat.choose (k + 4) 2 : ℝ) = ((k + 4 : ℕ) : ℝ) * ((k + 3 : ℕ) : ℝ) / 2 := by
      have hc : (Nat.choose (k + 4) 2 : ℝ) * 2 = ((k + 4 : ℕ) : ℝ) * ((k + 3 : ℕ) : ℝ) := by
        exact_mod_cast choose_two_succ_mul_two (k + 3)
      linarith
    have hdf2 : (Nat.descFactorial (k + 4) 2 : ℝ) = ((k + 4 : ℕ) : ℝ) * ((k + 3 : ℕ) : ℝ) := by
      have hnat : Nat.descFactorial (k + 4) 2 = (k + 4) * (k + 3) := by
        simp [Nat.descFactorial_succ]; ring
      exact_mod_cast hnat
    have hdf3 : (Nat.descFactorial (k + 4) 3 : ℝ) =
        ((k + 4 : ℕ) : ℝ) * ((k + 3 : ℕ) : ℝ) * ((k + 2 : ℕ) : ℝ) := by
      have hnat : Nat.descFactorial (k + 4) 3 = (k + 4) * (k + 3) * (k + 2) := by
        simp [Nat.descFactorial_succ]; ring
      exact_mod_cast hnat
    have hdf4 : (Nat.descFactorial (k + 4) 4 : ℝ) =
        ((k + 4 : ℕ) : ℝ) * ((k + 3 : ℕ) : ℝ) * ((k + 2 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) := by
      have hnat : Nat.descFactorial (k + 4) 4 = (k + 4) * (k + 3) * (k + 2) * (k + 1) := by
        simp [Nat.descFactorial_succ]; ring
      exact_mod_cast hnat
    have hp0 : ((1 - ε) ^ 2) ^ k = (1 - ε) ^ k * (1 - ε) ^ k := by
      rw [← pow_mul, show 2 * k = k + k by omega, pow_add]
    have hp1 : ((1 - ε) ^ 2) ^ (k + 1) = (1 - ε) ^ (k + 1) * (1 - ε) ^ (k + 1) := by
      rw [← pow_mul, show 2 * (k + 1) = (k + 1) + (k + 1) by omega, pow_add]
    have hp2 : ((1 - ε) ^ 2) ^ (k + 2) = (1 - ε) ^ (k + 2) * (1 - ε) ^ (k + 2) := by
      rw [← pow_mul, show 2 * (k + 2) = (k + 2) + (k + 2) by omega, pow_add]
    have hq1 : (1 - ε) ^ (k + 1) = (1 - ε) * (1 - ε) ^ k := by ring
    have hq2 : (1 - ε) ^ (k + 2) = (1 - ε) ^ 2 * (1 - ε) ^ k := by ring
    change ((Nat.choose (k + 4) 2 : ℝ) * ε ^ 2 * (1 - ε) ^ (k + 2)) *
        ((Nat.choose (k + 4) 2 : ℝ) * ε ^ 2 * (1 - ε) ^ (k + 2)) =
      ε ^ 4 * (1 - ε) ^ 4 / 4 * ((Nat.descFactorial (k + 4) 4 : ℝ) * ((1 - ε) ^ 2) ^ k) +
      ε ^ 4 * (1 - ε) ^ 2 * ((Nat.descFactorial (k + 4) 3 : ℝ) * ((1 - ε) ^ 2) ^ (k + 1)) +
      ε ^ 4 / 2 * ((Nat.descFactorial (k + 4) 2 : ℝ) * ((1 - ε) ^ 2) ^ (k + 2))
    rw [hchoose, hdf2, hdf3, hdf4, hp0, hp1, hp2, hq1, hq2]
    push_cast
    ring

private theorem integral_poisson_binomWeight_mul (γ : ℝ≥0) (ε : ℝ) :
    let ξc := ε * (γ : ℝ)
    let η := ε ^ 2 * (γ : ℝ)
    let E := Real.exp (-2 * ξc + η)
    (∫ w : ℕ, binomWeight w 0 ε * binomWeight w 0 ε ∂poissonMeasure γ) = E ∧
    (∫ w : ℕ, binomWeight w 0 ε * binomWeight w 1 ε ∂poissonMeasure γ) = (ξc - η) * E ∧
    (∫ w : ℕ, binomWeight w 0 ε * binomWeight w 2 ε ∂poissonMeasure γ) = ((ξc - η) ^ 2 / 2) * E ∧
    (∫ w : ℕ, binomWeight w 1 ε * binomWeight w 1 ε ∂poissonMeasure γ) = ((ξc - η) ^ 2 + η) * E ∧
    (∫ w : ℕ, binomWeight w 1 ε * binomWeight w 2 ε ∂poissonMeasure γ) =
      ((ξc - η) ^ 3 / 2 + η * (ξc - η)) * E ∧
    (∫ w : ℕ, binomWeight w 2 ε * binomWeight w 2 ε ∂poissonMeasure γ) =
      ((ξc - η) ^ 4 / 4 + η * (ξc - η) ^ 2 + η ^ 2 / 2) * E := by
  have hs0 : 0 ≤ (1 - ε) ^ 2 := sq_nonneg _
  have hi : ∀ m, Integrable (descPow m ((1 - ε) ^ 2)) (poissonMeasure γ) := fun m =>
    integrable_poisson_descPow γ m hs0
  have heq_exp : Real.exp ((γ : ℝ) * ((1 - ε) ^ 2 - 1)) =
      Real.exp (-2 * (ε * (γ : ℝ)) + ε ^ 2 * (γ : ℝ)) := by
    congr 1; ring
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp_rw [binomWeight_mul_00]
    rw [integral_poisson_descPow γ 0 hs0, pow_zero, one_mul, heq_exp]
  · simp_rw [binomWeight_mul_01]
    rw [integral_const_mul, integral_poisson_descPow γ 1 hs0, pow_one, heq_exp]
    ring
  · simp_rw [binomWeight_mul_02]
    rw [integral_const_mul, integral_poisson_descPow γ 2 hs0, heq_exp]
    ring
  · simp_rw [binomWeight_mul_11]
    rw [integral_add ((hi 2).const_mul _) ((hi 1).const_mul _),
      integral_const_mul, integral_const_mul,
      integral_poisson_descPow γ 2 hs0, integral_poisson_descPow γ 1 hs0,
      pow_one, heq_exp]
    ring
  · simp_rw [binomWeight_mul_12]
    rw [integral_add ((hi 3).const_mul _) ((hi 2).const_mul _),
      integral_const_mul, integral_const_mul,
      integral_poisson_descPow γ 3 hs0, integral_poisson_descPow γ 2 hs0, heq_exp]
    ring
  · simp_rw [binomWeight_mul_22]
    have h43 : Integrable (fun w : ℕ =>
        ε ^ 4 * (1 - ε) ^ 4 / 4 * descPow 4 ((1 - ε) ^ 2) w +
        ε ^ 4 * (1 - ε) ^ 2 * descPow 3 ((1 - ε) ^ 2) w) (poissonMeasure γ) :=
      ((hi 4).const_mul _).add ((hi 3).const_mul _)
    rw [integral_add h43 ((hi 2).const_mul _),
      integral_add ((hi 4).const_mul _) ((hi 3).const_mul _),
      integral_const_mul, integral_const_mul, integral_const_mul,
      integral_poisson_descPow γ 4 hs0, integral_poisson_descPow γ 3 hs0,
      integral_poisson_descPow γ 2 hs0, heq_exp]
    ring

private theorem binomWeight_add_0 (ε : ℝ) (u w : ℕ) :
    binomWeight (u + w) 0 ε = binomWeight u 0 ε * binomWeight w 0 ε := by
  simp [binomWeight, pow_add]

private theorem binomWeight_add_1 (ε : ℝ) (u w : ℕ) :
    binomWeight (u + w) 1 ε =
      binomWeight u 1 ε * binomWeight w 0 ε + binomWeight u 0 ε * binomWeight w 1 ε := by
  rcases u with _ | u' <;> rcases w with _ | w'
  · simp [binomWeight]
  · simp [binomWeight]
  · simp [binomWeight]
  · unfold binomWeight
    simp only [Nat.zero_le, show 1 ≤ u' + 1 + (w' + 1) by omega,
      show 1 ≤ u' + 1 by omega, show 1 ≤ w' + 1 by omega, ↓reduceIte,
      Nat.choose_zero_right, Nat.choose_one_right, Nat.cast_one, pow_zero, pow_one,
      one_mul, Nat.sub_zero, show u' + 1 + (w' + 1) - 1 = u' + w' + 1 by omega,
      Nat.add_sub_cancel]
    have hp1 : (1 - ε) ^ (u' + w' + 1) = (1 - ε) ^ u' * (1 - ε) ^ (w' + 1) :=
      pow_add (1 - ε) u' (w' + 1)
    have hp2 : (1 - ε) ^ (u' + w' + 1) = (1 - ε) ^ (u' + 1) * (1 - ε) ^ w' := by
      rw [← pow_add]; congr 1; omega
    push_cast
    have hsplit : ((u' : ℝ) + 1 + ((w' : ℝ) + 1)) * ε * (1 - ε) ^ (u' + w' + 1) =
        ((u' : ℝ) + 1) * ε * (1 - ε) ^ (u' + w' + 1) +
        ((w' : ℝ) + 1) * ε * (1 - ε) ^ (u' + w' + 1) := by ring
    rw [hsplit]
    have ht1 : ((u' : ℝ) + 1) * ε * (1 - ε) ^ (u' + w' + 1) =
        ((u' : ℝ) + 1) * ε * (1 - ε) ^ u' * (1 - ε) ^ (w' + 1) := by rw [hp1]; ring
    have ht2 : ((w' : ℝ) + 1) * ε * (1 - ε) ^ (u' + w' + 1) =
        (1 - ε) ^ (u' + 1) * (((w' : ℝ) + 1) * ε * (1 - ε) ^ w') := by rw [hp2]; ring
    rw [ht1, ht2]

private theorem binomWeight_add_2 (ε : ℝ) (u w : ℕ) :
    binomWeight (u + w) 2 ε =
      binomWeight u 2 ε * binomWeight w 0 ε +
      binomWeight u 1 ε * binomWeight w 1 ε +
      binomWeight u 0 ε * binomWeight w 2 ε := by
  have hchoose : ∀ a b : ℕ, (Nat.choose (a + b) 2 : ℝ) =
      (Nat.choose a 2 : ℝ) + (a : ℝ) * (b : ℝ) + (Nat.choose b 2 : ℝ) := by
    intro a b
    have hnat : Nat.choose (a + b) 2 * 2 =
        Nat.choose a 2 * 2 + 2 * (a * b) + Nat.choose b 2 * 2 := by
      rcases a with _ | a' <;> rcases b with _ | b'
      · simp
      · simp
      · simp
      · rw [show a' + 1 + (b' + 1) = (a' + b' + 1) + 1 by omega,
          choose_two_succ_mul_two (a' + b' + 1), choose_two_succ_mul_two a',
          choose_two_succ_mul_two b']
        ring
    have hcast : (Nat.choose (a + b) 2 : ℝ) * 2 =
        (Nat.choose a 2 : ℝ) * 2 + 2 * ((a : ℝ) * (b : ℝ)) + (Nat.choose b 2 : ℝ) * 2 := by
      exact_mod_cast hnat
    linarith
  rcases u with _ | _ | u' <;> rcases w with _ | _ | w'
  · simp [binomWeight]
  · simp [binomWeight]
  · simp [binomWeight]
  · simp [binomWeight]
  · norm_num [binomWeight]; ring
  · unfold binomWeight
    have hs1 : 1 + (w' + 1 + 1) - 2 = w' + 1 := by omega
    have hs2 : w' + 1 + 1 - 1 = w' + 1 := by omega
    have hs3 : w' + 1 + 1 - 2 = w' := by omega
    simp only [Nat.zero_le, show 1 ≤ w' + 1 + 1 by omega, show 2 ≤ w' + 1 + 1 by omega,
      show 2 ≤ 1 + (w' + 1 + 1) by omega, show ¬ (2 : ℕ) ≤ 1 by omega, le_refl, ↓reduceIte,
      Nat.choose_zero_right, Nat.choose_one_right, Nat.cast_one, pow_zero, pow_one,
      one_mul, mul_one, zero_mul, zero_add, Nat.sub_zero, Nat.sub_self, hs1, hs2, hs3]
    change (Nat.choose (1 + (w' + 2)) 2 : ℝ) * ε ^ 2 * (1 - ε) ^ (w' + 1) =
      ε * (((w' + 2 : ℕ) : ℝ) * ε * (1 - ε) ^ (w' + 1)) +
      (1 - ε) * ((Nat.choose (w' + 2) 2 : ℝ) * ε ^ 2 * (1 - ε) ^ w')
    rw [hchoose 1 (w' + 2)]
    simp only [show Nat.choose 1 2 = 0 by decide, Nat.cast_zero, Nat.cast_one, zero_add, one_mul]
    have hp : (1 - ε) ^ (w' + 1) = (1 - ε) * (1 - ε) ^ w' := by ring
    rw [hp]
    ring
  · simp [binomWeight]
  · unfold binomWeight
    have hs1 : u' + 1 + 1 + 1 - 2 = u' + 1 := by omega
    have hs2 : u' + 1 + 1 - 1 = u' + 1 := by omega
    have hs3 : u' + 1 + 1 - 2 = u' := by omega
    simp only [Nat.zero_le, show 1 ≤ u' + 1 + 1 by omega, show 2 ≤ u' + 1 + 1 by omega,
      show 2 ≤ u' + 1 + 1 + 1 by omega, show ¬ (2 : ℕ) ≤ 1 by omega, le_refl, ↓reduceIte,
      Nat.choose_zero_right, Nat.choose_one_right, Nat.cast_one, pow_zero, pow_one,
      one_mul, mul_one, mul_zero, zero_add, add_zero, Nat.sub_zero, Nat.sub_self, hs1, hs2, hs3]
    change (Nat.choose ((u' + 2) + 1) 2 : ℝ) * ε ^ 2 * (1 - ε) ^ (u' + 1) =
      (Nat.choose (u' + 2) 2 : ℝ) * ε ^ 2 * (1 - ε) ^ u' * (1 - ε) +
      ((u' + 2 : ℕ) : ℝ) * ε * (1 - ε) ^ (u' + 1) * ε
    rw [hchoose (u' + 2) 1]
    simp only [show Nat.choose 1 2 = 0 by decide, Nat.cast_zero, Nat.cast_one, add_zero, mul_one]
    have hp : (1 - ε) ^ (u' + 1) = (1 - ε) ^ u' * (1 - ε) := by ring
    rw [hp]
    ring
  · unfold binomWeight
    have hs0 : u' + 1 + 1 + (w' + 1 + 1) - 2 = u' + w' + 2 := by omega
    have hs1 : u' + 1 + 1 - 1 = u' + 1 := by omega
    have hs2 : u' + 1 + 1 - 2 = u' := by omega
    have hs3 : w' + 1 + 1 - 1 = w' + 1 := by omega
    have hs4 : w' + 1 + 1 - 2 = w' := by omega
    simp only [Nat.zero_le, show 1 ≤ u' + 1 + 1 by omega, show 2 ≤ u' + 1 + 1 by omega,
      show 1 ≤ w' + 1 + 1 by omega, show 2 ≤ w' + 1 + 1 by omega,
      show 2 ≤ u' + 1 + 1 + (w' + 1 + 1) by omega, ↓reduceIte,
      Nat.choose_zero_right, Nat.choose_one_right, Nat.cast_one, pow_zero, pow_one,
      one_mul, Nat.sub_zero, hs0, hs1, hs2, hs3, hs4]
    change (Nat.choose ((u' + 2) + (w' + 2)) 2 : ℝ) * ε ^ 2 * (1 - ε) ^ (u' + w' + 2) =
      (Nat.choose (u' + 2) 2 : ℝ) * ε ^ 2 * (1 - ε) ^ u' * (1 - ε) ^ (w' + 2) +
      ((u' + 2 : ℕ) : ℝ) * ε * (1 - ε) ^ (u' + 1) *
        (((w' + 2 : ℕ) : ℝ) * ε * (1 - ε) ^ (w' + 1)) +
      (1 - ε) ^ (u' + 2) * ((Nat.choose (w' + 2) 2 : ℝ) * ε ^ 2 * (1 - ε) ^ w')
    rw [hchoose (u' + 2) (w' + 2)]
    have hp1 : (1 - ε) ^ (u' + w' + 2) = (1 - ε) ^ u' * (1 - ε) ^ (w' + 2) :=
      pow_add (1 - ε) u' (w' + 2)
    have hp2 : (1 - ε) ^ (u' + w' + 2) = (1 - ε) ^ (u' + 1) * (1 - ε) ^ (w' + 1) := by
      rw [← pow_add]; congr 1; omega
    have hp3 : (1 - ε) ^ (u' + w' + 2) = (1 - ε) ^ (u' + 2) * (1 - ε) ^ w' := by
      rw [← pow_add]; congr 1; omega
    have hsp : ((Nat.choose (u' + 2) 2 : ℝ) + ((u' + 2 : ℕ) : ℝ) * ((w' + 2 : ℕ) : ℝ) +
        (Nat.choose (w' + 2) 2 : ℝ)) * ε ^ 2 * (1 - ε) ^ (u' + w' + 2) =
        (Nat.choose (u' + 2) 2 : ℝ) * ε ^ 2 * (1 - ε) ^ (u' + w' + 2) +
        ((u' + 2 : ℕ) : ℝ) * ((w' + 2 : ℕ) : ℝ) * ε ^ 2 * (1 - ε) ^ (u' + w' + 2) +
        (Nat.choose (w' + 2) 2 : ℝ) * ε ^ 2 * (1 - ε) ^ (u' + w' + 2) := by ring
    rw [hsp]
    have ht1 : (Nat.choose (u' + 2) 2 : ℝ) * ε ^ 2 * (1 - ε) ^ (u' + w' + 2) =
        (Nat.choose (u' + 2) 2 : ℝ) * ε ^ 2 * (1 - ε) ^ u' * (1 - ε) ^ (w' + 2) := by
      rw [hp1]; ring
    have ht2 : ((u' + 2 : ℕ) : ℝ) * ((w' + 2 : ℕ) : ℝ) * ε ^ 2 * (1 - ε) ^ (u' + w' + 2) =
        ((u' + 2 : ℕ) : ℝ) * ε * (1 - ε) ^ (u' + 1) *
          (((w' + 2 : ℕ) : ℝ) * ε * (1 - ε) ^ (w' + 1)) := by
      rw [hp2]; ring
    have ht3 : (Nat.choose (w' + 2) 2 : ℝ) * ε ^ 2 * (1 - ε) ^ (u' + w' + 2) =
        (1 - ε) ^ (u' + 2) * ((Nat.choose (w' + 2) 2 : ℝ) * ε ^ 2 * (1 - ε) ^ w') := by
      rw [hp3]; ring
    rw [ht1, ht2, ht3]

private theorem sorkinWeight_add (ε : ℝ) (u w : ℕ) :
    sorkinWeight ε (u + w) =
      sorkinWeight ε u * binomWeight w 0 ε +
      (-2 * binomWeight u 0 ε + binomWeight u 1 ε) * binomWeight w 1 ε +
      binomWeight u 0 ε * binomWeight w 2 ε := by
  unfold sorkinWeight
  rw [binomWeight_add_0, binomWeight_add_1, binomWeight_add_2]
  ring

private theorem sorkinWeight_succ (ε : ℝ) (n : ℕ) :
    sorkinWeight ε (n + 1) =
      sorkinWeight ε n +
        ε * (-3 * binomWeight n 0 ε + 3 * binomWeight n 1 ε - binomWeight n 2 ε) := by
  rw [sorkinWeight_add]
  have h0 : binomWeight 1 0 ε = 1 - ε := by simp [binomWeight]
  have h1 : binomWeight 1 1 ε = ε := by simp [binomWeight]
  have h2 : binomWeight 1 2 ε = 0 := by simp [binomWeight]
  rw [h0, h1, h2]
  unfold sorkinWeight
  ring

private def bdsPoly (u : ℝ) : ℝ := 1 - 2 * u + u ^ 2 / 2
private def diffPoly (u : ℝ) : ℝ := -3 + 3 * u - u ^ 2 / 2

private def sorkinCovPoly1 (ξ₁ ξ₂ η : ℝ) : ℝ :=
  bdsPoly (ξ₁ - η) * bdsPoly (ξ₂ - η) + η * (ξ₁ - η - 2) * (ξ₂ - η - 2) + η ^ 2 / 2

private def sorkinCovPoly2 (ξ₁ ξ₂ η ε : ℝ) : ℝ :=
  sorkinCovPoly1 ξ₁ ξ₂ η +
    ε * (diffPoly (ξ₁ - η) * bdsPoly (ξ₂ - η) + η * (3 - (ξ₁ - η)) * (ξ₂ - η - 2) - η ^ 2 / 2)

private theorem sorkin_gen_poly_id (c₀ c₁ c₂ a b d η : ℝ) :
    let I₀ := 1 - 2 * b + b ^ 2 / 2
    let I₁ := -2 + b
    let I₂ := (1 : ℝ)
    let P := c₀ + c₁ * a + c₂ * a ^ 2 / 2
    let Q := c₁ + c₂ * a
    let R := c₂
    (1 * I₀ + d * I₁ + (d ^ 2 / 2) * I₂) * P +
    (d * I₀ + (d ^ 2 + η) * I₁ + (d ^ 3 / 2 + η * d) * I₂) * Q +
    ((d ^ 2 / 2) * I₀ + (d ^ 3 / 2 + η * d) * I₁ +
      (d ^ 4 / 4 + η * d ^ 2 + η ^ 2 / 2) * I₂) * R =
    (c₀ + c₁ * (a + d) + c₂ * (a + d) ^ 2 / 2) * (1 - 2 * (b + d) + (b + d) ^ 2 / 2) +
    η * (c₁ + c₂ * (a + d)) * (b + d - 2) +
    c₂ * η ^ 2 / 2 := by
  dsimp only
  ring

private theorem integral_poisson_sorkin_gen_inner (γ : ℝ≥0)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (c₀ c₁ c₂ : ℝ) (u v : ℕ) :
    let P := c₀ * binomWeight u 0 ε + c₁ * binomWeight u 1 ε + c₂ * binomWeight u 2 ε
    let Q := c₁ * binomWeight u 0 ε + c₂ * binomWeight u 1 ε
    let R := c₂ * binomWeight u 0 ε
    let S₀ := sorkinWeight ε v
    let S₁ := -2 * binomWeight v 0 ε + binomWeight v 1 ε
    let S₂ := binomWeight v 0 ε
    let d := ε * (γ : ℝ) - ε ^ 2 * (γ : ℝ)
    let η := ε ^ 2 * (γ : ℝ)
    let Eγ := Real.exp (-2 * (ε * (γ : ℝ)) + η)
    (∫ w : ℕ,
        (c₀ * binomWeight (u + w) 0 ε + c₁ * binomWeight (u + w) 1 ε +
          c₂ * binomWeight (u + w) 2 ε) * sorkinWeight ε (v + w) ∂poissonMeasure γ) =
      Eγ *
        ((P * S₀) * 1 + (P * S₁) * d + (P * S₂) * (d ^ 2 / 2) +
         (Q * S₀) * d + (Q * S₁) * (d ^ 2 + η) + (Q * S₂) * (d ^ 3 / 2 + η * d) +
         (R * S₀) * (d ^ 2 / 2) + (R * S₁) * (d ^ 3 / 2 + η * d) +
         (R * S₂) * (d ^ 4 / 4 + η * d ^ 2 + η ^ 2 / 2)) := by
  dsimp only
  have hbm_int : ∀ a b : ℕ,
      Integrable (fun w : ℕ => binomWeight w a ε * binomWeight w b ε) (poissonMeasure γ) :=
    fun a b => Integrable.of_bound (measurable_of_countable _).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun w => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (binomWeight_nonneg hε0 hε1),
          abs_of_nonneg (binomWeight_nonneg hε0 hε1)]
        have ha := binomWeight_le_one (m := w) (k := a) hε0 hε1
        have hb := binomWeight_le_one (m := w) (k := b) hε0 hε1
        nlinarith [binomWeight_nonneg (m := w) (k := b) hε0 hε1])
  obtain ⟨m00, m01, m02, m11, m12, m22⟩ := integral_poisson_binomWeight_mul γ ε
  have m10 : (∫ w : ℕ, binomWeight w 1 ε * binomWeight w 0 ε ∂poissonMeasure γ) =
      (ε * (γ : ℝ) - ε ^ 2 * (γ : ℝ)) * Real.exp (-2 * (ε * (γ : ℝ)) + ε ^ 2 * (γ : ℝ)) := by
    simpa only [mul_comm (binomWeight _ 1 ε)] using m01
  have m20 : (∫ w : ℕ, binomWeight w 2 ε * binomWeight w 0 ε ∂poissonMeasure γ) =
      ((ε * (γ : ℝ) - ε ^ 2 * (γ : ℝ)) ^ 2 / 2) *
        Real.exp (-2 * (ε * (γ : ℝ)) + ε ^ 2 * (γ : ℝ)) := by
    simpa only [mul_comm (binomWeight _ 2 ε)] using m02
  have m21 : (∫ w : ℕ, binomWeight w 2 ε * binomWeight w 1 ε ∂poissonMeasure γ) =
      ((ε * (γ : ℝ) - ε ^ 2 * (γ : ℝ)) ^ 3 / 2 +
        ε ^ 2 * (γ : ℝ) * (ε * (γ : ℝ) - ε ^ 2 * (γ : ℝ))) *
        Real.exp (-2 * (ε * (γ : ℝ)) + ε ^ 2 * (γ : ℝ)) := by
    simpa only [mul_comm (binomWeight _ 2 ε)] using m12
  set P := c₀ * binomWeight u 0 ε + c₁ * binomWeight u 1 ε + c₂ * binomWeight u 2 ε
  set Q := c₁ * binomWeight u 0 ε + c₂ * binomWeight u 1 ε
  set R := c₂ * binomWeight u 0 ε
  set S₀ := sorkinWeight ε v
  set S₁ := -2 * binomWeight v 0 ε + binomWeight v 1 ε
  set S₂ := binomWeight v 0 ε
  let t : Fin 9 → ℕ → ℝ :=
    ![fun w => (P * S₀) * (binomWeight w 0 ε * binomWeight w 0 ε),
      fun w => (P * S₁) * (binomWeight w 0 ε * binomWeight w 1 ε),
      fun w => (P * S₂) * (binomWeight w 0 ε * binomWeight w 2 ε),
      fun w => (Q * S₀) * (binomWeight w 1 ε * binomWeight w 0 ε),
      fun w => (Q * S₁) * (binomWeight w 1 ε * binomWeight w 1 ε),
      fun w => (Q * S₂) * (binomWeight w 1 ε * binomWeight w 2 ε),
      fun w => (R * S₀) * (binomWeight w 2 ε * binomWeight w 0 ε),
      fun w => (R * S₁) * (binomWeight w 2 ε * binomWeight w 1 ε),
      fun w => (R * S₂) * (binomWeight w 2 ε * binomWeight w 2 ε)]
  have hsum_eq : (fun w : ℕ =>
      (c₀ * binomWeight (u + w) 0 ε + c₁ * binomWeight (u + w) 1 ε +
        c₂ * binomWeight (u + w) 2 ε) * sorkinWeight ε (v + w)) =
      fun w => ∑ i : Fin 9, t i w := by
    funext w
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, t,
      Matrix.cons_val_zero, Matrix.cons_val_succ]
    rw [binomWeight_add_0, binomWeight_add_1, binomWeight_add_2, sorkinWeight_add]
    dsimp only [P, Q, R, S₀, S₁, S₂]
    ring
  have ht_int : ∀ i : Fin 9, Integrable (t i) (poissonMeasure γ) := fun i => by
    fin_cases i
    · exact (hbm_int 0 0).const_mul _
    · exact (hbm_int 0 1).const_mul _
    · exact (hbm_int 0 2).const_mul _
    · exact (hbm_int 1 0).const_mul _
    · exact (hbm_int 1 1).const_mul _
    · exact (hbm_int 1 2).const_mul _
    · exact (hbm_int 2 0).const_mul _
    · exact (hbm_int 2 1).const_mul _
    · exact (hbm_int 2 2).const_mul _
  rw [hsum_eq, integral_finsetSum _ fun i _ => ht_int i]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, t,
    Matrix.cons_val_zero, Matrix.cons_val_succ,
    integral_const_mul, m00, m01, m02, m10, m11, m12, m20, m21, m22]
  ring

private theorem integral_three_poisson_sorkin_gen (α β γ : ℝ≥0)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (c₀ c₁ c₂ : ℝ) :
    let ξ₁ := ε * ((α : ℝ) + (γ : ℝ))
    let ξ₂ := ε * ((β : ℝ) + (γ : ℝ))
    let η := ε ^ 2 * (γ : ℝ)
    (∫ u : ℕ, (∫ v : ℕ, (∫ w : ℕ,
        (c₀ * binomWeight (u + w) 0 ε + c₁ * binomWeight (u + w) 1 ε +
          c₂ * binomWeight (u + w) 2 ε) * sorkinWeight ε (v + w)
      ∂poissonMeasure γ) ∂poissonMeasure β) ∂poissonMeasure α) =
      Real.exp (-ξ₁ - ξ₂ + η) *
        ((c₀ + c₁ * (ξ₁ - η) + c₂ * (ξ₁ - η) ^ 2 / 2) * bdsPoly (ξ₂ - η) +
          η * (c₁ + c₂ * (ξ₁ - η)) * (ξ₂ - η - 2) +
          c₂ * η ^ 2 / 2) := by
  dsimp only
  have hb_int : ∀ (r : ℝ≥0) (k : ℕ),
      Integrable (fun n : ℕ => binomWeight n k ε) (poissonMeasure r) :=
    fun r k => Integrable.of_bound (measurable_of_countable _).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun n => by
        rw [Real.norm_eq_abs, abs_of_nonneg (binomWeight_nonneg hε0 hε1)]
        exact binomWeight_le_one hε0 hε1)
  let P : ℕ → ℝ := fun u => c₀ * binomWeight u 0 ε + c₁ * binomWeight u 1 ε + c₂ * binomWeight u 2 ε
  let Q : ℕ → ℝ := fun u => c₁ * binomWeight u 0 ε + c₂ * binomWeight u 1 ε
  let R : ℕ → ℝ := fun u => c₂ * binomWeight u 0 ε
  let S₀ : ℕ → ℝ := fun v => sorkinWeight ε v
  let S₁ : ℕ → ℝ := fun v => -2 * binomWeight v 0 ε + binomWeight v 1 ε
  let S₂ : ℕ → ℝ := fun v => binomWeight v 0 ε
  set d := ε * (γ : ℝ) - ε ^ 2 * (γ : ℝ)
  set η := ε ^ 2 * (γ : ℝ)
  set Eγ := Real.exp (-2 * (ε * (γ : ℝ)) + η)
  have hw_eval : ∀ u v : ℕ,
      (∫ w : ℕ,
        (c₀ * binomWeight (u + w) 0 ε + c₁ * binomWeight (u + w) 1 ε +
          c₂ * binomWeight (u + w) 2 ε) * sorkinWeight ε (v + w) ∂poissonMeasure γ) =
      Eγ *
        ((P u * S₀ v) * 1 +
         (P u * S₁ v) * d +
         (P u * S₂ v) * (d ^ 2 / 2) +
         (Q u * S₀ v) * d +
         (Q u * S₁ v) * (d ^ 2 + η) +
         (Q u * S₂ v) * (d ^ 3 / 2 + η * d) +
         (R u * S₀ v) * (d ^ 2 / 2) +
         (R u * S₁ v) * (d ^ 3 / 2 + η * d) +
         (R u * S₂ v) * (d ^ 4 / 4 + η * d ^ 2 + η ^ 2 / 2)) :=
    fun u v => integral_poisson_sorkin_gen_inner γ hε0 hε1 c₀ c₁ c₂ u v
  simp_rw [hw_eval]
  have hS0_int : Integrable S₀ (poissonMeasure β) :=
    ((hb_int β 0).sub ((hb_int β 1).const_mul 2)).add (hb_int β 2)
  have hS1_int : Integrable S₁ (poissonMeasure β) :=
    ((hb_int β 0).const_mul (-2)).add (hb_int β 1)
  have hS2_int : Integrable S₂ (poissonMeasure β) := hb_int β 0
  have hS0_val : (∫ v : ℕ, S₀ v ∂poissonMeasure β) = bdsExpKernel (ε * (β : ℝ)) :=
    integral_poisson_sorkinWeight β hε0 hε1
  have hS1_val : (∫ v : ℕ, S₁ v ∂poissonMeasure β) =
      (-2 + ε * (β : ℝ)) * Real.exp (-(ε * (β : ℝ))) := by
    dsimp only [S₁]
    rw [integral_add ((hb_int β 0).const_mul (-2)) (hb_int β 1), integral_const_mul,
      integral_poisson_binomWeight β 0 hε0 hε1, integral_poisson_binomWeight β 1 hε0 hε1]
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_mul, pow_one,
      Nat.factorial_one]
    ring
  have hS2_val : (∫ v : ℕ, S₂ v ∂poissonMeasure β) = Real.exp (-(ε * (β : ℝ))) := by
    dsimp only [S₂]
    rw [integral_poisson_binomWeight β 0 hε0 hε1]
    simp
  have hP_int : Integrable P (poissonMeasure α) :=
    (((hb_int α 0).const_mul c₀).add ((hb_int α 1).const_mul c₁)).add ((hb_int α 2).const_mul c₂)
  have hQ_int : Integrable Q (poissonMeasure α) :=
    ((hb_int α 0).const_mul c₁).add ((hb_int α 1).const_mul c₂)
  have hR_int : Integrable R (poissonMeasure α) := (hb_int α 0).const_mul c₂
  have hP_val : (∫ u : ℕ, P u ∂poissonMeasure α) =
      (c₀ + c₁ * (ε * (α : ℝ)) + c₂ * (ε * (α : ℝ)) ^ 2 / 2) * Real.exp (-(ε * (α : ℝ))) := by
    have h01 : Integrable (fun u : ℕ => c₀ * binomWeight u 0 ε + c₁ * binomWeight u 1 ε)
        (poissonMeasure α) := ((hb_int α 0).const_mul c₀).add ((hb_int α 1).const_mul c₁)
    dsimp only [P]
    rw [integral_add h01 ((hb_int α 2).const_mul c₂),
      integral_add ((hb_int α 0).const_mul c₀) ((hb_int α 1).const_mul c₁),
      integral_const_mul, integral_const_mul, integral_const_mul,
      integral_poisson_binomWeight α 0 hε0 hε1, integral_poisson_binomWeight α 1 hε0 hε1,
      integral_poisson_binomWeight α 2 hε0 hε1]
    have h2 : ((2 : ℕ).factorial : ℝ) = 2 := by norm_num
    rw [h2]
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_mul, pow_one,
      Nat.factorial_one]
    ring
  have hQ_val : (∫ u : ℕ, Q u ∂poissonMeasure α) =
      (c₁ + c₂ * (ε * (α : ℝ))) * Real.exp (-(ε * (α : ℝ))) := by
    dsimp only [Q]
    rw [integral_add ((hb_int α 0).const_mul c₁) ((hb_int α 1).const_mul c₂),
      integral_const_mul, integral_const_mul,
      integral_poisson_binomWeight α 0 hε0 hε1, integral_poisson_binomWeight α 1 hε0 hε1]
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_mul, pow_one,
      Nat.factorial_one]
    ring
  have hR_val : (∫ u : ℕ, R u ∂poissonMeasure α) = c₂ * Real.exp (-(ε * (α : ℝ))) := by
    dsimp only [R]
    rw [integral_const_mul, integral_poisson_binomWeight α 0 hε0 hε1]
    simp
  have hlin_v : ∀ u : ℕ,
      (∫ v : ℕ, Eγ *
        ((P u * S₀ v) * 1 + (P u * S₁ v) * d + (P u * S₂ v) * (d ^ 2 / 2) +
         (Q u * S₀ v) * d + (Q u * S₁ v) * (d ^ 2 + η) +
         (Q u * S₂ v) * (d ^ 3 / 2 + η * d) +
         (R u * S₀ v) * (d ^ 2 / 2) + (R u * S₁ v) * (d ^ 3 / 2 + η * d) +
         (R u * S₂ v) * (d ^ 4 / 4 + η * d ^ 2 + η ^ 2 / 2)) ∂poissonMeasure β) =
      Eγ *
        ((P u * 1 + Q u * d + R u * (d ^ 2 / 2)) * (∫ v, S₀ v ∂poissonMeasure β) +
         (P u * d + Q u * (d ^ 2 + η) + R u * (d ^ 3 / 2 + η * d)) *
            (∫ v, S₁ v ∂poissonMeasure β) +
         (P u * (d ^ 2 / 2) + Q u * (d ^ 3 / 2 + η * d) +
            R u * (d ^ 4 / 4 + η * d ^ 2 + η ^ 2 / 2)) *
            (∫ v, S₂ v ∂poissonMeasure β)) := by
    intro u
    rw [integral_const_mul]
    refine congrArg (Eγ * ·) ?_
    set A₀ := P u * 1 + Q u * d + R u * (d ^ 2 / 2)
    set A₁ := P u * d + Q u * (d ^ 2 + η) + R u * (d ^ 3 / 2 + η * d)
    set A₂ := P u * (d ^ 2 / 2) + Q u * (d ^ 3 / 2 + η * d) +
      R u * (d ^ 4 / 4 + η * d ^ 2 + η ^ 2 / 2)
    have hgroup : (fun v : ℕ =>
        (P u * S₀ v) * 1 + (P u * S₁ v) * d + (P u * S₂ v) * (d ^ 2 / 2) +
        (Q u * S₀ v) * d + (Q u * S₁ v) * (d ^ 2 + η) +
        (Q u * S₂ v) * (d ^ 3 / 2 + η * d) +
        (R u * S₀ v) * (d ^ 2 / 2) + (R u * S₁ v) * (d ^ 3 / 2 + η * d) +
        (R u * S₂ v) * (d ^ 4 / 4 + η * d ^ 2 + η ^ 2 / 2)) =
        fun v => A₀ * S₀ v + A₁ * S₁ v + A₂ * S₂ v := by
      funext v; dsimp only [A₀, A₁, A₂]; ring
    have h01v : Integrable (fun v : ℕ => A₀ * S₀ v + A₁ * S₁ v) (poissonMeasure β) :=
      (hS0_int.const_mul A₀).add (hS1_int.const_mul A₁)
    rw [hgroup, integral_add h01v (hS2_int.const_mul A₂),
      integral_add (hS0_int.const_mul A₀) (hS1_int.const_mul A₁),
      integral_const_mul, integral_const_mul, integral_const_mul]
  simp_rw [hlin_v]
  set I₀ := ∫ v, S₀ v ∂poissonMeasure β
  set I₁ := ∫ v, S₁ v ∂poissonMeasure β
  set I₂ := ∫ v, S₂ v ∂poissonMeasure β
  rw [integral_const_mul]
  set B₀ := 1 * I₀ + d * I₁ + (d ^ 2 / 2) * I₂
  set B₁ := d * I₀ + (d ^ 2 + η) * I₁ + (d ^ 3 / 2 + η * d) * I₂
  set B₂ := (d ^ 2 / 2) * I₀ + (d ^ 3 / 2 + η * d) * I₁ +
    (d ^ 4 / 4 + η * d ^ 2 + η ^ 2 / 2) * I₂
  have hgroup_u : (fun u : ℕ =>
      (P u * 1 + Q u * d + R u * (d ^ 2 / 2)) * I₀ +
      (P u * d + Q u * (d ^ 2 + η) + R u * (d ^ 3 / 2 + η * d)) * I₁ +
      (P u * (d ^ 2 / 2) + Q u * (d ^ 3 / 2 + η * d) +
        R u * (d ^ 4 / 4 + η * d ^ 2 + η ^ 2 / 2)) * I₂) =
      fun u => B₀ * P u + B₁ * Q u + B₂ * R u := by
    funext u; dsimp only [B₀, B₁, B₂]; ring
  have h01u : Integrable (fun u : ℕ => B₀ * P u + B₁ * Q u) (poissonMeasure α) :=
    (hP_int.const_mul B₀).add (hQ_int.const_mul B₁)
  rw [hgroup_u, integral_add h01u (hR_int.const_mul B₂),
    integral_add (hP_int.const_mul B₀) (hQ_int.const_mul B₁),
    integral_const_mul, integral_const_mul, integral_const_mul,
    hP_val, hQ_val, hR_val]
  dsimp only [B₀, B₁, B₂]
  rw [hS0_val, hS1_val, hS2_val]
  unfold bdsExpKernel bdsPoly
  set a := ε * (α : ℝ)
  set b := ε * (β : ℝ)
  have hexp_comb : Eγ * (Real.exp (-b) * Real.exp (-a)) =
      Real.exp (-(ε * ((α : ℝ) + (γ : ℝ))) - ε * ((β : ℝ) + (γ : ℝ)) + η) := by
    dsimp only [Eγ, η, a, b]
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1; ring
  have had : a + d = ε * ((α : ℝ) + (γ : ℝ)) - η := by dsimp only [a, d, η]; ring
  have hbd : b + d = ε * ((β : ℝ) + (γ : ℝ)) - η := by dsimp only [b, d, η]; ring
  have hfac :
      Eγ *
        ((1 * ((1 - 2 * b + b ^ 2 / 2) * Real.exp (-b)) +
            d * ((-2 + b) * Real.exp (-b)) + d ^ 2 / 2 * Real.exp (-b)) *
          ((c₀ + c₁ * a + c₂ * a ^ 2 / 2) * Real.exp (-a)) +
         (d * ((1 - 2 * b + b ^ 2 / 2) * Real.exp (-b)) +
            (d ^ 2 + η) * ((-2 + b) * Real.exp (-b)) +
            (d ^ 3 / 2 + η * d) * Real.exp (-b)) *
          ((c₁ + c₂ * a) * Real.exp (-a)) +
         (d ^ 2 / 2 * ((1 - 2 * b + b ^ 2 / 2) * Real.exp (-b)) +
            (d ^ 3 / 2 + η * d) * ((-2 + b) * Real.exp (-b)) +
            (d ^ 4 / 4 + η * d ^ 2 + η ^ 2 / 2) * Real.exp (-b)) *
          (c₂ * Real.exp (-a))) =
      (Eγ * (Real.exp (-b) * Real.exp (-a))) *
        ((1 * (1 - 2 * b + b ^ 2 / 2) + d * (-2 + b) + (d ^ 2 / 2) * 1) *
            (c₀ + c₁ * a + c₂ * a ^ 2 / 2) +
         (d * (1 - 2 * b + b ^ 2 / 2) + (d ^ 2 + η) * (-2 + b) + (d ^ 3 / 2 + η * d) * 1) *
            (c₁ + c₂ * a) +
         ((d ^ 2 / 2) * (1 - 2 * b + b ^ 2 / 2) + (d ^ 3 / 2 + η * d) * (-2 + b) +
            (d ^ 4 / 4 + η * d ^ 2 + η ^ 2 / 2) * 1) * c₂) := by
    ring
  rw [hfac, hexp_comb, sorkin_gen_poly_id c₀ c₁ c₂ a b d η, had, hbd]

private theorem integral_three_poisson_sorkin_case1 (α β γ : ℝ≥0)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    let ξ₁ := ε * ((α : ℝ) + (γ : ℝ))
    let ξ₂ := ε * ((β : ℝ) + (γ : ℝ))
    let η := ε ^ 2 * (γ : ℝ)
    (∫ u : ℕ, (∫ v : ℕ, (∫ w : ℕ, sorkinWeight ε (u + w) * sorkinWeight ε (v + w)
      ∂poissonMeasure γ) ∂poissonMeasure β) ∂poissonMeasure α) =
      Real.exp (-ξ₁ - ξ₂ + η) * sorkinCovPoly1 ξ₁ ξ₂ η := by
  have h := integral_three_poisson_sorkin_gen α β γ hε0 hε1 1 (-2) 1
  dsimp only at h ⊢
  have hrew : ∀ u v w : ℕ, sorkinWeight ε (u + w) * sorkinWeight ε (v + w) =
      (1 * binomWeight (u + w) 0 ε + (-2) * binomWeight (u + w) 1 ε +
        1 * binomWeight (u + w) 2 ε) * sorkinWeight ε (v + w) := fun u v w => by
    unfold sorkinWeight; ring
  simp_rw [hrew]
  rw [h]
  unfold sorkinCovPoly1 bdsPoly
  ring

private theorem integral_three_poisson_sorkin_case2 (α β γ : ℝ≥0)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    let ξ₁ := ε * ((α : ℝ) + (γ : ℝ))
    let ξ₂ := ε * ((β : ℝ) + (γ : ℝ))
    let η := ε ^ 2 * (γ : ℝ)
    (∫ u : ℕ, (∫ v : ℕ, (∫ w : ℕ, sorkinWeight ε (u + w + 1) * sorkinWeight ε (v + w)
      ∂poissonMeasure γ) ∂poissonMeasure β) ∂poissonMeasure α) =
      Real.exp (-ξ₁ - ξ₂ + η) * sorkinCovPoly2 ξ₁ ξ₂ η ε := by
  have h := integral_three_poisson_sorkin_gen α β γ hε0 hε1 (1 - 3 * ε) (-2 + 3 * ε) (1 - ε)
  dsimp only at h ⊢
  have hrew : ∀ u v w : ℕ, sorkinWeight ε (u + w + 1) * sorkinWeight ε (v + w) =
      ((1 - 3 * ε) * binomWeight (u + w) 0 ε +
        (-2 + 3 * ε) * binomWeight (u + w) 1 ε +
        (1 - ε) * binomWeight (u + w) 2 ε) * sorkinWeight ε (v + w) := fun u v w => by
    rw [sorkinWeight_succ]
    unfold sorkinWeight
    ring
  simp_rw [hrew]
  rw [h]
  unfold sorkinCovPoly2 sorkinCovPoly1 bdsPoly diffPoly
  ring

private theorem integral_poisson_sorkinWeight_sq (lam : ℝ≥0)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    let ξ := ε * (lam : ℝ)
    (∫ w : ℕ, (sorkinWeight ε w) ^ 2 ∂poissonMeasure lam) =
      Real.exp (-2 * ξ + ε * ξ) * sorkinCovPoly1 ξ ξ (ε * ξ) := by
  have h := integral_three_poisson_sorkin_case1 0 0 lam hε0 hε1
  have hdirac : ∀ (f : ℕ → ℝ), (∫ n : ℕ, f n ∂poissonMeasure (0 : ℝ≥0)) = f 0 := fun f => by
    rw [integral_poissonMeasure]
    rw [tsum_eq_single 0]
    · simp
    · intro n hn
      simp [zero_pow hn]
  simp_rw [hdirac, zero_add] at h
  dsimp only at h ⊢
  have hsq : (fun w : ℕ => (sorkinWeight ε w) ^ 2) =
      fun w => sorkinWeight ε w * sorkinWeight ε w := by funext w; ring
  rw [hsq, h]
  simp only [NNReal.coe_zero, zero_add]
  have hε2 : ε ^ 2 * (lam : ℝ) = ε * (ε * (lam : ℝ)) := by ring
  rw [hε2]
  congr 1
  congr 1
  ring

private def polyQ (u : ℝ) : ℝ := 1 + 2 * u + u ^ 2 / 2

private theorem polyQ_ge_one {u : ℝ} (hu : 0 ≤ u) : 1 ≤ polyQ u := by
  unfold polyQ; nlinarith

private theorem exp_quarter_ge_quad {u : ℝ} (hu : 0 ≤ u) :
    1 + u / 4 + u ^ 2 / 32 ≤ Real.exp (u / 4) := by
  have h := Real.sum_le_exp_of_nonneg (show 0 ≤ u / 4 by linarith) 3
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at h
  norm_num [Nat.factorial] at h
  linarith

private theorem exp_quarter_ge_cubic {u : ℝ} (hu : 0 ≤ u) :
    1 + u / 4 + u ^ 2 / 32 + u ^ 3 / 384 ≤ Real.exp (u / 4) := by
  have h := Real.sum_le_exp_of_nonneg (show 0 ≤ u / 4 by linarith) 4
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one] at h
  norm_num [Nat.factorial] at h
  linarith

private theorem polyQ_mul_exp_le {u : ℝ} (hu : 0 ≤ u) :
    polyQ u * Real.exp (-(u / 4)) ≤ 16 := by
  have h1 := exp_quarter_ge_quad hu
  have h2 : polyQ u ≤ 16 * Real.exp (u / 4) := by unfold polyQ; nlinarith
  have h3 := mul_le_mul_of_nonneg_right h2 (Real.exp_pos (-(u / 4))).le
  have h4 : Real.exp (u / 4) * Real.exp (-(u / 4)) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  linarith

private theorem lin_mul_polyQ_exp_le {u : ℝ} (hu : 0 ≤ u) :
    (4 + 16 * u) * polyQ u * Real.exp (-(u / 4)) ≤ 3072 := by
  have h1 := exp_quarter_ge_cubic hu
  have h2 : (4 + 16 * u) * polyQ u ≤ 3072 * Real.exp (u / 4) := by
    unfold polyQ; nlinarith [sq_nonneg u]
  have h3 := mul_le_mul_of_nonneg_right h2 (Real.exp_pos (-(u / 4))).le
  have h4 : Real.exp (u / 4) * Real.exp (-(u / 4)) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  linarith

private theorem diag_sorkin_bound {ξ ε : ℝ} (hξ : 0 ≤ ξ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    Real.exp (-2 * ξ + ε * ξ) * sorkinCovPoly1 ξ ξ (ε * ξ) ≤
      4096 * Real.exp (-(ξ / 4)) := by
  set η := ε * ξ
  set A := ξ - η
  have hη0 : 0 ≤ η := mul_nonneg hε0 hξ
  have hηle : η ≤ ξ := by nlinarith
  have hA0 : 0 ≤ A := sub_nonneg.mpr hηle
  have hAle : A ≤ ξ := by linarith
  have hbA : |bdsPoly A| ≤ polyQ ξ := by
    unfold bdsPoly polyQ
    rw [abs_le]
    constructor <;> nlinarith
  have hA2 : |A - 2| ≤ 2 * polyQ ξ := by
    unfold polyQ
    rw [abs_le]
    constructor <;> nlinarith
  have hP1 : sorkinCovPoly1 ξ ξ η ≤ (2 + 4 * ξ) * (polyQ ξ) ^ 2 := by
    unfold sorkinCovPoly1
    have h1 : bdsPoly A * bdsPoly A ≤ (polyQ ξ) ^ 2 := by
      have := sq_le_sq' (by linarith [abs_nonneg (bdsPoly A)]) hbA
      rw [sq_abs] at this; linarith
    have h2 : η * (A - 2) * (A - 2) ≤ 4 * ξ * (polyQ ξ) ^ 2 := by
      have ha : (A - 2) ^ 2 ≤ (2 * polyQ ξ) ^ 2 := by
        have := sq_le_sq' (by linarith [abs_nonneg (A - 2)]) hA2
        rwa [sq_abs] at this
      have hb : η * (A - 2) ^ 2 ≤ ξ * (4 * (polyQ ξ) ^ 2) := by
        calc
          η * (A - 2) ^ 2 ≤ ξ * (A - 2) ^ 2 := mul_le_mul_of_nonneg_right hηle (sq_nonneg _)
          _ ≤ ξ * (4 * (polyQ ξ) ^ 2) := by
              refine mul_le_mul_of_nonneg_left ?_ hξ
              linarith
      linarith
    have h3 : η ^ 2 / 2 ≤ (polyQ ξ) ^ 2 := by
      have hQ1 : 1 ≤ polyQ ξ := polyQ_ge_one hξ
      have hq : η ^ 2 / 2 ≤ polyQ ξ := by unfold polyQ; nlinarith
      nlinarith
    linarith
  have hexp_le : Real.exp (-2 * ξ + η) ≤ Real.exp (-ξ) :=
    Real.exp_le_exp.mpr (by linarith)
  have hlin : (2 + 4 * ξ) * Real.exp (-(ξ / 4)) ≤ 16 := by
    have h1 : 1 + ξ / 4 ≤ Real.exp (ξ / 4) := by linarith [Real.add_one_le_exp (ξ / 4)]
    have h2 : 2 + 4 * ξ ≤ 16 * Real.exp (ξ / 4) := by linarith
    have h3 := mul_le_mul_of_nonneg_right h2 (Real.exp_pos (-(ξ / 4))).le
    have h4 : Real.exp (ξ / 4) * Real.exp (-(ξ / 4)) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    linarith
  have hQexp := polyQ_mul_exp_le hξ
  have hQ0 : 0 ≤ polyQ ξ * Real.exp (-(ξ / 4)) :=
    mul_nonneg (by linarith [polyQ_ge_one hξ]) (Real.exp_pos _).le
  have hsplit : Real.exp (-ξ) =
      Real.exp (-(ξ / 4)) * Real.exp (-(ξ / 4)) * Real.exp (-(ξ / 4)) * Real.exp (-(ξ / 4)) := by
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have hnn_P : 0 ≤ (2 + 4 * ξ) * (polyQ ξ) ^ 2 := by
    have := polyQ_ge_one hξ; positivity
  calc
    Real.exp (-2 * ξ + η) * sorkinCovPoly1 ξ ξ η
        ≤ Real.exp (-2 * ξ + η) * ((2 + 4 * ξ) * (polyQ ξ) ^ 2) :=
          mul_le_mul_of_nonneg_left hP1 (Real.exp_pos _).le
    _ ≤ Real.exp (-ξ) * ((2 + 4 * ξ) * (polyQ ξ) ^ 2) :=
          mul_le_mul_of_nonneg_right hexp_le hnn_P
    _ = ((2 + 4 * ξ) * Real.exp (-(ξ / 4))) *
          ((polyQ ξ * Real.exp (-(ξ / 4))) ^ 2) * Real.exp (-(ξ / 4)) := by
          rw [hsplit]; ring
    _ ≤ 16 * (16 ^ 2) * Real.exp (-(ξ / 4)) := by
          have hsq : (polyQ ξ * Real.exp (-(ξ / 4))) ^ 2 ≤ 16 ^ 2 := by nlinarith
          have h12 : ((2 + 4 * ξ) * Real.exp (-(ξ / 4))) *
              ((polyQ ξ * Real.exp (-(ξ / 4))) ^ 2) ≤ 16 * 16 ^ 2 :=
            mul_le_mul hlin hsq (sq_nonneg _) (by norm_num)
          exact mul_le_mul_of_nonneg_right h12 (Real.exp_pos _).le
    _ = 4096 * Real.exp (-(ξ / 4)) := by ring

private theorem cov_sorkin_case1_bound {ξ₁ ξ₂ η ε : ℝ} (hξ₁ : 0 ≤ ξ₁) (hξ₂ : 0 ≤ ξ₂)
    (hη0 : 0 ≤ η) (hη1 : η ≤ ξ₁) (hη2 : η ≤ ξ₂) (hηε : η ≤ ε * ξ₁) :
    |Real.exp (-ξ₁ - ξ₂ + η) * sorkinCovPoly1 ξ₁ ξ₂ η -
        bdsExpKernel ξ₁ * bdsExpKernel ξ₂| ≤
      10 * ε * ξ₁ * polyQ ξ₁ * polyQ ξ₂ * Real.exp (-(ξ₁ / 2)) * Real.exp (-(ξ₂ / 2)) := by
  set A := ξ₁ - η
  set B := ξ₂ - η
  have hA0 : 0 ≤ A := sub_nonneg.mpr hη1
  have hB0 : 0 ≤ B := sub_nonneg.mpr hη2
  have hQ1 : 1 ≤ polyQ ξ₁ := polyQ_ge_one hξ₁
  have hQ2 : 1 ≤ polyQ ξ₂ := polyQ_ge_one hξ₂
  have hb1 : |bdsPoly ξ₁| ≤ polyQ ξ₁ := by
    unfold bdsPoly polyQ; rw [abs_le]; constructor <;> nlinarith
  have hb2 : |bdsPoly ξ₂| ≤ polyQ ξ₂ := by
    unfold bdsPoly polyQ; rw [abs_le]; constructor <;> nlinarith
  have hbB : |bdsPoly B| ≤ polyQ ξ₂ := by
    unfold bdsPoly polyQ; rw [abs_le]; constructor <;> nlinarith
  have hdiffA : |bdsPoly A - bdsPoly ξ₁| ≤ 2 * η * polyQ ξ₁ := by
    have hrew : bdsPoly A - bdsPoly ξ₁ = η * (2 - ξ₁ + η / 2) := by
      dsimp only [A, bdsPoly]; ring
    rw [hrew, abs_mul, abs_of_nonneg hη0]
    have hmid : |2 - ξ₁ + η / 2| ≤ 2 * polyQ ξ₁ := by
      unfold polyQ; rw [abs_le]; constructor <;> nlinarith
    have := mul_le_mul_of_nonneg_left hmid hη0
    linarith
  have hdiffB : |bdsPoly B - bdsPoly ξ₂| ≤ 2 * η * polyQ ξ₂ := by
    have hrew : bdsPoly B - bdsPoly ξ₂ = η * (2 - ξ₂ + η / 2) := by
      dsimp only [B, bdsPoly]; ring
    rw [hrew, abs_mul, abs_of_nonneg hη0]
    have hmid : |2 - ξ₂ + η / 2| ≤ 2 * polyQ ξ₂ := by
      unfold polyQ; rw [abs_le]; constructor <;> nlinarith
    have := mul_le_mul_of_nonneg_left hmid hη0
    linarith
  have hA2 : |A - 2| ≤ 2 * polyQ ξ₁ := by unfold polyQ; rw [abs_le]; constructor <;> nlinarith
  have hB2 : |B - 2| ≤ 2 * polyQ ξ₂ := by unfold polyQ; rw [abs_le]; constructor <;> nlinarith
  have h1me : |1 - Real.exp (-η)| ≤ η := by
    have hlo : 1 - η ≤ Real.exp (-η) := by linarith [Real.add_one_le_exp (-η)]
    have hhi : Real.exp (-η) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    rw [abs_le]; constructor <;> linarith
  have hfactor : Real.exp (-ξ₁ - ξ₂ + η) * sorkinCovPoly1 ξ₁ ξ₂ η -
      bdsExpKernel ξ₁ * bdsExpKernel ξ₂ =
      Real.exp (-ξ₁ - ξ₂ + η) *
        ((bdsPoly A - bdsPoly ξ₁) * bdsPoly B +
         bdsPoly ξ₁ * (bdsPoly B - bdsPoly ξ₂) +
         η * (A - 2) * (B - 2) +
         η ^ 2 / 2 +
         (1 - Real.exp (-η)) * (bdsPoly ξ₁ * bdsPoly ξ₂)) := by
    have hexp : Real.exp (-ξ₁) * Real.exp (-ξ₂) =
        Real.exp (-ξ₁ - ξ₂ + η) * Real.exp (-η) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    unfold sorkinCovPoly1 bdsExpKernel bdsPoly
    have hprod : (1 - 2 * ξ₁ + ξ₁ ^ 2 / 2) * Real.exp (-ξ₁) *
        ((1 - 2 * ξ₂ + ξ₂ ^ 2 / 2) * Real.exp (-ξ₂)) =
        (1 - 2 * ξ₁ + ξ₁ ^ 2 / 2) * (1 - 2 * ξ₂ + ξ₂ ^ 2 / 2) *
          (Real.exp (-ξ₁) * Real.exp (-ξ₂)) := by ring
    rw [hprod, hexp]
    dsimp only [A, B]
    ring
  rw [hfactor, abs_mul, abs_of_pos (Real.exp_pos _)]
  have ht1 : |(bdsPoly A - bdsPoly ξ₁) * bdsPoly B| ≤ 2 * η * polyQ ξ₁ * polyQ ξ₂ := by
    rw [abs_mul]
    have := mul_le_mul hdiffA hbB (abs_nonneg _) (by positivity)
    linarith
  have ht2 : |bdsPoly ξ₁ * (bdsPoly B - bdsPoly ξ₂)| ≤ 2 * η * polyQ ξ₁ * polyQ ξ₂ := by
    rw [abs_mul]
    have := mul_le_mul hb1 hdiffB (abs_nonneg _) (by linarith)
    linarith
  have ht3 : |η * (A - 2) * (B - 2)| ≤ 4 * η * polyQ ξ₁ * polyQ ξ₂ := by
    rw [abs_mul, abs_mul, abs_of_nonneg hη0]
    have hAB := mul_le_mul hA2 hB2 (abs_nonneg _) (by linarith)
    have := mul_le_mul_of_nonneg_left hAB hη0
    linarith
  have ht4 : |η ^ 2 / 2| ≤ η * polyQ ξ₁ * polyQ ξ₂ := by
    rw [abs_of_nonneg (by positivity)]
    have hη_le_Q2 : η / 2 ≤ polyQ ξ₂ := by unfold polyQ; nlinarith
    have h1 : η * (η / 2) ≤ η * polyQ ξ₂ := mul_le_mul_of_nonneg_left hη_le_Q2 hη0
    have h2 : η * polyQ ξ₂ ≤ η * polyQ ξ₁ * polyQ ξ₂ := by nlinarith
    linarith
  have ht5 : |(1 - Real.exp (-η)) * (bdsPoly ξ₁ * bdsPoly ξ₂)| ≤ η * polyQ ξ₁ * polyQ ξ₂ := by
    rw [abs_mul, abs_mul]
    have h12 := mul_le_mul hb1 hb2 (abs_nonneg _) (by linarith)
    have := mul_le_mul h1me h12 (by positivity) hη0
    linarith
  have hbr : |(bdsPoly A - bdsPoly ξ₁) * bdsPoly B + bdsPoly ξ₁ * (bdsPoly B - bdsPoly ξ₂) +
      η * (A - 2) * (B - 2) + η ^ 2 / 2 +
      (1 - Real.exp (-η)) * (bdsPoly ξ₁ * bdsPoly ξ₂)| ≤ 10 * η * polyQ ξ₁ * polyQ ξ₂ := by
    have ha := abs_add_le ((bdsPoly A - bdsPoly ξ₁) * bdsPoly B +
        bdsPoly ξ₁ * (bdsPoly B - bdsPoly ξ₂) + η * (A - 2) * (B - 2) + η ^ 2 / 2)
      ((1 - Real.exp (-η)) * (bdsPoly ξ₁ * bdsPoly ξ₂))
    have hb := abs_add_le ((bdsPoly A - bdsPoly ξ₁) * bdsPoly B +
        bdsPoly ξ₁ * (bdsPoly B - bdsPoly ξ₂) + η * (A - 2) * (B - 2)) (η ^ 2 / 2)
    have hc := abs_add_le ((bdsPoly A - bdsPoly ξ₁) * bdsPoly B +
        bdsPoly ξ₁ * (bdsPoly B - bdsPoly ξ₂)) (η * (A - 2) * (B - 2))
    have hd := abs_add_le ((bdsPoly A - bdsPoly ξ₁) * bdsPoly B)
      (bdsPoly ξ₁ * (bdsPoly B - bdsPoly ξ₂))
    linarith
  have hexp_le : Real.exp (-ξ₁ - ξ₂ + η) ≤ Real.exp (-(ξ₁ / 2)) * Real.exp (-(ξ₂ / 2)) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)
  have hbr' : 10 * η * polyQ ξ₁ * polyQ ξ₂ ≤ 10 * ε * ξ₁ * polyQ ξ₁ * polyQ ξ₂ := by
    have hnn : 0 ≤ 10 * polyQ ξ₁ * polyQ ξ₂ := by positivity
    nlinarith
  have h1 := mul_le_mul_of_nonneg_left (hbr.trans hbr') (Real.exp_pos (-ξ₁ - ξ₂ + η)).le
  have h2 := mul_le_mul_of_nonneg_right hexp_le
    (show 0 ≤ 10 * ε * ξ₁ * polyQ ξ₁ * polyQ ξ₂ by
      have : 0 ≤ 10 * η * polyQ ξ₁ * polyQ ξ₂ := by positivity
      linarith)
  linarith

private theorem cov_sorkin_unified_bound {ξ₁ ξ₂ η ε : ℝ} (hξ₁ : 0 ≤ ξ₁) (hξ₂ : 0 ≤ ξ₂)
    (hε0 : 0 ≤ ε) (hη0 : 0 ≤ η) (hη1 : η ≤ ξ₁) (hη2 : η ≤ ξ₂) (hηε : η ≤ ε * ξ₁) :
    |Real.exp (-ξ₁ - ξ₂ + η) * sorkinCovPoly1 ξ₁ ξ₂ η -
        bdsExpKernel ξ₁ * bdsExpKernel ξ₂| ≤
      49152 * ε * Real.exp (-(ξ₁ / 4)) * Real.exp (-(ξ₂ / 4)) ∧
    |Real.exp (-ξ₁ - ξ₂ + η) * sorkinCovPoly2 ξ₁ ξ₂ η ε -
        bdsExpKernel ξ₁ * bdsExpKernel ξ₂| ≤
      49152 * ε * Real.exp (-(ξ₁ / 4)) * Real.exp (-(ξ₂ / 4)) := by
  have h1 := cov_sorkin_case1_bound hξ₁ hξ₂ hη0 hη1 hη2 hηε
  have hQ1 := polyQ_ge_one hξ₁
  have hQ2 := polyQ_ge_one hξ₂
  have hQ2e := polyQ_mul_exp_le hξ₂
  have hL1e := lin_mul_polyQ_exp_le hξ₁
  have hsplit1 : Real.exp (-(ξ₁ / 2)) = Real.exp (-(ξ₁ / 4)) * Real.exp (-(ξ₁ / 4)) := by
    rw [← Real.exp_add]; congr 1; ring
  have hsplit2 : Real.exp (-(ξ₂ / 2)) = Real.exp (-(ξ₂ / 4)) * Real.exp (-(ξ₂ / 4)) := by
    rw [← Real.exp_add]; congr 1; ring
  have hmain : ∀ c : ℝ, c ≤ 4 + 16 * ξ₁ → 0 ≤ c →
      ε * c * polyQ ξ₁ * polyQ ξ₂ * Real.exp (-(ξ₁ / 2)) * Real.exp (-(ξ₂ / 2)) ≤
      49152 * ε * Real.exp (-(ξ₁ / 4)) * Real.exp (-(ξ₂ / 4)) := by
    intro c hc hc0
    have hstep1 : c * polyQ ξ₁ * Real.exp (-(ξ₁ / 4)) ≤ 3072 := by
      have hm := mul_le_mul_of_nonneg_right hc
        (mul_nonneg (show 0 ≤ polyQ ξ₁ by linarith) (Real.exp_pos (-(ξ₁ / 4))).le)
      rw [← mul_assoc, ← mul_assoc] at hm
      exact hm.trans hL1e
    have hstep2 : (c * polyQ ξ₁ * Real.exp (-(ξ₁ / 4))) *
        (polyQ ξ₂ * Real.exp (-(ξ₂ / 4))) ≤ 3072 * 16 :=
      mul_le_mul hstep1 hQ2e (mul_nonneg (by linarith) (Real.exp_pos _).le) (by norm_num)
    have hrew : ε * c * polyQ ξ₁ * polyQ ξ₂ * Real.exp (-(ξ₁ / 2)) * Real.exp (-(ξ₂ / 2)) =
        ((c * polyQ ξ₁ * Real.exp (-(ξ₁ / 4))) * (polyQ ξ₂ * Real.exp (-(ξ₂ / 4)))) *
        (ε * Real.exp (-(ξ₁ / 4)) * Real.exp (-(ξ₂ / 4))) := by
      rw [hsplit1, hsplit2]; ring
    rw [hrew]
    have hmul := mul_le_mul_of_nonneg_right hstep2
      (show 0 ≤ ε * Real.exp (-(ξ₁ / 4)) * Real.exp (-(ξ₂ / 4)) by positivity)
    linarith
  refine ⟨?_, ?_⟩
  · refine h1.trans ?_
    have hrew : 10 * ε * ξ₁ * polyQ ξ₁ * polyQ ξ₂ * Real.exp (-(ξ₁ / 2)) * Real.exp (-(ξ₂ / 2)) =
        ε * (10 * ξ₁) * polyQ ξ₁ * polyQ ξ₂ * Real.exp (-(ξ₁ / 2)) * Real.exp (-(ξ₂ / 2)) := by
      ring
    rw [hrew]
    exact hmain (10 * ξ₁) (by linarith) (by linarith)
  · set A := ξ₁ - η
    set B := ξ₂ - η
    have hdiffA : |diffPoly A| ≤ 3 * polyQ ξ₁ := by
      unfold diffPoly polyQ; rw [abs_le]; constructor <;> nlinarith
    have hbB : |bdsPoly B| ≤ polyQ ξ₂ := by
      unfold bdsPoly polyQ; rw [abs_le]; constructor <;> nlinarith
    have h3A : |3 - A| ≤ 3 * polyQ ξ₁ := by
      unfold polyQ; rw [abs_le]; constructor <;> nlinarith
    have hB2 : |B - 2| ≤ 2 * polyQ ξ₂ := by
      unfold polyQ; rw [abs_le]; constructor <;> nlinarith
    have hP2diff : |diffPoly A * bdsPoly B + η * (3 - A) * (B - 2) - η ^ 2 / 2| ≤
        (4 + 6 * ξ₁) * polyQ ξ₁ * polyQ ξ₂ := by
      have ha : |diffPoly A * bdsPoly B| ≤ 3 * polyQ ξ₁ * polyQ ξ₂ := by
        rw [abs_mul]
        have := mul_le_mul hdiffA hbB (abs_nonneg _) (by linarith)
        linarith
      have hb : |η * (3 - A) * (B - 2)| ≤ 6 * ξ₁ * polyQ ξ₁ * polyQ ξ₂ := by
        rw [abs_mul, abs_mul, abs_of_nonneg hη0]
        have hAB := mul_le_mul h3A hB2 (abs_nonneg _) (by linarith)
        have h1' := mul_le_mul hη1 hAB (by positivity) hξ₁
        linarith
      have hc : |η ^ 2 / 2| ≤ polyQ ξ₁ * polyQ ξ₂ := by
        rw [abs_of_nonneg (by positivity)]
        have hq : η ^ 2 / 2 ≤ polyQ ξ₁ := by unfold polyQ; nlinarith
        nlinarith
      have htri1 := abs_sub (diffPoly A * bdsPoly B + η * (3 - A) * (B - 2)) (η ^ 2 / 2)
      have htri2 := abs_add_le (diffPoly A * bdsPoly B) (η * (3 - A) * (B - 2))
      linarith
    have hexp_le : Real.exp (-ξ₁ - ξ₂ + η) ≤ Real.exp (-(ξ₁ / 2)) * Real.exp (-(ξ₂ / 2)) := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
    have h2 : |Real.exp (-ξ₁ - ξ₂ + η) * sorkinCovPoly2 ξ₁ ξ₂ η ε -
        Real.exp (-ξ₁ - ξ₂ + η) * sorkinCovPoly1 ξ₁ ξ₂ η| ≤
        ε * (4 + 6 * ξ₁) * polyQ ξ₁ * polyQ ξ₂ * Real.exp (-(ξ₁ / 2)) * Real.exp (-(ξ₂ / 2)) := by
      have hrew : Real.exp (-ξ₁ - ξ₂ + η) * sorkinCovPoly2 ξ₁ ξ₂ η ε -
          Real.exp (-ξ₁ - ξ₂ + η) * sorkinCovPoly1 ξ₁ ξ₂ η =
          Real.exp (-ξ₁ - ξ₂ + η) * (ε * (diffPoly A * bdsPoly B + η * (3 - A) * (B - 2) -
            η ^ 2 / 2)) := by
        unfold sorkinCovPoly2; dsimp only [A, B]; ring
      rw [hrew, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_nonneg hε0]
      have hstep1 := mul_le_mul_of_nonneg_left hP2diff hε0
      have hstep2 := mul_le_mul hexp_le hstep1 (by positivity)
        (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
      linarith
    have htri := abs_sub_le (Real.exp (-ξ₁ - ξ₂ + η) * sorkinCovPoly2 ξ₁ ξ₂ η ε)
      (Real.exp (-ξ₁ - ξ₂ + η) * sorkinCovPoly1 ξ₁ ξ₂ η) (bdsExpKernel ξ₁ * bdsExpKernel ξ₂)
    have hcomb : |Real.exp (-ξ₁ - ξ₂ + η) * sorkinCovPoly2 ξ₁ ξ₂ η ε -
        bdsExpKernel ξ₁ * bdsExpKernel ξ₂| ≤
        ε * (4 + 16 * ξ₁) * polyQ ξ₁ * polyQ ξ₂ * Real.exp (-(ξ₁ / 2)) * Real.exp (-(ξ₂ / 2)) := by
      linarith
    exact hcomb.trans (hmain (4 + 16 * ξ₁) le_rfl (by linarith))

private theorem integral_exp_nullSquare_le {a : ℝ} (ha : 0 < a) :
    (∫ p : NullPoint, Real.exp (-(a * ((1 - (p.1 : ℝ)) * (1 - (p.2 : ℝ))))) ∂volume) ≤
      (1 + Real.log (1 + a)) / a := by
  let F : ℝ × ℝ → ℝ := fun q => Real.exp (-(a * ((1 - q.1) * (1 - q.2))))
  have hF : Continuous F := by unfold F; fun_prop
  change (∫ p : I × I, F ((p.1 : ℝ), (p.2 : ℝ))) ≤ _
  rw [integral_unitSquare_eq_double hF]
  have hsubX : ∀ y : ℝ, (∫ x in (0 : ℝ)..1, F (x, y)) =
      ∫ s in (0 : ℝ)..1, Real.exp (-(a * (s * (1 - y)))) := by
    intro y
    have hcomp := intervalIntegral.integral_comp_sub_left
      (f := fun x : ℝ => F (x, y)) (a := (0 : ℝ)) (b := 1) (1 : ℝ)
    simpa [F] using hcomp.symm
  simp_rw [hsubX]
  have hcompY := intervalIntegral.integral_comp_sub_left
    (f := fun y : ℝ => ∫ s in (0 : ℝ)..1, Real.exp (-(a * (s * (1 - y)))))
    (a := (0 : ℝ)) (b := 1) (1 : ℝ)
  have hcompY' : (∫ y in (0 : ℝ)..1, ∫ s in (0 : ℝ)..1, Real.exp (-(a * (s * (1 - y))))) =
      ∫ t in (0 : ℝ)..1, ∫ s in (0 : ℝ)..1, Real.exp (-(a * (s * t))) := by
    simpa using hcompY.symm
  rw [hcompY']
  have hinner_le_one : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      (∫ s in (0 : ℝ)..1, Real.exp (-(a * (s * t)))) ≤ 1 := by
    intro t ht
    calc
      (∫ s in (0 : ℝ)..1, Real.exp (-(a * (s * t))))
          ≤ ∫ _ in (0 : ℝ)..1, (1 : ℝ) := by
            refine intervalIntegral.integral_mono_on zero_le_one
              ((by fun_prop : Continuous _).intervalIntegrable 0 1)
              (continuous_const.intervalIntegrable 0 1) fun s hs => ?_
            exact Real.exp_le_one_iff.mpr (by
              have hst : 0 ≤ a * (s * t) := mul_nonneg ha.le (mul_nonneg hs.1 ht.1)
              linarith)
      _ = 1 := by simp
  by_cases ha1 : a ≤ 1
  · have htot : (∫ t in (0 : ℝ)..1, ∫ s in (0 : ℝ)..1, Real.exp (-(a * (s * t)))) ≤ 1 := by
      have hc : Continuous (fun t : ℝ => ∫ s in (0 : ℝ)..1, Real.exp (-(a * (s * t)))) :=
        intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
          (by fun_prop) 0 1
      calc
        (∫ t in (0 : ℝ)..1, ∫ s in (0 : ℝ)..1, Real.exp (-(a * (s * t))))
            ≤ ∫ _ in (0 : ℝ)..1, (1 : ℝ) :=
              intervalIntegral.integral_mono_on zero_le_one (hc.intervalIntegrable 0 1)
                (continuous_const.intervalIntegrable 0 1) hinner_le_one
        _ = 1 := by simp
    have hlog0 : 0 ≤ Real.log (1 + a) := Real.log_nonneg (by linarith)
    have h1 : 1 ≤ (1 + Real.log (1 + a)) / a := by
      rw [le_div_iff₀ ha]; linarith
    exact htot.trans h1
  · push Not at ha1
    have hinner_inv : ∀ t : ℝ, 0 < t →
        (∫ s in (0 : ℝ)..1, Real.exp (-(a * (s * t)))) ≤ 1 / (a * t) := by
      intro t ht
      have hat : 0 < a * t := mul_pos ha ht
      have hd : ∀ s : ℝ, HasDerivAt (fun u => -Real.exp (-(a * t * u)) / (a * t))
          (Real.exp (-(a * (s * t)))) s := by
        intro s
        have h := ((((hasDerivAt_id' s).const_mul (a * t)).fun_neg).exp.fun_neg).div_const (a * t)
        refine h.congr_deriv ?_
        have harg : a * t * s = a * (s * t) := by ring
        rw [harg]
        field_simp [hat.ne']
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hd s)
        ((by fun_prop : Continuous _).intervalIntegrable 0 1)
      rw [hftc]
      simp only [mul_one, mul_zero, neg_zero, Real.exp_zero]
      have hpos : 0 < Real.exp (-(a * t)) / (a * t) := div_pos (Real.exp_pos _) hat
      have hrew : -Real.exp (-(a * t)) / (a * t) - -1 / (a * t) =
          1 / (a * t) - Real.exp (-(a * t)) / (a * t) := by ring
      linarith
    have hc : Continuous (fun t : ℝ => ∫ s in (0 : ℝ)..1, Real.exp (-(a * (s * t)))) :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (by fun_prop) 0 1
    set δ := 1 / a
    have hδ0 : 0 < δ := one_div_pos.mpr ha
    have hδ1 : δ ≤ 1 := (one_div_le_one_div ha zero_lt_one).mpr ha1.le |>.trans (by norm_num)
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable 0 δ) (hc.intervalIntegrable δ 1)]
    have hpart1 : (∫ t in (0 : ℝ)..δ, ∫ s in (0 : ℝ)..1, Real.exp (-(a * (s * t)))) ≤ 1 / a := by
      calc
        (∫ t in (0 : ℝ)..δ, ∫ s in (0 : ℝ)..1, Real.exp (-(a * (s * t))))
            ≤ ∫ _ in (0 : ℝ)..δ, (1 : ℝ) :=
              intervalIntegral.integral_mono_on hδ0.le (hc.intervalIntegrable 0 δ)
                (continuous_const.intervalIntegrable 0 δ) fun t ht =>
                  hinner_le_one t ⟨ht.1, ht.2.trans hδ1⟩
        _ = 1 / a := by simp [δ]
    have hpart2 : (∫ t in δ..1, ∫ s in (0 : ℝ)..1, Real.exp (-(a * (s * t)))) ≤
        Real.log a / a := by
      have hinv_on : ContinuousOn (fun t : ℝ => t⁻¹) (Set.Icc δ 1) :=
        continuousOn_inv₀.mono fun t ht => ne_of_gt (lt_of_lt_of_le hδ0 ht.1)
      have hcont_inv : ContinuousOn (fun t : ℝ => (1 / a) * t⁻¹) (Set.Icc δ 1) :=
        continuousOn_const.mul hinv_on
      have hint_inv : IntervalIntegrable (fun t : ℝ => (1 / a) * t⁻¹) volume δ 1 :=
        hcont_inv.intervalIntegrable_of_Icc hδ1
      calc
        (∫ t in δ..1, ∫ s in (0 : ℝ)..1, Real.exp (-(a * (s * t))))
            ≤ ∫ t in δ..1, (1 / a) * t⁻¹ := by
              refine intervalIntegral.integral_mono_on hδ1 (hc.intervalIntegrable δ 1)
                hint_inv fun t ht => ?_
              have ht0 : 0 < t := lt_of_lt_of_le hδ0 ht.1
              have hle := hinner_inv t ht0
              have heq : 1 / (a * t) = (1 / a) * t⁻¹ := by field_simp [ha.ne', ht0.ne']
              rwa [heq] at hle
        _ = (1 / a) * ∫ t in δ..1, t⁻¹ := intervalIntegral.integral_const_mul _ _
        _ = (1 / a) * Real.log (1 / δ) := by
              rw [integral_inv_of_pos hδ0 zero_lt_one]
        _ = Real.log a / a := by
              simp only [δ, one_div, inv_inv]
              ring
    have hlog_le : Real.log a ≤ Real.log (1 + a) := Real.log_le_log ha (by linarith)
    have hdiv_le : Real.log a / a ≤ Real.log (1 + a) / a :=
      div_le_div_of_nonneg_right hlog_le ha.le
    have hsum : 1 / a + Real.log (1 + a) / a = (1 + Real.log (1 + a)) / a := by ring
    linarith

private theorem upperBox_decomp_sum (r : ℝ≥0) (p₁ p₂ : NullPoint) :
    ((r * ((volume : Measure NullPoint) (upperBox p₁ \ upperBox p₂)).toNNReal : ℝ≥0) : ℝ) +
      ((r * ((volume : Measure NullPoint) (upperBox p₁ ∩ upperBox p₂)).toNNReal : ℝ≥0) : ℝ) =
      (r : ℝ) * ((1 - (p₁.1 : ℝ)) * (1 - (p₁.2 : ℝ))) := by
  let μ : Measure NullPoint := volume
  have hA1 : MeasurableSet (upperBox p₁) := measurableSet_Ioi.prod measurableSet_Ioi
  have hA2 : MeasurableSet (upperBox p₂) := measurableSet_Ioi.prod measurableSet_Ioi
  have hdisj : Disjoint (upperBox p₁ \ upperBox p₂) (upperBox p₁ ∩ upperBox p₂) :=
    Set.disjoint_left.mpr fun _ h1 h2 => h1.2 h2.2
  have hμ1 : μ (upperBox p₁ \ upperBox p₂) + μ (upperBox p₁ ∩ upperBox p₂) = μ (upperBox p₁) := by
    rw [← measure_union hdisj (hA1.inter hA2), Set.sdiff_union_inter]
  have h1 : (μ (upperBox p₁ \ upperBox p₂)).toReal + (μ (upperBox p₁ ∩ upperBox p₂)).toReal =
      (μ (upperBox p₁)).toReal := by
    rw [← ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), hμ1]
  have h2 : (μ (upperBox p₁)).toReal = (1 - (p₁.1 : ℝ)) * (1 - (p₁.2 : ℝ)) :=
    upperBox_measure_real' p₁
  simp only [NNReal.coe_mul]
  have ht1 : ((μ (upperBox p₁ \ upperBox p₂)).toNNReal : ℝ) =
      (μ (upperBox p₁ \ upperBox p₂)).toReal := rfl
  have ht2 : ((μ (upperBox p₁ ∩ upperBox p₂)).toNNReal : ℝ) =
      (μ (upperBox p₁ ∩ upperBox p₂)).toReal := rfl
  rw [ht1, ht2, ← mul_add, h1, h2]

open Classical in
private theorem sorkinPairKernel_eq (r : ℝ≥0) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (p₁ p₂ : NullPoint) :
    let a1 := (1 - (p₁.1 : ℝ)) * (1 - (p₁.2 : ℝ))
    let a2 := (1 - (p₂.1 : ℝ)) * (1 - (p₂.2 : ℝ))
    let c := (1 - (max p₁.1 p₂.1 : ℝ)) * (1 - (max p₁.2 p₂.2 : ℝ))
    let ξ₁ := ε * ((r : ℝ) * a1)
    let ξ₂ := ε * ((r : ℝ) * a2)
    let η := ε ^ 2 * ((r : ℝ) * c)
    (∫ a : ℕ, (∫ b : ℕ, (∫ c : ℕ,
        sorkinWeight ε (a + c + (if p₂ ∈ upperBox p₁ then 1 else 0)) *
        sorkinWeight ε (b + c + (if p₁ ∈ upperBox p₂ then 1 else 0))
      ∂poissonMeasure (r * ((volume : Measure NullPoint) (upperBox p₁ ∩ upperBox p₂)).toNNReal))
      ∂poissonMeasure (r * ((volume : Measure NullPoint) (upperBox p₂ \ upperBox p₁)).toNNReal))
      ∂poissonMeasure (r * ((volume : Measure NullPoint) (upperBox p₁ \ upperBox p₂)).toNNReal)) =
      if p₂ ∈ upperBox p₁ then Real.exp (-ξ₁ - ξ₂ + η) * sorkinCovPoly2 ξ₁ ξ₂ η ε
      else if p₁ ∈ upperBox p₂ then Real.exp (-ξ₂ - ξ₁ + η) * sorkinCovPoly2 ξ₂ ξ₁ η ε
      else Real.exp (-ξ₁ - ξ₂ + η) * sorkinCovPoly1 ξ₁ ξ₂ η := by
  dsimp only
  let μ : Measure NullPoint := volume
  have hinter : upperBox p₁ ∩ upperBox p₂ = upperBox (max p₁.1 p₂.1, max p₁.2 p₂.2) := by
    ext q
    simp only [Set.mem_inter_iff, upperBox, Set.mem_prod, Set.mem_Ioi, max_lt_iff]
    tauto
  have hc_eq : ((r * (μ (upperBox p₁ ∩ upperBox p₂)).toNNReal : ℝ≥0) : ℝ) =
      (r : ℝ) * ((1 - (max p₁.1 p₂.1 : ℝ)) * (1 - (max p₁.2 p₂.2 : ℝ))) := by
    rw [hinter, NNReal.coe_mul]
    have h := upperBox_measure_real' (max p₁.1 p₂.1, max p₁.2 p₂.2)
    have hto : ((μ (upperBox (max p₁.1 p₂.1, max p₁.2 p₂.2))).toNNReal : ℝ) =
        (μ (upperBox (max p₁.1 p₂.1, max p₁.2 p₂.2))).toReal := rfl
    rw [measureReal_def] at h
    rw [hto, h]
    rfl
  set α := r * (μ (upperBox p₁ \ upperBox p₂)).toNNReal
  set β := r * (μ (upperBox p₂ \ upperBox p₁)).toNNReal
  set γ := r * (μ (upperBox p₁ ∩ upperBox p₂)).toNNReal
  have hαγ : (α : ℝ) + (γ : ℝ) = (r : ℝ) * ((1 - (p₁.1 : ℝ)) * (1 - (p₁.2 : ℝ))) :=
    upperBox_decomp_sum r p₁ p₂
  have hβγ : (β : ℝ) + (γ : ℝ) = (r : ℝ) * ((1 - (p₂.1 : ℝ)) * (1 - (p₂.2 : ℝ))) := by
    simpa only [Set.inter_comm (upperBox p₂)] using upperBox_decomp_sum r p₂ p₁
  by_cases h12 : p₂ ∈ upperBox p₁
  · have h21 : p₁ ∉ upperBox p₂ := fun h =>
      lt_asymm (show p₁.1 < p₂.1 from h12.1) (show p₂.1 < p₁.1 from h.1)
    simp only [h12, h21, ↓reduceIte, add_zero]
    have hc := integral_three_poisson_sorkin_case2 α β γ hε0 hε1
    dsimp only at hc
    rw [hc, hαγ, hβγ, hc_eq]
  · by_cases h21 : p₁ ∈ upperBox p₂
    · simp only [h12, h21, ↓reduceIte, add_zero]
      have hswap : (∫ a : ℕ, (∫ b : ℕ, (∫ c : ℕ,
          sorkinWeight ε (a + c) * sorkinWeight ε (b + c + 1)
          ∂poissonMeasure γ) ∂poissonMeasure β) ∂poissonMeasure α) =
        ∫ b : ℕ, (∫ a : ℕ, (∫ c : ℕ,
          sorkinWeight ε (b + c + 1) * sorkinWeight ε (a + c)
          ∂poissonMeasure γ) ∂poissonMeasure α) ∂poissonMeasure β := by
        rw [integral_integral_swap]
        · refine integral_congr_ae (Filter.Eventually.of_forall fun b => ?_)
          refine integral_congr_ae (Filter.Eventually.of_forall fun a => ?_)
          refine integral_congr_ae (Filter.Eventually.of_forall fun c => mul_comm _ _)
        · refine Integrable.of_bound (measurable_of_countable _).aestronglyMeasurable 4
            (Filter.Eventually.of_forall fun ⟨a, b⟩ => ?_)
          have hbd4 : ∀ c : ℕ,
              ‖sorkinWeight ε (a + c) * sorkinWeight ε (b + c + 1)‖ ≤ 4 := fun c => by
            rw [Real.norm_eq_abs, abs_mul]
            have h1 := abs_sorkinWeight_le hε0 hε1 (a + c)
            have h2 := abs_sorkinWeight_le hε0 hε1 (b + c + 1)
            nlinarith [abs_nonneg (sorkinWeight ε (b + c + 1))]
          refine (norm_integral_le_of_norm_le_const
            (Filter.Eventually.of_forall hbd4)).trans (by rw [probReal_univ, mul_one])
      rw [hswap]
      have hc := integral_three_poisson_sorkin_case2 β α γ hε0 hε1
      dsimp only at hc
      rw [hc, hαγ, hβγ, hc_eq]
    · simp only [h12, h21, ↓reduceIte, add_zero]
      have hc := integral_three_poisson_sorkin_case1 α β γ hε0 hε1
      dsimp only at hc
      rw [hc, hαγ, hβγ, hc_eq]

private theorem expected_nullWeightedSum_sq_sorkin_le (r : ℝ≥0) (hr : 0 < (r : ℝ))
    {ε M : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    {g : NullPoint → ℝ} (hg : Measurable g) (hbound : ∀ p, |g p| ≤ M) :
    (∫ ω, nullWeightedSum (fun n => (sorkinWeight ε n) ^ 2) (fun p => (g p) ^ 2) ω
      ∂spatialLaw r (volume : Measure NullPoint)) ≤
      (r : ℝ) * M ^ 2 * 4096 *
        ((1 + Real.log (1 + ε * (r : ℝ) / 4)) / (ε * (r : ℝ) / 4)) := by
  let μ : Measure NullPoint := volume
  set a_param := ε * (r : ℝ) / 4
  have ha_pos : 0 < a_param := by positivity
  let E_exp : NullPoint → ℝ := fun p =>
    Real.exp (-(a_param * ((1 - (p.1 : ℝ)) * (1 - (p.2 : ℝ)))))
  have hE_int : Integrable E_exp μ :=
    (by unfold E_exp; fun_prop : Continuous E_exp).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hE_bound : (∫ p : NullPoint, E_exp p ∂μ) ≤ (1 + Real.log (1 + a_param)) / a_param :=
    integral_exp_nullSquare_le ha_pos
  have hdiag_eval := expected_nullWeightedSum r (fun n => (sorkinWeight ε n) ^ 2) 4
    (fun n => by
      rw [abs_of_nonneg (sq_nonneg _)]
      have hb := abs_sorkinWeight_le hε0.le hε1 n
      have h1 : |sorkinWeight ε n| ^ 2 ≤ 2 ^ 2 := by
        rw [sq, sq]; exact mul_self_le_mul_self (abs_nonneg _) hb
      rw [sq_abs] at h1; linarith)
    (hg.pow_const 2) (M ^ 2)
    (fun p => by
      rw [abs_of_nonneg (sq_nonneg _)]
      have h1 : |g p| ^ 2 ≤ M ^ 2 := by
        rw [sq, sq]; exact mul_self_le_mul_self (abs_nonneg _) (hbound p)
      rwa [sq_abs] at h1)
  rw [hdiag_eval]
  have hpt : ∀ p : NullPoint,
      (g p) ^ 2 * (∫ n : ℕ, (sorkinWeight ε n) ^ 2 ∂poissonMeasure
        (r * (μ (upperBox p)).toNNReal)) ≤ M ^ 2 * 4096 * E_exp p := by
    intro p
    rw [integral_poisson_sorkinWeight_sq _ hε0.le hε1]
    have hlam : ((r * (μ (upperBox p)).toNNReal : ℝ≥0) : ℝ) =
        (r : ℝ) * ((1 - (p.1 : ℝ)) * (1 - (p.2 : ℝ))) := by
      rw [NNReal.coe_mul, ← upperBox_measure_real' p]; rfl
    rw [hlam]
    have hξ0 : 0 ≤ ε * ((r : ℝ) * ((1 - (p.1 : ℝ)) * (1 - (p.2 : ℝ)))) := by
      have h1 : 0 ≤ 1 - (p.1 : ℝ) := sub_nonneg.mpr p.1.property.2
      have h2 : 0 ≤ 1 - (p.2 : ℝ) := sub_nonneg.mpr p.2.property.2
      positivity
    have hd := diag_sorkin_bound hξ0 hε0.le hε1
    have harg : ε * ((r : ℝ) * ((1 - (p.1 : ℝ)) * (1 - (p.2 : ℝ)))) / 4 =
        a_param * ((1 - (p.1 : ℝ)) * (1 - (p.2 : ℝ))) := by
      dsimp only [a_param]; ring
    rw [harg] at hd
    have hg2 : (g p) ^ 2 ≤ M ^ 2 := by
      have h1 : |g p| ^ 2 ≤ M ^ 2 := by
        rw [sq, sq]; exact mul_self_le_mul_self (abs_nonneg _) (hbound p)
      rwa [sq_abs] at h1
    have hnn : 0 ≤ Real.exp (-2 * (ε * ((r : ℝ) * ((1 - (p.1 : ℝ)) * (1 - (p.2 : ℝ))))) +
        ε * (ε * ((r : ℝ) * ((1 - (p.1 : ℝ)) * (1 - (p.2 : ℝ)))))) *
        sorkinCovPoly1 (ε * ((r : ℝ) * ((1 - (p.1 : ℝ)) * (1 - (p.2 : ℝ)))))
          (ε * ((r : ℝ) * ((1 - (p.1 : ℝ)) * (1 - (p.2 : ℝ)))))
          (ε * (ε * ((r : ℝ) * ((1 - (p.1 : ℝ)) * (1 - (p.2 : ℝ)))))) := by
      rw [← hlam, ← integral_poisson_sorkinWeight_sq _ hε0.le hε1]
      exact integral_nonneg fun _ => sq_nonneg _
    have hmul := mul_le_mul hg2 hd hnn (sq_nonneg M)
    dsimp only [E_exp]; linarith
  have hint_lhs : Integrable (fun p : NullPoint =>
      (g p) ^ 2 * (∫ n : ℕ, (sorkinWeight ε n) ^ 2 ∂poissonMeasure
        (r * (μ (upperBox p)).toNNReal))) μ := by
    have hrew : (fun p : NullPoint =>
        (g p) ^ 2 * (∫ n : ℕ, (sorkinWeight ε n) ^ 2 ∂poissonMeasure
          (r * (μ (upperBox p)).toNNReal))) =
        fun p => (g p) ^ 2 *
          (Real.exp (-2 * (ε * ((r : ℝ) * ((1 - (p.1 : ℝ)) * (1 - (p.2 : ℝ))))) +
            ε * (ε * ((r : ℝ) * ((1 - (p.1 : ℝ)) * (1 - (p.2 : ℝ)))))) *
            sorkinCovPoly1 (ε * ((r : ℝ) * ((1 - (p.1 : ℝ)) * (1 - (p.2 : ℝ)))))
              (ε * ((r : ℝ) * ((1 - (p.1 : ℝ)) * (1 - (p.2 : ℝ)))))
              (ε * (ε * ((r : ℝ) * ((1 - (p.1 : ℝ)) * (1 - (p.2 : ℝ))))))) := by
      funext p
      rw [integral_poisson_sorkinWeight_sq _ hε0.le hε1]
      have hlam : ((r * (μ (upperBox p)).toNNReal : ℝ≥0) : ℝ) =
          (r : ℝ) * ((1 - (p.1 : ℝ)) * (1 - (p.2 : ℝ))) := by
        rw [NNReal.coe_mul, ← upperBox_measure_real' p]; rfl
      rw [hlam]
    have hmeas : Measurable (fun p : NullPoint =>
        (g p) ^ 2 * (∫ n : ℕ, (sorkinWeight ε n) ^ 2 ∂poissonMeasure
          (r * (μ (upperBox p)).toNNReal))) := by
      rw [hrew]
      refine (hg.pow_const 2).mul ?_
      unfold sorkinCovPoly1 bdsPoly
      fun_prop
    refine Integrable.of_bound hmeas.aestronglyMeasurable (M ^ 2 * 4096)
      (Filter.Eventually.of_forall fun p => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _)
      (integral_nonneg fun _ => sq_nonneg _))]
    have hE1 : E_exp p ≤ 1 := Real.exp_le_one_iff.mpr (by
      have h1 : 0 ≤ 1 - (p.1 : ℝ) := sub_nonneg.mpr p.1.property.2
      have h2 : 0 ≤ 1 - (p.2 : ℝ) := sub_nonneg.mpr p.2.property.2
      have : 0 ≤ a_param * ((1 - (p.1 : ℝ)) * (1 - (p.2 : ℝ))) := by positivity
      linarith)
    exact (hpt p).trans (by nlinarith [sq_nonneg M])
  have hint_le : (∫ p : NullPoint,
      (g p) ^ 2 * (∫ n : ℕ, (sorkinWeight ε n) ^ 2 ∂poissonMeasure
        (r * (μ (upperBox p)).toNNReal)) ∂μ) ≤
      M ^ 2 * 4096 * ((1 + Real.log (1 + a_param)) / a_param) := by
    calc
      _ ≤ ∫ p : NullPoint, M ^ 2 * 4096 * E_exp p ∂μ :=
            integral_mono hint_lhs (hE_int.const_mul _) hpt
      _ = M ^ 2 * 4096 * ∫ p : NullPoint, E_exp p ∂μ := integral_const_mul _ _
      _ ≤ M ^ 2 * 4096 * ((1 + Real.log (1 + a_param)) / a_param) :=
            mul_le_mul_of_nonneg_left hE_bound (by positivity)
  have := mul_le_mul_of_nonneg_left hint_le hr.le
  linarith

open Classical in
private theorem sorkinPairKernel_cov_bound (r : ℝ≥0) (hr : 0 < (r : ℝ))
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) (p₁ p₂ : NullPoint) :
    let a1 := (1 - (p₁.1 : ℝ)) * (1 - (p₁.2 : ℝ))
    let a2 := (1 - (p₂.1 : ℝ)) * (1 - (p₂.2 : ℝ))
    let ξ₁ := ε * ((r : ℝ) * a1)
    let ξ₂ := ε * ((r : ℝ) * a2)
    |(∫ a : ℕ, (∫ b : ℕ, (∫ c : ℕ,
        sorkinWeight ε (a + c + (if p₂ ∈ upperBox p₁ then 1 else 0)) *
        sorkinWeight ε (b + c + (if p₁ ∈ upperBox p₂ then 1 else 0))
      ∂poissonMeasure (r * ((volume : Measure NullPoint) (upperBox p₁ ∩ upperBox p₂)).toNNReal))
      ∂poissonMeasure (r * ((volume : Measure NullPoint) (upperBox p₂ \ upperBox p₁)).toNNReal))
      ∂poissonMeasure (r * ((volume : Measure NullPoint) (upperBox p₁ \ upperBox p₂)).toNNReal)) -
      bdsExpKernel ξ₁ * bdsExpKernel ξ₂| ≤
      49152 * ε * Real.exp (-(ε * (r : ℝ) / 4 * a1)) * Real.exp (-(ε * (r : ℝ) / 4 * a2)) := by
  dsimp only
  have hKeq := sorkinPairKernel_eq r hε0.le hε1 p₁ p₂
  dsimp only at hKeq
  set a1 := (1 - (p₁.1 : ℝ)) * (1 - (p₁.2 : ℝ))
  set a2 := (1 - (p₂.1 : ℝ)) * (1 - (p₂.2 : ℝ))
  set c := (1 - (max p₁.1 p₂.1 : ℝ)) * (1 - (max p₁.2 p₂.2 : ℝ))
  set ξ₁ := ε * ((r : ℝ) * a1)
  set ξ₂ := ε * ((r : ℝ) * a2)
  set η := ε ^ 2 * ((r : ℝ) * c)
  have ha10 : 0 ≤ a1 :=
    mul_nonneg (sub_nonneg.mpr p₁.1.property.2) (sub_nonneg.mpr p₁.2.property.2)
  have ha20 : 0 ≤ a2 :=
    mul_nonneg (sub_nonneg.mpr p₂.1.property.2) (sub_nonneg.mpr p₂.2.property.2)
  have hc0 : 0 ≤ c :=
    mul_nonneg (sub_nonneg.mpr (max p₁.1 p₂.1).property.2)
      (sub_nonneg.mpr (max p₁.2 p₂.2).property.2)
  have hc_le1 : c ≤ a1 := mul_le_mul (sub_le_sub_left (le_max_left _ _) 1)
    (sub_le_sub_left (le_max_left _ _) 1) (sub_nonneg.mpr (max p₁.2 p₂.2).property.2)
    (sub_nonneg.mpr p₁.1.property.2)
  have hc_le2 : c ≤ a2 := mul_le_mul (sub_le_sub_left (le_max_right _ _) 1)
    (sub_le_sub_left (le_max_right _ _) 1) (sub_nonneg.mpr (max p₁.2 p₂.2).property.2)
    (sub_nonneg.mpr p₂.1.property.2)
  have hξ₁0 : 0 ≤ ξ₁ := by positivity
  have hξ₂0 : 0 ≤ ξ₂ := by positivity
  have hη0 : 0 ≤ η := by positivity
  have hηε1 : η ≤ ε * ξ₁ := by
    dsimp only [η, ξ₁]
    have : (r : ℝ) * c ≤ (r : ℝ) * a1 := mul_le_mul_of_nonneg_left hc_le1 hr.le
    nlinarith [sq_nonneg ε]
  have hηε2 : η ≤ ε * ξ₂ := by
    dsimp only [η, ξ₂]
    have : (r : ℝ) * c ≤ (r : ℝ) * a2 := mul_le_mul_of_nonneg_left hc_le2 hr.le
    nlinarith [sq_nonneg ε]
  have hη1 : η ≤ ξ₁ := by nlinarith
  have hη2 : η ≤ ξ₂ := by nlinarith
  have hE1 : Real.exp (-(ξ₁ / 4)) = Real.exp (-(ε * (r : ℝ) / 4 * a1)) := by
    dsimp only [ξ₁]; congr 1; ring
  have hE2 : Real.exp (-(ξ₂ / 4)) = Real.exp (-(ε * (r : ℝ) / 4 * a2)) := by
    dsimp only [ξ₂]; congr 1; ring
  rw [hKeq, ← hE1, ← hE2]
  by_cases h12 : p₂ ∈ upperBox p₁
  · rw [ite_eq_left h12]
    exact (cov_sorkin_unified_bound hξ₁0 hξ₂0 hε0.le hη0 hη1 hη2 hηε1).2
  · rw [ite_eq_right h12]
    by_cases h21 : p₁ ∈ upperBox p₂
    · rw [ite_eq_left h21, mul_comm (bdsExpKernel ξ₁)]
      have hb := (cov_sorkin_unified_bound hξ₂0 hξ₁0 hε0.le hη0 hη2 hη1 hηε2).2
      linarith
    · rw [ite_eq_right h21]
      exact (cov_sorkin_unified_bound hξ₁0 hξ₂0 hε0.le hη0 hη1 hη2 hηε1).1

private theorem offDiag_cov_sorkin_le (r : ℝ≥0) (hr : 0 < (r : ℝ))
    {ε M : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hM : 0 ≤ M)
    {g : NullPoint → ℝ} (hg : Measurable g) (hbound : ∀ p, |g p| ≤ M) :
    (∫ ω, nullOffDiagSum (sorkinWeight ε) g ω ∂spatialLaw r (volume : Measure NullPoint)) -
    (∫ ω, nullWeightedSum (sorkinWeight ε) g ω ∂spatialLaw r (volume : Measure NullPoint)) ^ 2 ≤
      (r : ℝ) ^ 2 * M ^ 2 * 49152 * ε *
        ((1 + Real.log (1 + ε * (r : ℝ) / 4)) / (ε * (r : ℝ) / 4)) ^ 2 := by
  classical
  let μ : Measure NullPoint := volume
  set a_param := ε * (r : ℝ) / 4
  have ha_pos : 0 < a_param := by positivity
  let E_exp : NullPoint → ℝ := fun p =>
    Real.exp (-(a_param * ((1 - (p.1 : ℝ)) * (1 - (p.2 : ℝ)))))
  have hE_int : Integrable E_exp μ :=
    (by unfold E_exp; fun_prop : Continuous E_exp).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hE_bound : (∫ p : NullPoint, E_exp p ∂μ) ≤ (1 + Real.log (1 + a_param)) / a_param :=
    integral_exp_nullSquare_le ha_pos
  have hmean_eval := expected_nullWeightedSum r (sorkinWeight ε) 2
    (abs_sorkinWeight_le hε0.le hε1) hg M hbound
  have hoff_eval := expected_nullOffDiagSum r (sorkinWeight ε) 2
    (abs_sorkinWeight_le hε0.le hε1) hg M hbound
  rw [hoff_eval, hmean_eval]
  let m1 : NullPoint → ℝ := fun p =>
    g p * bdsExpKernel (ε * ((r : ℝ) * ((1 - (p.1 : ℝ)) * (1 - (p.2 : ℝ)))))
  have hm1_eq : (∫ p : NullPoint, g p *
      (∫ n : ℕ, sorkinWeight ε n ∂poissonMeasure (r * (μ (upperBox p)).toNNReal)) ∂μ) =
      ∫ p : NullPoint, m1 p ∂μ := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
    dsimp only [m1]
    rw [integral_poisson_sorkinWeight _ hε0.le hε1]
    have hlam : ((r * (μ (upperBox p)).toNNReal : ℝ≥0) : ℝ) =
        (r : ℝ) * ((1 - (p.1 : ℝ)) * (1 - (p.2 : ℝ))) := by
      rw [NNReal.coe_mul, ← upperBox_measure_real' p]; rfl
    rw [hlam]
  have hm1_int : Integrable m1 μ := by
    have hm1_meas : Measurable m1 :=
      hg.mul (continuous_bdsExpKernel.measurable.comp (by fun_prop))
    refine Integrable.of_bound hm1_meas.aestronglyMeasurable (M * 2)
      (Filter.Eventually.of_forall fun p => ?_)
    rw [Real.norm_eq_abs]
    have hker : |bdsExpKernel (ε * ((r : ℝ) * ((1 - (p.1 : ℝ)) * (1 - (p.2 : ℝ)))))| ≤ 2 := by
      have hlam : ((r * (μ (upperBox p)).toNNReal : ℝ≥0) : ℝ) =
          (r : ℝ) * ((1 - (p.1 : ℝ)) * (1 - (p.2 : ℝ))) := by
        rw [NNReal.coe_mul, ← upperBox_measure_real' p]; rfl
      rw [← hlam, ← integral_poisson_sorkinWeight _ hε0.le hε1, ← Real.norm_eq_abs]
      refine (norm_integral_le_of_norm_le_const (Filter.Eventually.of_forall fun n => ?_)).trans
        (by rw [probReal_univ, mul_one])
      rw [Real.norm_eq_abs]
      exact abs_sorkinWeight_le hε0.le hε1 n
    dsimp only [m1]
    rw [abs_mul]
    exact mul_le_mul (hbound p) hker (abs_nonneg _) hM
  rw [hm1_eq, mul_pow]
  have hsq_prod : (∫ p : NullPoint, m1 p ∂μ) ^ 2 =
      ∫ p : NullPoint × NullPoint, m1 p.1 * m1 p.2 ∂(μ.prod μ) := by
    rw [sq, ← integral_prod_mul]
  rw [hsq_prod, ← mul_sub]
  let K : NullPoint × NullPoint → ℝ := fun p =>
    ∫ a : ℕ, (∫ b : ℕ, (∫ c : ℕ,
        sorkinWeight ε (a + c + (if p.2 ∈ upperBox p.1 then 1 else 0)) *
        sorkinWeight ε (b + c + (if p.1 ∈ upperBox p.2 then 1 else 0))
      ∂poissonMeasure (r * (μ (upperBox p.1 ∩ upperBox p.2)).toNNReal))
      ∂poissonMeasure (r * (μ (upperBox p.2 \ upperBox p.1)).toNNReal))
      ∂poissonMeasure (r * (μ (upperBox p.1 \ upperBox p.2)).toNNReal)
  have hK_eval : ∀ p : NullPoint × NullPoint,
      let ξ₁ := ε * ((r : ℝ) * ((1 - (p.1.1 : ℝ)) * (1 - (p.1.2 : ℝ))))
      let ξ₂ := ε * ((r : ℝ) * ((1 - (p.2.1 : ℝ)) * (1 - (p.2.2 : ℝ))))
      |K p - bdsExpKernel ξ₁ * bdsExpKernel ξ₂| ≤
        49152 * ε * E_exp p.1 * E_exp p.2 := fun ⟨p₁, p₂⟩ =>
    sorkinPairKernel_cov_bound r hr hε0 hε1 p₁ p₂
  have hK_meas : Measurable K := by
    have hrew : K = fun p : NullPoint × NullPoint =>
        let a1 := (1 - (p.1.1 : ℝ)) * (1 - (p.1.2 : ℝ))
        let a2 := (1 - (p.2.1 : ℝ)) * (1 - (p.2.2 : ℝ))
        let c := (1 - (max p.1.1 p.2.1 : ℝ)) * (1 - (max p.1.2 p.2.2 : ℝ))
        let ξ₁ := ε * ((r : ℝ) * a1)
        let ξ₂ := ε * ((r : ℝ) * a2)
        let η := ε ^ 2 * ((r : ℝ) * c)
        if p.2 ∈ upperBox p.1 then Real.exp (-ξ₁ - ξ₂ + η) * sorkinCovPoly2 ξ₁ ξ₂ η ε
        else if p.1 ∈ upperBox p.2 then Real.exp (-ξ₂ - ξ₁ + η) * sorkinCovPoly2 ξ₂ ξ₁ η ε
        else Real.exp (-ξ₁ - ξ₂ + η) * sorkinCovPoly1 ξ₁ ξ₂ η := by
      funext ⟨p₁, p₂⟩
      exact sorkinPairKernel_eq r hε0.le hε1 p₁ p₂
    rw [hrew]
    refine Measurable.ite measurableSet_upperBox_rel ?_
      (Measurable.ite (measurableSet_upperBox_rel.preimage measurable_swap) ?_ ?_) <;>
      · simp only [sorkinCovPoly2, sorkinCovPoly1, bdsPoly, diffPoly]
        fun_prop
  have hK_int : Integrable (fun p : NullPoint × NullPoint => g p.1 * g p.2 * K p) (μ.prod μ) := by
    refine Integrable.of_bound
      (((hg.comp measurable_fst).mul (hg.comp measurable_snd)).mul hK_meas).aestronglyMeasurable
      (M ^ 2 * 4) (Filter.Eventually.of_forall fun p => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul]
    have hK4 : |K p| ≤ 4 := by
      dsimp only [K]
      rw [← Real.norm_eq_abs]
      refine (norm_integral_le_of_norm_le_const (Filter.Eventually.of_forall fun a => ?_)).trans
        (by rw [probReal_univ, mul_one])
      refine (norm_integral_le_of_norm_le_const (Filter.Eventually.of_forall fun b => ?_)).trans
        (by rw [probReal_univ, mul_one])
      refine (norm_integral_le_of_norm_le_const (Filter.Eventually.of_forall fun c => ?_)).trans
        (by rw [probReal_univ, mul_one])
      rw [Real.norm_eq_abs, abs_mul]
      have h1 := abs_sorkinWeight_le hε0.le hε1 (a + c + if p.2 ∈ upperBox p.1 then 1 else 0)
      have h2 := abs_sorkinWeight_le hε0.le hε1 (b + c + if p.1 ∈ upperBox p.2 then 1 else 0)
      nlinarith [abs_nonneg (sorkinWeight ε (b + c + if p.1 ∈ upperBox p.2 then 1 else 0))]
    have hgg : |g p.1| * |g p.2| ≤ M ^ 2 := by
      rw [sq]; exact mul_le_mul (hbound p.1) (hbound p.2) (abs_nonneg _) hM
    exact mul_le_mul hgg hK4 (abs_nonneg _) (sq_nonneg M)
  have hm12_int : Integrable (fun p : NullPoint × NullPoint => m1 p.1 * m1 p.2) (μ.prod μ) :=
    hm1_int.mul_prod hm1_int
  change (r : ℝ) ^ 2 * ((∫ p : NullPoint × NullPoint, g p.1 * g p.2 * K p ∂(μ.prod μ)) -
      ∫ p : NullPoint × NullPoint, m1 p.1 * m1 p.2 ∂(μ.prod μ)) ≤ _
  rw [← integral_sub hK_int hm12_int]
  have hdiff_le : (∫ p : NullPoint × NullPoint,
      (g p.1 * g p.2 * K p - m1 p.1 * m1 p.2) ∂(μ.prod μ)) ≤
      M ^ 2 * 49152 * ε * ((1 + Real.log (1 + a_param)) / a_param) ^ 2 := by
    have hprod_int : Integrable (fun p : NullPoint × NullPoint =>
        M ^ 2 * 49152 * ε * (E_exp p.1 * E_exp p.2)) (μ.prod μ) :=
      (hE_int.mul_prod hE_int).const_mul _
    calc
      (∫ p : NullPoint × NullPoint, (g p.1 * g p.2 * K p - m1 p.1 * m1 p.2) ∂(μ.prod μ))
          ≤ ∫ p : NullPoint × NullPoint,
              M ^ 2 * 49152 * ε * (E_exp p.1 * E_exp p.2) ∂(μ.prod μ) := by
            refine integral_mono (hK_int.sub hm12_int) hprod_int fun p => ?_
            have hfac : g p.1 * g p.2 * K p - m1 p.1 * m1 p.2 =
                g p.1 * g p.2 * (K p -
                  bdsExpKernel (ε * ((r : ℝ) * ((1 - (p.1.1 : ℝ)) * (1 - (p.1.2 : ℝ))))) *
                  bdsExpKernel (ε * ((r : ℝ) * ((1 - (p.2.1 : ℝ)) * (1 - (p.2.2 : ℝ)))))) := by
              dsimp only [m1]; ring
            rw [hfac]
            refine (le_abs_self _).trans ?_
            rw [abs_mul, abs_mul]
            have hgg : |g p.1| * |g p.2| ≤ M ^ 2 := by
              rw [sq]; exact mul_le_mul (hbound p.1) (hbound p.2) (abs_nonneg _) hM
            have hk := hK_eval p
            have hmul := mul_le_mul hgg hk (abs_nonneg _) (sq_nonneg M)
            linarith
      _ = M ^ 2 * 49152 * ε *
            ((∫ p : NullPoint, E_exp p ∂μ) * (∫ p : NullPoint, E_exp p ∂μ)) := by
            rw [integral_const_mul, integral_prod_mul]
      _ ≤ M ^ 2 * 49152 * ε * ((1 + Real.log (1 + a_param)) / a_param) ^ 2 := by
            have hE0 : 0 ≤ ∫ p : NullPoint, E_exp p ∂μ :=
              integral_nonneg fun _ => (Real.exp_pos _).le
            have hsq : (∫ p : NullPoint, E_exp p ∂μ) * (∫ p : NullPoint, E_exp p ∂μ) ≤
                ((1 + Real.log (1 + a_param)) / a_param) ^ 2 := by
              rw [sq]; exact mul_le_mul hE_bound hE_bound hE0 (hE0.trans hE_bound)
            exact mul_le_mul_of_nonneg_left hsq (by positivity)
  have := mul_le_mul_of_nonneg_left hdiff_le (sq_nonneg (r : ℝ))
  linarith

private theorem variance_nullWeightedSum_sorkin_le (r : ℝ≥0) (hr : 0 < (r : ℝ))
    {ε M : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hM : 0 ≤ M)
    {g : NullPoint → ℝ} (hg : Measurable g) (hbound : ∀ p, |g p| ≤ M) :
    Var[nullWeightedSum (sorkinWeight ε) g; spatialLaw r (volume : Measure NullPoint)] ≤
      (r : ℝ) * M ^ 2 * 4096 *
        ((1 + Real.log (1 + ε * (r : ℝ) / 4)) / (ε * (r : ℝ) / 4)) +
      (r : ℝ) ^ 2 * M ^ 2 * 49152 * ε *
        ((1 + Real.log (1 + ε * (r : ℝ) / 4)) / (ε * (r : ℝ) / 4)) ^ 2 := by
  let μ : Measure NullPoint := volume
  have hmeas_sum : Measurable (nullWeightedSum (sorkinWeight ε) g) :=
    measurable_nullWeightedSum (sorkinWeight ε) hg
  have hmem : MemLp (nullWeightedSum (sorkinWeight ε) g) 2 (spatialLaw r μ) := by
    rw [memLp_two_iff_integrable_sq hmeas_sum.aestronglyMeasurable]
    have hdom : Integrable (fun ω : ℕ × (ℕ → NullPoint) => (2 * M) ^ 2 * (ω.1 : ℝ) ^ 2)
        (spatialLaw r μ) :=
      ((integrable_size_square r).const_mul ((2 * M) ^ 2)).comp_fst (placementLaw μ)
    refine hdom.mono' (hmeas_sum.pow_const 2).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have habs : |nullWeightedSum (sorkinWeight ε) g ω| ≤ 2 * M * (ω.1 : ℝ) := by
      unfold nullWeightedSum
      calc
        |∑ i ∈ Finset.range ω.1,
            sorkinWeight ε (natCountIn (upperBox (ω.2 i)) ω) * g (ω.2 i)|
            ≤ ∑ i ∈ Finset.range ω.1,
                |sorkinWeight ε (natCountIn (upperBox (ω.2 i)) ω) * g (ω.2 i)| :=
              Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i ∈ Finset.range ω.1, (2 * M) := by
              refine Finset.sum_le_sum fun i _ => ?_
              rw [abs_mul]
              exact mul_le_mul (abs_sorkinWeight_le hε0.le hε1 _) (hbound _) (abs_nonneg _)
                (by norm_num)
        _ = 2 * M * (ω.1 : ℝ) := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_comm]
    have hsq := sq_le_sq' (by linarith [abs_nonneg (nullWeightedSum (sorkinWeight ε) g ω)]) habs
    rw [sq_abs] at hsq
    calc
      (nullWeightedSum (sorkinWeight ε) g ω) ^ 2 ≤ (2 * M * (ω.1 : ℝ)) ^ 2 := hsq
      _ = (2 * M) ^ 2 * (ω.1 : ℝ) ^ 2 := by ring
  rw [variance_eq_sub hmem]
  simp only [Pi.pow_apply]
  have hdiag_int : Integrable (nullWeightedSum (fun n => (sorkinWeight ε n) ^ 2)
      (fun p => (g p) ^ 2)) (spatialLaw r μ) := by
    refine (((PoissonCount.integrable_count r).comp_fst (placementLaw μ)).const_mul
      (4 * M ^ 2)).mono'
      (measurable_nullWeightedSum _ (hg.pow_const 2)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs]
    calc
      |nullWeightedSum (fun n => (sorkinWeight ε n) ^ 2) (fun p => (g p) ^ 2) ω|
          ≤ ∑ i ∈ Finset.range ω.1,
              |(sorkinWeight ε (natCountIn (upperBox (ω.2 i)) ω)) ^ 2 * (g (ω.2 i)) ^ 2| :=
            Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i ∈ Finset.range ω.1, (4 * M ^ 2) := by
            refine Finset.sum_le_sum fun i _ => ?_
            rw [abs_mul, abs_of_nonneg (sq_nonneg _), abs_of_nonneg (sq_nonneg _)]
            have hw : (sorkinWeight ε (natCountIn (upperBox (ω.2 i)) ω)) ^ 2 ≤ 4 := by
              have hb := abs_sorkinWeight_le hε0.le hε1 (natCountIn (upperBox (ω.2 i)) ω)
              have h1 : |sorkinWeight ε (natCountIn (upperBox (ω.2 i)) ω)| ^ 2 ≤ 2 ^ 2 := by
                rw [sq, sq]; exact mul_self_le_mul_self (abs_nonneg _) hb
              rw [sq_abs] at h1; linarith
            have hg2 : (g (ω.2 i)) ^ 2 ≤ M ^ 2 := by
              have h1 : |g (ω.2 i)| ^ 2 ≤ M ^ 2 := by
                rw [sq, sq]; exact mul_self_le_mul_self (abs_nonneg _) (hbound (ω.2 i))
              rwa [sq_abs] at h1
            exact mul_le_mul hw hg2 (sq_nonneg _) (by norm_num)
      _ = 4 * M ^ 2 * (ω.1 : ℝ) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_comm]
  have hoff_int : Integrable (nullOffDiagSum (sorkinWeight ε) g) (spatialLaw r μ) := by
    have hdiff : nullOffDiagSum (sorkinWeight ε) g =
        (fun ω => (nullWeightedSum (sorkinWeight ε) g ω) ^ 2) -
        nullWeightedSum (fun n => (sorkinWeight ε n) ^ 2) (fun p => (g p) ^ 2) := by
      funext ω; dsimp only [Pi.sub_apply]; linarith [nullWeightedSum_sq_eq (sorkinWeight ε) g ω]
    rw [hdiff]
    exact hmem.integrable_sq.sub hdiag_int
  have hsq_split : (∫ ω, (nullWeightedSum (sorkinWeight ε) g ω) ^ 2 ∂spatialLaw r μ) =
      (∫ ω, nullWeightedSum (fun n => (sorkinWeight ε n) ^ 2) (fun p => (g p) ^ 2) ω
        ∂spatialLaw r μ) +
      (∫ ω, nullOffDiagSum (sorkinWeight ε) g ω ∂spatialLaw r μ) := by
    simp_rw [nullWeightedSum_sq_eq]
    exact integral_add hdiag_int hoff_int
  rw [hsq_split]
  have hdiag_le := expected_nullWeightedSum_sq_sorkin_le r hr hε0 hε1 hg hbound
  have hoff_cov_le := offDiag_cov_sorkin_le r hr hε0 hε1 hM hg hbound
  linarith

theorem variance_smearedDAlembertian2d_le (D : Diamond) (density : ℝ≥0)
    {scale M : ℝ} (hscale : 0 < scale) (hreg : 1 ≤ (density : ℝ) * scale ^ 2)
    (hM : 0 ≤ M) {phi : Event → ℝ} (hphi : Continuous phi)
    (hbound : ∀ p ∈ D.region, |phi p| ≤ M) :
    Var[smearedDAlembertian2d D density scale phi;
      poissonLaw D (intensity D density)] ≤
      smearedVarBound ((volume : Measure Event).real D.region) M scale density := by
  have hρ_pos : 0 < (density : ℝ) := by
    by_contra hle
    have h0 : (density : ℝ) = 0 := le_antisymm (not_lt.mp hle) density.coe_nonneg
    rw [h0, zero_mul] at hreg
    linarith
  set ε := smearingParam density scale
  have hε0 : 0 < ε := by dsimp only [ε, smearingParam]; positivity
  have hε1 : ε ≤ 1 := by dsimp only [ε, smearingParam]; exact inv_le_one_of_one_le₀ hreg
  set r := intensity D density
  have hV : 0 < (volume : Measure Event).real D.region := region_volume_real_pos D
  have hr_pos : 0 < (r : ℝ) := mul_pos hρ_pos hV
  have hmem_tip := memLp_smearedTipSum D r hε0.le hε1 hphi
  have hvar_lin :
      Var[smearedDAlembertian2d D density scale phi; poissonLaw D r] =
        (4 * ε / scale ^ 2) ^ 2 * Var[smearedTipSum D ε phi; poissonLaw D r] := by
    have hrew : smearedDAlembertian2d D density scale phi =
        fun ω => (-(2 / scale ^ 2) * phi D.future) +
          (4 * ε / scale ^ 2) * smearedTipSum D ε phi ω := by
      funext ω; unfold smearedDAlembertian2d; dsimp only [ε]; ring
    rw [hrew, variance_const_add (hmem_tip.const_mul _).aestronglyMeasurable, variance_const_mul]
  rw [hvar_lin]
  have hvar_null :
      Var[smearedTipSum D ε phi; poissonLaw D r] =
        Var[nullWeightedSum (sorkinWeight ε) (fun p => phi (D.event p));
          spatialLaw r (volume : Measure NullPoint)] := by
    have hmp := nullMap_measurePreserving D r
    have hcomp_eq : Var[smearedTipSum D ε phi; poissonLaw D r] =
        Var[fun ω => smearedTipSum D ε phi (nullMap D ω);
          spatialLaw r (volume : Measure NullPoint)] := by
      rw [← hmp.map_eq, variance_map (measurable_smearedTipSum D ε hphi).aemeasurable
        hmp.measurable.aemeasurable]
      rfl
    rw [hcomp_eq]
    exact variance_congr (weightedTipSum_nullMap_ae D r (sorkinWeight ε) phi)
  rw [hvar_null]
  have hg_bound : ∀ p : NullPoint, |phi (D.event p)| ≤ M := fun p =>
    hbound (D.event p) (by rw [← D.range_event]; exact Set.mem_range_self _)
  have hnull_le := variance_nullWeightedSum_sorkin_le r hr_pos hε0 hε1 hM
    (hphi.measurable.comp (measurable_diamond_event D)) hg_bound
  have hmul := mul_le_mul_of_nonneg_left hnull_le (sq_nonneg (4 * ε / scale ^ 2))
  set V := (volume : Measure Event).real D.region
  have hsne : scale ≠ 0 := hscale.ne'
  have hρne : (density : ℝ) ≠ 0 := hρ_pos.ne'
  have hVne : V ≠ 0 := hV.ne'
  have hεr_eq : ε * (r : ℝ) = V / scale ^ 2 := by
    have hr_eq : (r : ℝ) = (density : ℝ) * V := rfl
    rw [hr_eq]; dsimp only [ε, smearingParam]
    field_simp [hρne, hsne]
  have ha_eq : ε * (r : ℝ) / 4 = V / (4 * scale ^ 2) := by rw [hεr_eq]; ring
  set L := 1 + Real.log (1 + V / (4 * scale ^ 2))
  have hL1 : 1 ≤ L := by
    have hlog0 : 0 ≤ Real.log (1 + V / (4 * scale ^ 2)) :=
      Real.log_nonneg (le_add_of_nonneg_right (by positivity))
    linarith
  have hL_le_sq : L ≤ L ^ 2 := by nlinarith
  have hterm1 : (4 * ε / scale ^ 2) ^ 2 *
      ((r : ℝ) * M ^ 2 * 4096 * (L / (V / (4 * scale ^ 2)))) =
      262144 * M ^ 2 * L / ((density : ℝ) * scale ^ 6) := by
    have hr_eq : (r : ℝ) = (density : ℝ) * V := rfl
    rw [hr_eq]; dsimp only [ε, smearingParam]
    field_simp [hρne, hsne, hVne]
    ring
  have hterm2 : (4 * ε / scale ^ 2) ^ 2 *
      ((r : ℝ) ^ 2 * M ^ 2 * 49152 * ε * (L / (V / (4 * scale ^ 2))) ^ 2) =
      12582912 * M ^ 2 * L ^ 2 / ((density : ℝ) * scale ^ 6) := by
    have hr_eq : (r : ℝ) = (density : ℝ) * V := rfl
    rw [hr_eq]; dsimp only [ε, smearingParam]
    field_simp [hρne, hsne, hVne]
    ring
  rw [ha_eq] at hmul
  rw [mul_add, hterm1, hterm2] at hmul
  refine hmul.trans ?_
  unfold smearedVarBound
  have hden : 0 < (density : ℝ) * scale ^ 6 := by positivity
  have h1 : 262144 * M ^ 2 * L / ((density : ℝ) * scale ^ 6) ≤
      262144 * M ^ 2 * L ^ 2 / ((density : ℝ) * scale ^ 6) :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hL_le_sq (by positivity)) hden.le
  have hsum : 262144 * M ^ 2 * L ^ 2 / ((density : ℝ) * scale ^ 6) +
      12582912 * M ^ 2 * L ^ 2 / ((density : ℝ) * scale ^ 6) =
      12845056 * M ^ 2 * L ^ 2 / ((density : ℝ) * scale ^ 6) := by ring
  linarith

theorem variance_smearedDAlembertian2d_tendsto_zero (D : Diamond)
    {scale : ℝ} (hscale : 0 < scale) {phi : Event → ℝ} (hphi : Continuous phi) :
    Tendsto
      (fun density : ℝ≥0 =>
        Var[smearedDAlembertian2d D density scale phi;
          poissonLaw D (intensity D density)])
      atTop (nhds 0) := by
  obtain ⟨M, hM, hbound⟩ := continuous_bound_on_diamond_abs D hphi
  set V := (volume : Measure Event).real D.region
  set C := 12845056 * M ^ 2 * (1 + Real.log (1 + V / (4 * scale ^ 2))) ^ 2 / scale ^ 6
  have hcoe : Tendsto (fun density : ℝ≥0 => (density : ℝ)) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b =>
      ⟨⟨max b 0, le_max_right _ _⟩, fun x hx => le_trans (le_max_left _ _) hx⟩
  have hlim : Tendsto (fun density : ℝ≥0 => C / (density : ℝ)) atTop (nhds 0) :=
    (tendsto_const_nhds (x := C)).div_atTop hcoe
  have hev : ∀ᶠ density : ℝ≥0 in atTop, 1 ≤ (density : ℝ) * scale ^ 2 :=
    (hcoe.atTop_mul_const (by positivity : 0 < scale ^ 2)).eventually (eventually_ge_atTop 1)
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ => variance_nonneg _ _) ?_ hlim
  filter_upwards [hev] with density hreg
  have hle := variance_smearedDAlembertian2d_le D density hscale hreg hM hphi hbound
  refine hle.trans (le_of_eq ?_)
  unfold smearedVarBound
  dsimp only [C]
  ring

theorem smearedDAlembertian2d_prob_dev_mean_le (D : Diamond) (density : ℝ≥0)
    {scale M δ : ℝ} (hscale : 0 < scale) (hreg : 1 ≤ (density : ℝ) * scale ^ 2)
    (hM : 0 ≤ M) (hδ : 0 < δ) {phi : Event → ℝ} (hphi : Continuous phi)
    (hbound : ∀ p ∈ D.region, |phi p| ≤ M) :
    (poissonLaw D (intensity D density)).real
      {ω | δ ≤ |smearedDAlembertian2d D density scale phi ω -
        ∫ ω', discreteDAlembertian2d D (effectiveDensity scale) phi ω'
          ∂poissonLaw D (intensity D (effectiveDensity scale))|} ≤
      smearedVarBound ((volume : Measure Event).real D.region) M scale density / δ ^ 2 := by
  have hmem := memLp_smearedDAlembertian2d D density hreg hphi
  have hcheb := meas_ge_le_variance_div_sq hmem hδ
  rw [expected_smearedDAlembertian2d_eq_unsmeared D density hscale hreg hphi] at hcheb
  calc
    (poissonLaw D (intensity D density)).real
        {ω | δ ≤ |smearedDAlembertian2d D density scale phi ω -
          ∫ ω', discreteDAlembertian2d D (effectiveDensity scale) phi ω'
            ∂poissonLaw D (intensity D (effectiveDensity scale))|}
        ≤ (ENNReal.ofReal (Var[smearedDAlembertian2d D density scale phi;
            poissonLaw D (intensity D density)] / δ ^ 2)).toReal :=
          ENNReal.toReal_mono ENNReal.ofReal_ne_top hcheb
    _ = Var[smearedDAlembertian2d D density scale phi;
          poissonLaw D (intensity D density)] / δ ^ 2 :=
          ENNReal.toReal_ofReal (div_nonneg (variance_nonneg _ _) (sq_nonneg _))
    _ ≤ smearedVarBound ((volume : Measure Event).real D.region) M scale density / δ ^ 2 :=
          div_le_div_of_nonneg_right
            (variance_smearedDAlembertian2d_le D density hscale hreg hM hphi hbound) (sq_nonneg _)

private theorem sorkinScale_pos {α : ℝ} {density : ℝ≥0} (hρ : 0 < (density : ℝ)) :
    0 < sorkinScale α density :=
  Real.rpow_pos_of_pos hρ (-α)

private theorem sorkinScale_regime {α : ℝ} (hα : α ≤ 1 / 2) {density : ℝ≥0}
    (hρ : 1 ≤ (density : ℝ)) :
    1 ≤ (density : ℝ) * (sorkinScale α density) ^ 2 := by
  have hρ0 : 0 < (density : ℝ) := lt_of_lt_of_le zero_lt_one hρ
  unfold sorkinScale
  rw [← Real.rpow_natCast ((density : ℝ) ^ (-α)) 2, ← Real.rpow_mul hρ0.le]
  have h1 : (density : ℝ) * (density : ℝ) ^ (-α * (2 : ℕ)) =
      (density : ℝ) ^ ((1 : ℝ) + (-α * 2)) := by
    rw [Real.rpow_add hρ0, Real.rpow_one]; norm_num
  rw [h1]
  exact Real.one_le_rpow hρ (by linarith)

private theorem effectiveDensity_sorkinScale_eq {α : ℝ} {density : ℝ≥0}
    (hρ : 0 < (density : ℝ)) :
    (effectiveDensity (sorkinScale α density) : ℝ) = (density : ℝ) ^ (2 * α) := by
  change ((sorkinScale α density) ^ 2)⁻¹ = (density : ℝ) ^ (2 * α)
  unfold sorkinScale
  rw [← Real.rpow_natCast ((density : ℝ) ^ (-α)) 2, ← Real.rpow_mul hρ.le,
    ← Real.rpow_neg hρ.le]
  congr 1; norm_num; ring

private theorem tendsto_effectiveDensity_sorkinScale {α : ℝ} (hα : 0 < α) :
    Tendsto (fun density : ℝ≥0 => effectiveDensity (sorkinScale α density)) atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro b
  have hlim : Tendsto (fun x : ℝ => x ^ (2 * α)) atTop atTop :=
    tendsto_rpow_atTop (by linarith)
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp (hlim.eventually (eventually_ge_atTop (b : ℝ)))
  refine ⟨⟨max M 1, by positivity⟩, fun density hd => ?_⟩
  have hd_real : max M 1 ≤ (density : ℝ) := hd
  have hρ1 : 1 ≤ (density : ℝ) := le_trans (le_max_right M 1) hd_real
  have hρM : M ≤ (density : ℝ) := le_trans (le_max_left M 1) hd_real
  have hρ0 : 0 < (density : ℝ) := lt_of_lt_of_le zero_lt_one hρ1
  change (b : ℝ) ≤ (effectiveDensity (sorkinScale α density) : ℝ)
  rw [effectiveDensity_sorkinScale_eq hρ0]
  exact hM (density : ℝ) hρM

theorem variance_smearedDAlembertian2d_joint_tendsto_zero (D : Diamond)
    {phi : Event → ℝ} (hphi : Continuous phi)
    {α : ℝ} (hα0 : 0 < α) (hα6 : α < 1 / 6) :
    Tendsto
      (fun density : ℝ≥0 =>
        Var[smearedDAlembertian2d D density (sorkinScale α density) phi;
          poissonLaw D (intensity D density)])
      atTop (nhds 0) := by
  have hα2 : α ≤ 1 / 2 := hα6.le.trans (by norm_num)
  obtain ⟨M, hM, hbound⟩ := continuous_bound_on_diamond_abs D hphi
  set V := (volume : Measure Event).real D.region
  have hV : 0 < V := region_volume_real_pos D
  set β := 1 - 6 * α
  have hβ0 : 0 < β := by dsimp only [β]; linarith
  set γ := β / (8 * α)
  have hγ0 : 0 < γ := by positivity
  set K := 12845056 * M ^ 2 * (1 + (1 + V / 4) ^ γ / γ) ^ 2
  have hcoe : Tendsto (fun density : ℝ≥0 => (density : ℝ)) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b =>
      ⟨⟨max b 0, le_max_right _ _⟩, fun x hx => le_trans (le_max_left _ _) hx⟩
  have hpow : Tendsto (fun density : ℝ≥0 => (density : ℝ) ^ (β / 2)) atTop atTop :=
    (tendsto_rpow_atTop (by positivity : 0 < β / 2)).comp hcoe
  have hlim : Tendsto (fun density : ℝ≥0 => K / (density : ℝ) ^ (β / 2)) atTop (nhds 0) :=
    (tendsto_const_nhds (x := K)).div_atTop hpow
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ => variance_nonneg _ _) ?_ hlim
  filter_upwards [hcoe.eventually (eventually_ge_atTop (1 : ℝ))] with density hρ1
  have hρ0 : 0 < (density : ℝ) := lt_of_lt_of_le zero_lt_one hρ1
  have hsc : 0 < sorkinScale α density := sorkinScale_pos hρ0
  have hreg : 1 ≤ (density : ℝ) * (sorkinScale α density) ^ 2 :=
    sorkinScale_regime hα2 hρ1
  have hvar := variance_smearedDAlembertian2d_le D density hsc hreg hM hphi hbound
  refine hvar.trans ?_
  unfold smearedVarBound
  have hden_eq : (density : ℝ) * (sorkinScale α density) ^ 6 = (density : ℝ) ^ β := by
    unfold sorkinScale
    rw [← Real.rpow_natCast ((density : ℝ) ^ (-α)) 6, ← Real.rpow_mul hρ0.le]
    have h1 : (density : ℝ) * (density : ℝ) ^ (-α * (6 : ℕ)) =
        (density : ℝ) ^ ((1 : ℝ) + (-α * 6)) := by
      rw [Real.rpow_add hρ0, Real.rpow_one]; norm_num
    rw [h1]; congr 1; dsimp only [β]; ring
  have hsc2_eq : V / (4 * (sorkinScale α density) ^ 2) = (V / 4) * (density : ℝ) ^ (2 * α) := by
    have h : ((sorkinScale α density) ^ 2)⁻¹ = (density : ℝ) ^ (2 * α) :=
      effectiveDensity_sorkinScale_eq (α := α) hρ0
    rw [div_eq_mul_inv, mul_inv, ← mul_assoc, mul_comm (V * (4 : ℝ)⁻¹), h]
    ring
  rw [hden_eq, hsc2_eq]
  have harg_le : 1 + (V / 4) * (density : ℝ) ^ (2 * α) ≤
      (1 + V / 4) * (density : ℝ) ^ (2 * α) := by
    have hge1 : 1 ≤ (density : ℝ) ^ (2 * α) := Real.one_le_rpow hρ1 (by positivity)
    linarith
  have harg_pos : 0 < 1 + (V / 4) * (density : ℝ) ^ (2 * α) := by positivity
  have hlog_le : Real.log (1 + (V / 4) * (density : ℝ) ^ (2 * α)) ≤
      ((1 + V / 4) ^ γ / γ) * (density : ℝ) ^ (β / 4) := by
    have h1 : γ * Real.log (1 + (V / 4) * (density : ℝ) ^ (2 * α)) =
        Real.log ((1 + (V / 4) * (density : ℝ) ^ (2 * α)) ^ γ) :=
      (Real.log_rpow harg_pos γ).symm
    have h2 : Real.log ((1 + (V / 4) * (density : ℝ) ^ (2 * α)) ^ γ) ≤
        (1 + (V / 4) * (density : ℝ) ^ (2 * α)) ^ γ := by
      have := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos harg_pos γ)
      linarith
    have h3 : (1 + (V / 4) * (density : ℝ) ^ (2 * α)) ^ γ ≤
        ((1 + V / 4) * (density : ℝ) ^ (2 * α)) ^ γ :=
      Real.rpow_le_rpow harg_pos.le harg_le hγ0.le
    have h4 : ((1 + V / 4) * (density : ℝ) ^ (2 * α)) ^ γ =
        (1 + V / 4) ^ γ * (density : ℝ) ^ (β / 4) := by
      rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hρ0.le _),
        ← Real.rpow_mul hρ0.le]
      congr 2
      dsimp only [γ]
      have hαne : α ≠ 0 := hα0.ne'
      field_simp [hαne]
      ring
    have h5 : γ * Real.log (1 + (V / 4) * (density : ℝ) ^ (2 * α)) ≤
        (1 + V / 4) ^ γ * (density : ℝ) ^ (β / 4) := by linarith
    have h6 := div_le_div_of_nonneg_right h5 hγ0.le
    rw [mul_div_cancel_left₀ _ hγ0.ne', mul_div_right_comm] at h6
    exact h6
  have hge_q : 1 ≤ (density : ℝ) ^ (β / 4) := Real.one_le_rpow hρ1 (by positivity)
  have h1log : 1 + Real.log (1 + (V / 4) * (density : ℝ) ^ (2 * α)) ≤
      (1 + (1 + V / 4) ^ γ / γ) * (density : ℝ) ^ (β / 4) := by linarith
  have h1log0 : 0 ≤ 1 + Real.log (1 + (V / 4) * (density : ℝ) ^ (2 * α)) := by
    have hlog0 : 0 ≤ Real.log (1 + (V / 4) * (density : ℝ) ^ (2 * α)) :=
      Real.log_nonneg (le_add_of_nonneg_right (by positivity))
    linarith
  have hsq_le : (1 + Real.log (1 + (V / 4) * (density : ℝ) ^ (2 * α))) ^ 2 ≤
      (1 + (1 + V / 4) ^ γ / γ) ^ 2 * (density : ℝ) ^ (β / 2) := by
    have hsq := mul_le_mul h1log h1log h1log0 (by positivity)
    have hrhs : ((1 + (1 + V / 4) ^ γ / γ) * (density : ℝ) ^ (β / 4)) *
        ((1 + (1 + V / 4) ^ γ / γ) * (density : ℝ) ^ (β / 4)) =
        (1 + (1 + V / 4) ^ γ / γ) ^ 2 * (density : ℝ) ^ (β / 2) := by
      have hmul : (density : ℝ) ^ (β / 4) * (density : ℝ) ^ (β / 4) =
          (density : ℝ) ^ (β / 2) := by
        rw [← Real.rpow_add hρ0]; congr 1; ring
      calc
        _ = (1 + (1 + V / 4) ^ γ / γ) ^ 2 *
            ((density : ℝ) ^ (β / 4) * (density : ℝ) ^ (β / 4)) := by ring
        _ = (1 + (1 + V / 4) ^ γ / γ) ^ 2 * (density : ℝ) ^ (β / 2) := by rw [hmul]
    rw [sq]; linarith
  have hnum_le : 12845056 * M ^ 2 * (1 + Real.log (1 + (V / 4) * (density : ℝ) ^ (2 * α))) ^ 2 ≤
      K * (density : ℝ) ^ (β / 2) := by
    have := mul_le_mul_of_nonneg_left hsq_le (by positivity : 0 ≤ 12845056 * M ^ 2)
    dsimp only [K]; linarith
  have hβ_pos : 0 < (density : ℝ) ^ β := Real.rpow_pos_of_pos hρ0 β
  have hdiv := div_le_div_of_nonneg_right hnum_le hβ_pos.le
  refine hdiv.trans (le_of_eq ?_)
  have hsplit : (density : ℝ) ^ β = (density : ℝ) ^ (β / 2) * (density : ℝ) ^ (β / 2) := by
    rw [← Real.rpow_add hρ0]; congr 1; ring
  rw [hsplit]
  have hne : (density : ℝ) ^ (β / 2) ≠ 0 := (Real.rpow_pos_of_pos hρ0 _).ne'
  field_simp [hne]

private theorem l2_error_eq_variance_add_bias_sq {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → ℝ} (hX : MemLp X 2 μ) (a : ℝ) :
    (∫ ω, (X ω - a) ^ 2 ∂μ) = Var[X; μ] + ((∫ ω, X ω ∂μ) - a) ^ 2 := by
  have hX1 : Integrable X μ := hX.integrable one_le_two
  have hX2 : Integrable (fun ω => (X ω) ^ 2) μ := hX.integrable_sq
  have hsub_int : Integrable (fun ω => (X ω) ^ 2 - (2 * a) * X ω) μ :=
    hX2.sub (hX1.const_mul (2 * a))
  have hexp : (fun ω => (X ω - a) ^ 2) = fun ω => (X ω) ^ 2 - (2 * a) * X ω + a ^ 2 := by
    funext ω; ring
  rw [hexp, integral_add hsub_int (integrable_const (a ^ 2)),
    integral_sub hX2 (hX1.const_mul (2 * a)), integral_const_mul, integral_const,
    probReal_univ, one_smul, variance_eq_sub hX]
  simp only [Pi.pow_apply]
  ring

private theorem markov_l2_prob_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → ℝ} (hX : MemLp X 2 μ)
    (a : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    μ.real {ω | δ ≤ |X ω - a|} ≤ (∫ ω, (X ω - a) ^ 2 ∂μ) / δ ^ 2 := by
  have hint : Integrable (fun ω => (X ω - a) ^ 2) μ :=
    (hX.sub (memLp_const a)).integrable_sq
  have hsub : {ω | δ ≤ |X ω - a|} ⊆ {ω | δ ^ 2 ≤ (X ω - a) ^ 2} := by
    intro ω hω
    have hω' : δ ≤ |X ω - a| := hω
    change δ ^ 2 ≤ (X ω - a) ^ 2
    have h1 : δ ^ 2 ≤ |X ω - a| ^ 2 := by
      rw [sq, sq]; exact mul_self_le_mul_self hδ.le hω'
    rwa [sq_abs] at h1
  have hmono : μ.real {ω | δ ≤ |X ω - a|} ≤ μ.real {ω | δ ^ 2 ≤ (X ω - a) ^ 2} :=
    measureReal_mono hsub
  have hmarkov := mul_meas_ge_le_integral_of_nonneg (ae_of_all μ fun ω => sq_nonneg (X ω - a))
    hint (δ ^ 2)
  have hdiv : μ.real {ω | δ ^ 2 ≤ (X ω - a) ^ 2} ≤ (∫ ω, (X ω - a) ^ 2 ∂μ) / δ ^ 2 := by
    rw [le_div_iff₀ (sq_pos_of_pos hδ), mul_comm]
    exact hmarkov
  exact hmono.trans hdiv

theorem expected_smearedDAlembertian2d_joint_tendsto_minkowskiBox
    (D : Diamond) (F : DiamondTestField D) (hC2 : ContDiffAt ℝ 2 F.phi D.future)
    {α : ℝ} (hα0 : 0 < α) (hα2 : α ≤ 1 / 2) :
    Tendsto
      (fun density : ℝ≥0 =>
        ∫ ω, smearedDAlembertian2d D density (sorkinScale α density) F.phi ω
          ∂poissonLaw D (intensity D density))
      atTop
      (nhds (-deriv (fun t => deriv (fun u => F.phi (u, D.future.2)) t) D.future.1 +
        deriv (fun x => deriv (fun y => F.phi (D.future.1, y)) x) D.future.2)) := by
  have hcomp := (expected_discreteDAlembertian2d_tendsto_minkowskiBox D F hC2).comp
    (tendsto_effectiveDensity_sorkinScale hα0)
  have hcoe : Tendsto (fun density : ℝ≥0 => (density : ℝ)) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b =>
      ⟨⟨max b 0, le_max_right _ _⟩, fun x hx => le_trans (le_max_left _ _) hx⟩
  refine hcomp.congr' ?_
  filter_upwards [hcoe.eventually (eventually_ge_atTop (1 : ℝ))] with density hρ1
  have hρ0 : 0 < (density : ℝ) := lt_of_lt_of_le zero_lt_one hρ1
  exact (expected_smearedDAlembertian2d_eq_unsmeared D density (sorkinScale_pos hρ0)
    (sorkinScale_regime hα2 hρ1) F.phi_cont).symm

theorem smearedDAlembertian2d_L2_tendsto_minkowskiBox
    (D : Diamond) (F : DiamondTestField D) (hC2 : ContDiffAt ℝ 2 F.phi D.future)
    {α : ℝ} (hα0 : 0 < α) (hα6 : α < 1 / 6) :
    Tendsto
      (fun density : ℝ≥0 =>
        ∫ ω, (smearedDAlembertian2d D density (sorkinScale α density) F.phi ω -
          (-deriv (fun t => deriv (fun u => F.phi (u, D.future.2)) t) D.future.1 +
            deriv (fun x => deriv (fun y => F.phi (D.future.1, y)) x) D.future.2)) ^ 2
          ∂poissonLaw D (intensity D density))
      atTop (nhds 0) := by
  have hα2 : α ≤ 1 / 2 := hα6.le.trans (by norm_num)
  set L := -deriv (fun t => deriv (fun u => F.phi (u, D.future.2)) t) D.future.1 +
    deriv (fun x => deriv (fun y => F.phi (D.future.1, y)) x) D.future.2
  have hvar := variance_smearedDAlembertian2d_joint_tendsto_zero D F.phi_cont hα0 hα6
  have hmean := expected_smearedDAlembertian2d_joint_tendsto_minkowskiBox D F hC2 hα0 hα2
  have hbias_sq : Tendsto (fun density : ℝ≥0 =>
      ((∫ ω, smearedDAlembertian2d D density (sorkinScale α density) F.phi ω
        ∂poissonLaw D (intensity D density)) - L) ^ 2) atTop (nhds 0) := by
    have hsub : Tendsto (fun density : ℝ≥0 =>
        (∫ ω, smearedDAlembertian2d D density (sorkinScale α density) F.phi ω
          ∂poissonLaw D (intensity D density)) - L) atTop (nhds (L - L)) :=
      hmean.sub tendsto_const_nhds
    rw [sub_self] at hsub
    simpa using hsub.pow 2
  have hsum : Tendsto (fun density : ℝ≥0 =>
      Var[smearedDAlembertian2d D density (sorkinScale α density) F.phi;
        poissonLaw D (intensity D density)] +
      ((∫ ω, smearedDAlembertian2d D density (sorkinScale α density) F.phi ω
        ∂poissonLaw D (intensity D density)) - L) ^ 2) atTop (nhds 0) := by
    simpa using hvar.add hbias_sq
  have hcoe : Tendsto (fun density : ℝ≥0 => (density : ℝ)) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b =>
      ⟨⟨max b 0, le_max_right _ _⟩, fun x hx => le_trans (le_max_left _ _) hx⟩
  refine hsum.congr' ?_
  filter_upwards [hcoe.eventually (eventually_ge_atTop (1 : ℝ))] with density hρ1
  have hmem := memLp_smearedDAlembertian2d D density (sorkinScale_regime hα2 hρ1) F.phi_cont
  exact (l2_error_eq_variance_add_bias_sq hmem L).symm

theorem smearedDAlembertian2d_tendsto_in_prob_minkowskiBox
    (D : Diamond) (F : DiamondTestField D) (hC2 : ContDiffAt ℝ 2 F.phi D.future)
    {α : ℝ} (hα0 : 0 < α) (hα6 : α < 1 / 6) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto
      (fun density : ℝ≥0 =>
        (poissonLaw D (intensity D density)).real
          {ω | δ ≤ |smearedDAlembertian2d D density (sorkinScale α density) F.phi ω -
            (-deriv (fun t => deriv (fun u => F.phi (u, D.future.2)) t) D.future.1 +
              deriv (fun x => deriv (fun y => F.phi (D.future.1, y)) x) D.future.2)|})
      atTop (nhds 0) := by
  have hα2 : α ≤ 1 / 2 := hα6.le.trans (by norm_num)
  set L := -deriv (fun t => deriv (fun u => F.phi (u, D.future.2)) t) D.future.1 +
    deriv (fun x => deriv (fun y => F.phi (D.future.1, y)) x) D.future.2
  have hl2 := smearedDAlembertian2d_L2_tendsto_minkowskiBox D F hC2 hα0 hα6
  have hdiv : Tendsto (fun density : ℝ≥0 =>
      (∫ ω, (smearedDAlembertian2d D density (sorkinScale α density) F.phi ω - L) ^ 2
        ∂poissonLaw D (intensity D density)) / δ ^ 2) atTop (nhds 0) := by
    simpa using hl2.div_const (δ ^ 2)
  have hcoe : Tendsto (fun density : ℝ≥0 => (density : ℝ)) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b =>
      ⟨⟨max b 0, le_max_right _ _⟩, fun x hx => le_trans (le_max_left _ _) hx⟩
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ => measureReal_nonneg) ?_ hdiv
  filter_upwards [hcoe.eventually (eventually_ge_atTop (1 : ℝ))] with density hρ1
  have hmem := memLp_smearedDAlembertian2d D density (sorkinScale_regime hα2 hρ1) F.phi_cont
  exact markov_l2_prob_le hmem L hδ

theorem smearedDAlembertian2d_const_L2_tendsto_zero (D : Diamond) (c : ℝ)
    {α : ℝ} (hα0 : 0 < α) (hα6 : α < 1 / 6) :
    Tendsto
      (fun density : ℝ≥0 =>
        ∫ ω, (smearedDAlembertian2d D density (sorkinScale α density) (fun _ => c) ω) ^ 2
          ∂poissonLaw D (intensity D density))
      atTop (nhds 0) := by
  have hα2 : α ≤ 1 / 2 := hα6.le.trans (by norm_num)
  have hvar := variance_smearedDAlembertian2d_joint_tendsto_zero D
    (phi := fun _ => c) continuous_const hα0 hα6
  have hmean_comp := (expected_discreteDAlembertian2d_const_tendsto D c).comp
    (tendsto_effectiveDensity_sorkinScale hα0)
  have hcoe : Tendsto (fun density : ℝ≥0 => (density : ℝ)) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b =>
      ⟨⟨max b 0, le_max_right _ _⟩, fun x hx => le_trans (le_max_left _ _) hx⟩
  have hmean : Tendsto (fun density : ℝ≥0 =>
      ∫ ω, smearedDAlembertian2d D density (sorkinScale α density) (fun _ => c) ω
        ∂poissonLaw D (intensity D density)) atTop (nhds 0) := by
    refine hmean_comp.congr' ?_
    filter_upwards [hcoe.eventually (eventually_ge_atTop (1 : ℝ))] with density hρ1
    have hρ0 : 0 < (density : ℝ) := lt_of_lt_of_le zero_lt_one hρ1
    exact (expected_smearedDAlembertian2d_eq_unsmeared D density (sorkinScale_pos hρ0)
      (sorkinScale_regime hα2 hρ1) continuous_const).symm
  have hsum : Tendsto (fun density : ℝ≥0 =>
      Var[smearedDAlembertian2d D density (sorkinScale α density) (fun _ => c);
        poissonLaw D (intensity D density)] +
      ((∫ ω, smearedDAlembertian2d D density (sorkinScale α density) (fun _ => c) ω
        ∂poissonLaw D (intensity D density)) - 0) ^ 2) atTop (nhds 0) := by
    have hsq : Tendsto (fun density : ℝ≥0 =>
        ((∫ ω, smearedDAlembertian2d D density (sorkinScale α density) (fun _ => c) ω
          ∂poissonLaw D (intensity D density)) - 0) ^ 2) atTop (nhds 0) := by
      simpa using hmean.pow 2
    simpa using hvar.add hsq
  refine hsum.congr' ?_
  filter_upwards [hcoe.eventually (eventually_ge_atTop (1 : ℝ))] with density hρ1
  have hmem := memLp_smearedDAlembertian2d D density (sorkinScale_regime hα2 hρ1)
    (phi := fun _ => c) continuous_const
  simpa only [sub_zero] using (l2_error_eq_variance_add_bias_sq hmem 0).symm

theorem smearedDAlembertian2d_const_tendsto_in_prob_zero (D : Diamond) (c : ℝ)
    {α : ℝ} (hα0 : 0 < α) (hα6 : α < 1 / 6) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto
      (fun density : ℝ≥0 =>
        (poissonLaw D (intensity D density)).real
          {ω | δ ≤ |smearedDAlembertian2d D density (sorkinScale α density) (fun _ => c) ω - 0|})
      atTop (nhds 0) := by
  have hα2 : α ≤ 1 / 2 := hα6.le.trans (by norm_num)
  have hl2 := smearedDAlembertian2d_const_L2_tendsto_zero D c hα0 hα6
  have hdiv : Tendsto (fun density : ℝ≥0 =>
      (∫ ω, (smearedDAlembertian2d D density (sorkinScale α density) (fun _ => c) ω) ^ 2
        ∂poissonLaw D (intensity D density)) / δ ^ 2) atTop (nhds 0) := by
    simpa using hl2.div_const (δ ^ 2)
  have hcoe : Tendsto (fun density : ℝ≥0 => (density : ℝ)) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b =>
      ⟨⟨max b 0, le_max_right _ _⟩, fun x hx => le_trans (le_max_left _ _) hx⟩
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ => measureReal_nonneg) ?_ hdiv
  filter_upwards [hcoe.eventually (eventually_ge_atTop (1 : ℝ))] with density hρ1
  have hmem := memLp_smearedDAlembertian2d D density (sorkinScale_regime hα2 hρ1)
    (phi := fun _ => c) continuous_const
  simpa only [sub_zero] using markov_l2_prob_le hmem 0 hδ

theorem unsmeared_vs_smeared_const_contrast (D : Diamond) {c : ℝ} (hc : c ≠ 0)
    {α : ℝ} (hα0 : 0 < α) (hα6 : α < 1 / 6) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto
      (fun density : ℝ≥0 =>
        Var[discreteDAlembertian2d D density (fun _ => c);
          poissonLaw D (intensity D density)])
      atTop atTop ∧
    (∀ density : ℝ≥0, δ ≤ 2 * (density : ℝ) * |c| →
      (poissonLaw D (intensity D density)).real
        {ω | δ ≤ |discreteDAlembertian2d D density (fun _ => c) ω - 0|} = 1) ∧
    Tendsto
      (fun density : ℝ≥0 =>
        Var[smearedDAlembertian2d D density (sorkinScale α density) (fun _ => c);
          poissonLaw D (intensity D density)])
      atTop (nhds 0) ∧
    Tendsto
      (fun density : ℝ≥0 =>
        (poissonLaw D (intensity D density)).real
          {ω | δ ≤ |smearedDAlembertian2d D density (sorkinScale α density) (fun _ => c) ω - 0|})
      atTop (nhds 0) :=
  ⟨variance_discreteDAlembertian2d_const_tendsto_atTop D hc,
   fun _ hρ => discreteDAlembertian2d_const_prob_dev_eq_one D hρ,
   variance_smearedDAlembertian2d_joint_tendsto_zero D continuous_const hα0 hα6,
   smearedDAlembertian2d_const_tendsto_in_prob_zero D c hα0 hα6 hδ⟩

theorem quarticWaveField_smeared_L2_and_prob_tendsto {δ : ℝ} (hδ : 0 < δ) :
    Tendsto
      (fun density : ℝ≥0 =>
        ∫ ω, (smearedDAlembertian2d unitDiamond density (sorkinScale (1 / 8) density)
            quarticWaveField.phi ω - (-16 : ℝ)) ^ 2
          ∂poissonLaw unitDiamond (intensity unitDiamond density))
      atTop (nhds 0) ∧
    Tendsto
      (fun density : ℝ≥0 =>
        (poissonLaw unitDiamond (intensity unitDiamond density)).real
          {ω | δ ≤ |smearedDAlembertian2d unitDiamond density (sorkinScale (1 / 8) density)
            quarticWaveField.phi ω - (-16 : ℝ)|})
      atTop (nhds 0) := by
  have hC2 : ContDiffAt ℝ 2 quarticWaveField.phi unitDiamond.future := by
    have hp : ContDiff ℝ 2 (fun p : Event => (p.1 ^ 2 - p.2 ^ 2) ^ 2) :=
      ((contDiff_fst.pow 2).sub (contDiff_snd.pow 2)).pow 2
    exact hp.contDiffAt
  have hbox : -deriv (fun t => deriv (fun u => quarticWaveField.phi (u, unitDiamond.future.2)) t)
      unitDiamond.future.1 +
      deriv (fun x => deriv (fun y => quarticWaveField.phi (unitDiamond.future.1, y)) x)
        unitDiamond.future.2 = (-16 : ℝ) := by
    rw [quarticWaveField.minkowskiBox_eq_boxAtTip hC2, quarticWaveField_boxAtTip]
  refine ⟨?_, ?_⟩
  · simpa only [hbox] using smearedDAlembertian2d_L2_tendsto_minkowskiBox unitDiamond
      quarticWaveField hC2 (α := 1 / 8) (by norm_num) (by norm_num)
  · simpa only [hbox] using smearedDAlembertian2d_tendsto_in_prob_minkowskiBox unitDiamond
      quarticWaveField hC2 (α := 1 / 8) (by norm_num) (by norm_num) hδ

assert_no_sorry sorkinWeight_one_zero
assert_no_sorry sorkinWeight_one_one
assert_no_sorry sorkinWeight_one_two
assert_no_sorry sorkinWeight_one_ge_three
assert_no_sorry sorkinWeight_eq_sorkin_form
assert_no_sorry abs_sorkinWeight_le
assert_no_sorry weightedTipSum_eq_finset_sum
assert_no_sorry weightedTipSum_sorkinWeight_one
assert_no_sorry smearedDAlembertian2d_eq_unsmeared_at_cutoff
assert_no_sorry discreteDAlembertian2d_const_parity
assert_no_sorry abs_discreteDAlembertian2d_const_ge
assert_no_sorry memLp_discreteDAlembertian2d
assert_no_sorry variance_discreteDAlembertian2d_const_ge_sq
assert_no_sorry variance_discreteDAlembertian2d_const_ge_linear
assert_no_sorry variance_discreteDAlembertian2d_const_tendsto_atTop
assert_no_sorry discreteDAlembertian2d_const_prob_dev_eq_one
assert_no_sorry nullMap_measurePreserving
assert_no_sorry measurable_smearedTipSum
assert_no_sorry measurable_smearedDAlembertian2d
assert_no_sorry memLp_smearedTipSum
assert_no_sorry memLp_smearedDAlembertian2d
assert_no_sorry integral_poisson_binomWeight
assert_no_sorry integral_poisson_sorkinWeight
assert_no_sorry expected_smearedTipSum
assert_no_sorry expected_smearedDAlembertian2d_eq_unsmeared
assert_no_sorry expected_smearedDAlembertian2d_const
assert_no_sorry variance_smearedDAlembertian2d_le
assert_no_sorry variance_smearedDAlembertian2d_tendsto_zero
assert_no_sorry smearedDAlembertian2d_prob_dev_mean_le
assert_no_sorry variance_smearedDAlembertian2d_joint_tendsto_zero
assert_no_sorry expected_smearedDAlembertian2d_joint_tendsto_minkowskiBox
assert_no_sorry smearedDAlembertian2d_L2_tendsto_minkowskiBox
assert_no_sorry smearedDAlembertian2d_tendsto_in_prob_minkowskiBox
assert_no_sorry smearedDAlembertian2d_const_L2_tendsto_zero
assert_no_sorry smearedDAlembertian2d_const_tendsto_in_prob_zero
assert_no_sorry unsmeared_vs_smeared_const_contrast
assert_no_sorry quarticWaveField_smeared_L2_and_prob_tendsto

assert_pure_kernel sorkinWeight
assert_pure_kernel smearingParam
assert_pure_kernel effectiveDensity
assert_pure_kernel sorkinScale
assert_pure_kernel weightedTipSum
assert_pure_kernel smearedTipSum
assert_pure_kernel smearedDAlembertian2d
assert_pure_kernel smearedVarBound
assert_pure_kernel upperBox
assert_pure_kernel natCountIn
assert_pure_kernel nullWeightedSum
assert_pure_kernel nullOffDiagSum
assert_pure_kernel nullMap
assert_pure_kernel sorkinWeight_one_zero
assert_pure_kernel sorkinWeight_one_one
assert_pure_kernel sorkinWeight_one_two
assert_pure_kernel sorkinWeight_one_ge_three
assert_pure_kernel sorkinWeight_eq_sorkin_form
assert_pure_kernel abs_sorkinWeight_le
assert_pure_kernel weightedTipSum_eq_finset_sum
assert_pure_kernel weightedTipSum_sorkinWeight_one
assert_pure_kernel smearedDAlembertian2d_eq_unsmeared_at_cutoff
assert_pure_kernel discreteDAlembertian2d_const_parity
assert_pure_kernel abs_discreteDAlembertian2d_const_ge
assert_pure_kernel memLp_discreteDAlembertian2d
assert_pure_kernel variance_discreteDAlembertian2d_const_ge_sq
assert_pure_kernel variance_discreteDAlembertian2d_const_ge_linear
assert_pure_kernel variance_discreteDAlembertian2d_const_tendsto_atTop
assert_pure_kernel discreteDAlembertian2d_const_prob_dev_eq_one
assert_pure_kernel nullMap_measurePreserving
assert_pure_kernel measurable_smearedTipSum
assert_pure_kernel measurable_smearedDAlembertian2d
assert_pure_kernel memLp_smearedTipSum
assert_pure_kernel memLp_smearedDAlembertian2d
assert_pure_kernel integral_poisson_binomWeight
assert_pure_kernel integral_poisson_sorkinWeight
assert_pure_kernel expected_smearedTipSum
assert_pure_kernel expected_smearedDAlembertian2d_eq_unsmeared
assert_pure_kernel expected_smearedDAlembertian2d_const
assert_pure_kernel variance_smearedDAlembertian2d_le
assert_pure_kernel variance_smearedDAlembertian2d_tendsto_zero
assert_pure_kernel smearedDAlembertian2d_prob_dev_mean_le
assert_pure_kernel variance_smearedDAlembertian2d_joint_tendsto_zero
assert_pure_kernel expected_smearedDAlembertian2d_joint_tendsto_minkowskiBox
assert_pure_kernel smearedDAlembertian2d_L2_tendsto_minkowskiBox
assert_pure_kernel smearedDAlembertian2d_tendsto_in_prob_minkowskiBox
assert_pure_kernel smearedDAlembertian2d_const_L2_tendsto_zero
assert_pure_kernel smearedDAlembertian2d_const_tendsto_in_prob_zero
assert_pure_kernel unsmeared_vs_smeared_const_contrast
assert_pure_kernel quarticWaveField_smeared_L2_and_prob_tendsto

end PhysProof.Pregeometry.SmearedCausalSetDAlembertian
