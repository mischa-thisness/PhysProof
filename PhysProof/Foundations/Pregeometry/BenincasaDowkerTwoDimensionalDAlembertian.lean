import PhysProof.Foundations.Pregeometry.BenincasaDowkerTwoDimensionalLimit
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Util.AssertNoSorry

/-! 2D BD discrete d'Alembertian — Exact Poisson expectation and continuum limit. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped unitInterval ENNReal NNReal Nat Topology

namespace PhysProof.Pregeometry.BenincasaDowkerTwoDimensionalDAlembertian

open MyrheimMeyerTwoDimensional MyrheimMeyerDiamondTransport
open MyrheimMeyerDiamondTransport.Diamond
open MyrheimMeyerPoisson
open BenincasaDowkerTwoDimensionalIntegrals
open BenincasaDowkerTwoDimensionalLimit

def tipLayerSum (D : Diamond) (k : ℕ) (phi : Event → ℝ) (S : Finset Event) : ℝ :=
  let S' := insert D.future S
  letI : CausalSet (SprinkledPoint S') := sprinkledPointCausalSet S'
  letI : DecidableEq (SprinkledPoint S') := Classical.decEq _
  letI : Fintype (SprinkledPoint S') := sprinkledPointFintype S'
  letI : DecidableLE (SprinkledPoint S') := Classical.decRel _
  let q : SprinkledPoint S' := ⟨D.future, Finset.mem_insert_self _ _⟩
  Finset.univ.sum fun y : SprinkledPoint S' =>
    if y ≤ q ∧ y ≠ q then (orderIntervalCount y q k : ℝ) * phi y.val else 0

def fixedSizeTipLayerSum (D : Diamond) (n k : ℕ) (phi : Event → ℝ) (x : Fin n → Event) : ℝ :=
  tipLayerSum D k phi ((Finset.univ : Finset (Fin n)).image x)

def dalembertianLayerSum (D : Diamond) (k : ℕ) (phi : Event → ℝ)
    (ω : ℕ × (ℕ → Event)) : ℝ :=
  tipLayerSum D k phi (sprinkledFinset ω)

def discreteDAlembertian2d (D : Diamond) (density : ℝ≥0) (phi : Event → ℝ)
    (ω : ℕ × (ℕ → Event)) : ℝ :=
  2 * (density : ℝ) * (-phi D.future +
    2 * dalembertianLayerSum D 0 phi ω -
    4 * dalembertianLayerSum D 1 phi ω +
    2 * dalembertianLayerSum D 2 phi ω)

theorem tipLayerSum_eq_finset_sum [DecidableRel Precedes]
    (D : Diamond) (k : ℕ) (phi : Event → ℝ) (S : Finset Event) :
    tipLayerSum D k phi S =
      ∑ y ∈ insert D.future S,
        if Precedes y D.future ∧ y ≠ D.future then
          (if ((insert D.future S).filter
              (fun z => z ≠ y ∧ z ≠ D.future ∧ Precedes y z ∧ Precedes z D.future)).card = k then
            (1 : ℝ)
          else 0) * phi y
        else 0 := by
  let S' := insert D.future S
  let : CausalSet (SprinkledPoint S') := sprinkledPointCausalSet S'
  let : DecidableEq (SprinkledPoint S') := Classical.decEq _
  let : Fintype (SprinkledPoint S') := sprinkledPointFintype S'
  let : DecidableLE (SprinkledPoint S') := Classical.decRel _
  let q : SprinkledPoint S' := ⟨D.future, Finset.mem_insert_self _ _⟩
  unfold tipLayerSum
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
      (if y ≤ q ∧ y ≠ q then (orderIntervalCount y q k : ℝ) * phi y.val else 0) =
      (if Precedes y.val D.future ∧ y.val ≠ D.future then
        (if (S'.filter (fun z => z ≠ y.val ∧ z ≠ D.future ∧
            Precedes y.val z ∧ Precedes z D.future)).card = k then (1 : ℝ) else 0) * phi y.val
      else 0) := by
    intro y
    have hle_iff : y ≤ q ↔ Precedes y.val D.future := Iff.rfl
    have hne_iff : y ≠ q ↔ y.val ≠ D.future :=
      ⟨fun h he => h (SprinkledPoint.ext he), fun h he => h (congrArg SprinkledPoint.val he)⟩
    by_cases hyq : Precedes y.val D.future ∧ y.val ≠ D.future
    · have hyq' : y ≤ q ∧ y ≠ q := ⟨hle_iff.mpr hyq.1, hne_iff.mpr hyq.2⟩
      rw [ite_eq_left hyq', ite_eq_left hyq]
      simp only [orderIntervalCount, hopen y]
      split_ifs <;> norm_num
    · have hyq' : ¬ (y ≤ q ∧ y ≠ q) := fun h => hyq ⟨hle_iff.mp h.1, hne_iff.mp h.2⟩
      rw [ite_eq_right hyq', ite_eq_right hyq]
  have hsum :
      (∑ y : SprinkledPoint S',
        if y ≤ q ∧ y ≠ q then (orderIntervalCount y q k : ℝ) * phi y.val else 0) =
      ∑ y : SprinkledPoint S',
        (fun e =>
          if Precedes e D.future ∧ e ≠ D.future then
            (if (S'.filter (fun z => z ≠ e ∧ z ≠ D.future ∧
                Precedes e z ∧ Precedes z D.future)).card = k then (1 : ℝ) else 0) * phi e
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

private def isFirstOccTip {n : ℕ} (D : Diamond) (x : Fin n → Event) (i : Fin n) : Prop :=
  x i ≠ D.future ∧ ∀ j : Fin n, j < i → x j ≠ x i

private theorem measurableSet_isFirstOccTip {n : ℕ} (D : Diamond) (i : Fin n) :
    MeasurableSet {x : Fin n → Event | isFirstOccTip D x i} := by
  have heq : {x : Fin n → Event | isFirstOccTip D x i} =
      {x : Fin n → Event | x i = D.future}ᶜ ∩
        ⋂ j ∈ (Finset.univ : Finset (Fin n)).filter (fun j => j < i),
          {x : Fin n → Event | x j = x i}ᶜ := by
    ext x
    simp [isFirstOccTip]
  rw [heq]
  refine (measurableSet_eq_fun (measurable_pi_apply i) measurable_const).compl.inter ?_
  exact Finset.measurableSet_biInter _ fun j _ =>
    (measurableSet_eq_fun (measurable_pi_apply j) (measurable_pi_apply i)).compl

private theorem measurableSet_precedes_pair_tip {n : ℕ} (i j : Fin n) :
    MeasurableSet {x : Fin n → Event | Precedes (x i) (x j)} :=
  measurableSet_le (by fun_prop) (by fun_prop)

private theorem measurableSet_precedes_tip {n : ℕ} (D : Diamond) (i : Fin n) :
    MeasurableSet {x : Fin n → Event | Precedes (x i) D.future} :=
  measurableSet_le (by fun_prop) (by fun_prop)

theorem measurable_fixedSizeTipLayerSum (D : Diamond) (n k : ℕ)
    {phi : Event → ℝ} (hphi : Continuous phi) :
    Measurable (fixedSizeTipLayerSum D n k phi) := by
  classical
  have heq : fixedSizeTipLayerSum D n k phi = fun x : Fin n → Event =>
      ∑ i : Fin n,
        if isFirstOccTip D x i ∧ Precedes (x i) D.future ∧
            (∑ l : Fin n,
              if isFirstOccTip D x l ∧ x l ≠ x i ∧
                  Precedes (x i) (x l) ∧ Precedes (x l) D.future then (1 : ℕ) else 0) = k then
          phi (x i)
        else 0 := by
    ext x
    unfold fixedSizeTipLayerSum
    rw [tipLayerSum_eq_finset_sum]
    set S : Finset Event := (Finset.univ : Finset (Fin n)).image x
    set F : Finset (Fin n) := Finset.univ.filter (fun i => isFirstOccTip D x i)
    have hFinj : Set.InjOn x F := by
      intro i hi j hj hxy
      have hi' : isFirstOccTip D x i := (Finset.mem_filter.mp hi).2
      have hj' : isFirstOccTip D x j := (Finset.mem_filter.mp hj).2
      rcases lt_trichotomy i j with hlt | rfl | hgt
      · exact (hj'.2 i hlt hxy).elim
      · rfl
      · exact (hi'.2 j hgt hxy.symm).elim
    have hFimg : F.image x = S.erase D.future := by
      ext e
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_erase, S, F]
      constructor
      · rintro ⟨i, hi, rfl⟩
        exact ⟨hi.1, i, rfl⟩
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
            if isFirstOccTip D x l ∧ x l ≠ x i ∧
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
      congr 1
      ext l
      simp [F]
    have hsum_erase :
        (∑ y ∈ insert D.future S,
          if Precedes y D.future ∧ y ≠ D.future then
            (if ((insert D.future S).filter
                (fun z => z ≠ y ∧ z ≠ D.future ∧ Precedes y z ∧ Precedes z D.future)).card = k
              then (1 : ℝ) else 0) * phi y
          else 0) =
        ∑ y ∈ F.image x,
          if Precedes y D.future ∧ y ≠ D.future then
            (if ((insert D.future S).filter
                (fun z => z ≠ y ∧ z ≠ D.future ∧ Precedes y z ∧ Precedes z D.future)).card = k
              then (1 : ℝ) else 0) * phi y
          else 0 := by
      rw [hFimg]
      have hdecomp : insert D.future S = insert D.future (S.erase D.future) := by
        ext z; by_cases hz : z = D.future <;> simp [hz]
      rw [hdecomp, Finset.sum_insert (Finset.notMem_erase D.future S)]
      simp
    rw [hsum_erase, Finset.sum_image hFinj]
    trans (∑ i ∈ F,
      if Precedes (x i) D.future ∧
          (∑ l : Fin n,
            if isFirstOccTip D x l ∧ x l ≠ x i ∧
                Precedes (x i) (x l) ∧ Precedes (x l) D.future then (1 : ℕ) else 0) = k then
        phi (x i)
      else 0)
    · apply Finset.sum_congr rfl
      intro i hi
      have hne : x i ≠ D.future := (Finset.mem_filter.mp hi).2.1
      rw [hcard i]
      by_cases hp : Precedes (x i) D.future <;>
        by_cases hc : (∑ l : Fin n,
          if isFirstOccTip D x l ∧ x l ≠ x i ∧
              Precedes (x i) (x l) ∧ Precedes (x l) D.future then (1 : ℕ) else 0) = k <;>
        simp [hne, hp, hc]
    · rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : isFirstOccTip D x i <;> simp [hi]
  rw [heq]
  apply Finset.measurable_sum
  intro i _
  have hcount : Measurable (fun x : Fin n → Event =>
      ∑ l : Fin n,
        if isFirstOccTip D x l ∧ x l ≠ x i ∧
            Precedes (x i) (x l) ∧ Precedes (x l) D.future then (1 : ℕ) else 0) := by
    apply Finset.measurable_sum
    intro l _
    have hP : MeasurableSet {x : Fin n → Event |
        isFirstOccTip D x l ∧ x l ≠ x i ∧
        Precedes (x i) (x l) ∧ Precedes (x l) D.future} :=
      (measurableSet_isFirstOccTip D l).inter
        ((measurableSet_eq_fun (measurable_pi_apply l) (measurable_pi_apply i)).compl.inter
          ((measurableSet_precedes_pair_tip i l).inter
            (measurableSet_precedes_tip D l)))
    exact Measurable.ite hP measurable_const measurable_const
  have hcond : MeasurableSet {x : Fin n → Event |
      isFirstOccTip D x i ∧ Precedes (x i) D.future ∧
      (∑ l : Fin n,
        if isFirstOccTip D x l ∧ x l ≠ x i ∧
            Precedes (x i) (x l) ∧ Precedes (x l) D.future then (1 : ℕ) else 0) = k} :=
    (measurableSet_isFirstOccTip D i).inter
      ((measurableSet_precedes_tip D i).inter
        (hcount (measurableSet_singleton k)))
  exact Measurable.ite hcond (hphi.measurable.comp (measurable_pi_apply i)) measurable_const

theorem measurable_dalembertianLayerSum (D : Diamond) (k : ℕ)
    {phi : Event → ℝ} (hphi : Continuous phi) :
    Measurable (dalembertianLayerSum D k phi) := by
  apply measurable_from_prod_countable_right
  intro n
  exact (measurable_fixedSizeTipLayerSum D n k hphi).comp (measurable_samplePrefix n)

theorem measurable_discreteDAlembertian2d (D : Diamond) (density : ℝ≥0)
    {phi : Event → ℝ} (hphi : Continuous phi) :
    Measurable (discreteDAlembertian2d D density phi) := by
  unfold discreteDAlembertian2d
  exact measurable_const.mul
    (((measurable_const.add (measurable_const.mul (measurable_dalembertianLayerSum D 0 hphi))).sub
      (measurable_const.mul (measurable_dalembertianLayerSum D 1 hphi))).add
      (measurable_const.mul (measurable_dalembertianLayerSum D 2 hphi)))

private theorem continuous_diamond_place (D : Diamond) : Continuous D.place :=
  continuous_const.add D.linearPart.toContinuousLinearEquiv.continuous

private theorem continuous_diamond_event (D : Diamond) : Continuous D.event :=
  (continuous_diamond_place D).comp
    ((continuous_subtypeVal.comp continuous_fst).prodMk
      (continuous_subtypeVal.comp continuous_snd))

private theorem continuous_bound_on_diamond (D : Diamond)
    {phi : Event → ℝ} (hphi : Continuous phi) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ p ∈ D.region, ‖phi p‖ ≤ M := by
  have hcont : Continuous (fun p : NullPoint => phi (D.event p)) :=
    hphi.comp (continuous_diamond_event D)
  obtain ⟨C, hC⟩ := (isCompact_univ (X := NullPoint)).exists_bound_of_continuousOn
    hcont.continuousOn
  refine ⟨max C 0, le_max_right _ _, fun p hp => ?_⟩
  rw [← D.range_event] at hp
  rcases hp with ⟨q, rfl⟩
  exact (hC q (Set.mem_univ q)).trans (le_max_left _ _)

private theorem norm_tipLayerSum_le (D : Diamond) (k : ℕ) (phi : Event → ℝ) (M : ℝ)
    (hM : 0 ≤ M) (hbound : ∀ p ∈ D.region, ‖phi p‖ ≤ M)
    (S : Finset Event) (hS : ∀ p ∈ S, p ∈ D.region) :
    ‖tipLayerSum D k phi S‖ ≤ M * (S.card : ℝ) := by
  classical
  rw [tipLayerSum_eq_finset_sum]
  have hdecomp : insert D.future S = insert D.future (S.erase D.future) := by
    ext z; by_cases hz : z = D.future <;> simp [hz]
  rw [hdecomp, Finset.sum_insert (Finset.notMem_erase D.future S)]
  simp only [ne_eq, not_true_eq_false, and_false, ↓reduceIte, zero_add]
  calc
    ‖∑ y ∈ S.erase D.future,
        if Precedes y D.future ∧ y ≠ D.future then
          (if ((insert D.future (S.erase D.future)).filter
              (fun z => z ≠ y ∧ z ≠ D.future ∧ Precedes y z ∧ Precedes z D.future)).card = k then
            (1 : ℝ) else 0) * phi y
        else 0‖
        ≤ ∑ y ∈ S.erase D.future,
            ‖if Precedes y D.future ∧ y ≠ D.future then
              (if ((insert D.future (S.erase D.future)).filter
                  (fun z => z ≠ y ∧ z ≠ D.future ∧ Precedes y z ∧ Precedes z D.future)).card = k
                then (1 : ℝ) else 0) * phi y
            else 0‖ := norm_sum_le _ _
    _ ≤ ∑ _y ∈ S.erase D.future, M := by
          apply Finset.sum_le_sum
          intro y hy
          have hyS : y ∈ S := Finset.mem_of_mem_erase hy
          split_ifs
          · rw [one_mul]; exact hbound y (hS y hyS)
          · simp [hM]
          · simp [hM]
    _ = ((S.erase D.future).card : ℝ) * M := by simp [nsmul_eq_mul]
    _ ≤ (S.card : ℝ) * M := by
          have hcard : ((S.erase D.future).card : ℝ) ≤ (S.card : ℝ) := by
            exact_mod_cast Finset.card_erase_le
          exact mul_le_mul_of_nonneg_right hcard hM
    _ = M * (S.card : ℝ) := by ring

theorem integrable_dalembertianLayerSum (D : Diamond) (r : ℝ≥0) (k : ℕ)
    {phi : Event → ℝ} (hphi : Continuous phi) :
    Integrable (dalembertianLayerSum D k phi) (poissonLaw D r) := by
  obtain ⟨M, hM, hbound⟩ := continuous_bound_on_diamond D hphi
  have hdom : Integrable (fun ω : ℕ × (ℕ → Event) => M * (ω.1 : ℝ)) (poissonLaw D r) :=
    ((PoissonCount.integrable_count r).const_mul M).comp_fst (PoissonSpatial.placementLaw D.law)
  refine hdom.mono' (measurable_dalembertianLayerSum D k hphi).aestronglyMeasurable ?_
  filter_upwards [sprinkledFinset_subset_region_ae D r] with ω hω
  have hS : ∀ p ∈ sprinkledFinset ω, p ∈ D.region := fun p hp => hω ⟨p, hp⟩
  have h1 := norm_tipLayerSum_le D k phi M hM hbound (sprinkledFinset ω) hS
  have h2 : ((sprinkledFinset ω).card : ℝ) ≤ (ω.1 : ℝ) := by
    exact_mod_cast sprinkledFinset_card_le ω
  exact h1.trans (mul_le_mul_of_nonneg_left h2 hM)

theorem integrable_discreteDAlembertian2d (D : Diamond) (density : ℝ≥0)
    {phi : Event → ℝ} (hphi : Continuous phi) :
    Integrable (discreteDAlembertian2d D density phi) (poissonLaw D (intensity D density)) := by
  unfold discreteDAlembertian2d
  exact (((integrable_const (-phi D.future)).add
    ((integrable_dalembertianLayerSum D (intensity D density) 0 hphi).const_mul 2)).sub
    ((integrable_dalembertianLayerSum D (intensity D density) 1 hphi).const_mul 4)).add
    ((integrable_dalembertianLayerSum D (intensity D density) 2 hphi).const_mul 2) |>.const_mul _

private def tipNullOpenCount {n : ℕ} (ω : Sample n) (i : Fin n) : ℕ := by
  classical
  exact (Finset.univ.filter (fun l : Fin n =>
    (ω i).1 < (ω l).1 ∧ (ω i).2 < (ω l).2)).card

private def tipNullTerm {n : ℕ} (D : Diamond) (k : ℕ) (phi : Event → ℝ) (i : Fin n)
    (ω : Sample n) : ℝ := by
  classical
  exact if tipNullOpenCount ω i = k then phi (D.event (ω i)) else 0

private theorem measurable_tipNullTerm {n : ℕ} (D : Diamond) (k : ℕ)
    {phi : Event → ℝ} (hphi : Continuous phi) (i : Fin n) :
    Measurable (tipNullTerm (n := n) D k phi i) := by
  classical
  have hcount : Measurable (fun ω : Sample n => tipNullOpenCount ω i) := by
    have heq : (fun ω : Sample n => tipNullOpenCount ω i) =
        fun ω => ∑ l : Fin n,
          if (ω i).1 < (ω l).1 ∧ (ω i).2 < (ω l).2 then (1 : ℕ) else 0 := by
      ext ω; simp [tipNullOpenCount, Finset.sum_boole]
    rw [heq]
    apply Finset.measurable_sum
    intro l _
    have hP : MeasurableSet {ω : Sample n | (ω i).1 < (ω l).1 ∧ (ω i).2 < (ω l).2} :=
      (measurableSet_lt (by fun_prop) (by fun_prop)).inter
        (measurableSet_lt (by fun_prop) (by fun_prop))
    exact Measurable.ite hP measurable_const measurable_const
  exact Measurable.ite (hcount (measurableSet_singleton k))
    ((hphi.comp (continuous_diamond_event D)).measurable.comp (measurable_pi_apply i))
    measurable_const

private theorem integrable_tipNullTerm {n : ℕ} (D : Diamond) (k : ℕ)
    {phi : Event → ℝ} (hphi : Continuous phi) (i : Fin n) :
    Integrable (tipNullTerm (n := n) D k phi i) (sampleLaw n) := by
  obtain ⟨M, hM, hbound⟩ := continuous_bound_on_diamond D hphi
  apply (integrable_const M).mono' (measurable_tipNullTerm D k hphi i).aestronglyMeasurable
  refine Filter.Eventually.of_forall fun ω => ?_
  classical
  unfold tipNullTerm
  split_ifs
  · have hmem : D.event (ω i) ∈ D.region := by
      rw [← D.range_event]; exact Set.mem_range_self _
    exact hbound _ hmem
  · simp [hM]

private theorem sample_interior_tip_ae (n : ℕ) :
    ∀ᵐ ω : Sample n ∂sampleLaw n, ∀ i : Fin n, (ω i).1 < 1 ∧ (ω i).2 < 1 := by
  rw [ae_all_iff]
  intro i
  have h1 : (volume : Measure I) {1} = 0 := by simp
  have hlt1 : ∀ᵐ u : I ∂volume, u < 1 := by
    have hne : ∀ᵐ u : I ∂volume, u ≠ 1 := measure_eq_zero_iff_ae_notMem.mp h1
    filter_upwards [hne] with u hu
    exact lt_of_le_of_ne u.property.2 hu
  have hnull : ∀ᵐ p : NullPoint ∂volume, p.1 < 1 ∧ p.2 < 1 := by
    have hfst := (Measure.quasiMeasurePreserving_fst (μ := (volume : Measure I))
      (ν := (volume : Measure I))).ae hlt1
    have hsnd := (Measure.quasiMeasurePreserving_snd (μ := (volume : Measure I))
      (ν := (volume : Measure I))).ae hlt1
    filter_upwards [hfst, hsnd] with p hp1 hp2
    exact ⟨hp1, hp2⟩
  exact (measurePreserving_eval (fun _ : Fin n => (volume : Measure NullPoint))
    i).quasiMeasurePreserving.ae hnull

private theorem fixedSizeTipLayerSum_sampleMap_ae (D : Diamond) (n k : ℕ) (phi : Event → ℝ) :
    (fun ω : Sample n => fixedSizeTipLayerSum D n k phi (D.sampleMap ω)) =ᵐ[sampleLaw n]
      fun ω => ∑ i : Fin n, tipNullTerm D k phi i ω := by
  classical
  filter_upwards [sample_no_null_ae n, sample_interior_tip_ae n] with ω hω hint
  unfold fixedSizeTipLayerSum
  rw [tipLayerSum_eq_finset_sum]
  have hinj : Function.Injective (D.sampleMap ω) := by
    intro i j hij
    by_contra hne
    exact hω i j hne (Or.inl (congrArg Prod.fst (D.event_injective hij)))
  have hnotmem : D.future ∉ (Finset.univ : Finset (Fin n)).image (D.sampleMap ω) := by
    intro hmem
    rcases Finset.mem_image.mp hmem with ⟨i, _, hi⟩
    have h1 : D.place ((ω i).1, (ω i).2) = D.place (1, 1) := by
      simpa only [Diamond.sampleMap, Diamond.event, D.place_one] using hi
    have heq := D.place_injective h1
    have hlt := (hint i).1
    have : ((ω i).1 : ℝ) = 1 := congrArg Prod.fst heq
    exact ne_of_lt hlt (Subtype.ext this)
  rw [Finset.sum_insert hnotmem]
  simp only [ne_eq, not_true_eq_false, and_false, ↓reduceIte, zero_add]
  rw [Finset.sum_image (fun a _ b _ h => hinj h)]
  apply Finset.sum_congr rfl
  intro i _
  have hne_q : D.sampleMap ω i ≠ D.future := fun h =>
    hnotmem (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, h⟩)
  have hprec_q : Precedes (D.sampleMap ω i) D.future := by
    have hmem : D.sampleMap ω i ∈ D.region := by
      rw [← D.range_event]; exact Set.mem_range_self _
    exact hmem.2
  rw [ite_eq_left ⟨hprec_q, hne_q⟩]
  have hcard :
      ((insert D.future ((Finset.univ : Finset (Fin n)).image (D.sampleMap ω))).filter
        (fun z => z ≠ D.sampleMap ω i ∧ z ≠ D.future ∧
          Precedes (D.sampleMap ω i) z ∧ Precedes z D.future)).card =
      tipNullOpenCount ω i := by
    have hf : (insert D.future ((Finset.univ : Finset (Fin n)).image (D.sampleMap ω))).filter
        (fun z => z ≠ D.sampleMap ω i ∧ z ≠ D.future ∧
          Precedes (D.sampleMap ω i) z ∧ Precedes z D.future) =
        ((Finset.univ : Finset (Fin n)).image (D.sampleMap ω)).filter
          (fun z => z ≠ D.sampleMap ω i ∧ Precedes (D.sampleMap ω i) z) := by
      ext z
      simp only [Finset.mem_filter, Finset.mem_insert]
      constructor
      · rintro ⟨rfl | hz, h1, h2, h3, _⟩
        · exact (h2 rfl).elim
        · exact ⟨hz, h1, h3⟩
      · rintro ⟨hz, h1, h3⟩
        refine ⟨Or.inr hz, h1, fun h => hnotmem (h ▸ hz), h3, ?_⟩
        rcases Finset.mem_image.mp hz with ⟨l, _, rfl⟩
        have hmem : D.sampleMap ω l ∈ D.region := by
          rw [← D.range_event]; exact Set.mem_range_self _
        exact hmem.2
    rw [hf, Finset.filter_image, Finset.card_image_of_injOn (fun a _ b _ h => hinj h)]
    unfold tipNullOpenCount
    congr 1
    ext l
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hli, hpil⟩
      have hli' : i ≠ l := fun h => hli (congrArg (D.sampleMap ω) h.symm)
      have hc : (ω i).1 ≠ (ω l).1 ∧ (ω i).2 ≠ (ω l).2 := by
        simpa only [nullBoundary, Set.mem_ofPred_eq, not_or] using hω i l hli'
      simp only [Diamond.sampleMap, D.event_precedes_iff, le_iff_lt_or_eq,
        hc.1, hc.2, or_false] at hpil
      exact hpil
    · rintro ⟨h1, h2⟩
      have hli : l ≠ i := fun h => by subst h; exact lt_irrefl _ h1
      exact ⟨fun h => hli (hinj h), (D.event_precedes_iff (ω i) (ω l)).mpr ⟨h1.le, h2.le⟩⟩
  rw [hcard]
  unfold tipNullTerm
  by_cases hc : tipNullOpenCount ω i = k <;> simp [hc, Diamond.sampleMap]

private theorem expected_tipNullTerm_perm {m : ℕ} (D : Diamond) (k : ℕ)
    {phi : Event → ℝ} (hphi : Continuous phi) (i : Fin (m + 1)) :
    (∫ ω : Sample (m + 1), tipNullTerm D k phi i ω ∂sampleLaw (m + 1)) =
      ∫ ω : Sample (m + 1), tipNullTerm D k phi 0 ω ∂sampleLaw (m + 1) := by
  let perm : Equiv.Perm (Fin (m + 1)) := Equiv.swap 0 i
  have hmp : MeasurePreserving
      (MeasurableEquiv.piCongrLeft (fun _ : Fin (m + 1) => NullPoint) perm.symm)
      (sampleLaw (m + 1)) (sampleLaw (m + 1)) :=
    MeasureTheory.measurePreserving_piCongrLeft
      (fun _ : Fin (m + 1) => (volume : Measure NullPoint)) perm.symm
  have hmap := integral_map_of_stronglyMeasurable (μ := sampleLaw (m + 1)) hmp.measurable
    (measurable_tipNullTerm (n := m + 1) D k hphi 0).stronglyMeasurable
  rw [hmp.map_eq] at hmap
  rw [hmap]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun ω => ?_
  have heval : ∀ t : Fin (m + 1),
      MeasurableEquiv.piCongrLeft
        (fun _ : Fin (m + 1) => NullPoint) perm.symm ω t = ω (perm t) := by
    intro t
    change Equiv.piCongrLeft (fun _ : Fin (m + 1) => NullPoint) perm.symm ω t = ω (perm t)
    simp [Equiv.piCongrLeft_apply]
  have hperm0 : perm 0 = i := Equiv.swap_apply_left 0 i
  classical
  unfold tipNullTerm tipNullOpenCount
  simp_rw [heval, hperm0]
  have hcard :
      (Finset.univ.filter (fun l : Fin (m + 1) =>
        (ω i).1 < (ω (perm l)).1 ∧ (ω i).2 < (ω (perm l)).2)).card =
      (Finset.univ.filter (fun l : Fin (m + 1) =>
        (ω i).1 < (ω l).1 ∧ (ω i).2 < (ω l).2)).card := by
    apply Finset.card_bij (fun l _ => perm l)
    · intro l hl
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl ⊢
      exact hl
    · intro a _ b _ h; exact perm.injective h
    · intro l hl
      refine ⟨perm.symm l, ?_, perm.apply_symm_apply l⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl ⊢
      simpa only [Equiv.apply_symm_apply] using hl
  rw [hcard]

private theorem unitInterval_volume_Ioi (a : I) :
    (volume : Measure I) (Set.Ioi a) = ENNReal.ofReal (1 - (a : ℝ)) := by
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

private theorem upperBox_measure_real (p : NullPoint) :
    (volume : Measure NullPoint).real (Set.Ioi p.1 ×ˢ Set.Ioi p.2) =
      (1 - (p.1 : ℝ)) * (1 - (p.2 : ℝ)) := by
  have h1 : 0 ≤ 1 - (p.1 : ℝ) := sub_nonneg.mpr p.1.property.2
  have h2 : 0 ≤ 1 - (p.2 : ℝ) := sub_nonneg.mpr p.2.property.2
  rw [measureReal_def, Measure.volume_eq_prod, Measure.prod_prod,
    unitInterval_volume_Ioi p.1, unitInterval_volume_Ioi p.2,
    ← ENNReal.ofReal_mul h1, ENNReal.toReal_ofReal (mul_nonneg h1 h2)]

private theorem binomial_set_measure (m k : ℕ) (B : Set NullPoint) [DecidablePred (· ∈ B)]
    (hB : MeasurableSet B) :
    (sampleLaw m).real
      {z : Sample m | (Finset.univ.filter (fun l : Fin m => z l ∈ B)).card = k} =
    binomWeight m k ((volume : Measure NullPoint).real B) := by
  classical
  let E : Finset (Fin m) → Set (Sample m) := fun T =>
    Set.univ.pi (fun l => if l ∈ T then B else Bᶜ)
  have hE_meas : ∀ T : Finset (Fin m), MeasurableSet (E T) := fun T =>
    MeasurableSet.univ_pi fun l => by
      by_cases hl : l ∈ T
      · simp [hl, hB]
      · simp [hl, hB.compl]
  have hE_eq :
      {z : Sample m | (Finset.univ.filter (fun l : Fin m => z l ∈ B)).card = k} =
      ⋃ T ∈ (Finset.univ : Finset (Fin m)).powersetCard k, E T := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_powersetCard,
      Finset.subset_univ, true_and, E, Set.mem_univ_pi]
    constructor
    · intro hcard
      refine ⟨Finset.univ.filter (fun l : Fin m => z l ∈ B), hcard, fun l => ?_⟩
      by_cases hl : z l ∈ B <;> simp [hl]
    · rintro ⟨T, hTcard, hzT⟩
      have hf : Finset.univ.filter (fun l : Fin m => z l ∈ B) = T := by
        ext l
        have hl := hzT l
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        by_cases hmem : l ∈ T
        · rw [ite_eq_left hmem] at hl
          exact ⟨fun _ => hmem, fun _ => hl⟩
        · rw [ite_eq_right hmem] at hl
          exact ⟨fun h => (hl h).elim, fun h => (hmem h).elim⟩
      rw [hf, hTcard]
  have hdisj : Set.PairwiseDisjoint
      (((Finset.univ : Finset (Fin m)).powersetCard k : Finset (Finset (Fin m))) :
        Set (Finset (Fin m))) E := by
    intro T₁ _ T₂ _ hne
    change Disjoint (E T₁) (E T₂)
    rw [Set.disjoint_left]
    intro z hz₁ hz₂
    apply hne
    ext l
    have h1 := hz₁ l (Set.mem_univ l)
    have h2 := hz₂ l (Set.mem_univ l)
    dsimp only at h1 h2
    by_cases hl₁ : l ∈ T₁
    · rw [ite_eq_left hl₁] at h1
      by_cases hl₂ : l ∈ T₂
      · exact ⟨fun _ => hl₂, fun _ => hl₁⟩
      · rw [ite_eq_right hl₂] at h2
        exact (h2 h1).elim
    · rw [ite_eq_right hl₁] at h1
      by_cases hl₂ : l ∈ T₂
      · rw [ite_eq_left hl₂] at h2
        exact (h1 h2).elim
      · exact ⟨fun h => (hl₁ h).elim, fun h => (hl₂ h).elim⟩
  have hE_prob : ∀ T ∈ (Finset.univ : Finset (Fin m)).powersetCard k,
      (sampleLaw m).real (E T) =
        ((volume : Measure NullPoint).real B) ^ k *
        (1 - (volume : Measure NullPoint).real B) ^ (m - k) := by
    intro T hT
    have hTcard : T.card = k := (Finset.mem_powersetCard.mp hT).2
    rw [measureReal_def, sampleLaw, Measure.pi_pi, ENNReal.toReal_prod]
    have hfactor : ∀ l : Fin m,
        ((volume : Measure NullPoint) (if l ∈ T then B else Bᶜ)).toReal =
          if l ∈ T then (volume : Measure NullPoint).real B
          else 1 - (volume : Measure NullPoint).real B := by
      intro l
      by_cases hl : l ∈ T
      · simp [hl, measureReal_def]
      · simp only [hl, ↓reduceIte]
        rw [← measureReal_def, measureReal_compl hB, probReal_univ]
    simp_rw [hfactor]
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const]
    have h1 : (Finset.univ.filter (fun l : Fin m => l ∈ T)).card = k := by simpa using hTcard
    have h2 : (Finset.univ.filter (fun l : Fin m => l ∉ T)).card = m - k := by
      have htot := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin m)))
        (p := fun l => l ∈ T)
      rw [h1, Finset.card_univ, Fintype.card_fin] at htot
      omega
    rw [h1, h2]
  rw [hE_eq, measureReal_biUnion_finset hdisj (fun T _ => hE_meas T)]
  rw [Finset.sum_congr rfl hE_prob, Finset.sum_const, Finset.card_powersetCard,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  unfold binomWeight
  by_cases hkm : k ≤ m
  · rw [ite_eq_left hkm]; ring
  · rw [ite_eq_right hkm, Nat.choose_eq_zero_of_lt (not_le.mp hkm)]; simp

private theorem expected_tipNullTerm_zero (D : Diamond) (m k : ℕ)
    {phi : Event → ℝ} (hphi : Continuous phi) :
    (∫ ω : Sample (m + 1), tipNullTerm D k phi 0 ω ∂sampleLaw (m + 1)) =
      ∫ t in (0 : ℝ)..1, ∫ s in (0 : ℝ)..1,
        phi (D.place (1 - s, 1 - t)) * binomWeight m k (s * t) := by
  classical
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => NullPoint) 0
  have hmp : MeasurePreserving e (sampleLaw (m + 1))
      ((volume : Measure NullPoint).prod (sampleLaw m)) :=
    measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => (volume : Measure NullPoint)) 0
  let g : NullPoint × Sample m → ℝ := fun pz => tipNullTerm D k phi 0 (e.symm pz)
  have hg_meas : Measurable g := (measurable_tipNullTerm D k hphi 0).comp e.symm.measurable
  have hg_int : Integrable g ((volume : Measure NullPoint).prod (sampleLaw m)) := by
    rw [← hmp.map_eq]
    exact (integrable_map_measure hg_meas.aestronglyMeasurable hmp.aemeasurable).mpr
      (by simpa [g, Function.comp_def] using integrable_tipNullTerm (n := m + 1) D k hphi 0)
  have hmap := integral_map_of_stronglyMeasurable (μ := sampleLaw (m + 1))
    hmp.measurable hg_meas.stronglyMeasurable
  rw [hmp.map_eq] at hmap
  have hcomp : (fun ω : Sample (m + 1) => g (e ω)) = tipNullTerm D k phi 0 := by
    ext ω; simp [g]
  rw [hcomp] at hmap
  rw [← hmap, integral_prod _ hg_int]
  have hinner : ∀ p : NullPoint,
      (∫ z : Sample m, g (p, z) ∂sampleLaw m) =
        phi (D.event p) * binomWeight m k ((1 - (p.1 : ℝ)) * (1 - (p.2 : ℝ))) := by
    intro p
    have hval : ∀ z : Sample m,
        g (p, z) =
          ({z' : Sample m |
            (Finset.univ.filter (fun l : Fin m =>
              z' l ∈ Set.Ioi p.1 ×ˢ Set.Ioi p.2)).card = k}).indicator
            (fun _ => phi (D.event p)) z := by
      intro z
      dsimp [g, tipNullTerm]
      have h0 : e.symm (p, z) 0 = p := congrArg Prod.fst (e.apply_symm_apply (p, z))
      have hsucc : ∀ l : Fin m, e.symm (p, z) l.succ = z l := fun l =>
        congrArg (fun x => x.2 l) (e.apply_symm_apply (p, z))
      have hcnt : tipNullOpenCount (e.symm (p, z)) 0 =
          (Finset.univ.filter (fun l : Fin m => z l ∈ Set.Ioi p.1 ×ˢ Set.Ioi p.2)).card := by
        unfold tipNullOpenCount
        rw [h0]
        apply Finset.card_bij (fun l hl =>
          ⟨l.val - 1, by
            have hne0 : l ≠ 0 := by
              intro hl0
              have hlt := (Finset.mem_filter.mp hl).2.1
              rw [hl0, h0] at hlt
              exact lt_irrefl _ hlt
            have hv0 : l.val ≠ 0 := fun h => hne0 (Fin.ext h)
            omega⟩)
        · intro l hl
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_prod, Set.mem_Ioi]
          have hne0 : l ≠ 0 := by
            intro hl0
            have hlt := (Finset.mem_filter.mp hl).2.1
            rw [hl0, h0] at hlt
            exact lt_irrefl _ hlt
          have hv0 : l.val ≠ 0 := fun h => hne0 (Fin.ext h)
          have hidx : (⟨l.val - 1, by omega⟩ : Fin m).succ = l := by ext; simp; omega
          have hzl : z ⟨l.val - 1, by omega⟩ = e.symm (p, z) l := by rw [← hsucc, hidx]
          rw [hzl]
          exact (Finset.mem_filter.mp hl).2
        · intro l₁ hl₁ l₂ hl₂ heq
          have h1_0 : l₁.val ≠ 0 := fun h => by
            have hlt := (Finset.mem_filter.mp hl₁).2.1
            have hl : l₁ = 0 := Fin.ext h
            rw [hl, h0] at hlt
            exact lt_irrefl _ hlt
          have h2_0 : l₂.val ≠ 0 := fun h => by
            have hlt := (Finset.mem_filter.mp hl₂).2.1
            have hl : l₂ = 0 := Fin.ext h
            rw [hl, h0] at hlt
            exact lt_irrefl _ hlt
          have hv : l₁.val - 1 = l₂.val - 1 := congrArg Fin.val heq
          exact Fin.ext (by omega)
        · intro l hl
          refine ⟨l.succ, ?_, ?_⟩
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and, hsucc]
            exact (Finset.mem_filter.mp hl).2
          · ext; simp
      rw [h0, hcnt]
      simp only [Set.indicator, Set.mem_ofPred_eq]
    simp_rw [hval]
    have hB : MeasurableSet (Set.Ioi p.1 ×ˢ Set.Ioi p.2) :=
      measurableSet_Ioi.prod measurableSet_Ioi
    have hset : MeasurableSet
        {z' : Sample m |
          (Finset.univ.filter (fun l : Fin m => z' l ∈ Set.Ioi p.1 ×ˢ Set.Ioi p.2)).card = k} := by
      have hcnt_meas : Measurable (fun z' : Sample m =>
          ∑ l : Fin m, if z' l ∈ Set.Ioi p.1 ×ˢ Set.Ioi p.2 then (1 : ℕ) else 0) :=
        Finset.measurable_sum Finset.univ fun l _ =>
          Measurable.ite (hB.preimage (measurable_pi_apply l)) measurable_const measurable_const
      have heq : {z' : Sample m |
          (Finset.univ.filter (fun l : Fin m => z' l ∈ Set.Ioi p.1 ×ˢ Set.Ioi p.2)).card = k} =
          (fun z' : Sample m =>
            ∑ l : Fin m,
              if z' l ∈ Set.Ioi p.1 ×ˢ Set.Ioi p.2 then (1 : ℕ) else 0) ⁻¹' {k} := by
        ext z'; simp [Finset.sum_boole]
      rw [heq]
      exact hcnt_meas (measurableSet_singleton k)
    rw [integral_indicator_const _ hset, smul_eq_mul,
      binomial_set_measure m k _ hB, upperBox_measure_real p, mul_comm]
  simp_rw [hinner]
  let F : ℝ × ℝ → ℝ := fun q => phi (D.place (q.1, q.2)) * binomWeight m k ((1 - q.1) * (1 - q.2))
  have hF : Continuous F :=
    (hphi.comp (continuous_diamond_place D)).mul
      ((continuous_binomWeight m k).comp
        ((continuous_const.sub continuous_fst).mul (continuous_const.sub continuous_snd)))
  change (∫ p : I × I, F ((p.1 : ℝ), (p.2 : ℝ))) = _
  rw [integral_unitSquare_eq_double hF]
  have hsubX : ∀ y : ℝ,
      (∫ x in (0 : ℝ)..1, F (x, y)) =
        ∫ s in (0 : ℝ)..1, phi (D.place (1 - s, y)) * binomWeight m k (s * (1 - y)) := by
    intro y
    have hcomp := intervalIntegral.integral_comp_sub_left
      (f := fun x : ℝ => F (x, y)) (a := (0 : ℝ)) (b := 1) (1 : ℝ)
    simpa [F] using hcomp.symm
  simp_rw [hsubX]
  have hcompY := intervalIntegral.integral_comp_sub_left
    (f := fun y : ℝ => ∫ s in (0 : ℝ)..1, phi (D.place (1 - s, y)) * binomWeight m k (s * (1 - y)))
    (a := (0 : ℝ)) (b := 1) (1 : ℝ)
  simpa using hcompY.symm

theorem expected_fixedSizeTipLayerSum_succ (D : Diamond) (m k : ℕ)
    {phi : Event → ℝ} (hphi : Continuous phi) :
    (∫ x, fixedSizeTipLayerSum D (m + 1) k phi x ∂D.iidLaw (m + 1)) =
      ((m + 1 : ℕ) : ℝ) * ∫ t in (0 : ℝ)..1, ∫ s in (0 : ℝ)..1,
        phi (D.place (1 - s, 1 - t)) * binomWeight m k (s * t) := by
  rw [← (D.sampleMap_preserving (m + 1)).map_eq,
    integral_map_of_stronglyMeasurable (D.sampleMap_preserving (m + 1)).measurable
      (measurable_fixedSizeTipLayerSum D (m + 1) k hphi).stronglyMeasurable]
  rw [integral_congr_ae (fixedSizeTipLayerSum_sampleMap_ae D (m + 1) k phi)]
  rw [integral_finsetSum _ (fun i _ => integrable_tipNullTerm D k hphi i)]
  have hconst : ∀ i ∈ (Finset.univ : Finset (Fin (m + 1))),
      (∫ ω : Sample (m + 1), tipNullTerm D k phi i ω ∂sampleLaw (m + 1)) =
        ∫ t in (0 : ℝ)..1, ∫ s in (0 : ℝ)..1,
          phi (D.place (1 - s, 1 - t)) * binomWeight m k (s * t) := by
    intro i _
    rw [expected_tipNullTerm_perm D k hphi i]
    exact expected_tipNullTerm_zero D m k hphi
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]

private theorem fixedSizeTipLayerSum_zero (D : Diamond) (k : ℕ) (phi : Event → ℝ)
    (x : Fin 0 → Event) : fixedSizeTipLayerSum D 0 k phi x = 0 := by
  classical
  unfold fixedSizeTipLayerSum
  rw [tipLayerSum_eq_finset_sum]
  simp

private theorem hasSum_poisson_tipWeight (r : ℝ≥0) (k : ℕ) (a : ℝ) :
    HasSum (fun m : ℕ =>
      (Real.exp (-(r : ℝ)) * (r : ℝ) ^ (m + 1) / ((m + 1).factorial : ℝ)) *
        (((m + 1 : ℕ) : ℝ) * binomWeight m k a))
      ((r : ℝ) * (((r : ℝ) * a) ^ k / (k.factorial : ℝ) * Real.exp (-((r : ℝ) * a)))) := by
  let f : ℕ → ℝ := fun m =>
    (Real.exp (-(r : ℝ)) * (r : ℝ) ^ (m + 1) / ((m + 1).factorial : ℝ)) *
      (((m + 1 : ℕ) : ℝ) * binomWeight m k a)
  change HasSum f _
  rw [← hasSum_nat_add_iff' k]
  have hzero : ∑ i ∈ Finset.range k, f i = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    have hlt : ¬ k ≤ i := not_le.mpr (Finset.mem_range.mp hi)
    simp [f, binomWeight, hlt]
  rw [hzero, sub_zero]
  have hexp : HasSum (fun j : ℕ => ((r : ℝ) * (1 - a)) ^ j / (j.factorial : ℝ))
      (Real.exp ((r : ℝ) * (1 - a))) := by
    simpa [Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp ((r : ℝ) * (1 - a))
  have hscaled := hexp.mul_left
    ((r : ℝ) * Real.exp (-(r : ℝ)) * (((r : ℝ) * a) ^ k / (k.factorial : ℝ)))
  have htarget : (r : ℝ) * Real.exp (-(r : ℝ)) * (((r : ℝ) * a) ^ k / (k.factorial : ℝ)) *
      Real.exp ((r : ℝ) * (1 - a)) =
      (r : ℝ) * (((r : ℝ) * a) ^ k / (k.factorial : ℝ) * Real.exp (-((r : ℝ) * a))) := by
    have hexp_mul : Real.exp (-(r : ℝ)) * Real.exp ((r : ℝ) * (1 - a)) =
        Real.exp (-((r : ℝ) * a)) := by
      rw [← Real.exp_add]; congr 1; ring
    calc
      (r : ℝ) * Real.exp (-(r : ℝ)) * (((r : ℝ) * a) ^ k / (k.factorial : ℝ)) *
          Real.exp ((r : ℝ) * (1 - a))
          = (r : ℝ) * (((r : ℝ) * a) ^ k / (k.factorial : ℝ) *
              (Real.exp (-(r : ℝ)) * Real.exp ((r : ℝ) * (1 - a)))) := by ring
      _ = (r : ℝ) * (((r : ℝ) * a) ^ k / (k.factorial : ℝ) * Real.exp (-((r : ℝ) * a))) := by
            rw [hexp_mul]
  rw [htarget] at hscaled
  refine hscaled.congr_fun fun j => ?_
  dsimp [f, binomWeight]
  have hle : k ≤ j + k := Nat.le_add_left k j
  rw [ite_eq_left hle, Nat.add_sub_cancel]
  have hfact : ((j + k + 1).factorial : ℝ) =
      ((j + k + 1 : ℕ) : ℝ) * ((j + k).factorial : ℝ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  have hchoose : (Nat.choose (j + k) k : ℝ) * (k.factorial : ℝ) * (j.factorial : ℝ) =
      ((j + k).factorial : ℝ) := by
    have hnat : Nat.choose (j + k) k * k.factorial * j.factorial = (j + k).factorial := by
      simpa [Nat.add_sub_cancel] using Nat.choose_mul_factorial_mul_factorial hle
    exact_mod_cast hnat
  have hne1 : ((j + k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hnek : (k.factorial : ℝ) ≠ 0 := by positivity
  have hnej : (j.factorial : ℝ) ≠ 0 := by positivity
  have hnejk : ((j + k).factorial : ℝ) ≠ 0 := by positivity
  have hchoose_eq : (Nat.choose (j + k) k : ℝ) =
      ((j + k).factorial : ℝ) / ((k.factorial : ℝ) * (j.factorial : ℝ)) := by
    rw [eq_div_iff (mul_ne_zero hnek hnej)]; linarith [hchoose]
  rw [hfact, hchoose_eq]
  have hpow : (r : ℝ) ^ (j + k + 1) = (r : ℝ) * (r : ℝ) ^ k * (r : ℝ) ^ j := by
    calc
      (r : ℝ) ^ (j + k + 1) = (r : ℝ) ^ (1 + k + j) := by congr 1; omega
      _ = (r : ℝ) * (r : ℝ) ^ k * (r : ℝ) ^ j := by rw [pow_add, pow_add, pow_one]
  rw [hpow, mul_pow, mul_pow]
  field_simp [hne1, hnek, hnej, hnejk]

theorem expected_dalembertianLayerSum (D : Diamond) (r : ℝ≥0) (k : ℕ)
    {phi : Event → ℝ} (hphi : Continuous phi) :
    (∫ ω, dalembertianLayerSum D k phi ω ∂poissonLaw D r) =
      (r : ℝ) * ∫ t in (0 : ℝ)..1, ∫ s in (0 : ℝ)..1,
        phi (D.place (1 - s, 1 - t)) * (((r : ℝ) * (s * t)) ^ k / (k.factorial : ℝ) *
          Real.exp (-((r : ℝ) * (s * t)))) := by
  rw [poissonLaw, PoissonSpatial.spatialLaw,
    integral_prod _ (integrable_dalembertianLayerSum D r k hphi)]
  have hslice : ∀ n : ℕ,
      (∫ x, dalembertianLayerSum D k phi (n, x) ∂PoissonSpatial.placementLaw D.law) =
        ∫ y, fixedSizeTipLayerSum D n k phi y ∂D.iidLaw n := fun n => by
    rw [← (samplePrefix_preserving D n).map_eq,
      integral_map_of_stronglyMeasurable (measurable_samplePrefix n)
        (measurable_fixedSizeTipLayerSum D n k hphi).stronglyMeasurable]
    rfl
  simp_rw [hslice]
  rw [integral_poissonMeasure]
  let g : ℕ → ℝ := fun n =>
    (Real.exp (-(r : ℝ)) * (r : ℝ) ^ n / (n.factorial : ℝ)) *
      (∫ y, fixedSizeTipLayerSum D n k phi y ∂D.iidLaw n)
  have hg_sum : Summable g := by
    have hint : Integrable (fun n : ℕ => ∫ y, fixedSizeTipLayerSum D n k phi y ∂D.iidLaw n)
        (poissonMeasure r) := by
      have h1 := (integrable_dalembertianLayerSum D r k hphi).integral_prod_left
      simpa [poissonLaw, PoissonSpatial.spatialLaw, hslice] using h1
    rw [integrable_poissonMeasure_iff] at hint
    exact Summable.of_norm (by
      refine hint.congr fun n => ?_
      have hc0 : 0 ≤ Real.exp (-(r : ℝ)) * (r : ℝ) ^ n / (n.factorial : ℝ) := by
        have hr0 : (0 : ℝ) ≤ r := r.coe_nonneg
        positivity
      rw [norm_mul, Real.norm_of_nonneg hc0])
  have hg0 : g 0 = 0 := by simp [g, fixedSizeTipLayerSum_zero]
  change (∑' n : ℕ, g n) = _
  rw [hg_sum.tsum_eq_zero_add, hg0, zero_add]
  obtain ⟨M, hM, hbound⟩ := continuous_bound_on_diamond D hphi
  let term : ℕ → I × I → ℝ := fun m p =>
    phi (D.place (1 - (p.1 : ℝ), 1 - (p.2 : ℝ))) *
      ((Real.exp (-(r : ℝ)) * (r : ℝ) ^ (m + 1) / ((m + 1).factorial : ℝ)) *
        (((m + 1 : ℕ) : ℝ) * binomWeight m k ((p.1 : ℝ) * (p.2 : ℝ))))
  have hcont_term : ∀ m : ℕ, Continuous (term m) := fun m => by
    have h1 : Continuous (fun p : I × I => phi (D.place (1 - (p.1 : ℝ), 1 - (p.2 : ℝ)))) :=
      (hphi.comp (continuous_diamond_place D)).comp
        ((continuous_const.sub (continuous_subtypeVal.comp continuous_fst)).prodMk
          (continuous_const.sub (continuous_subtypeVal.comp continuous_snd)))
    have h2 : Continuous (fun p : I × I => binomWeight m k ((p.1 : ℝ) * (p.2 : ℝ))) :=
      (continuous_binomWeight m k).comp
        ((continuous_subtypeVal.comp continuous_fst).mul
          (continuous_subtypeVal.comp continuous_snd))
    exact h1.mul (continuous_const.mul (continuous_const.mul h2))
  have hint_term : ∀ m : ℕ, Integrable (term m) (volume : Measure (I × I)) := fun m =>
    (hcont_term m).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hterm_eq : ∀ m : ℕ, (∫ p : I × I, term m p) = g (m + 1) := by
    intro m
    let F : ℝ × ℝ → ℝ := fun p =>
      phi (D.place (1 - p.1, 1 - p.2)) *
        ((Real.exp (-(r : ℝ)) * (r : ℝ) ^ (m + 1) / ((m + 1).factorial : ℝ)) *
          (((m + 1 : ℕ) : ℝ) * binomWeight m k (p.1 * p.2)))
    have hF : Continuous F :=
      ((hphi.comp (continuous_diamond_place D)).comp
        ((continuous_const.sub continuous_fst).prodMk (continuous_const.sub continuous_snd))).mul
        (continuous_const.mul (continuous_const.mul
          ((continuous_binomWeight m k).comp (continuous_fst.mul continuous_snd))))
    change (∫ p : I × I, F ((p.1 : ℝ), (p.2 : ℝ))) = _
    rw [integral_unitSquare_eq_double hF]
    dsimp [g]
    rw [expected_fixedSizeTipLayerSum_succ D m k hphi]
    have hinner : ∀ t : ℝ,
        (∫ s in (0 : ℝ)..1, F (s, t)) =
          (Real.exp (-(r : ℝ)) * (r : ℝ) ^ (m + 1) / ((m + 1).factorial : ℝ)) *
            (((m + 1 : ℕ) : ℝ) *
              ∫ s in (0 : ℝ)..1, phi (D.place (1 - s, 1 - t)) * binomWeight m k (s * t)) := by
      intro t
      have heq : (fun s : ℝ => F (s, t)) = fun s =>
          ((Real.exp (-(r : ℝ)) * (r : ℝ) ^ (m + 1) / ((m + 1).factorial : ℝ)) *
            ((m + 1 : ℕ) : ℝ)) *
          (phi (D.place (1 - s, 1 - t)) * binomWeight m k (s * t)) := by
        ext s; dsimp [F]; ring
      rw [heq, intervalIntegral.integral_const_mul, mul_assoc]
    simp_rw [hinner]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  have hbound_int : ∀ m : ℕ, (∫ p : I × I, ‖term m p‖) ≤
      M * (r : ℝ) * (Real.exp (-(r : ℝ)) * (r : ℝ) ^ m / (m.factorial : ℝ)) := by
    intro m
    have hle : ∀ p : I × I, ‖term m p‖ ≤
        M * (r : ℝ) * (Real.exp (-(r : ℝ)) * (r : ℝ) ^ m / (m.factorial : ℝ)) := by
      intro p
      have h10 : 0 ≤ (p.1 : ℝ) := p.1.property.1
      have h11 : (p.1 : ℝ) ≤ 1 := p.1.property.2
      have h20 : 0 ≤ (p.2 : ℝ) := p.2.property.1
      have h21 : (p.2 : ℝ) ≤ 1 := p.2.property.2
      have ha0 : 0 ≤ (p.1 : ℝ) * (p.2 : ℝ) := mul_nonneg h10 h20
      have ha1 : (p.1 : ℝ) * (p.2 : ℝ) ≤ 1 := by nlinarith
      have hbw0 : 0 ≤ binomWeight m k ((p.1 : ℝ) * (p.2 : ℝ)) := binomWeight_nonneg ha0 ha1
      have hbw1 : binomWeight m k ((p.1 : ℝ) * (p.2 : ℝ)) ≤ 1 := binomWeight_le_one ha0 ha1
      have hmem : D.place (1 - (p.1 : ℝ), 1 - (p.2 : ℝ)) ∈ D.region := by
        have hsub : (1 - (p.1 : ℝ), 1 - (p.2 : ℝ)) ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 := by
          constructor <;> constructor <;> linarith
        rw [← D.preimage_region] at hsub
        exact Set.mem_preimage.mp hsub
      have hphi_le : |phi (D.place (1 - (p.1 : ℝ), 1 - (p.2 : ℝ)))| ≤ M := by
        simpa [Real.norm_eq_abs] using hbound _ hmem
      have hcoef : (Real.exp (-(r : ℝ)) * (r : ℝ) ^ (m + 1) / ((m + 1).factorial : ℝ)) *
          ((m + 1 : ℕ) : ℝ) =
          (r : ℝ) * (Real.exp (-(r : ℝ)) * (r : ℝ) ^ m / (m.factorial : ℝ)) := by
        have hfact : ((m + 1).factorial : ℝ) = ((m + 1 : ℕ) : ℝ) * (m.factorial : ℝ) := by
          rw [Nat.factorial_succ]; push_cast; ring
        have hne1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        have hnem : (m.factorial : ℝ) ≠ 0 := by positivity
        rw [hfact, pow_succ]
        field_simp [hne1, hnem]
      dsimp [term]
      rw [abs_mul]
      have hc0 : 0 ≤ (r : ℝ) * (Real.exp (-(r : ℝ)) * (r : ℝ) ^ m / (m.factorial : ℝ)) := by
        have hr0 : (0 : ℝ) ≤ r := r.coe_nonneg
        positivity
      have hrhs_eq :
          (Real.exp (-(r : ℝ)) * (r : ℝ) ^ (m + 1) / ((m + 1).factorial : ℝ)) *
            (((m + 1 : ℕ) : ℝ) * binomWeight m k ((p.1 : ℝ) * (p.2 : ℝ))) =
          ((r : ℝ) * (Real.exp (-(r : ℝ)) * (r : ℝ) ^ m / (m.factorial : ℝ))) *
            binomWeight m k ((p.1 : ℝ) * (p.2 : ℝ)) := by
        rw [← hcoef]; ring
      rw [hrhs_eq, abs_of_nonneg (mul_nonneg hc0 hbw0)]
      have hle2 : ((r : ℝ) * (Real.exp (-(r : ℝ)) * (r : ℝ) ^ m / (m.factorial : ℝ))) *
          binomWeight m k ((p.1 : ℝ) * (p.2 : ℝ)) ≤
          (r : ℝ) * (Real.exp (-(r : ℝ)) * (r : ℝ) ^ m / (m.factorial : ℝ)) := by nlinarith
      calc
        |phi (D.place (1 - (p.1 : ℝ), 1 - (p.2 : ℝ)))| *
            ((r : ℝ) * (Real.exp (-(r : ℝ)) * (r : ℝ) ^ m / (m.factorial : ℝ)) *
              binomWeight m k ((p.1 : ℝ) * (p.2 : ℝ)))
            ≤ M * ((r : ℝ) * (Real.exp (-(r : ℝ)) * (r : ℝ) ^ m / (m.factorial : ℝ))) :=
          mul_le_mul hphi_le hle2 (mul_nonneg hc0 hbw0) hM
        _ = M * (r : ℝ) * (Real.exp (-(r : ℝ)) * (r : ℝ) ^ m / (m.factorial : ℝ)) := by ring
    calc
      (∫ p : I × I, ‖term m p‖) ≤
          ∫ _ : I × I, M * (r : ℝ) * (Real.exp (-(r : ℝ)) * (r : ℝ) ^ m / (m.factorial : ℝ)) :=
        integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _)
          (integrable_const _) (Filter.Eventually.of_forall hle)
      _ = M * (r : ℝ) * (Real.exp (-(r : ℝ)) * (r : ℝ) ^ m / (m.factorial : ℝ)) := by
        simp [integral_const]
  have hsumb : Summable (fun m : ℕ =>
      M * (r : ℝ) * (Real.exp (-(r : ℝ)) * (r : ℝ) ^ m / (m.factorial : ℝ))) := by
    have hexp : Summable (fun m : ℕ => (r : ℝ) ^ m / (m.factorial : ℝ)) :=
      (NormedSpace.expSeries_div_hasSum_exp (r : ℝ)).summable
    refine (hexp.mul_left (M * (r : ℝ) * Real.exp (-(r : ℝ)))).congr fun m => ?_
    ring
  have hsum_norm : Summable (fun m : ℕ => ∫ p : I × I, ‖term m p‖) :=
    Summable.of_nonneg_of_le (fun m => integral_nonneg fun _ => norm_nonneg _) hbound_int hsumb
  have hswap := (hasSum_integral_of_summable_integral_norm hint_term hsum_norm).tsum_eq
  simp_rw [← hterm_eq]
  rw [hswap]
  have htsum_pt : ∀ p : I × I,
      (∑' m : ℕ, term m p) =
        (r : ℝ) * (phi (D.place (1 - (p.1 : ℝ), 1 - (p.2 : ℝ))) *
          (((r : ℝ) * ((p.1 : ℝ) * (p.2 : ℝ))) ^ k / (k.factorial : ℝ) *
            Real.exp (-((r : ℝ) * ((p.1 : ℝ) * (p.2 : ℝ)))))) := by
    intro p
    have hhs := (hasSum_poisson_tipWeight r k ((p.1 : ℝ) * (p.2 : ℝ))).mul_left
      (phi (D.place (1 - (p.1 : ℝ), 1 - (p.2 : ℝ))))
    rw [hhs.tsum_eq]
    ring
  simp_rw [htsum_pt]
  let G : ℝ × ℝ → ℝ := fun p =>
    phi (D.place (1 - p.1, 1 - p.2)) *
      (((r : ℝ) * (p.1 * p.2)) ^ k / (k.factorial : ℝ) * Real.exp (-((r : ℝ) * (p.1 * p.2))))
  have hG : Continuous G :=
    ((hphi.comp (continuous_diamond_place D)).comp
      ((continuous_const.sub continuous_fst).prodMk (continuous_const.sub continuous_snd))).mul
      (by fun_prop)
  rw [integral_const_mul]
  exact congrArg ((r : ℝ) * ·) (integral_unitSquare_eq_double hG)

theorem expected_discreteDAlembertian2d_integral (D : Diamond) (density : ℝ≥0)
    {phi : Event → ℝ} (hphi : Continuous phi) :
    let r : ℝ := (density : ℝ) * (volume : Measure Event).real D.region
    (∫ ω, discreteDAlembertian2d D density phi ω ∂poissonLaw D (intensity D density)) =
      2 * (density : ℝ) * (-phi D.future + 2 * r *
        ∫ t in (0 : ℝ)..1, ∫ s in (0 : ℝ)..1,
          phi (D.place (1 - s, 1 - t)) * bdsExpKernel (r * s * t)) := by
  dsimp only
  set rNN : ℝ≥0 := intensity D density
  have hr_eq : (rNN : ℝ) = (density : ℝ) * (volume : Measure Event).real D.region := rfl
  rw [← hr_eq]
  unfold discreteDAlembertian2d
  have h0 := (integrable_dalembertianLayerSum D rNN 0 hphi).const_mul 2
  have h1 := (integrable_dalembertianLayerSum D rNN 1 hphi).const_mul 4
  have h2 := (integrable_dalembertianLayerSum D rNN 2 hphi).const_mul 2
  have hc := integrable_const (μ := poissonLaw D rNN) (-phi D.future)
  have h01 : Integrable (fun ω => -phi D.future + 2 * dalembertianLayerSum D 0 phi ω)
      (poissonLaw D rNN) := hc.add h0
  have h012 : Integrable (fun ω =>
      -phi D.future + 2 * dalembertianLayerSum D 0 phi ω - 4 * dalembertianLayerSum D 1 phi ω)
      (poissonLaw D rNN) := h01.sub h1
  rw [integral_const_mul, integral_add h012 h2, integral_sub h01 h1, integral_add hc h0,
    integral_const, probReal_univ, one_smul,
    integral_const_mul, integral_const_mul, integral_const_mul,
    expected_dalembertianLayerSum D rNN 0 hphi,
    expected_dalembertianLayerSum D rNN 1 hphi,
    expected_dalembertianLayerSum D rNN 2 hphi]
  congr 1
  have hcont_k : ∀ k : ℕ, Continuous (fun p : ℝ × ℝ =>
      phi (D.place (1 - p.2, 1 - p.1)) *
        (((rNN : ℝ) * (p.2 * p.1)) ^ k / (k.factorial : ℝ) *
          Real.exp (-((rNN : ℝ) * (p.2 * p.1))))) := fun k =>
    ((hphi.comp (continuous_diamond_place D)).comp
      ((continuous_const.sub continuous_snd).prodMk (continuous_const.sub continuous_fst))).mul
      (by fun_prop)
  have hcont_out : ∀ k : ℕ, Continuous (fun t : ℝ =>
      ∫ s in (0 : ℝ)..1, phi (D.place (1 - s, 1 - t)) *
        (((rNN : ℝ) * (s * t)) ^ k / (k.factorial : ℝ) *
          Real.exp (-((rNN : ℝ) * (s * t))))) := fun k =>
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (hcont_k k) 0 1
  have hi0 := ((hcont_out 0).intervalIntegrable (μ := volume) 0 1).const_mul (2 * (rNN : ℝ))
  have hi1 := ((hcont_out 1).intervalIntegrable (μ := volume) 0 1).const_mul (4 * (rNN : ℝ))
  have hi2 := ((hcont_out 2).intervalIntegrable (μ := volume) 0 1).const_mul (2 * (rNN : ℝ))
  have hcomb :
      2 * ((rNN : ℝ) * ∫ t in (0 : ℝ)..1, ∫ s in (0 : ℝ)..1,
        phi (D.place (1 - s, 1 - t)) *
          (((rNN : ℝ) * (s * t)) ^ 0 / ((0 : ℕ).factorial : ℝ) *
            Real.exp (-((rNN : ℝ) * (s * t))))) -
      4 * ((rNN : ℝ) * ∫ t in (0 : ℝ)..1, ∫ s in (0 : ℝ)..1,
        phi (D.place (1 - s, 1 - t)) *
          (((rNN : ℝ) * (s * t)) ^ 1 / ((1 : ℕ).factorial : ℝ) *
            Real.exp (-((rNN : ℝ) * (s * t))))) +
      2 * ((rNN : ℝ) * ∫ t in (0 : ℝ)..1, ∫ s in (0 : ℝ)..1,
        phi (D.place (1 - s, 1 - t)) *
          (((rNN : ℝ) * (s * t)) ^ 2 / ((2 : ℕ).factorial : ℝ) *
            Real.exp (-((rNN : ℝ) * (s * t))))) =
      2 * (rNN : ℝ) * ∫ t in (0 : ℝ)..1, ∫ s in (0 : ℝ)..1,
        phi (D.place (1 - s, 1 - t)) * bdsExpKernel ((rNN : ℝ) * s * t) := by
    rw [← mul_assoc, ← mul_assoc, ← mul_assoc,
      ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub hi0 hi1,
      ← intervalIntegral.integral_add (hi0.sub hi1) hi2]
    apply intervalIntegral.integral_congr
    intro t _
    dsimp only
    have hcs : ∀ k : ℕ, Continuous (fun s : ℝ =>
        phi (D.place (1 - s, 1 - t)) *
          (((rNN : ℝ) * (s * t)) ^ k / (k.factorial : ℝ) *
            Real.exp (-((rNN : ℝ) * (s * t))))) := fun k =>
      ((hphi.comp (continuous_diamond_place D)).comp
        ((continuous_const.sub continuous_id).prodMk continuous_const)).mul (by fun_prop)
    have hs0 := ((hcs 0).intervalIntegrable (μ := volume) 0 1).const_mul (2 * (rNN : ℝ))
    have hs1 := ((hcs 1).intervalIntegrable (μ := volume) 0 1).const_mul (4 * (rNN : ℝ))
    have hs2 := ((hcs 2).intervalIntegrable (μ := volume) 0 1).const_mul (2 * (rNN : ℝ))
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub hs0 hs1,
      ← intervalIntegral.integral_add (hs0.sub hs1) hs2]
    apply intervalIntegral.integral_congr
    intro s _
    dsimp only
    unfold bdsExpKernel
    have hfac2 : ((2 : ℕ).factorial : ℝ) = 2 := by norm_num
    rw [hfac2]
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_mul, pow_one,
      Nat.factorial_one]
    have harg : (rNN : ℝ) * (s * t) = (rNN : ℝ) * s * t := by ring
    rw [harg]
    ring
  linarith

set_option genInjectivity false in
set_option genSizeOf false in
structure DiamondTestField (D : Diamond) where
  phi : Event → ℝ
  phi_cont : Continuous phi
  ft : ℝ → ℝ → ℝ
  fst : ℝ → ℝ → ℝ
  fsst : ℝ → ℝ → ℝ
  fsstt : ℝ → ℝ → ℝ
  ft_cont : Continuous (Function.uncurry ft)
  fst_cont : Continuous (Function.uncurry fst)
  fsst_cont : Continuous (Function.uncurry fsst)
  fsstt_cont : Continuous (Function.uncurry fsstt)
  hasDerivAt_t : ∀ s t : ℝ,
    HasDerivAt (fun τ => phi (D.place (1 - s, 1 - τ))) (ft s t) t
  hasDerivAt_st : ∀ s t : ℝ, HasDerivAt (fun u => ft u t) (fst s t) s
  hasDerivAt_sst : ∀ s t : ℝ, HasDerivAt (fun u => fst u t) (fsst s t) s
  hasDerivAt_sstt : ∀ s t : ℝ, HasDerivAt (fun τ => fsst s τ) (fsstt s t) t
  vanish_past_t : ∀ s : ℝ, phi (D.place (1 - s, 0)) = 0
  vanish_past_s : ∀ t : ℝ, ft 1 t = 0
  vanish_past_st : ∀ t : ℝ, fst 1 t = 0

def DiamondTestField.boxAtTip {D : Diamond} (F : DiamondTestField D) : ℝ :=
  -(2 / (volume : Measure Event).real D.region) * F.fst 0 0

private theorem hasDerivAt_kerM_s (r s t : ℝ) :
    HasDerivAt (fun u => (r * u * t - 1) * Real.exp (-(r * u * t)))
      (r * t * (2 - r * s * t) * Real.exp (-(r * s * t))) s := by
  have h1 := (((hasDerivAt_id' s).const_mul r).mul_const t).fun_sub (hasDerivAt_const s (1 : ℝ))
  have h2 := ((((hasDerivAt_id' s).const_mul r).mul_const t).fun_neg).exp
  refine (h1.fun_mul h2).congr_deriv ?_
  ring

private theorem hasDerivAt_kerMs_t (r s t : ℝ) :
    HasDerivAt (fun τ => r * τ * (2 - r * s * τ) * Real.exp (-(r * s * τ)))
      (2 * r * bdsExpKernel (r * s * t)) t := by
  have h1 := (hasDerivAt_id' t).const_mul r
  have h2 := (hasDerivAt_const t (2 : ℝ)).fun_sub ((hasDerivAt_id' t).const_mul (r * s))
  have h3 := (((hasDerivAt_id' t).const_mul (r * s)).fun_neg).exp
  have h12 : HasDerivAt (fun τ => r * τ * (2 - r * s * τ)) _ t := h1.fun_mul h2
  refine (h12.fun_mul h3).congr_deriv ?_
  unfold bdsExpKernel
  ring

private theorem hasDerivAt_kerN_s (r s t : ℝ) :
    HasDerivAt (fun u => -(r * u * Real.exp (-(r * u * t))))
      (r * (r * s * t - 1) * Real.exp (-(r * s * t))) s := by
  have h1 := (hasDerivAt_id' s).const_mul r
  have h2 := ((((hasDerivAt_id' s).const_mul r).mul_const t).fun_neg).exp
  refine (h1.fun_mul h2).fun_neg.congr_deriv ?_
  ring

private theorem swap_unitSquare_double {H : ℝ × ℝ → ℝ} (hH : Continuous H) :
    (∫ t in (0 : ℝ)..1, ∫ s in (0 : ℝ)..1, H (s, t)) =
      ∫ s in (0 : ℝ)..1, ∫ t in (0 : ℝ)..1, H (s, t) := by
  rw [← integral_unitSquare_eq_double hH]
  have hint : Integrable (fun p : I × I => H ((p.1 : ℝ), (p.2 : ℝ)))
      ((volume : Measure I).prod (volume : Measure I)) :=
    (hH.comp ((continuous_subtypeVal.comp continuous_fst).prodMk
      (continuous_subtypeVal.comp continuous_snd))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [Measure.volume_eq_prod, integral_prod _ hint]
  have hinner : ∀ s : I,
      (∫ t : I, H ((s : ℝ), (t : ℝ))) = ∫ t in (0 : ℝ)..1, H ((s : ℝ), t) := fun s =>
    integral_unitInterval_eq (fun t => H ((s : ℝ), t))
  simp_rw [hinner]
  exact integral_unitInterval_eq (fun s => ∫ t in (0 : ℝ)..1, H (s, t))

private theorem dalembertian_ibp_core (D : Diamond) (F : DiamondTestField D) (r : ℝ) :
    -F.phi D.future + 2 * r *
        (∫ t in (0 : ℝ)..1, ∫ s in (0 : ℝ)..1,
          F.phi (D.place (1 - s, 1 - t)) * bdsExpKernel (r * s * t)) =
      ∫ t in (0 : ℝ)..1, ∫ s in (0 : ℝ)..1,
        F.fst s t * ((r * s * t - 1) * Real.exp (-(r * s * t))) := by
  have hpull :
      2 * r * (∫ t in (0 : ℝ)..1, ∫ s in (0 : ℝ)..1,
        F.phi (D.place (1 - s, 1 - t)) * bdsExpKernel (r * s * t)) =
      ∫ t in (0 : ℝ)..1, ∫ s in (0 : ℝ)..1,
        F.phi (D.place (1 - s, 1 - t)) * (2 * r * bdsExpKernel (r * s * t)) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro t _
    dsimp only
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro s _
    ring
  have hH1 : Continuous (fun p : ℝ × ℝ =>
      F.phi (D.place (1 - p.1, 1 - p.2)) * (2 * r * bdsExpKernel (r * p.1 * p.2))) :=
    ((F.phi_cont.comp (continuous_diamond_place D)).comp
      ((continuous_const.sub continuous_fst).prodMk (continuous_const.sub continuous_snd))).mul
      (continuous_const.mul (continuous_bdsExpKernel.comp
        ((continuous_const.mul continuous_fst).mul continuous_snd)))
  have hibp1 : ∀ s : ℝ,
      (∫ t in (0 : ℝ)..1,
        F.phi (D.place (1 - s, 1 - t)) * (2 * r * bdsExpKernel (r * s * t))) =
      -(∫ t in (0 : ℝ)..1,
        F.ft s t * (r * t * (2 - r * s * t) * Real.exp (-(r * s * t)))) := by
    intro s
    have hd : ∀ t : ℝ,
        HasDerivAt (fun τ =>
          F.phi (D.place (1 - s, 1 - τ)) * (r * τ * (2 - r * s * τ) * Real.exp (-(r * s * τ))))
        (F.ft s t * (r * t * (2 - r * s * t) * Real.exp (-(r * s * t))) +
          F.phi (D.place (1 - s, 1 - t)) * (2 * r * bdsExpKernel (r * s * t))) t := fun t =>
      (F.hasDerivAt_t s t).fun_mul (hasDerivAt_kerMs_t r s t)
    have hc1 : Continuous (fun t : ℝ =>
        F.ft s t * (r * t * (2 - r * s * t) * Real.exp (-(r * s * t)))) :=
      (F.ft_cont.comp (continuous_const.prodMk continuous_id)).mul (by fun_prop)
    have hc2 : Continuous (fun t : ℝ =>
        F.phi (D.place (1 - s, 1 - t)) * (2 * r * bdsExpKernel (r * s * t))) :=
      ((F.phi_cont.comp (continuous_diamond_place D)).comp
        (continuous_const.prodMk (continuous_const.sub continuous_id))).mul
        (continuous_const.mul (continuous_bdsExpKernel.comp
          ((continuous_const.mul continuous_const).mul continuous_id)))
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ => hd t) ((hc1.add hc2).intervalIntegrable (μ := volume) 0 1)
    rw [intervalIntegral.integral_add (hc1.intervalIntegrable (μ := volume) 0 1)
      (hc2.intervalIntegrable (μ := volume) 0 1)] at hftc
    simp only [sub_self, F.vanish_past_t s, zero_mul, mul_zero, sub_zero] at hftc
    linarith
  have hH2 : Continuous (fun p : ℝ × ℝ =>
      F.ft p.1 p.2 * (r * p.2 * (2 - r * p.1 * p.2) * Real.exp (-(r * p.1 * p.2)))) :=
    F.ft_cont.mul (by fun_prop)
  have hibp2 : ∀ t : ℝ,
      -(∫ s in (0 : ℝ)..1,
        F.ft s t * (r * t * (2 - r * s * t) * Real.exp (-(r * s * t)))) =
      -(F.ft 0 t) + ∫ s in (0 : ℝ)..1,
        F.fst s t * ((r * s * t - 1) * Real.exp (-(r * s * t))) := by
    intro t
    have hd : ∀ s : ℝ,
        HasDerivAt (fun u => F.ft u t * ((r * u * t - 1) * Real.exp (-(r * u * t))))
        (F.fst s t * ((r * s * t - 1) * Real.exp (-(r * s * t))) +
          F.ft s t * (r * t * (2 - r * s * t) * Real.exp (-(r * s * t)))) s := fun s =>
      (F.hasDerivAt_st s t).fun_mul (hasDerivAt_kerM_s r s t)
    have hc1 : Continuous (fun s : ℝ =>
        F.fst s t * ((r * s * t - 1) * Real.exp (-(r * s * t)))) :=
      (F.fst_cont.comp (continuous_id.prodMk continuous_const)).mul (by fun_prop)
    have hc2 : Continuous (fun s : ℝ =>
        F.ft s t * (r * t * (2 - r * s * t) * Real.exp (-(r * s * t)))) :=
      (F.ft_cont.comp (continuous_id.prodMk continuous_const)).mul (by fun_prop)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s _ => hd s) ((hc1.add hc2).intervalIntegrable (μ := volume) 0 1)
    rw [intervalIntegral.integral_add (hc1.intervalIntegrable (μ := volume) 0 1)
      (hc2.intervalIntegrable (μ := volume) 0 1)] at hftc
    simp only [F.vanish_past_s t, zero_mul, mul_zero, zero_sub, neg_zero, Real.exp_zero,
      mul_one] at hftc
    linarith
  rw [hpull, swap_unitSquare_double hH1]
  simp_rw [hibp1]
  rw [intervalIntegral.integral_neg, ← swap_unitSquare_double hH2, ← intervalIntegral.integral_neg]
  simp_rw [hibp2]
  have hft0_cont : Continuous (fun t : ℝ => -(F.ft 0 t)) :=
    (F.ft_cont.comp (continuous_const.prodMk continuous_id)).neg
  have hfst_cont : Continuous (fun t : ℝ =>
      ∫ s in (0 : ℝ)..1, F.fst s t * ((r * s * t - 1) * Real.exp (-(r * s * t)))) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      ((F.fst_cont.comp (continuous_snd.prodMk continuous_fst)).mul (by fun_prop)) 0 1
  rw [intervalIntegral.integral_add (hft0_cont.intervalIntegrable (μ := volume) 0 1)
    (hfst_cont.intervalIntegrable (μ := volume) 0 1)]
  have hcancel : (∫ t in (0 : ℝ)..1, -(F.ft 0 t)) = F.phi D.future := by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ => F.hasDerivAt_t 0 t)
      ((F.ft_cont.comp (continuous_const.prodMk continuous_id)).intervalIntegrable
        (μ := volume) 0 1)
    have h0 : F.phi (D.place (1, 0)) = 0 := by simpa using F.vanish_past_t 0
    rw [intervalIntegral.integral_neg, hftc]
    simp only [sub_zero, sub_self, h0, D.place_one]
    ring
  rw [hcancel]
  ring

private theorem dalembertian_ibp_third_inner (D : Diamond) (F : DiamondTestField D) (r t : ℝ) :
    (∫ s in (0 : ℝ)..1, F.fst s t * (r * (r * s * t - 1) * Real.exp (-(r * s * t)))) =
      ∫ s in (0 : ℝ)..1, F.fsst s t * (r * s * Real.exp (-(r * s * t))) := by
  have hd : ∀ s : ℝ,
      HasDerivAt (fun u => F.fst u t * (-(r * u * Real.exp (-(r * u * t)))))
      (F.fsst s t * (-(r * s * Real.exp (-(r * s * t)))) +
        F.fst s t * (r * (r * s * t - 1) * Real.exp (-(r * s * t)))) s := fun s =>
    (F.hasDerivAt_sst s t).fun_mul (hasDerivAt_kerN_s r s t)
  have hexp_s : Continuous (fun s : ℝ => Real.exp (-(r * s * t))) :=
    Real.continuous_exp.comp (((continuous_const.mul continuous_id).mul continuous_const).neg)
  have hc1 : Continuous (fun s : ℝ => F.fsst s t * (-(r * s * Real.exp (-(r * s * t))))) :=
    (F.fsst_cont.comp (continuous_id.prodMk continuous_const)).mul
      (((continuous_const.mul continuous_id).mul hexp_s).neg)
  have hc2 : Continuous (fun s : ℝ =>
      F.fst s t * (r * (r * s * t - 1) * Real.exp (-(r * s * t)))) :=
    (F.fst_cont.comp (continuous_id.prodMk continuous_const)).mul
      ((continuous_const.mul
        (((continuous_const.mul continuous_id).mul continuous_const).sub continuous_const)).mul
        hexp_s)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ => hd s) ((hc1.add hc2).intervalIntegrable (μ := volume) 0 1)
  rw [intervalIntegral.integral_add (hc1.intervalIntegrable (μ := volume) 0 1)
    (hc2.intervalIntegrable (μ := volume) 0 1)] at hftc
  simp only [F.vanish_past_st t, zero_mul, mul_zero, neg_zero, sub_self] at hftc
  have hneg : (∫ s in (0 : ℝ)..1, F.fsst s t * (-(r * s * Real.exp (-(r * s * t))))) =
      -(∫ s in (0 : ℝ)..1, F.fsst s t * (r * s * Real.exp (-(r * s * t)))) := by
    simp_rw [mul_neg, intervalIntegral.integral_neg]
  linarith

private theorem dalembertian_ibp_third (D : Diamond) (F : DiamondTestField D) (r : ℝ) :
    r * (∫ t in (0 : ℝ)..1, ∫ s in (0 : ℝ)..1,
        F.fst s t * ((r * s * t - 1) * Real.exp (-(r * s * t)))) =
      ∫ s in (0 : ℝ)..1, ∫ t in (0 : ℝ)..1,
        F.fsst s t * (r * s * Real.exp (-(r * s * t))) := by
  have hpull :
      r * (∫ t in (0 : ℝ)..1, ∫ s in (0 : ℝ)..1,
        F.fst s t * ((r * s * t - 1) * Real.exp (-(r * s * t)))) =
      ∫ t in (0 : ℝ)..1, ∫ s in (0 : ℝ)..1,
        F.fst s t * (r * (r * s * t - 1) * Real.exp (-(r * s * t))) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro t _
    dsimp only
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro s _
    ring
  rw [hpull]
  simp_rw [dalembertian_ibp_third_inner D F r]
  have hH3 : Continuous (fun p : ℝ × ℝ =>
      F.fsst p.1 p.2 * (r * p.1 * Real.exp (-(r * p.1 * p.2)))) :=
    F.fsst_cont.mul ((continuous_const.mul continuous_fst).mul
      (Real.continuous_exp.comp (((continuous_const.mul continuous_fst).mul continuous_snd).neg)))
  have hswap := swap_unitSquare_double hH3
  exact hswap

theorem expected_discreteDAlembertian2d_ibp (D : Diamond) (F : DiamondTestField D)
    (density : ℝ≥0) :
    (volume : Measure Event).real D.region *
        (∫ ω, discreteDAlembertian2d D density F.phi ω ∂poissonLaw D (intensity D density)) =
      2 * ∫ s in (0 : ℝ)..1, ∫ t in (0 : ℝ)..1,
        F.fsst s t *
          (((density : ℝ) * (volume : Measure Event).real D.region) * s *
            Real.exp (-(((density : ℝ) * (volume : Measure Event).real D.region) * s * t))) := by
  have h1 := expected_discreteDAlembertian2d_integral D density F.phi_cont
  dsimp only at h1
  have h2 := dalembertian_ibp_core D F ((density : ℝ) * (volume : Measure Event).real D.region)
  have h3 := dalembertian_ibp_third D F ((density : ℝ) * (volume : Measure Event).real D.region)
  rw [h1, h2]
  calc
    (volume : Measure Event).real D.region *
        (2 * (density : ℝ) *
          ∫ t in (0 : ℝ)..1, ∫ s in (0 : ℝ)..1,
            F.fst s t *
              ((((density : ℝ) * (volume : Measure Event).real D.region) * s * t - 1) *
                Real.exp (-(((density : ℝ) * (volume : Measure Event).real D.region) * s * t))))
        = 2 * (((density : ℝ) * (volume : Measure Event).real D.region) *
          ∫ t in (0 : ℝ)..1, ∫ s in (0 : ℝ)..1,
            F.fst s t *
              ((((density : ℝ) * (volume : Measure Event).real D.region) * s * t - 1) *
                Real.exp
                  (-(((density : ℝ) * (volume : Measure Event).real D.region) * s * t)))) := by
          ring
    _ = 2 * ∫ s in (0 : ℝ)..1, ∫ t in (0 : ℝ)..1,
          F.fsst s t *
            (((density : ℝ) * (volume : Measure Event).real D.region) * s *
              Real.exp (-(((density : ℝ) * (volume : Measure Event).real D.region) * s * t))) := by
          rw [h3]

private theorem integral_exp_linear (a : ℝ) :
    (∫ t in (0 : ℝ)..1, a * Real.exp (-(a * t))) = 1 - Real.exp (-a) := by
  have hd : ∀ t : ℝ, HasDerivAt (fun τ => -Real.exp (-(a * τ))) (a * Real.exp (-(a * t))) t := by
    intro t
    have h := (((hasDerivAt_id' t).const_mul a).fun_neg).exp.fun_neg
    refine h.congr_deriv ?_
    ring
  have hcont : Continuous (fun t : ℝ => a * Real.exp (-(a * t))) := by fun_prop
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => hd t) (hcont.intervalIntegrable (μ := volume) 0 1)
  rw [hftc]
  simp
  ring

private theorem integral_t_exp_linear_le (a : ℝ) (ha : 0 < a) :
    (∫ t in (0 : ℝ)..1, t * (a * Real.exp (-(a * t)))) ≤ 1 / a := by
  have hd : ∀ t : ℝ,
      HasDerivAt (fun τ => -((a * τ + 1) / a) * Real.exp (-(a * τ)))
        (t * (a * Real.exp (-(a * t)))) t := by
    intro t
    have h1 := ((((hasDerivAt_id' t).const_mul a).fun_add
      (hasDerivAt_const t (1 : ℝ))).div_const a).fun_neg
    have h2 := (((hasDerivAt_id' t).const_mul a).fun_neg).exp
    refine (h1.fun_mul h2).congr_deriv ?_
    field_simp [ha.ne']
    ring
  have hcont : Continuous (fun t : ℝ => t * (a * Real.exp (-(a * t)))) := by fun_prop
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => hd t) (hcont.intervalIntegrable (μ := volume) 0 1)
  rw [hftc]
  simp only [mul_one, mul_zero, zero_add, neg_zero, Real.exp_zero]
  have hpos : 0 < ((a + 1) / a) * Real.exp (-a) := by
    have := Real.exp_pos (-a)
    positivity
  linarith

private theorem dalembertian_tail_integral_bound (D : Diamond) (F : DiamondTestField D)
    {M₂ r : ℝ} (hM₂0 : 0 ≤ M₂) (hr1 : 1 ≤ r)
    (hdiff_bound : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      |F.fsst s t - F.fsst s 0| ≤ M₂ * t) :
    Real.sqrt r * |∫ s in (0 : ℝ)..1, ∫ t in (0 : ℝ)..1,
      (F.fsst s t - F.fsst s 0) * (r * s * Real.exp (-(r * s * t)))| ≤
    2 * M₂ := by
  have hr_pos : 0 < r := lt_of_lt_of_le zero_lt_one hr1
  have hcC : Continuous (fun s : ℝ =>
      ∫ t in (0 : ℝ)..1, (F.fsst s t - F.fsst s 0) * (r * s * Real.exp (-(r * s * t)))) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      ((F.fsst_cont.sub (F.fsst_cont.comp
        (continuous_fst.prodMk (continuous_const (y := (0 : ℝ)))))).mul (by fun_prop)) 0 1
  set δ : ℝ := 1 / Real.sqrt r
  have hsq_pos : 0 < Real.sqrt r := Real.sqrt_pos.mpr hr_pos
  have hsq_ge1 : 1 ≤ Real.sqrt r := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hr1
  have hδ0 : 0 ≤ δ := by positivity
  have hδ1 : δ ≤ 1 := by
    dsimp [δ]; rw [div_le_one hsq_pos]; exact hsq_ge1
  have hpt : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      |∫ t in (0 : ℝ)..1,
        (F.fsst s t - F.fsst s 0) * (r * s * Real.exp (-(r * s * t)))| ≤
      M₂ * min 1 (1 / (r * s)) := by
    intro s hs
    have hpt1 : |∫ t in (0 : ℝ)..1,
        (F.fsst s t - F.fsst s 0) * (r * s * Real.exp (-(r * s * t)))| ≤
        ∫ t in (0 : ℝ)..1, M₂ * (t * (r * s * Real.exp (-(r * s * t)))) := by
      have hc_in : Continuous (fun t : ℝ =>
          (F.fsst s t - F.fsst s 0) * (r * s * Real.exp (-(r * s * t)))) :=
        ((F.fsst_cont.comp (continuous_const.prodMk continuous_id)).sub continuous_const).mul
          (by fun_prop)
      calc
        |∫ t in (0 : ℝ)..1,
            (F.fsst s t - F.fsst s 0) * (r * s * Real.exp (-(r * s * t)))|
            ≤ ∫ t in (0 : ℝ)..1,
              |(F.fsst s t - F.fsst s 0) * (r * s * Real.exp (-(r * s * t)))| :=
          intervalIntegral.abs_integral_le_integral_abs zero_le_one
        _ ≤ ∫ t in (0 : ℝ)..1, M₂ * (t * (r * s * Real.exp (-(r * s * t)))) := by
          apply intervalIntegral.integral_mono_on zero_le_one
            (hc_in.abs.intervalIntegrable (μ := volume) 0 1)
            ((by fun_prop : Continuous _).intervalIntegrable (μ := volume) 0 1)
          intro t ht
          have hrs0 : 0 ≤ r * s * Real.exp (-(r * s * t)) := by
            have := hs.1
            have := Real.exp_pos (-(r * s * t))
            positivity
          rw [abs_mul, abs_of_nonneg hrs0]
          have hd := hdiff_bound s hs t ht
          have := mul_le_mul_of_nonneg_right hd hrs0
          linarith
    have hle1 : (∫ t in (0 : ℝ)..1, M₂ * (t * (r * s * Real.exp (-(r * s * t))))) ≤ M₂ * 1 := by
      have hsub : (∫ t in (0 : ℝ)..1, M₂ * (t * (r * s * Real.exp (-(r * s * t))))) ≤
          ∫ _ in (0 : ℝ)..1, M₂ := by
        apply intervalIntegral.integral_mono_on zero_le_one
          ((by fun_prop : Continuous _).intervalIntegrable (μ := volume) 0 1)
          (continuous_const.intervalIntegrable (μ := volume) 0 1)
        intro t ht
        have hu : 0 ≤ r * s * t := by have := hs.1; have := ht.1; positivity
        have hexp : r * s * t * Real.exp (-(r * s * t)) ≤ 1 := by
          have h1 : 1 + r * s * t ≤ Real.exp (r * s * t) := by
            linarith [Real.add_one_le_exp (r * s * t)]
          have hepos : 0 < Real.exp (r * s * t) := Real.exp_pos _
          rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one hepos]
          linarith
        have hmul : t * (r * s * Real.exp (-(r * s * t))) =
            r * s * t * Real.exp (-(r * s * t)) := by ring
        rw [hmul]
        nlinarith
      simpa using hsub
    rcases eq_or_lt_of_le hs.1 with rfl | hs_pos
    · have hz : (∫ t in (0 : ℝ)..1,
          (F.fsst 0 t - F.fsst 0 0) * (r * 0 * Real.exp (-(r * 0 * t)))) = 0 := by simp
      rw [hz, abs_zero]
      simp [mul_zero, div_zero]
    · have hle2 : (∫ t in (0 : ℝ)..1, M₂ * (t * (r * s * Real.exp (-(r * s * t))))) ≤
          M₂ * (1 / (r * s)) := by
        rw [intervalIntegral.integral_const_mul]
        exact mul_le_mul_of_nonneg_left
          (integral_t_exp_linear_le (r * s) (mul_pos hr_pos hs_pos)) hM₂0
      have hmin : (∫ t in (0 : ℝ)..1, M₂ * (t * (r * s * Real.exp (-(r * s * t))))) ≤
          M₂ * min 1 (1 / (r * s)) := by
        rw [mul_min_of_nonneg _ _ hM₂0]
        exact le_min hle1 hle2
      exact hpt1.trans hmin
  have hsplit_int :
      (∫ s in (0 : ℝ)..1,
        ∫ t in (0 : ℝ)..1,
          (F.fsst s t - F.fsst s 0) * (r * s * Real.exp (-(r * s * t)))) =
      (∫ s in (0 : ℝ)..δ,
        ∫ t in (0 : ℝ)..1,
          (F.fsst s t - F.fsst s 0) * (r * s * Real.exp (-(r * s * t)))) +
      (∫ s in δ..1,
        ∫ t in (0 : ℝ)..1,
          (F.fsst s t - F.fsst s 0) * (r * s * Real.exp (-(r * s * t)))) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hcC.intervalIntegrable (μ := volume) 0 δ) (hcC.intervalIntegrable (μ := volume) δ 1)).symm
  rw [hsplit_int]
  have hpart1 :
      |∫ s in (0 : ℝ)..δ,
        ∫ t in (0 : ℝ)..1,
          (F.fsst s t - F.fsst s 0) * (r * s * Real.exp (-(r * s * t)))| ≤
      M₂ / Real.sqrt r := by
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := δ)
      (f := fun s => ∫ t in (0 : ℝ)..1,
        (F.fsst s t - F.fsst s 0) * (r * s * Real.exp (-(r * s * t))))
      (C := M₂) fun s hs => by
        rw [Set.uIoc_of_le hδ0] at hs
        have hmem : s ∈ Set.Icc (0 : ℝ) 1 := ⟨hs.1.le, hs.2.trans hδ1⟩
        have hp := hpt s hmem
        have hmin : M₂ * min 1 (1 / (r * s)) ≤ M₂ := by
          have := mul_le_mul_of_nonneg_left (min_le_left 1 (1 / (r * s))) hM₂0
          linarith
        simpa [Real.norm_eq_abs] using hp.trans hmin
    simpa [Real.norm_eq_abs, abs_of_nonneg hδ0, δ, abs_of_pos hsq_pos, div_eq_mul_inv,
      mul_comm] using hle
  have hpart2 :
      |∫ s in δ..1,
        ∫ t in (0 : ℝ)..1,
          (F.fsst s t - F.fsst s 0) * (r * s * Real.exp (-(r * s * t)))| ≤
      M₂ / Real.sqrt r := by
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := δ) (b := 1)
      (f := fun s => ∫ t in (0 : ℝ)..1,
        (F.fsst s t - F.fsst s 0) * (r * s * Real.exp (-(r * s * t))))
      (C := M₂ / Real.sqrt r) fun s hs => by
        rw [Set.uIoc_of_le hδ1] at hs
        have hmem : s ∈ Set.Icc (0 : ℝ) 1 := ⟨le_trans hδ0 hs.1.le, hs.2⟩
        have hp := hpt s hmem
        have hrs_ge : Real.sqrt r ≤ r * s := by
          have h1 : r * δ ≤ r * s := mul_le_mul_of_nonneg_left hs.1.le hr_pos.le
          have h2 : r * δ = Real.sqrt r := by
            dsimp [δ]
            rw [mul_one_div, div_eq_iff hsq_pos.ne', Real.mul_self_sqrt hr_pos.le]
          linarith
        have hdiv : 1 / (r * s) ≤ 1 / Real.sqrt r :=
          one_div_le_one_div_of_le hsq_pos hrs_ge
        have hmin : M₂ * min 1 (1 / (r * s)) ≤ M₂ / Real.sqrt r := by
          have := mul_le_mul_of_nonneg_left ((min_le_right 1 _).trans hdiv) hM₂0
          simpa [div_eq_mul_inv] using this
        simpa [Real.norm_eq_abs] using hp.trans hmin
    have hsub_le : |1 - δ| ≤ 1 := by
      rw [abs_of_nonneg (sub_nonneg.mpr hδ1)]; linarith
    have hmr0 : 0 ≤ M₂ / Real.sqrt r := div_nonneg hM₂0 hsq_pos.le
    have hfin : (M₂ / Real.sqrt r) * |1 - δ| ≤ M₂ / Real.sqrt r := by nlinarith
    simpa [Real.norm_eq_abs] using hle.trans hfin
  have htri := abs_add_le
    (∫ s in (0 : ℝ)..δ, ∫ t in (0 : ℝ)..1,
      (F.fsst s t - F.fsst s 0) * (r * s * Real.exp (-(r * s * t))))
    (∫ s in δ..1, ∫ t in (0 : ℝ)..1,
      (F.fsst s t - F.fsst s 0) * (r * s * Real.exp (-(r * s * t))))
  have hadd_eq : M₂ / Real.sqrt r + M₂ / Real.sqrt r = 2 * M₂ / Real.sqrt r := by ring
  have hdiv_le : |∫ s in (0 : ℝ)..δ, ∫ t in (0 : ℝ)..1,
        (F.fsst s t - F.fsst s 0) * (r * s * Real.exp (-(r * s * t)))| +
      |∫ s in δ..1, ∫ t in (0 : ℝ)..1,
        (F.fsst s t - F.fsst s 0) * (r * s * Real.exp (-(r * s * t)))| ≤
      2 * M₂ / Real.sqrt r := by linarith
  have hle_div := htri.trans hdiv_le
  rw [le_div_iff₀ hsq_pos, mul_comm] at hle_div
  exact hle_div

private theorem dalembertian_ibp_err_bound (D : Diamond) (F : DiamondTestField D)
    {M₁ M₂ r : ℝ} (hM₁0 : 0 ≤ M₁) (hM₂0 : 0 ≤ M₂) (hr1 : 1 ≤ r)
    (hM₁ : ∀ s ∈ Set.Icc (0 : ℝ) 1, |F.fsst s 0| ≤ M₁)
    (hdiff_bound : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      |F.fsst s t - F.fsst s 0| ≤ M₂ * t) :
    r * |(∫ s in (0 : ℝ)..1, ∫ t in (0 : ℝ)..1,
        F.fsst s t * (r * s * Real.exp (-(r * s * t)))) - (-(F.fst 0 0))| ≤
      M₁ + 2 * M₂ * Real.sqrt r := by
  have hr_pos : 0 < r := lt_of_lt_of_le zero_lt_one hr1
  have hftc_fst : (∫ s in (0 : ℝ)..1, F.fsst s 0) = -(F.fst 0 0) := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s _ => F.hasDerivAt_sst s 0)
      ((F.fsst_cont.comp (continuous_id.prodMk
        (continuous_const (y := (0 : ℝ))))).intervalIntegrable (μ := volume) 0 1)
    rw [h, F.vanish_past_st 0, zero_sub]
  have hsplit : ∀ s : ℝ, 0 < s →
      (∫ t in (0 : ℝ)..1, F.fsst s t * (r * s * Real.exp (-(r * s * t)))) =
      F.fsst s 0 - F.fsst s 0 * Real.exp (-(r * s)) +
      ∫ t in (0 : ℝ)..1, (F.fsst s t - F.fsst s 0) * (r * s * Real.exp (-(r * s * t))) := by
    intro s _
    have hc1 : Continuous (fun t : ℝ => F.fsst s 0 * (r * s * Real.exp (-(r * s * t)))) :=
      continuous_const.mul (continuous_const.mul
        (Real.continuous_exp.comp ((continuous_const.mul continuous_id).neg)))
    have hc2 : Continuous (fun t : ℝ =>
        (F.fsst s t - F.fsst s 0) * (r * s * Real.exp (-(r * s * t)))) :=
      ((F.fsst_cont.comp (continuous_const.prodMk continuous_id)).sub continuous_const).mul
        (continuous_const.mul
          (Real.continuous_exp.comp ((continuous_const.mul continuous_id).neg)))
    have hadd : (fun t : ℝ => F.fsst s t * (r * s * Real.exp (-(r * s * t)))) =
        fun t => F.fsst s 0 * (r * s * Real.exp (-(r * s * t))) +
          (F.fsst s t - F.fsst s 0) * (r * s * Real.exp (-(r * s * t))) := by
      ext t; ring
    rw [hadd, intervalIntegral.integral_add (hc1.intervalIntegrable (μ := volume) 0 1)
      (hc2.intervalIntegrable (μ := volume) 0 1), intervalIntegral.integral_const_mul,
      integral_exp_linear (r * s)]
    ring
  have hcongr :
      (∫ s in (0 : ℝ)..1, ∫ t in (0 : ℝ)..1, F.fsst s t * (r * s * Real.exp (-(r * s * t)))) =
      ∫ s in (0 : ℝ)..1,
        (F.fsst s 0 - F.fsst s 0 * Real.exp (-(r * s)) +
          ∫ t in (0 : ℝ)..1,
            (F.fsst s t - F.fsst s 0) * (r * s * Real.exp (-(r * s * t)))) := by
    rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one]
    exact setIntegral_congr_fun measurableSet_Ioc fun s hs => hsplit s hs.1
  have hcA : Continuous (fun s : ℝ => F.fsst s 0) :=
    F.fsst_cont.comp (continuous_id.prodMk (continuous_const (y := (0 : ℝ))))
  have hcB : Continuous (fun s : ℝ => F.fsst s 0 * Real.exp (-(r * s))) :=
    hcA.mul (by fun_prop)
  have hcAB : Continuous (fun s : ℝ => F.fsst s 0 - F.fsst s 0 * Real.exp (-(r * s))) :=
    hcA.sub hcB
  have hcC : Continuous (fun s : ℝ =>
      ∫ t in (0 : ℝ)..1, (F.fsst s t - F.fsst s 0) * (r * s * Real.exp (-(r * s * t)))) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      ((F.fsst_cont.sub (F.fsst_cont.comp
        (continuous_fst.prodMk (continuous_const (y := (0 : ℝ)))))).mul (by fun_prop)) 0 1
  rw [hcongr,
    intervalIntegral.integral_add (hcAB.intervalIntegrable (μ := volume) 0 1)
      (hcC.intervalIntegrable (μ := volume) 0 1),
    intervalIntegral.integral_sub (hcA.intervalIntegrable (μ := volume) 0 1)
      (hcB.intervalIntegrable (μ := volume) 0 1),
    hftc_fst]
  have hsub_eq :
      (-(F.fst 0 0) - (∫ s in (0 : ℝ)..1, F.fsst s 0 * Real.exp (-(r * s))) +
        ∫ s in (0 : ℝ)..1, ∫ t in (0 : ℝ)..1,
          (F.fsst s t - F.fsst s 0) * (r * s * Real.exp (-(r * s * t)))) - (-(F.fst 0 0)) =
      -(∫ s in (0 : ℝ)..1, F.fsst s 0 * Real.exp (-(r * s))) +
        ∫ s in (0 : ℝ)..1, ∫ t in (0 : ℝ)..1,
          (F.fsst s t - F.fsst s 0) * (r * s * Real.exp (-(r * s * t))) := by ring
  rw [hsub_eq]
  have hterm1 : |∫ s in (0 : ℝ)..1, F.fsst s 0 * Real.exp (-(r * s))| ≤ M₁ / r := by
    have h1 : |∫ s in (0 : ℝ)..1, F.fsst s 0 * Real.exp (-(r * s))| ≤
        ∫ s in (0 : ℝ)..1, M₁ * Real.exp (-(r * s)) := by
      calc
        |∫ s in (0 : ℝ)..1, F.fsst s 0 * Real.exp (-(r * s))|
            ≤ ∫ s in (0 : ℝ)..1, |F.fsst s 0 * Real.exp (-(r * s))| :=
          intervalIntegral.abs_integral_le_integral_abs zero_le_one
        _ ≤ ∫ s in (0 : ℝ)..1, M₁ * Real.exp (-(r * s)) := by
          apply intervalIntegral.integral_mono_on zero_le_one
            (hcB.abs.intervalIntegrable (μ := volume) 0 1)
            ((continuous_const.mul (by fun_prop)).intervalIntegrable (μ := volume) 0 1)
          intro s hs
          rw [abs_mul, abs_of_pos (Real.exp_pos _)]
          exact mul_le_mul_of_nonneg_right (hM₁ s hs) (Real.exp_pos _).le
    have h2 : (∫ s in (0 : ℝ)..1, M₁ * Real.exp (-(r * s))) =
        (M₁ / r) * (1 - Real.exp (-r)) := by
      have heq : (fun s : ℝ => M₁ * Real.exp (-(r * s))) =
          fun s => (M₁ / r) * (r * Real.exp (-(r * s))) := by
        ext s; field_simp [hr_pos.ne']
      rw [heq, intervalIntegral.integral_const_mul, integral_exp_linear r]
    rw [h2] at h1
    have hle : (M₁ / r) * (1 - Real.exp (-r)) ≤ M₁ / r := by
      have := Real.exp_pos (-r)
      have hmr : 0 ≤ M₁ / r := div_nonneg hM₁0 hr_pos.le
      nlinarith
    exact h1.trans hle
  have hterm2_raw := dalembertian_tail_integral_bound D F hM₂0 hr1 hdiff_bound
  have hsq_pos : 0 < Real.sqrt r := Real.sqrt_pos.mpr hr_pos
  have hterm2 :
      |∫ s in (0 : ℝ)..1, ∫ t in (0 : ℝ)..1,
        (F.fsst s t - F.fsst s 0) * (r * s * Real.exp (-(r * s * t)))| ≤
      2 * M₂ / Real.sqrt r := by
    rw [le_div_iff₀ hsq_pos, mul_comm]
    exact hterm2_raw
  have htri := abs_add_le
    (-(∫ s in (0 : ℝ)..1, F.fsst s 0 * Real.exp (-(r * s))))
    (∫ s in (0 : ℝ)..1, ∫ t in (0 : ℝ)..1,
      (F.fsst s t - F.fsst s 0) * (r * s * Real.exp (-(r * s * t))))
  rw [abs_neg] at htri
  have hsum :
      |-(∫ s in (0 : ℝ)..1, F.fsst s 0 * Real.exp (-(r * s))) +
        ∫ s in (0 : ℝ)..1, ∫ t in (0 : ℝ)..1,
          (F.fsst s t - F.fsst s 0) * (r * s * Real.exp (-(r * s * t)))| ≤
      M₁ / r + 2 * M₂ / Real.sqrt r := by linarith
  have hmul := mul_le_mul_of_nonneg_left hsum hr_pos.le
  have hrhs : r * (M₁ / r + 2 * M₂ / Real.sqrt r) = M₁ + 2 * M₂ * Real.sqrt r := by
    have hsq_eq : r / Real.sqrt r = Real.sqrt r := by
      rw [div_eq_iff hsq_pos.ne', Real.mul_self_sqrt hr_pos.le]
    calc
      r * (M₁ / r + 2 * M₂ / Real.sqrt r)
          = M₁ * (r / r) + 2 * M₂ * (r / Real.sqrt r) := by ring
      _ = M₁ + 2 * M₂ * Real.sqrt r := by rw [div_self hr_pos.ne', hsq_eq, mul_one]
  linarith

theorem expected_discreteDAlembertian2d_tendsto (D : Diamond) (F : DiamondTestField D) :
    Tendsto
      (fun density : ℝ≥0 =>
        ∫ ω, discreteDAlembertian2d D density F.phi ω ∂poissonLaw D (intensity D density))
      atTop (nhds F.boxAtTip) := by
  set V : ℝ := (volume : Measure Event).real D.region
  have hV : 0 < V := region_volume_real_pos D
  have hcont0 : Continuous (fun s : ℝ => F.fsst s 0) :=
    F.fsst_cont.comp (continuous_id.prodMk (continuous_const (y := (0 : ℝ))))
  obtain ⟨C₁, hC₁⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hcont0.continuousOn
  set M₁ : ℝ := max C₁ 0
  have hM₁0 : 0 ≤ M₁ := le_max_right C₁ 0
  have hM₁ : ∀ s ∈ Set.Icc (0 : ℝ) 1, |F.fsst s 0| ≤ M₁ := fun s hs => by
    have hle : ‖F.fsst s 0‖ ≤ M₁ := (hC₁ s hs).trans (le_max_left C₁ 0)
    simpa [Real.norm_eq_abs] using hle
  obtain ⟨C₂, hC₂⟩ := (isCompact_Icc.prod isCompact_Icc : IsCompact
      (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1)).exists_bound_of_continuousOn
      F.fsstt_cont.continuousOn
  set M₂ : ℝ := max C₂ 0
  have hM₂0 : 0 ≤ M₂ := le_max_right C₂ 0
  have hM₂ : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1, |F.fsstt s t| ≤ M₂ :=
    fun s hs t ht => by
      have hle : ‖F.fsstt s t‖ ≤ M₂ := (hC₂ (s, t) ⟨hs, ht⟩).trans (le_max_left C₂ 0)
      simpa [Real.norm_eq_abs] using hle
  have hdiff_bound : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      |F.fsst s t - F.fsst s 0| ≤ M₂ * t := by
    intro s hs t ht
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun τ _ => F.hasDerivAt_sstt s τ)
      ((F.fsstt_cont.comp (continuous_const.prodMk continuous_id)).intervalIntegrable
        (μ := volume) 0 t)
    rw [← hftc]
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := t)
      (f := fun τ => F.fsstt s τ) (C := M₂) fun τ hτ => by
        rw [Set.uIoc_of_le ht.1] at hτ
        simpa [Real.norm_eq_abs] using hM₂ s hs τ ⟨hτ.1.le, hτ.2.trans ht.2⟩
    simpa [Real.norm_eq_abs, abs_of_nonneg ht.1, mul_comm] using hle
  have herr : ∀ {density : ℝ≥0}, 1 ≤ (density : ℝ) * V →
      |(∫ ω, discreteDAlembertian2d D density F.phi ω ∂poissonLaw D (intensity D density)) -
        F.boxAtTip| ≤
      (2 / V) * (M₁ / ((density : ℝ) * V) + 2 * M₂ / Real.sqrt ((density : ℝ) * V)) := by
    intro density hr1
    have hibp_mul := expected_discreteDAlembertian2d_ibp D F density
    have hibp :
        (∫ ω, discreteDAlembertian2d D density F.phi ω ∂poissonLaw D (intensity D density)) =
        (2 / V) * ∫ s in (0 : ℝ)..1, ∫ t in (0 : ℝ)..1,
          F.fsst s t * (((density : ℝ) * V) * s * Real.exp (-(((density : ℝ) * V) * s * t))) := by
      have hne : V ≠ 0 := hV.ne'
      have h1 : V * (∫ ω, discreteDAlembertian2d D density F.phi ω
          ∂poissonLaw D (intensity D density)) =
          V * ((2 / V) * ∫ s in (0 : ℝ)..1, ∫ t in (0 : ℝ)..1,
            F.fsst s t *
              (((density : ℝ) * V) * s * Real.exp (-(((density : ℝ) * V) * s * t)))) := by
        rw [hibp_mul, ← mul_assoc, mul_div_cancel₀ _ hne]
      exact mul_left_cancel₀ hne h1
    rw [hibp]
    unfold DiamondTestField.boxAtTip
    have hfac : (2 / V) *
        (∫ s in (0 : ℝ)..1, ∫ t in (0 : ℝ)..1,
          F.fsst s t * (((density : ℝ) * V) * s * Real.exp (-(((density : ℝ) * V) * s * t)))) -
        -(2 / V) * F.fst 0 0 =
        (2 / V) *
          ((∫ s in (0 : ℝ)..1, ∫ t in (0 : ℝ)..1,
            F.fsst s t * (((density : ℝ) * V) * s * Real.exp (-(((density : ℝ) * V) * s * t)))) -
            (-(F.fst 0 0))) := by ring
    change |(2 / V) * _ - -(2 / V) * F.fst 0 0| ≤ _
    rw [hfac, abs_mul, abs_of_pos (div_pos (by norm_num) hV)]
    apply mul_le_mul_of_nonneg_left _ (div_nonneg (by norm_num) hV.le)
    have hr_pos : 0 < (density : ℝ) * V := lt_of_lt_of_le zero_lt_one hr1
    have hsq_pos : 0 < Real.sqrt ((density : ℝ) * V) := Real.sqrt_pos.mpr hr_pos
    have hbd := dalembertian_ibp_err_bound D F hM₁0 hM₂0 hr1 hM₁ hdiff_bound
    have hdiv := div_le_div_of_nonneg_right hbd hr_pos.le
    rw [mul_div_cancel_left₀ _ hr_pos.ne'] at hdiv
    have hrhs_eq :
        (M₁ + 2 * M₂ * Real.sqrt ((density : ℝ) * V)) / ((density : ℝ) * V) =
        M₁ / ((density : ℝ) * V) + 2 * M₂ / Real.sqrt ((density : ℝ) * V) := by
      have hsq_eq : Real.sqrt ((density : ℝ) * V) / ((density : ℝ) * V) =
          1 / Real.sqrt ((density : ℝ) * V) := by
        rw [div_eq_div_iff hr_pos.ne' hsq_pos.ne', one_mul, Real.mul_self_sqrt hr_pos.le]
      calc
        (M₁ + 2 * M₂ * Real.sqrt ((density : ℝ) * V)) / ((density : ℝ) * V)
            = M₁ / ((density : ℝ) * V) +
                2 * M₂ * (Real.sqrt ((density : ℝ) * V) / ((density : ℝ) * V)) := by ring
        _ = M₁ / ((density : ℝ) * V) + 2 * M₂ / Real.sqrt ((density : ℝ) * V) := by
              rw [hsq_eq]; ring
    linarith
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hcoe : Tendsto (fun density : ℝ≥0 => (density : ℝ) * V) atTop atTop :=
    Tendsto.atTop_mul_const hV (tendsto_atTop_atTop.mpr fun b =>
      ⟨⟨max b 0, le_max_right _ _⟩, fun x hx => le_trans (le_max_left _ _) hx⟩)
  have hbound_zero : Tendsto (fun density : ℝ≥0 =>
      (2 / V) * (M₁ / ((density : ℝ) * V) + 2 * M₂ / Real.sqrt ((density : ℝ) * V)))
      atTop (nhds 0) := by
    have h1 : Tendsto (fun density : ℝ≥0 => M₁ / ((density : ℝ) * V)) atTop (nhds 0) :=
      (tendsto_const_nhds (x := M₁)).div_atTop hcoe
    have hsq : Tendsto (fun density : ℝ≥0 => Real.sqrt ((density : ℝ) * V)) atTop atTop :=
      (Filter.tendsto_atTop_atTop.mpr fun b =>
        ⟨(max b 0) ^ 2, fun x hx => by
          have hb : 0 ≤ max b 0 := le_max_right _ _
          have h := Real.sqrt_le_sqrt hx
          rw [Real.sqrt_sq hb] at h
          exact le_trans (le_max_left _ _) h⟩).comp hcoe
    have h2 : Tendsto (fun density : ℝ≥0 => 2 * M₂ / Real.sqrt ((density : ℝ) * V))
        atTop (nhds 0) :=
      (tendsto_const_nhds (x := 2 * M₂)).div_atTop hsq
    simpa using (h1.add h2).const_mul (2 / V)
  obtain ⟨ρ₁, hρ₁⟩ := Filter.eventually_atTop.mp (hcoe.eventually (eventually_ge_atTop 1))
  obtain ⟨ρ₂, hρ₂⟩ := Metric.tendsto_atTop.mp hbound_zero ε hε
  refine ⟨max ρ₁ ρ₂, fun d hd => ?_⟩
  have h1 : 1 ≤ (d : ℝ) * V := hρ₁ d (le_of_max_le_left hd)
  have h2_dist := hρ₂ d (le_of_max_le_right hd)
  have hnn : 0 ≤ (2 / V) * (M₁ / ((d : ℝ) * V) + 2 * M₂ / Real.sqrt ((d : ℝ) * V)) := by
    have hsq : 0 ≤ Real.sqrt ((d : ℝ) * V) := Real.sqrt_nonneg _
    have hd0 : 0 ≤ (d : ℝ) * V := mul_nonneg d.coe_nonneg hV.le
    positivity
  have h2 : (2 / V) * (M₁ / ((d : ℝ) * V) + 2 * M₂ / Real.sqrt ((d : ℝ) * V)) < ε := by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn] at h2_dist
    exact h2_dist
  rw [Real.dist_eq]
  exact lt_of_le_of_lt (herr h1) h2

theorem expected_discreteDAlembertian2d_finiteVolume_tendsto (D : Diamond)
    (F : DiamondTestField D) :
    Tendsto
      (fun density : ℝ≥0 =>
        ∫ ω, discreteDAlembertian2d D density F.phi ω
          ∂PoissonSpatial.finiteVolumeLaw density ((volume : Measure Event).restrict D.region))
      atTop (nhds F.boxAtTip) := by
  simp_rw [← poissonLaw_eq_finiteVolume D]
  exact expected_discreteDAlembertian2d_tendsto D F

private theorem hasDerivAt_dir_line (p v : Event) (s : ℝ) :
    HasDerivAt (fun u : ℝ => p + u • v) v s := by
  have h : HasDerivAt (fun u : ℝ => u • v) ((1 : ℝ) • v) s :=
    (hasDerivAt_id' s).smul_const v
  simpa only [one_smul] using h.const_add p

private theorem directional_snd_deriv_eq {phi : Event → ℝ} {p₀ : Event}
    (hC2 : ContDiffAt ℝ 2 phi p₀) (v w : Event) :
    HasDerivAt (fun s : ℝ => deriv (fun τ : ℝ => phi (p₀ + s • v + τ • w)) 0)
      (fderiv ℝ (fderiv ℝ phi) p₀ v w) 0 := by
  obtain ⟨U, hU, hU_c2⟩ : ∃ U ∈ 𝓝 p₀, ContDiffOn ℝ 2 phi U :=
    hC2.contDiffOn (m := 2) (by simp) (by simp)
  rcases mem_nhds_iff.1 hU with ⟨V, hVU, hVopen, hpV⟩
  have hdiff_V : ∀ y ∈ V, DifferentiableAt ℝ phi y := fun y hy =>
    ((hU_c2.mono hVU y hy).contDiffAt (hVopen.mem_nhds hy)).differentiableAt two_ne_zero
  have hline_cont : Continuous (fun s : ℝ => p₀ + s • v) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hnhds_s : ∀ᶠ s : ℝ in 𝓝 (0 : ℝ), p₀ + s • v ∈ V := by
    have h0 : p₀ + (0 : ℝ) • v ∈ V := by simpa using hpV
    exact hline_cont.continuousAt.eventually (hVopen.mem_nhds h0)
  have heq_ev : (fun s : ℝ => deriv (fun τ : ℝ => phi (p₀ + s • v + τ • w)) 0) =ᶠ[𝓝 (0 : ℝ)]
      fun s : ℝ => fderiv ℝ phi (p₀ + s • v) w := by
    filter_upwards [hnhds_s] with s hs
    have hf : HasFDerivAt phi (fderiv ℝ phi (p₀ + s • v)) (p₀ + s • v + (0 : ℝ) • w) := by
      simpa only [zero_smul, add_zero] using (hdiff_V _ hs).hasFDerivAt
    have hd := hf.comp_hasDerivAt (0 : ℝ) (hasDerivAt_dir_line (p₀ + s • v) w 0)
    exact hd.deriv
  have hfderiv_diff : DifferentiableAt ℝ (fderiv ℝ phi) p₀ :=
    (hC2.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hcomp : HasDerivAt (fun s : ℝ => fderiv ℝ phi (p₀ + s • v))
      (fderiv ℝ (fderiv ℝ phi) p₀ v) 0 := by
    have hf : HasFDerivAt (fderiv ℝ phi) (fderiv ℝ (fderiv ℝ phi) p₀) (p₀ + (0 : ℝ) • v) := by
      simpa only [zero_smul, add_zero] using hfderiv_diff.hasFDerivAt
    exact hf.comp_hasDerivAt (0 : ℝ) (hasDerivAt_dir_line p₀ v 0)
  have happ : HasDerivAt (fun s : ℝ => fderiv ℝ phi (p₀ + s • v) w)
      (fderiv ℝ (fderiv ℝ phi) p₀ v w) 0 := by
    have h := hcomp.clm_apply (hasDerivAt_const (0 : ℝ) w)
    simpa [map_zero, add_zero] using h
  exact happ.congr_of_eventuallyEq heq_ev

private theorem diamond_place_step_expansion (D : Diamond) (s t : ℝ) :
    D.place (1 - s, 1 - t) =
      D.future + s • (-(D.widthU / 2), -(D.widthU / 2)) +
        t • (-(D.widthV / 2), D.widthV / 2) := by
  have h1 := D.place_one
  have ht1 := congrArg Prod.fst h1
  have hx1 := congrArg Prod.snd h1
  apply Prod.ext <;>
    simp only [Diamond.place, Diamond.linearPart, Diamond.scaling, nullEquiv,
      LinearEquiv.trans_apply, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
      Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at ht1 hx1 ⊢ <;>
    linarith

theorem DiamondTestField.minkowskiBox_eq_boxAtTip {D : Diamond} (F : DiamondTestField D)
    (hC2 : ContDiffAt ℝ 2 F.phi D.future) :
    -deriv (fun t => deriv (fun u => F.phi (u, D.future.2)) t) D.future.1 +
      deriv (fun x => deriv (fun y => F.phi (D.future.1, y)) x) D.future.2 =
    F.boxAtTip := by
  set L := fderiv ℝ (fderiv ℝ F.phi) D.future
  have hsym : L (1, 0) (0, 1) = L (0, 1) (1, 0) :=
    (hC2.isSymmSndFDerivAt (by simp)) (1, 0) (0, 1)
  have h_tt : deriv (fun t => deriv (fun u => F.phi (u, D.future.2)) t) D.future.1 =
      L (1, 0) (1, 0) := by
    have hdir := directional_snd_deriv_eq hC2 (1, 0) (1, 0)
    have hshift : (fun s : ℝ => deriv (fun τ : ℝ => F.phi (D.future + s • (1, 0) + τ • (1, 0))) 0) =
        fun s : ℝ => deriv (fun u : ℝ => F.phi (u, D.future.2)) (D.future.1 + s) := by
      ext s
      have harg : (fun τ : ℝ => F.phi (D.future + s • (1, 0) + τ • (1, 0))) =
          fun τ => (fun u => F.phi (u, D.future.2)) (D.future.1 + s + τ) := by
        ext τ; congr 1; ext <;> simp
      rw [harg]
      simpa [add_zero] using deriv_comp_const_add (fun u => F.phi (u, D.future.2))
        (D.future.1 + s) (0 : ℝ)
    rw [hshift] at hdir
    have hcomp := hdir.deriv
    simpa [add_zero] using (deriv_comp_const_add
      (fun t => deriv (fun u => F.phi (u, D.future.2)) t) D.future.1 (0 : ℝ)).symm.trans hcomp
  have h_xx : deriv (fun x => deriv (fun y => F.phi (D.future.1, y)) x) D.future.2 =
      L (0, 1) (0, 1) := by
    have hdir := directional_snd_deriv_eq hC2 (0, 1) (0, 1)
    have hshift : (fun s : ℝ => deriv (fun τ : ℝ => F.phi (D.future + s • (0, 1) + τ • (0, 1))) 0) =
        fun s : ℝ => deriv (fun y : ℝ => F.phi (D.future.1, y)) (D.future.2 + s) := by
      ext s
      have harg : (fun τ : ℝ => F.phi (D.future + s • (0, 1) + τ • (0, 1))) =
          fun τ => (fun y => F.phi (D.future.1, y)) (D.future.2 + s + τ) := by
        ext τ; congr 1; ext <;> simp
      rw [harg]
      simpa [add_zero] using deriv_comp_const_add (fun y => F.phi (D.future.1, y))
        (D.future.2 + s) (0 : ℝ)
    rw [hshift] at hdir
    have hcomp := hdir.deriv
    simpa [add_zero] using (deriv_comp_const_add
      (fun x => deriv (fun y => F.phi (D.future.1, y)) x) D.future.2 (0 : ℝ)).symm.trans hcomp
  set vs : Event := (-(D.widthU / 2), -(D.widthU / 2))
  set vt : Event := (-(D.widthV / 2), D.widthV / 2)
  have h_st : F.fst 0 0 = L vs vt := by
    have hdir := directional_snd_deriv_eq hC2 vs vt
    have hft_eq : (fun s : ℝ => deriv (fun τ : ℝ => F.phi (D.future + s • vs + τ • vt)) 0) =
        fun s : ℝ => F.ft s 0 := by
      ext s
      have harg : (fun τ : ℝ => F.phi (D.future + s • vs + τ • vt)) =
          fun τ => F.phi (D.place (1 - s, 1 - τ)) := by
        ext τ; rw [diamond_place_step_expansion]
      rw [harg]
      exact (F.hasDerivAt_t s 0).deriv
    rw [hft_eq] at hdir
    exact (F.hasDerivAt_st 0 0).unique hdir
  have hvs_decomp : vs = (-(D.widthU / 2)) • ((1 : ℝ), (0 : ℝ)) +
      (-(D.widthU / 2)) • ((0 : ℝ), (1 : ℝ)) := by
    ext <;> simp [vs]
  have hvt_decomp : vt = (-(D.widthV / 2)) • ((1 : ℝ), (0 : ℝ)) +
      (D.widthV / 2) • ((0 : ℝ), (1 : ℝ)) := by
    ext <;> simp [vt]
  have hL_expand : L vs vt =
      (D.widthU * D.widthV / 4) * (L (1, 0) (1, 0) - L (0, 1) (0, 1)) := by
    rw [hvs_decomp, hvt_decomp]
    simp only [map_add, map_smul]
    simp [hsym]
    ring
  rw [h_tt, h_xx]
  unfold DiamondTestField.boxAtTip
  rw [h_st, hL_expand, diamond_region_volume_real D]
  have hwu : D.widthU ≠ 0 := ne_of_gt D.widthU_pos
  have hwv : D.widthV ≠ 0 := ne_of_gt D.widthV_pos
  field_simp [hwu, hwv]
  ring

theorem expected_discreteDAlembertian2d_tendsto_minkowskiBox (D : Diamond)
    (F : DiamondTestField D) (hC2 : ContDiffAt ℝ 2 F.phi D.future) :
    Tendsto
      (fun density : ℝ≥0 =>
        ∫ ω, discreteDAlembertian2d D density F.phi ω ∂poissonLaw D (intensity D density))
      atTop
      (nhds (-deriv (fun t => deriv (fun u => F.phi (u, D.future.2)) t) D.future.1 +
        deriv (fun x => deriv (fun y => F.phi (D.future.1, y)) x) D.future.2)) := by
  rw [F.minkowskiBox_eq_boxAtTip hC2]
  exact expected_discreteDAlembertian2d_tendsto D F

theorem expected_discreteDAlembertian2d_const (D : Diamond) (density : ℝ≥0) (c : ℝ) :
    (∫ ω, discreteDAlembertian2d D density (fun _ => c) ω
        ∂poissonLaw D (intensity D density)) =
      2 * (density : ℝ) * c *
        (((density : ℝ) * (volume : Measure Event).real D.region - 1) *
          Real.exp (-((density : ℝ) * (volume : Measure Event).real D.region))) := by
  rw [expected_discreteDAlembertian2d_integral D density continuous_const]
  set r : ℝ := (density : ℝ) * (volume : Measure Event).real D.region
  have hinner : ∀ s : ℝ,
      (∫ t in (0 : ℝ)..1, 2 * r * bdsExpKernel (r * s * t)) =
        r * (2 - r * s) * Real.exp (-(r * s)) := by
    intro s
    have hc : Continuous (fun t : ℝ => 2 * r * bdsExpKernel (r * s * t)) :=
      continuous_const.mul (continuous_bdsExpKernel.comp
        ((continuous_const.mul continuous_const).mul continuous_id))
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ => hasDerivAt_kerMs_t r s t) (hc.intervalIntegrable (μ := volume) 0 1)
    simpa [mul_one, mul_zero] using hftc
  have houter : (∫ s in (0 : ℝ)..1, r * (2 - r * s) * Real.exp (-(r * s))) =
      1 + (r - 1) * Real.exp (-r) := by
    have hc : Continuous (fun s : ℝ => r * (2 - r * s) * Real.exp (-(r * s))) :=
      (continuous_const.mul (continuous_const.sub (continuous_const.mul continuous_id))).mul
        (Real.continuous_exp.comp ((continuous_const.mul continuous_id).neg))
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s _ => by simpa [mul_one] using hasDerivAt_kerM_s r s 1)
      (hc.intervalIntegrable (μ := volume) 0 1)
    simp only [mul_one, mul_zero, zero_sub, neg_zero, Real.exp_zero, sub_neg_eq_add] at hftc
    linarith
  have hH : Continuous (fun p : ℝ × ℝ => 2 * r * bdsExpKernel (r * p.1 * p.2)) :=
    continuous_const.mul (continuous_bdsExpKernel.comp
      ((continuous_const.mul continuous_fst).mul continuous_snd))
  have h2r :
      2 * r * (∫ t in (0 : ℝ)..1, ∫ s in (0 : ℝ)..1, c * bdsExpKernel (r * s * t)) =
        c * (1 + (r - 1) * Real.exp (-r)) := by
    have hpull :
        (∫ t in (0 : ℝ)..1, ∫ s in (0 : ℝ)..1, c * bdsExpKernel (r * s * t)) =
          c * ∫ t in (0 : ℝ)..1, ∫ s in (0 : ℝ)..1, bdsExpKernel (r * s * t) := by
      simp_rw [intervalIntegral.integral_const_mul]
    rw [hpull]
    have hmul : 2 * r * (c * ∫ t in (0 : ℝ)..1, ∫ s in (0 : ℝ)..1, bdsExpKernel (r * s * t)) =
        c * (2 * r * ∫ t in (0 : ℝ)..1, ∫ s in (0 : ℝ)..1, bdsExpKernel (r * s * t)) := by ring
    rw [hmul]
    congr 1
    have hpull2 :
        2 * r * (∫ t in (0 : ℝ)..1, ∫ s in (0 : ℝ)..1, bdsExpKernel (r * s * t)) =
          ∫ t in (0 : ℝ)..1, ∫ s in (0 : ℝ)..1, 2 * r * bdsExpKernel (r * s * t) := by
      simp_rw [← intervalIntegral.integral_const_mul]
    rw [hpull2, swap_unitSquare_double hH]
    simp_rw [hinner]
    exact houter
  rw [h2r]
  ring

theorem expected_discreteDAlembertian2d_const_tendsto (D : Diamond) (c : ℝ) :
    Tendsto
      (fun density : ℝ≥0 =>
        ∫ ω, discreteDAlembertian2d D density (fun _ => c) ω
          ∂poissonLaw D (intensity D density))
      atTop (nhds 0) := by
  simp_rw [expected_discreteDAlembertian2d_const D _ c]
  have hV : 0 < (volume : Measure Event).real D.region := region_volume_real_pos D
  have hcoe : Tendsto (fun density : ℝ≥0 => (density : ℝ) * (volume : Measure Event).real D.region)
      atTop atTop :=
    Tendsto.atTop_mul_const hV (tendsto_atTop_atTop.mpr fun b =>
      ⟨⟨max b 0, le_max_right _ _⟩, fun x hx => le_trans (le_max_left _ _) hx⟩)
  have h1 : Tendsto (fun x : ℝ => x * Real.exp (-x)) atTop (nhds 0) := by
    simpa [Real.exp_neg, div_eq_mul_inv] using
      Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
  have h2 : Tendsto (fun x : ℝ => x ^ 2 * Real.exp (-x)) atTop (nhds 0) :=
    Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2
  have hcomb : Tendsto (fun x : ℝ => (2 * c / (volume : Measure Event).real D.region) *
      (x ^ 2 * Real.exp (-x) - x * Real.exp (-x))) atTop (nhds 0) := by
    simpa using ((h2.sub h1).const_mul (2 * c / (volume : Measure Event).real D.region))
  refine (hcomb.comp hcoe).congr fun density => ?_
  dsimp only [Function.comp_apply]
  have hVne : (volume : Measure Event).real D.region ≠ 0 := hV.ne'
  field_simp [hVne]

theorem discreteDAlembertian2d_empty_eq (D : Diamond) (density : ℝ≥0) (phi : Event → ℝ)
    (x : ℕ → Event) :
    discreteDAlembertian2d D density phi (0, x) = -(2 * (density : ℝ) * phi D.future) := by
  have hz : ∀ k : ℕ, dalembertianLayerSum D k phi (0, x) = 0 := fun k =>
    fixedSizeTipLayerSum_zero D k phi (samplePrefix 0 x)
  unfold discreteDAlembertian2d
  rw [hz 0, hz 1, hz 2]
  ring

theorem discreteDAlembertian2d_const_fluctuates (D : Diamond) {density : ℝ≥0} (hρ : 0 < density)
    {c : ℝ} (hc : c ≠ 0) :
    0 < (poissonLaw D (intensity D density)).real
      {ω | discreteDAlembertian2d D density (fun _ => c) ω = -(2 * (density : ℝ) * c)} ∧
    -(2 * (density : ℝ) * c) ≠ 0 := by
  have hne : -(2 * (density : ℝ) * c) ≠ 0 := by
    have hρ' : (density : ℝ) ≠ 0 := ne_of_gt (by exact_mod_cast hρ)
    exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero two_ne_zero hρ') hc)
  refine ⟨?_, hne⟩
  have hsub : ({0} ×ˢ (Set.univ : Set (ℕ → Event))) ⊆
      {ω : ℕ × (ℕ → Event) |
        discreteDAlembertian2d D density (fun _ => c) ω = -(2 * (density : ℝ) * c)} := by
    rintro ⟨n, x⟩ ⟨hn, _⟩
    simp only [Set.mem_singleton_iff] at hn
    subst hn
    exact discreteDAlembertian2d_empty_eq D density (fun _ => c) x
  have hmeas : MeasurableSet {ω : ℕ × (ℕ → Event) |
      discreteDAlembertian2d D density (fun _ => c) ω = -(2 * (density : ℝ) * c)} :=
    (measurable_discreteDAlembertian2d D density continuous_const) (measurableSet_singleton _)
  have hmono : (poissonLaw D (intensity D density)).real ({0} ×ˢ Set.univ) ≤
      (poissonLaw D (intensity D density)).real
        {ω | discreteDAlembertian2d D density (fun _ => c) ω = -(2 * (density : ℝ) * c)} :=
    measureReal_mono hsub
  have hzero : (poissonLaw D (intensity D density)).real ({0} ×ˢ Set.univ) =
      Real.exp (-((intensity D density : ℝ≥0) : ℝ)) := by
    rw [measureReal_def, poissonLaw, PoissonSpatial.spatialLaw, Measure.prod_prod,
      measure_univ, mul_one, ← measureReal_def, poissonMeasure_real_singleton]
    simp
  have hpos : 0 < Real.exp (-((intensity D density : ℝ≥0) : ℝ)) := Real.exp_pos _
  linarith

def unitDiamond : Diamond := symmetricDiamond 1 zero_lt_one

def diamondQuarticField (D : Diamond) : DiamondTestField D where
  phi p :=
    let u := ((p.1 + p.2) - (D.past.1 + D.past.2)) / D.widthU
    let v := ((p.1 - p.2) - (D.past.1 - D.past.2)) / D.widthV
    u ^ 2 * v ^ 2
  phi_cont := by dsimp only; fun_prop
  ft s t := -2 * (1 - s) ^ 2 * (1 - t)
  fst s t := 4 * (1 - s) * (1 - t)
  fsst _ t := -4 * (1 - t)
  fsstt _ _ := 4
  ft_cont := by unfold Function.uncurry; fun_prop
  fst_cont := by unfold Function.uncurry; fun_prop
  fsst_cont := by unfold Function.uncurry; fun_prop
  fsstt_cont := by unfold Function.uncurry; fun_prop
  hasDerivAt_t s t := by
    have hwu : D.widthU ≠ 0 := ne_of_gt D.widthU_pos
    have hwv : D.widthV ≠ 0 := ne_of_gt D.widthV_pos
    have hrew : (fun τ : ℝ =>
        ((((D.place (1 - s, 1 - τ)).1 + (D.place (1 - s, 1 - τ)).2) -
            (D.past.1 + D.past.2)) / D.widthU) ^ 2 *
        ((((D.place (1 - s, 1 - τ)).1 - (D.place (1 - s, 1 - τ)).2) -
            (D.past.1 - D.past.2)) / D.widthV) ^ 2) =
        fun τ => (1 - s) ^ 2 * (1 - τ) ^ 2 := by
      ext τ
      rw [D.place_u, D.place_v]
      field_simp [hwu, hwv]
      ring
    dsimp only
    rw [hrew]
    have h1 := (hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id' t)
    have h2 := (h1.fun_pow 2).const_mul ((1 - s) ^ 2)
    refine h2.congr_deriv ?_
    simp only [Nat.reduceSub, pow_one]
    ring
  hasDerivAt_st s t := by
    have h1 := (hasDerivAt_const s (1 : ℝ)).fun_sub (hasDerivAt_id' s)
    have h2 := ((h1.fun_pow 2).const_mul (-2)).mul_const (1 - t)
    refine h2.congr_deriv ?_
    simp only [Nat.reduceSub, pow_one]
    ring
  hasDerivAt_sst s t := by
    have h1 := (hasDerivAt_const s (1 : ℝ)).fun_sub (hasDerivAt_id' s)
    have h2 := (h1.const_mul 4).mul_const (1 - t)
    refine h2.congr_deriv ?_
    ring
  hasDerivAt_sstt _ t := by
    have h1 := (hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id' t)
    have h2 := h1.const_mul (-4)
    refine h2.congr_deriv ?_
    ring
  vanish_past_t s := by
    dsimp only
    rw [D.place_v]
    simp
  vanish_past_s t := by ring
  vanish_past_st t := by ring

theorem diamondQuarticField_contDiffAt (D : Diamond) :
    ContDiffAt ℝ 2 (diamondQuarticField D).phi D.future := by
  have hu : ContDiff ℝ 2 (fun p : Event =>
      ((p.1 + p.2) - (D.past.1 + D.past.2)) / D.widthU) :=
    (((contDiff_fst.add contDiff_snd).sub contDiff_const).div_const D.widthU)
  have hv : ContDiff ℝ 2 (fun p : Event =>
      ((p.1 - p.2) - (D.past.1 - D.past.2)) / D.widthV) :=
    (((contDiff_fst.sub contDiff_snd).sub contDiff_const).div_const D.widthV)
  exact ((hu.pow 2).mul (hv.pow 2)).contDiffAt

theorem tiltedDiamond_quarticField_dalembertian_tendsto :
    Tendsto
      (fun density : ℝ≥0 =>
        ∫ ω, discreteDAlembertian2d tiltedDiamond density (diamondQuarticField tiltedDiamond).phi ω
          ∂poissonLaw tiltedDiamond (intensity tiltedDiamond density))
      atTop (nhds (-(2 / 3 : ℝ))) := by
  have hbox : (diamondQuarticField tiltedDiamond).boxAtTip = -(2 / 3 : ℝ) := by
    unfold DiamondTestField.boxAtTip diamondQuarticField
    rw [diamond_region_volume_real tiltedDiamond]
    norm_num [tiltedDiamond, Diamond.widthU, Diamond.widthV]
  rw [← hbox]
  exact expected_discreteDAlembertian2d_tendsto tiltedDiamond (diamondQuarticField tiltedDiamond)

def quarticWaveField : DiamondTestField unitDiamond where
  phi p := (p.1 ^ 2 - p.2 ^ 2) ^ 2
  phi_cont := by fun_prop
  ft s t := -2 * (1 - s) ^ 2 * (1 - t)
  fst s t := 4 * (1 - s) * (1 - t)
  fsst _ t := -4 * (1 - t)
  fsstt _ _ := 4
  ft_cont := by unfold Function.uncurry; fun_prop
  fst_cont := by unfold Function.uncurry; fun_prop
  fsst_cont := by unfold Function.uncurry; fun_prop
  fsstt_cont := by unfold Function.uncurry; fun_prop
  hasDerivAt_t s t := by
    have hrew : (fun τ : ℝ => ((unitDiamond.place (1 - s, 1 - τ)).1 ^ 2 -
        (unitDiamond.place (1 - s, 1 - τ)).2 ^ 2) ^ 2) =
        fun τ => (1 - s) ^ 2 * (1 - τ) ^ 2 := by
      ext τ
      simp only [unitDiamond, symmetricDiamond, Diamond.place, Diamond.linearPart,
        Diamond.scaling, Diamond.widthU, Diamond.widthV, nullEquiv, LinearEquiv.trans_apply,
        LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, Prod.mk_add_mk, zero_add]
      ring
    rw [hrew]
    have h1 := (hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id' t)
    have h2 := (h1.fun_pow 2).const_mul ((1 - s) ^ 2)
    refine h2.congr_deriv ?_
    simp only [Nat.reduceSub, pow_one]
    ring
  hasDerivAt_st s t := by
    have h1 := (hasDerivAt_const s (1 : ℝ)).fun_sub (hasDerivAt_id' s)
    have h2 := ((h1.fun_pow 2).const_mul (-2)).mul_const (1 - t)
    refine h2.congr_deriv ?_
    simp only [Nat.reduceSub, pow_one]
    ring
  hasDerivAt_sst s t := by
    have h1 := (hasDerivAt_const s (1 : ℝ)).fun_sub (hasDerivAt_id' s)
    have h2 := (h1.const_mul 4).mul_const (1 - t)
    refine h2.congr_deriv ?_
    ring
  hasDerivAt_sstt _ t := by
    have h1 := (hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id' t)
    have h2 := h1.const_mul (-4)
    refine h2.congr_deriv ?_
    ring
  vanish_past_t s := by
    simp only [unitDiamond, symmetricDiamond, Diamond.place, Diamond.linearPart,
      Diamond.scaling, Diamond.widthU, Diamond.widthV, nullEquiv, LinearEquiv.trans_apply,
      LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, Prod.mk_add_mk, zero_add]
    ring
  vanish_past_s t := by ring
  vanish_past_st t := by ring

theorem quarticWaveField_boxAtTip :
    quarticWaveField.boxAtTip = -16 := by
  unfold DiamondTestField.boxAtTip quarticWaveField unitDiamond
  rw [symmetricDiamond_volume_real 1 zero_lt_one]
  norm_num

theorem quarticWaveField_minkowskiBox_matches :
    -deriv (fun t => deriv (fun u => quarticWaveField.phi (u, 0)) t) 1 +
      deriv (fun x => deriv (fun y => quarticWaveField.phi (1, y)) x) 0 =
    quarticWaveField.boxAtTip := by
  have hdt1 : ∀ t : ℝ, HasDerivAt (fun u => quarticWaveField.phi (u, 0)) (4 * t ^ 3) t := by
    intro t
    have hrew : (fun u : ℝ => quarticWaveField.phi (u, 0)) = fun u => u ^ 4 := by
      ext u; simp [quarticWaveField]; ring
    rw [hrew]
    refine (hasDerivAt_pow 4 t).congr_deriv ?_
    norm_num
  have hdt2 : HasDerivAt (fun t => deriv (fun u => quarticWaveField.phi (u, 0)) t) 12 1 := by
    have heq : (fun t : ℝ => deriv (fun u => quarticWaveField.phi (u, 0)) t) =
        fun t => 4 * t ^ 3 := by
      ext t; exact (hdt1 t).deriv
    rw [heq]
    refine ((hasDerivAt_pow 3 (1 : ℝ)).const_mul 4).congr_deriv ?_
    norm_num
  have hdx1 : ∀ x : ℝ, HasDerivAt (fun y => quarticWaveField.phi (1, y))
      (-4 * x + 4 * x ^ 3) x := by
    intro x
    have hrew : (fun y : ℝ => quarticWaveField.phi (1, y)) = fun y => 1 - 2 * y ^ 2 + y ^ 4 := by
      ext y; simp [quarticWaveField]; ring
    rw [hrew]
    have h := ((hasDerivAt_const x (1 : ℝ)).fun_sub
      ((hasDerivAt_pow 2 x).const_mul 2)).fun_add (hasDerivAt_pow 4 x)
    refine h.congr_deriv ?_
    simp only [Nat.reduceSub, pow_one]
    ring
  have hdx2 : HasDerivAt (fun x => deriv (fun y => quarticWaveField.phi (1, y)) x) (-4) 0 := by
    have heq : (fun x : ℝ => deriv (fun y => quarticWaveField.phi (1, y)) x) =
        fun x => -4 * x + 4 * x ^ 3 := by
      ext x; exact (hdx1 x).deriv
    rw [heq]
    have h := ((hasDerivAt_id' (0 : ℝ)).const_mul (-4)).fun_add
      ((hasDerivAt_pow 3 (0 : ℝ)).const_mul 4)
    refine h.congr_deriv ?_
    norm_num
  rw [hdt2.deriv, hdx2.deriv, quarticWaveField_boxAtTip]
  norm_num

theorem quarticWaveField_dalembertian_tendsto :
    Tendsto
      (fun density : ℝ≥0 =>
        ∫ ω, discreteDAlembertian2d unitDiamond density quarticWaveField.phi ω
          ∂poissonLaw unitDiamond (intensity unitDiamond density))
      atTop (nhds (-16 : ℝ)) := by
  rw [← quarticWaveField_boxAtTip]
  exact expected_discreteDAlembertian2d_tendsto unitDiamond quarticWaveField

assert_no_sorry tipLayerSum_eq_finset_sum
assert_no_sorry measurable_dalembertianLayerSum
assert_no_sorry measurable_discreteDAlembertian2d
assert_no_sorry integrable_dalembertianLayerSum
assert_no_sorry integrable_discreteDAlembertian2d
assert_no_sorry expected_fixedSizeTipLayerSum_succ
assert_no_sorry expected_dalembertianLayerSum
assert_no_sorry expected_discreteDAlembertian2d_integral
assert_no_sorry expected_discreteDAlembertian2d_ibp
assert_no_sorry expected_discreteDAlembertian2d_tendsto
assert_no_sorry expected_discreteDAlembertian2d_finiteVolume_tendsto
assert_no_sorry DiamondTestField.minkowskiBox_eq_boxAtTip
assert_no_sorry expected_discreteDAlembertian2d_tendsto_minkowskiBox
assert_no_sorry expected_discreteDAlembertian2d_const
assert_no_sorry expected_discreteDAlembertian2d_const_tendsto
assert_no_sorry discreteDAlembertian2d_empty_eq
assert_no_sorry discreteDAlembertian2d_const_fluctuates
assert_no_sorry diamondQuarticField_contDiffAt
assert_no_sorry tiltedDiamond_quarticField_dalembertian_tendsto
assert_no_sorry quarticWaveField_boxAtTip
assert_no_sorry quarticWaveField_minkowskiBox_matches
assert_no_sorry quarticWaveField_dalembertian_tendsto

assert_pure_kernel tipLayerSum
assert_pure_kernel fixedSizeTipLayerSum
assert_pure_kernel dalembertianLayerSum
assert_pure_kernel discreteDAlembertian2d
assert_pure_kernel tipLayerSum_eq_finset_sum
assert_pure_kernel measurable_fixedSizeTipLayerSum
assert_pure_kernel measurable_dalembertianLayerSum
assert_pure_kernel measurable_discreteDAlembertian2d
assert_pure_kernel integrable_dalembertianLayerSum
assert_pure_kernel integrable_discreteDAlembertian2d
assert_pure_kernel expected_fixedSizeTipLayerSum_succ
assert_pure_kernel expected_dalembertianLayerSum
assert_pure_kernel expected_discreteDAlembertian2d_integral
assert_pure_kernel DiamondTestField
assert_pure_kernel DiamondTestField.boxAtTip
assert_pure_kernel expected_discreteDAlembertian2d_ibp
assert_pure_kernel expected_discreteDAlembertian2d_tendsto
assert_pure_kernel expected_discreteDAlembertian2d_finiteVolume_tendsto
assert_pure_kernel DiamondTestField.minkowskiBox_eq_boxAtTip
assert_pure_kernel expected_discreteDAlembertian2d_tendsto_minkowskiBox
assert_pure_kernel expected_discreteDAlembertian2d_const
assert_pure_kernel expected_discreteDAlembertian2d_const_tendsto
assert_pure_kernel discreteDAlembertian2d_empty_eq
assert_pure_kernel discreteDAlembertian2d_const_fluctuates
assert_pure_kernel unitDiamond
assert_pure_kernel diamondQuarticField
assert_pure_kernel diamondQuarticField_contDiffAt
assert_pure_kernel tiltedDiamond_quarticField_dalembertian_tendsto
assert_pure_kernel quarticWaveField
assert_pure_kernel quarticWaveField_boxAtTip
assert_pure_kernel quarticWaveField_minkowskiBox_matches
assert_pure_kernel quarticWaveField_dalembertian_tendsto

end PhysProof.Pregeometry.BenincasaDowkerTwoDimensionalDAlembertian
