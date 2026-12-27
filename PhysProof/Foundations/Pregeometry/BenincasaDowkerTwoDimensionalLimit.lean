import PhysProof.Foundations.Pregeometry.BenincasaDowkerAction
import PhysProof.Foundations.Pregeometry.MyrheimMeyerPoisson
import PhysProof.Foundations.Pregeometry.BenincasaDowkerTwoDimensionalIntegrals
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Util.AssertNoSorry

/-! Two-dimensional BD continuum limit — Exact expectations and limit on flat diamonds. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped unitInterval ENNReal NNReal Nat Topology

namespace PhysProof.Pregeometry.BenincasaDowkerTwoDimensionalLimit

open MyrheimMeyerTwoDimensional MyrheimMeyerDiamondTransport
open MyrheimMeyerDiamondTransport.Diamond
open MyrheimMeyerPoisson
open BenincasaDowkerTwoDimensionalIntegrals

set_option genInjectivity false in
set_option genSizeOf false in
structure SprinkledPoint (S : Finset Event) where
  val : Event
  mem : val ∈ S

theorem SprinkledPoint.ext {S : Finset Event} {a b : SprinkledPoint S}
    (h : a.val = b.val) : a = b := by
  cases a
  cases b
  cases h
  rfl

def sprinkledPointEquivSubtype (S : Finset Event) :
    SprinkledPoint S ≃ {p : Event // p ∈ S} where
  toFun p := ⟨p.val, p.mem⟩
  invFun p := ⟨p.val, p.property⟩
  left_inv p := by cases p; rfl
  right_inv p := by cases p; rfl

@[instance_reducible]
def sprinkledPointFintype (S : Finset Event) : Fintype (SprinkledPoint S) :=
  Fintype.ofEquiv {p : Event // p ∈ S} (sprinkledPointEquivSubtype S).symm

@[instance_reducible]
def sprinkledPointPartialOrder (S : Finset Event) : PartialOrder (SprinkledPoint S) where
  le a b := Precedes a.val b.val
  le_refl a := (precedes_iff_null a.val a.val).mpr ⟨le_rfl, le_rfl⟩
  le_trans a b c hab hbc := by
    rcases (precedes_iff_null a.val b.val).mp hab with ⟨h1, h2⟩
    rcases (precedes_iff_null b.val c.val).mp hbc with ⟨h3, h4⟩
    exact (precedes_iff_null a.val c.val).mpr ⟨h1.trans h3, h2.trans h4⟩
  le_antisymm a b hab hba := by
    rcases (precedes_iff_null a.val b.val).mp hab with ⟨h1, h2⟩
    rcases (precedes_iff_null b.val a.val).mp hba with ⟨h3, h4⟩
    apply SprinkledPoint.ext
    ext <;> linarith

@[instance_reducible]
def sprinkledPointLocallyFiniteOrder (S : Finset Event) :
    @LocallyFiniteOrder (SprinkledPoint S) (sprinkledPointPartialOrder S).toPreorder := by
  letI : PartialOrder (SprinkledPoint S) := sprinkledPointPartialOrder S
  letI : Fintype (SprinkledPoint S) := sprinkledPointFintype S
  classical
  exact
    { finsetIcc := fun a b => Finset.univ.filter (fun z => a ≤ z ∧ z ≤ b)
      finsetIco := fun a b => Finset.univ.filter (fun z => a ≤ z ∧ z < b)
      finsetIoc := fun a b => Finset.univ.filter (fun z => a < z ∧ z ≤ b)
      finsetIoo := fun a b => Finset.univ.filter (fun z => a < z ∧ z < b)
      finset_mem_Icc := fun a b x => by simp
      finset_mem_Ico := fun a b x => by simp
      finset_mem_Ioc := fun a b x => by simp
      finset_mem_Ioo := fun a b x => by simp }

@[instance_reducible]
def sprinkledPointCausalSet (S : Finset Event) : CausalSet (SprinkledPoint S) where
  toPartialOrder := sprinkledPointPartialOrder S
  toLocallyFiniteOrder := sprinkledPointLocallyFiniteOrder S
  countable := @Finite.to_countable _ (@Finite.of_fintype _ (sprinkledPointFintype S))

theorem sprinkledPoint_card (S : Finset Event) :
    @Fintype.card (SprinkledPoint S) (sprinkledPointFintype S) = S.card := by
  let : Fintype (SprinkledPoint S) := sprinkledPointFintype S
  rw [Fintype.card_congr (sprinkledPointEquivSubtype S)]
  exact Fintype.card_coe S

def causalSetAction2d (S : Finset Event) : ℝ :=
  @benincasaDowkerAction (SprinkledPoint S)
    (sprinkledPointCausalSet S)
    (Classical.decEq _)
    (sprinkledPointFintype S)
    (Classical.decRel _)
    2 2

def causalSetIntervalCount (k : ℕ) (S : Finset Event) : ℝ :=
  letI : CausalSet (SprinkledPoint S) := sprinkledPointCausalSet S
  letI : DecidableEq (SprinkledPoint S) := Classical.decEq _
  letI : Fintype (SprinkledPoint S) := sprinkledPointFintype S
  letI : DecidableLE (SprinkledPoint S) := Classical.decRel _
  Finset.univ.sum fun x : SprinkledPoint S =>
    Finset.univ.sum fun y : SprinkledPoint S =>
      if x ≤ y ∧ x ≠ y then (orderIntervalCount x y k : ℝ) else 0

theorem causalSetAction2d_eq (S : Finset Event) :
    causalSetAction2d S = (S.card : ℝ) -
      2 * causalSetIntervalCount 0 S +
      4 * causalSetIntervalCount 1 S -
      2 * causalSetIntervalCount 2 S := by
  let : CausalSet (SprinkledPoint S) := sprinkledPointCausalSet S
  let : DecidableEq (SprinkledPoint S) := Classical.decEq _
  let : Fintype (SprinkledPoint S) := sprinkledPointFintype S
  let : DecidableLE (SprinkledPoint S) := Classical.decRel _
  unfold causalSetAction2d causalSetIntervalCount benincasaDowkerAction
  rw [sprinkledPoint_card S]
  have hcoef : bdElementCoefficient 2 = 1 := by simp [bdElementCoefficient]
  rw [hcoef, one_mul]
  have hterm : ∀ x y : SprinkledPoint S,
      (if x ≤ y ∧ x ≠ y then
        (Finset.range (2 + 1)).sum (fun k => bdCoefficient 2 k * (orderIntervalCount x y k : ℝ))
      else 0) =
      (-2 : ℝ) * (if x ≤ y ∧ x ≠ y then (orderIntervalCount x y 0 : ℝ) else 0) +
      (4 : ℝ) * (if x ≤ y ∧ x ≠ y then (orderIntervalCount x y 1 : ℝ) else 0) -
      (2 : ℝ) * (if x ≤ y ∧ x ≠ y then (orderIntervalCount x y 2 : ℝ) else 0) := by
    intro x y
    split_ifs with hxy
    · rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
      simp only [bdCoefficient, ↓reduceIte, bdCoefficient2d]
      norm_num
      ring
    · ring
  simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

theorem causalSetIntervalCount_eq_finset_sum [DecidableRel Precedes] (k : ℕ) (S : Finset Event) :
    causalSetIntervalCount k S =
      ∑ x ∈ S, ∑ y ∈ S,
        if Precedes x y ∧ x ≠ y then
          if (S.filter (fun z => z ≠ x ∧ z ≠ y ∧ Precedes x z ∧ Precedes z y)).card = k then
            (1 : ℝ)
          else 0
        else 0 := by
  let : CausalSet (SprinkledPoint S) := sprinkledPointCausalSet S
  let : DecidableEq (SprinkledPoint S) := Classical.decEq _
  let : Fintype (SprinkledPoint S) := sprinkledPointFintype S
  let : DecidableLE (SprinkledPoint S) := Classical.decRel _
  unfold causalSetIntervalCount
  have hopen : ∀ x y : SprinkledPoint S,
      (openCausalInterval x y).card =
        (S.filter (fun z => z ≠ x.val ∧ z ≠ y.val ∧
          Precedes x.val z ∧ Precedes z y.val)).card := by
    intro x y
    apply Finset.card_bij (fun z _ => z.val)
    · intro z hz
      simp only [openCausalInterval, causalInterval, Finset.mem_filter, Finset.mem_Icc] at hz
      rcases hz with ⟨⟨hxz, hzy⟩, hzx, hzyne⟩
      refine Finset.mem_filter.mpr ⟨z.mem, ?_, ?_, hxz, hzy⟩
      · intro h; exact hzx (SprinkledPoint.ext h)
      · intro h; exact hzyne (SprinkledPoint.ext h)
    · intro z₁ _ z₂ _ h; exact SprinkledPoint.ext h
    · intro e he
      rcases Finset.mem_filter.mp he with ⟨heS, hex, hey, hxe, hey'⟩
      refine ⟨⟨e, heS⟩, ?_, rfl⟩
      simp only [openCausalInterval, causalInterval, Finset.mem_filter, Finset.mem_Icc]
      refine ⟨⟨hxe, hey'⟩, ?_, ?_⟩
      · intro h; exact hex (congrArg SprinkledPoint.val h)
      · intro h; exact hey (congrArg SprinkledPoint.val h)
  have hterm : ∀ x y : SprinkledPoint S,
      (if x ≤ y ∧ x ≠ y then (orderIntervalCount x y k : ℝ) else 0) =
      (if Precedes x.val y.val ∧ x.val ≠ y.val then
        if (S.filter (fun z => z ≠ x.val ∧ z ≠ y.val ∧
            Precedes x.val z ∧ Precedes z y.val)).card = k then (1 : ℝ) else 0
      else 0) := by
    intro x y
    have hle_iff : x ≤ y ↔ Precedes x.val y.val := Iff.rfl
    have hne_iff : x ≠ y ↔ x.val ≠ y.val :=
      ⟨fun h he => h (SprinkledPoint.ext he), fun h he => h (congrArg SprinkledPoint.val he)⟩
    by_cases hxy : Precedes x.val y.val ∧ x.val ≠ y.val
    · have hxy' : x ≤ y ∧ x ≠ y := ⟨hle_iff.mpr hxy.1, hne_iff.mpr hxy.2⟩
      rw [ite_eq_left hxy', ite_eq_left hxy]
      simp only [orderIntervalCount, hopen x y]
      split_ifs <;> norm_num
    · have hxy' : ¬ (x ≤ y ∧ x ≠ y) := fun h => hxy ⟨hle_iff.mp h.1, hne_iff.mp h.2⟩
      rw [ite_eq_right hxy', ite_eq_right hxy]
  have hsum_eq :
      (∑ x : SprinkledPoint S, ∑ y : SprinkledPoint S,
        if x ≤ y ∧ x ≠ y then (orderIntervalCount x y k : ℝ) else 0) =
      ∑ x : SprinkledPoint S,
        (fun a => ∑ y : SprinkledPoint S,
          if Precedes a y.val ∧ a ≠ y.val then
            if (S.filter (fun z => z ≠ a ∧ z ≠ y.val ∧ Precedes a z ∧ Precedes z y.val)).card = k
            then (1 : ℝ) else 0
          else 0) x.val := by
    apply Finset.sum_congr rfl
    intro x _
    apply Finset.sum_congr rfl
    intro y _
    convert hterm x y
  rw [hsum_eq]
  have h1 :
      (∑ x : SprinkledPoint S,
        (fun a => ∑ y : SprinkledPoint S,
          if Precedes a y.val ∧ a ≠ y.val then
            if (S.filter (fun z => z ≠ a ∧ z ≠ y.val ∧ Precedes a z ∧ Precedes z y.val)).card = k
            then (1 : ℝ) else 0
          else 0) x.val) =
      ∑ x ∈ S, ∑ y : SprinkledPoint S,
        if Precedes x y.val ∧ x ≠ y.val then
          if (S.filter (fun z => z ≠ x ∧ z ≠ y.val ∧ Precedes x z ∧ Precedes z y.val)).card = k
          then (1 : ℝ) else 0
        else 0 := by
    apply Finset.sum_bij (fun x _ => x.val)
    · intro x _; exact x.mem
    · intro x₁ _ x₂ _ h; exact SprinkledPoint.ext h
    · intro e he; exact ⟨⟨e, he⟩, Finset.mem_univ _, rfl⟩
    · intro _ _; rfl
  rw [h1]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_bij (fun y _ => y.val)
  · intro y _; exact y.mem
  · intro y₁ _ y₂ _ h; exact SprinkledPoint.ext h
  · intro e he; exact ⟨⟨e, he⟩, Finset.mem_univ _, rfl⟩
  · intro _ _; rfl

def sprinkledFinset (ω : ℕ × (ℕ → Event)) : Finset Event :=
  (Finset.univ : Finset (Fin ω.1)).image (samplePrefix ω.1 ω.2)

def fixedSizeIntervalCount (n k : ℕ) (x : Fin n → Event) : ℝ :=
  causalSetIntervalCount k ((Finset.univ : Finset (Fin n)).image x)

def fixedSizeAction (n : ℕ) (x : Fin n → Event) : ℝ :=
  causalSetAction2d ((Finset.univ : Finset (Fin n)).image x)

def sprinkledIntervalCount (k : ℕ) (ω : ℕ × (ℕ → Event)) : ℝ :=
  causalSetIntervalCount k (sprinkledFinset ω)

def sprinkledAction (ω : ℕ × (ℕ → Event)) : ℝ :=
  causalSetAction2d (sprinkledFinset ω)

theorem sprinkledAction_eq_fixedSize (ω : ℕ × (ℕ → Event)) :
    sprinkledAction ω = fixedSizeAction ω.1 (samplePrefix ω.1 ω.2) := rfl

theorem sprinkledIntervalCount_eq_fixedSize (k : ℕ) (ω : ℕ × (ℕ → Event)) :
    sprinkledIntervalCount k ω = fixedSizeIntervalCount ω.1 k (samplePrefix ω.1 ω.2) := rfl

theorem sprinkledAction_eq (ω : ℕ × (ℕ → Event)) :
    sprinkledAction ω =
      ((sprinkledFinset ω).card : ℝ) -
      2 * sprinkledIntervalCount 0 ω +
      4 * sprinkledIntervalCount 1 ω -
      2 * sprinkledIntervalCount 2 ω :=
  causalSetAction2d_eq (sprinkledFinset ω)

private def isFirstOcc {n : ℕ} (x : Fin n → Event) (i : Fin n) : Prop :=
  ∀ j : Fin n, j < i → x j ≠ x i

private theorem firstOcc_injOn {n : ℕ} (x : Fin n → Event) [DecidablePred (isFirstOcc x)] :
    Set.InjOn x ((Finset.univ : Finset (Fin n)).filter (fun i => isFirstOcc x i)) := by
  intro i hi j hj hxy
  have hi' : isFirstOcc x i := by simpa using hi
  have hj' : isFirstOcc x j := by simpa using hj
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · exact (hj' i hlt hxy).elim
  · rfl
  · exact (hi' j hgt hxy.symm).elim

private theorem image_firstOcc {n : ℕ} (x : Fin n → Event) [DecidablePred (isFirstOcc x)] :
    ((Finset.univ : Finset (Fin n)).filter (fun i => isFirstOcc x i)).image x =
    (Finset.univ : Finset (Fin n)).image x := by
  ext e
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨i, _, rfl⟩; exact ⟨i, rfl⟩
  · rintro ⟨i, rfl⟩
    let T : Finset (Fin n) := Finset.univ.filter (fun j => x j = x i)
    have hTne : T.Nonempty := ⟨i, by simp [T]⟩
    let m := T.min' hTne
    have hm_mem : m ∈ T := Finset.min'_mem T hTne
    have hm_eq : x m = x i := (Finset.mem_filter.mp hm_mem).2
    refine ⟨m, ?_, hm_eq⟩
    intro j hj hjm
    have hjT : j ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hjm.trans hm_eq⟩
    exact (not_le_of_gt hj) (Finset.min'_le T j hjT)

private theorem measurableSet_precedes_pair {n : ℕ} (i j : Fin n) :
    MeasurableSet {x : Fin n → Event | Precedes (x i) (x j)} :=
  measurableSet_le (by fun_prop) (by fun_prop)

private theorem measurableSet_eq_pair {n : ℕ} (i j : Fin n) :
    MeasurableSet {x : Fin n → Event | x i = x j} :=
  measurableSet_eq_fun (measurable_pi_apply i) (measurable_pi_apply j)

private theorem measurableSet_isFirstOcc {n : ℕ} (i : Fin n) :
    MeasurableSet {x : Fin n → Event | isFirstOcc x i} := by
  have heq : {x : Fin n → Event | isFirstOcc x i} =
      ⋂ j ∈ (Finset.univ : Finset (Fin n)).filter (fun j => j < i),
        {x : Fin n → Event | x j = x i}ᶜ := by
    ext x
    simp [isFirstOcc]
  rw [heq]
  exact Finset.measurableSet_biInter _ fun j _ => (measurableSet_eq_pair j i).compl

theorem measurable_fixedSizeCard (n : ℕ) :
    Measurable (fun x : Fin n → Event =>
      (((Finset.univ : Finset (Fin n)).image x).card : ℝ)) := by
  classical
  have heq : (fun x : Fin n → Event => (((Finset.univ : Finset (Fin n)).image x).card : ℝ)) =
      fun x => ∑ i : Fin n, if isFirstOcc x i then (1 : ℝ) else 0 := by
    ext x
    rw [← image_firstOcc x, Finset.card_image_of_injOn (firstOcc_injOn x)]
    simp [Finset.sum_boole]
  rw [heq]
  exact Finset.measurable_sum Finset.univ fun i _ =>
    Measurable.ite (measurableSet_isFirstOcc i) measurable_const measurable_const

theorem measurable_fixedSizeIntervalCount (n k : ℕ) :
    Measurable (fixedSizeIntervalCount n k) := by
  classical
  have heq : fixedSizeIntervalCount n k = fun x : Fin n → Event =>
      ∑ i : Fin n, ∑ j : Fin n,
        if isFirstOcc x i ∧ isFirstOcc x j ∧ Precedes (x i) (x j) ∧ x i ≠ x j ∧
            (∑ l : Fin n,
              if isFirstOcc x l ∧ x l ≠ x i ∧ x l ≠ x j ∧
                  Precedes (x i) (x l) ∧ Precedes (x l) (x j) then (1 : ℕ) else 0) = k then
          (1 : ℝ)
        else 0 := by
    ext x
    unfold fixedSizeIntervalCount
    rw [causalSetIntervalCount_eq_finset_sum]
    set F : Finset (Fin n) := Finset.univ.filter (fun i => isFirstOcc x i)
    have him : F.image x = (Finset.univ : Finset (Fin n)).image x := image_firstOcc x
    have hinj : Set.InjOn x F := firstOcc_injOn x
    rw [← him, Finset.sum_image hinj]
    have hcard : ∀ i j : Fin n,
        ((F.image x).filter (fun z => z ≠ x i ∧ z ≠ x j ∧
            Precedes (x i) z ∧ Precedes z (x j))).card =
          ∑ l : Fin n,
            if isFirstOcc x l ∧ x l ≠ x i ∧ x l ≠ x j ∧
                Precedes (x i) (x l) ∧ Precedes (x l) (x j) then (1 : ℕ) else 0 := by
      intro i j
      rw [Finset.filter_image, Finset.card_image_of_injOn (hinj.mono (Finset.filter_subset _ _))]
      simp only [Finset.sum_boole, Nat.cast_id]
      congr 1
      ext l
      simp [F]
    have hinner : ∀ i ∈ F,
        (∑ y ∈ F.image x,
          if Precedes (x i) y ∧ x i ≠ y then
            if ((F.image x).filter (fun z => z ≠ x i ∧ z ≠ y ∧
                Precedes (x i) z ∧ Precedes z y)).card = k then (1 : ℝ) else 0
          else 0) =
        ∑ j : Fin n,
          if isFirstOcc x j ∧ Precedes (x i) (x j) ∧ x i ≠ x j ∧
              (∑ l : Fin n,
                if isFirstOcc x l ∧ x l ≠ x i ∧ x l ≠ x j ∧
                    Precedes (x i) (x l) ∧ Precedes (x l) (x j) then (1 : ℕ) else 0) = k then
            (1 : ℝ)
          else 0 := by
      intro i _
      rw [Finset.sum_image hinj]
      simp_rw [hcard i]
      trans (∑ j ∈ F,
        if Precedes (x i) (x j) ∧ x i ≠ x j ∧
            (∑ l : Fin n,
              if isFirstOcc x l ∧ x l ≠ x i ∧ x l ≠ x j ∧
                  Precedes (x i) (x l) ∧ Precedes (x l) (x j) then (1 : ℕ) else 0) = k then
          (1 : ℝ)
        else 0)
      · apply Finset.sum_congr rfl
        intro j _
        split_ifs <;> tauto
      · rw [Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro j _
        by_cases hj : isFirstOcc x j <;> simp [hj]
    rw [Finset.sum_congr rfl hinner]
    trans (∑ i ∈ Finset.univ,
      if isFirstOcc x i then
        ∑ j : Fin n,
          if isFirstOcc x j ∧ Precedes (x i) (x j) ∧ x i ≠ x j ∧
              (∑ l : Fin n,
                if isFirstOcc x l ∧ x l ≠ x i ∧ x l ≠ x j ∧
                    Precedes (x i) (x l) ∧ Precedes (x l) (x j) then (1 : ℕ) else 0) = k then
            (1 : ℝ)
          else 0
      else 0)
    · rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
    · apply Finset.sum_congr rfl
      intro i _
      by_cases hi : isFirstOcc x i <;> simp [hi]
  rw [heq]
  apply Finset.measurable_sum
  intro i _
  apply Finset.measurable_sum
  intro j _
  have hcount : Measurable (fun x : Fin n → Event =>
      ∑ l : Fin n,
        if isFirstOcc x l ∧ x l ≠ x i ∧ x l ≠ x j ∧
            Precedes (x i) (x l) ∧ Precedes (x l) (x j) then (1 : ℕ) else 0) := by
    apply Finset.measurable_sum
    intro l _
    have hP : MeasurableSet {x : Fin n → Event |
        isFirstOcc x l ∧ x l ≠ x i ∧ x l ≠ x j ∧
        Precedes (x i) (x l) ∧ Precedes (x l) (x j)} :=
      (measurableSet_isFirstOcc l).inter
        ((measurableSet_eq_pair l i).compl.inter
          ((measurableSet_eq_pair l j).compl.inter
            ((measurableSet_precedes_pair i l).inter (measurableSet_precedes_pair l j))))
    exact Measurable.ite hP measurable_const measurable_const
  have hcond : MeasurableSet {x : Fin n → Event |
      isFirstOcc x i ∧ isFirstOcc x j ∧ Precedes (x i) (x j) ∧ x i ≠ x j ∧
      (∑ l : Fin n,
        if isFirstOcc x l ∧ x l ≠ x i ∧ x l ≠ x j ∧
            Precedes (x i) (x l) ∧ Precedes (x l) (x j) then (1 : ℕ) else 0) = k} :=
    (measurableSet_isFirstOcc i).inter
      ((measurableSet_isFirstOcc j).inter
        ((measurableSet_precedes_pair i j).inter
          ((measurableSet_eq_pair i j).compl.inter (hcount (measurableSet_singleton k)))))
  exact Measurable.ite hcond measurable_const measurable_const

theorem measurable_fixedSizeAction (n : ℕ) : Measurable (fixedSizeAction n) := by
  have heq : fixedSizeAction n = fun x =>
      (((Finset.univ : Finset (Fin n)).image x).card : ℝ) -
      2 * fixedSizeIntervalCount n 0 x +
      4 * fixedSizeIntervalCount n 1 x -
      2 * fixedSizeIntervalCount n 2 x := by
    ext x
    exact causalSetAction2d_eq _
  rw [heq]
  exact (((measurable_fixedSizeCard n).sub
    (measurable_const.mul (measurable_fixedSizeIntervalCount n 0))).add
    (measurable_const.mul (measurable_fixedSizeIntervalCount n 1))).sub
    (measurable_const.mul (measurable_fixedSizeIntervalCount n 2))

theorem measurable_sprinkledIntervalCount (k : ℕ) :
    Measurable (sprinkledIntervalCount k) := by
  apply measurable_from_prod_countable_right
  intro n
  exact (measurable_fixedSizeIntervalCount n k).comp (measurable_samplePrefix n)

theorem measurable_sprinkledAction : Measurable sprinkledAction := by
  apply measurable_from_prod_countable_right
  intro n
  exact (measurable_fixedSizeAction n).comp (measurable_samplePrefix n)

theorem causalSetIntervalCount_nonneg (k : ℕ) (S : Finset Event) :
    0 ≤ causalSetIntervalCount k S := by
  classical
  rw [causalSetIntervalCount_eq_finset_sum]
  apply Finset.sum_nonneg
  intro x _
  apply Finset.sum_nonneg
  intro y _
  split_ifs <;> norm_num

theorem causalSetIntervalCount_le_card_sq (k : ℕ) (S : Finset Event) :
    causalSetIntervalCount k S ≤ (S.card : ℝ) ^ 2 := by
  classical
  rw [causalSetIntervalCount_eq_finset_sum]
  calc
    (∑ x ∈ S, ∑ y ∈ S,
        if Precedes x y ∧ x ≠ y then
          if (S.filter (fun z => z ≠ x ∧ z ≠ y ∧ Precedes x z ∧ Precedes z y)).card = k
          then (1 : ℝ) else 0
        else 0)
        ≤ ∑ _x ∈ S, ∑ _y ∈ S, (1 : ℝ) := by
          apply Finset.sum_le_sum
          intro x _
          apply Finset.sum_le_sum
          intro y _
          split_ifs <;> norm_num
    _ = (S.card : ℝ) ^ 2 := by
          simp [sq]

theorem sprinkledFinset_card_le (ω : ℕ × (ℕ → Event)) :
    (sprinkledFinset ω).card ≤ ω.1 := by
  unfold sprinkledFinset
  exact Finset.card_image_le.trans (by simp)

theorem sprinkledIntervalCount_nonneg (k : ℕ) (ω : ℕ × (ℕ → Event)) :
    0 ≤ sprinkledIntervalCount k ω :=
  causalSetIntervalCount_nonneg k (sprinkledFinset ω)

theorem sprinkledIntervalCount_le_sq (k : ℕ) (ω : ℕ × (ℕ → Event)) :
    sprinkledIntervalCount k ω ≤ (ω.1 : ℝ) ^ 2 := by
  unfold sprinkledIntervalCount
  have h1 := causalSetIntervalCount_le_card_sq k (sprinkledFinset ω)
  have h2 : ((sprinkledFinset ω).card : ℝ) ≤ (ω.1 : ℝ) := by
    exact_mod_cast sprinkledFinset_card_le ω
  have h0 : (0 : ℝ) ≤ ((sprinkledFinset ω).card : ℝ) := by positivity
  nlinarith

theorem norm_sprinkledAction_le (ω : ℕ × (ℕ → Event)) :
    ‖sprinkledAction ω‖ ≤ (ω.1 : ℝ) + 8 * (ω.1 : ℝ) ^ 2 := by
  rw [sprinkledAction_eq, Real.norm_eq_abs]
  have hc0 : (0 : ℝ) ≤ ((sprinkledFinset ω).card : ℝ) := by positivity
  have hc1 : ((sprinkledFinset ω).card : ℝ) ≤ (ω.1 : ℝ) := by
    exact_mod_cast sprinkledFinset_card_le ω
  have h00 := sprinkledIntervalCount_nonneg 0 ω
  have h01 := sprinkledIntervalCount_le_sq 0 ω
  have h10 := sprinkledIntervalCount_nonneg 1 ω
  have h11 := sprinkledIntervalCount_le_sq 1 ω
  have h20 := sprinkledIntervalCount_nonneg 2 ω
  have h21 := sprinkledIntervalCount_le_sq 2 ω
  rw [abs_le]
  constructor <;> linarith

theorem integrable_fixedSizeIntervalCount (D : Diamond) (n k : ℕ) :
    Integrable (fixedSizeIntervalCount n k) (D.iidLaw n) := by
  apply (integrable_const ((n : ℝ) ^ 2)).mono'
    (measurable_fixedSizeIntervalCount n k).aestronglyMeasurable
  exact Filter.Eventually.of_forall fun x => by
    have h0 : 0 ≤ fixedSizeIntervalCount n k x := causalSetIntervalCount_nonneg k _
    have h1 : fixedSizeIntervalCount n k x ≤ (n : ℝ) ^ 2 := by
      unfold fixedSizeIntervalCount
      have ha := causalSetIntervalCount_le_card_sq k ((Finset.univ : Finset (Fin n)).image x)
      have hb : (((Finset.univ : Finset (Fin n)).image x).card : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast (Finset.card_image_le.trans
          (by simp : (Finset.univ : Finset (Fin n)).card ≤ n))
      have h0' : (0 : ℝ) ≤ (((Finset.univ : Finset (Fin n)).image x).card : ℝ) := by positivity
      nlinarith
    rw [Real.norm_of_nonneg h0]
    exact h1

theorem integrable_fixedSizeAction (D : Diamond) (n : ℕ) :
    Integrable (fixedSizeAction n) (D.iidLaw n) := by
  apply (integrable_const ((n : ℝ) + 8 * (n : ℝ) ^ 2)).mono'
    (measurable_fixedSizeAction n).aestronglyMeasurable
  exact Filter.Eventually.of_forall fun x => by
    have h := norm_sprinkledAction_le (n, fun i => if h : i < n then x ⟨i, h⟩ else (0, 0))
    have hpref : samplePrefix n (fun i => if h : i < n then x ⟨i, h⟩ else (0, 0)) = x := by
      funext i
      simp [samplePrefix, i.isLt]
    simpa only [sprinkledAction_eq_fixedSize, hpref] using h

theorem integrable_sprinkledIntervalCount (D : Diamond) (r : ℝ≥0) (k : ℕ) :
    Integrable (sprinkledIntervalCount k) (poissonLaw D r) := by
  apply ((integrable_size_square r).comp_fst (PoissonSpatial.placementLaw D.law)).mono_nonneg
    (measurable_sprinkledIntervalCount k).aestronglyMeasurable
  · exact Filter.Eventually.of_forall (sprinkledIntervalCount_nonneg k)
  · exact Filter.Eventually.of_forall (sprinkledIntervalCount_le_sq k)

theorem integrable_sprinkledAction_product (D : Diamond) (ν : Measure ℕ)
    (h1 : Integrable (fun n : ℕ => (n : ℝ)) ν)
    (h2 : Integrable (fun n : ℕ => (n : ℝ) ^ 2) ν) :
    Integrable sprinkledAction (ν.prod (PoissonSpatial.placementLaw D.law)) := by
  have hdom : Integrable (fun ω : ℕ × (ℕ → Event) => (ω.1 : ℝ) + 8 * (ω.1 : ℝ) ^ 2)
      (ν.prod (PoissonSpatial.placementLaw D.law)) :=
    (h1.comp_fst (PoissonSpatial.placementLaw D.law)).add
      ((h2.const_mul 8).comp_fst (PoissonSpatial.placementLaw D.law))
  exact hdom.mono' measurable_sprinkledAction.aestronglyMeasurable
    (Filter.Eventually.of_forall norm_sprinkledAction_le)

theorem integrable_sprinkledAction (D : Diamond) (r : ℝ≥0) :
    Integrable sprinkledAction (poissonLaw D r) :=
  integrable_sprinkledAction_product D (poissonMeasure r)
    (PoissonCount.integrable_count r) (integrable_size_square r)

def nullOpenCount {n : ℕ} (ω : Sample n) (i j : Fin n) : ℕ := by
  classical
  exact (Finset.univ.filter (fun l : Fin n =>
    (ω i).1 < (ω l).1 ∧ (ω l).1 < (ω j).1 ∧
    (ω i).2 < (ω l).2 ∧ (ω l).2 < (ω j).2)).card

def nullPairIndicator {n : ℕ} (k : ℕ) (i j : Fin n) (ω : Sample n) : ℝ := by
  classical
  exact if (ω i).1 < (ω j).1 ∧ (ω i).2 < (ω j).2 ∧ nullOpenCount ω i j = k then 1 else 0

def nullIntervalCount (n k : ℕ) (ω : Sample n) : ℝ :=
  ∑ ij ∈ (Finset.univ : Finset (Fin n)).offDiag, nullPairIndicator k ij.1 ij.2 ω

private theorem measurable_nullPairIndicator {n : ℕ} (k : ℕ) (i j : Fin n) :
    Measurable (nullPairIndicator (n := n) k i j) := by
  classical
  have hcount : Measurable (fun ω : Sample n => nullOpenCount ω i j) := by
    have heq : (fun ω : Sample n => nullOpenCount ω i j) =
        fun ω => ∑ l : Fin n,
          if (ω i).1 < (ω l).1 ∧ (ω l).1 < (ω j).1 ∧
             (ω i).2 < (ω l).2 ∧ (ω l).2 < (ω j).2 then (1 : ℕ) else 0 := by
      ext ω
      simp [nullOpenCount, Finset.sum_boole]
    rw [heq]
    apply Finset.measurable_sum
    intro l _
    have hP : MeasurableSet {ω : Sample n |
        (ω i).1 < (ω l).1 ∧ (ω l).1 < (ω j).1 ∧
        (ω i).2 < (ω l).2 ∧ (ω l).2 < (ω j).2} :=
      (measurableSet_lt (by fun_prop) (by fun_prop)).inter
      ((measurableSet_lt (by fun_prop) (by fun_prop)).inter
      ((measurableSet_lt (by fun_prop) (by fun_prop)).inter
      (measurableSet_lt (by fun_prop) (by fun_prop))))
    exact Measurable.ite hP measurable_const measurable_const
  have hcond : MeasurableSet {ω : Sample n |
      (ω i).1 < (ω j).1 ∧ (ω i).2 < (ω j).2 ∧ nullOpenCount ω i j = k} :=
    (measurableSet_lt (by fun_prop) (by fun_prop)).inter
    ((measurableSet_lt (by fun_prop) (by fun_prop)).inter
      (hcount (measurableSet_singleton k)))
  exact Measurable.ite hcond measurable_const measurable_const

private theorem integrable_nullPairIndicator {n : ℕ} (k : ℕ) (i j : Fin n) :
    Integrable (nullPairIndicator (n := n) k i j) (sampleLaw n) := by
  apply (integrable_const (1 : ℝ)).mono' (measurable_nullPairIndicator k i j).aestronglyMeasurable
  exact Filter.Eventually.of_forall fun ω => by
    unfold nullPairIndicator
    split_ifs <;> norm_num

theorem fixedSizeIntervalCount_sampleMap_ae (D : Diamond) (n k : ℕ) :
    (fun ω : Sample n => fixedSizeIntervalCount n k (D.sampleMap ω)) =ᵐ[sampleLaw n]
      nullIntervalCount n k := by
  classical
  filter_upwards [sample_no_null_ae n] with ω hω
  unfold fixedSizeIntervalCount nullIntervalCount
  rw [causalSetIntervalCount_eq_finset_sum]
  have hinj : Function.Injective (D.sampleMap ω) := by
    intro i j hij
    by_contra hne
    have hp := D.event_injective hij
    exact hω i j hne (Or.inl (congrArg Prod.fst hp))
  rw [Finset.sum_image (fun a _ b _ h => hinj h)]
  have hinner : ∀ i : Fin n,
      (∑ y ∈ (Finset.univ : Finset (Fin n)).image (D.sampleMap ω),
        if Precedes (D.sampleMap ω i) y ∧ D.sampleMap ω i ≠ y then
          if (((Finset.univ : Finset (Fin n)).image (D.sampleMap ω)).filter
              (fun z => z ≠ D.sampleMap ω i ∧ z ≠ y ∧
                Precedes (D.sampleMap ω i) z ∧ Precedes z y)).card = k then (1 : ℝ) else 0
        else 0) =
      ∑ j : Fin n,
        if i ≠ j then nullPairIndicator k i j ω else 0 := by
    intro i
    rw [Finset.sum_image (fun a _ b _ h => hinj h)]
    apply Finset.sum_congr rfl
    intro j _
    by_cases hij : i = j
    · subst hij
      simp
    · rw [ite_eq_left hij]
      have hne_ev : D.sampleMap ω i ≠ D.sampleMap ω j := fun h => hij (hinj h)
      have hnonull := hω i j hij
      have hcoords : (ω i).1 ≠ (ω j).1 ∧ (ω i).2 ≠ (ω j).2 := by
        simpa only [nullBoundary, Set.mem_ofPred_eq, not_or] using hnonull
      have hprec_iff : Precedes (D.sampleMap ω i) (D.sampleMap ω j) ↔
          (ω i).1 < (ω j).1 ∧ (ω i).2 < (ω j).2 := by
        simp only [Diamond.sampleMap, D.event_precedes_iff, le_iff_lt_or_eq,
          hcoords.1, hcoords.2, or_false]
      have hcard_eq :
          (((Finset.univ : Finset (Fin n)).image (D.sampleMap ω)).filter
            (fun z => z ≠ D.sampleMap ω i ∧ z ≠ D.sampleMap ω j ∧
              Precedes (D.sampleMap ω i) z ∧ Precedes z (D.sampleMap ω j))).card =
          nullOpenCount ω i j := by
        rw [Finset.filter_image, Finset.card_image_of_injOn
          (fun a _ b _ h => hinj h)]
        unfold nullOpenCount
        congr 1
        ext l
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨hli, hlj, hpil, hplj⟩
          have hli' : i ≠ l := fun h => hli (congrArg (D.sampleMap ω) h.symm)
          have hlj' : l ≠ j := fun h => hlj (congrArg (D.sampleMap ω) h)
          have hci : (ω i).1 ≠ (ω l).1 ∧ (ω i).2 ≠ (ω l).2 := by
            simpa only [nullBoundary, Set.mem_ofPred_eq, not_or] using hω i l hli'
          have hcj : (ω l).1 ≠ (ω j).1 ∧ (ω l).2 ≠ (ω j).2 := by
            simpa only [nullBoundary, Set.mem_ofPred_eq, not_or] using hω l j hlj'
          simp only [Diamond.sampleMap, D.event_precedes_iff, le_iff_lt_or_eq,
            hci.1, hci.2, hcj.1, hcj.2, or_false] at hpil hplj
          exact ⟨hpil.1, hplj.1, hpil.2, hplj.2⟩
        · rintro ⟨h1, h2, h3, h4⟩
          have hli : l ≠ i := fun h => by subst h; exact lt_irrefl _ h1
          have hlj : l ≠ j := fun h => by subst h; exact lt_irrefl _ h2
          refine ⟨fun h => hli (hinj h), fun h => hlj (hinj h), ?_, ?_⟩
          · exact (D.event_precedes_iff (ω i) (ω l)).mpr ⟨h1.le, h3.le⟩
          · exact (D.event_precedes_iff (ω l) (ω j)).mpr ⟨h2.le, h4.le⟩
      unfold nullPairIndicator
      by_cases h1 : (ω i).1 < (ω j).1 ∧ (ω i).2 < (ω j).2 <;>
        by_cases h2 : nullOpenCount ω i j = k <;>
        simp [hprec_iff, hcard_eq, hne_ev, h1, h2]
  simp_rw [hinner]
  have hoff : (Finset.univ : Finset (Fin n)).offDiag =
      ((Finset.univ : Finset (Fin n)) ×ˢ (Finset.univ : Finset (Fin n))).filter
        (fun ij => ij.1 ≠ ij.2) := by
    ext ⟨i, j⟩
    simp [Finset.mem_offDiag]
  rw [hoff, Finset.sum_filter, Finset.sum_product]

private theorem expected_nullPairIndicator_perm {m : ℕ} (k : ℕ)
    (i j : Fin (m + 2)) (hij : i ≠ j) :
    (∫ ω : Sample (m + 2), nullPairIndicator k i j ω ∂sampleLaw (m + 2)) =
      ∫ ω : Sample (m + 2), nullPairIndicator k 0 1 ω ∂sampleLaw (m + 2) := by
  let τ₁ : Equiv.Perm (Fin (m + 2)) := Equiv.swap 0 i
  let j' : Fin (m + 2) := τ₁.symm j
  have hj'0 : j' ≠ 0 := by
    intro h
    have : j = i := by
      have h1 := congrArg τ₁ h
      simpa [j', τ₁] using h1
    exact hij this.symm
  let τ₂ : Equiv.Perm (Fin (m + 2)) := Equiv.swap 1 j'
  let perm : Equiv.Perm (Fin (m + 2)) := τ₂.trans τ₁
  have hperm0 : perm 0 = i := by
    dsimp [perm, τ₂, τ₁]
    have h01 : (0 : Fin (m + 2)) ≠ 1 := by
      intro h
      have hv := congrArg Fin.val h
      simp at hv
    rw [Equiv.swap_apply_of_ne_of_ne h01 hj'0.symm, Equiv.swap_apply_left]
  have hperm1 : perm 1 = j := by
    dsimp [perm, τ₂, τ₁]
    rw [Equiv.swap_apply_left]
    exact τ₁.apply_symm_apply j
  have hmp : MeasurePreserving
      (MeasurableEquiv.piCongrLeft (fun _ : Fin (m + 2) => NullPoint) perm.symm)
      (sampleLaw (m + 2)) (sampleLaw (m + 2)) :=
    MeasureTheory.measurePreserving_piCongrLeft
      (fun _ : Fin (m + 2) => (volume : Measure NullPoint)) perm.symm
  have hmap := integral_map_of_stronglyMeasurable (μ := sampleLaw (m + 2)) hmp.measurable
    (measurable_nullPairIndicator (n := m + 2) k 0 1).stronglyMeasurable
  rw [hmp.map_eq] at hmap
  rw [hmap]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun ω => ?_
  have heval : ∀ t : Fin (m + 2),
      MeasurableEquiv.piCongrLeft
        (fun _ : Fin (m + 2) => NullPoint) perm.symm ω t = ω (perm t) := by
    intro t
    change Equiv.piCongrLeft (fun _ : Fin (m + 2) => NullPoint) perm.symm ω t = ω (perm t)
    simp [Equiv.piCongrLeft_apply]
  classical
  unfold nullPairIndicator nullOpenCount
  simp_rw [heval, hperm0, hperm1]
  have hcard :
      (Finset.univ.filter (fun l : Fin (m + 2) =>
        (ω i).1 < (ω (perm l)).1 ∧ (ω (perm l)).1 < (ω j).1 ∧
        (ω i).2 < (ω (perm l)).2 ∧ (ω (perm l)).2 < (ω j).2)).card =
      (Finset.univ.filter (fun l : Fin (m + 2) =>
        (ω i).1 < (ω l).1 ∧ (ω l).1 < (ω j).1 ∧
        (ω i).2 < (ω l).2 ∧ (ω l).2 < (ω j).2)).card := by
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

private theorem unitInterval_volume_Ioo (a b : I) :
    (volume : Measure I) (Set.Ioo a b) = ENNReal.ofReal ((b : ℝ) - a) := by
  have hpre : ((↑) : I → ℝ) ⁻¹' Set.Ioo (a : ℝ) (b : ℝ) = Set.Ioo a b := by
    ext x; rfl
  rw [← hpre, unitInterval.measurePreserving_subtypeVal.measure_preimage
    measurableSet_Ioo.nullMeasurableSet, Measure.restrict_apply measurableSet_Ioo]
  have hinter : Set.Ioo (a : ℝ) (b : ℝ) ∩ (I : Set ℝ) = Set.Ioo (a : ℝ) (b : ℝ) := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_Ioo, Set.mem_Icc]
    constructor
    · exact And.left
    · intro hx
      exact ⟨hx, le_trans a.property.1 hx.1.le, le_trans hx.2.le b.property.2⟩
  rw [hinter, Real.volume_Ioo]

private theorem nullBox_measure_real (p q : NullPoint) (h1 : p.1 < q.1) (h2 : p.2 < q.2) :
    (volume : Measure NullPoint).real (Set.Ioo p.1 q.1 ×ˢ Set.Ioo p.2 q.2) =
      ((q.1 : ℝ) - p.1) * ((q.2 : ℝ) - p.2) := by
  rw [measureReal_def, Measure.volume_eq_prod, Measure.prod_prod,
    unitInterval_volume_Ioo p.1 q.1, unitInterval_volume_Ioo p.2 q.2,
    ← ENNReal.ofReal_mul (sub_nonneg.mpr h1.le),
    ENNReal.toReal_ofReal (mul_nonneg (sub_nonneg.mpr h1.le) (sub_nonneg.mpr h2.le))]

private theorem binomial_box_measure (m k : ℕ) (B : Set NullPoint) [DecidablePred (· ∈ B)]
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
    rw [measureReal_def, sampleLaw, Measure.pi_pi]
    rw [ENNReal.toReal_prod]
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
    have h1 : (Finset.univ.filter (fun l : Fin m => l ∈ T)).card = k := by
      simpa using hTcard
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
  · rw [ite_eq_left hkm]
    ring
  · rw [ite_eq_right hkm, Nat.choose_eq_zero_of_lt (not_le.mp hkm)]
    simp

private theorem nullOpenCount_split {m : ℕ} (ω : Sample (m + 2)) (p q : NullPoint) (z : Sample m)
    [DecidablePred (fun x : NullPoint => x ∈ Set.Ioo p.1 q.1 ×ˢ Set.Ioo p.2 q.2)]
    (h0 : ω 0 = p) (h1 : ω 1 = q) (hsucc : ∀ l : Fin m, ω l.succ.succ = z l) :
    nullOpenCount ω 0 1 =
      (Finset.univ.filter (fun l : Fin m =>
        z l ∈ Set.Ioo p.1 q.1 ×ˢ Set.Ioo p.2 q.2)).card := by
  classical
  unfold nullOpenCount
  rw [h0, h1]
  apply Finset.card_bij (fun l hl =>
    ⟨l.val - 2, by
      have hne0 : l ≠ 0 := by
        intro hl0
        have hlt := (Finset.mem_filter.mp hl).2.1
        rw [hl0, h0] at hlt
        exact lt_irrefl _ hlt
      have hne1 : l ≠ 1 := by
        intro hl1
        have hlt := (Finset.mem_filter.mp hl).2.2.1
        rw [hl1, h1] at hlt
        exact lt_irrefl _ hlt
      have hv0 : l.val ≠ 0 := fun h => hne0 (Fin.ext h)
      have hv1 : l.val ≠ 1 := fun h => hne1 (Fin.ext h)
      omega⟩)
  · intro l hl
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_prod, Set.mem_Ioo]
    have hne0 : l ≠ 0 := by
      intro hl0
      have hlt := (Finset.mem_filter.mp hl).2.1
      rw [hl0, h0] at hlt
      exact lt_irrefl _ hlt
    have hne1 : l ≠ 1 := by
      intro hl1
      have hlt := (Finset.mem_filter.mp hl).2.2.1
      rw [hl1, h1] at hlt
      exact lt_irrefl _ hlt
    have hv0 : l.val ≠ 0 := fun h => hne0 (Fin.ext h)
    have hv1 : l.val ≠ 1 := fun h => hne1 (Fin.ext h)
    have hidx : (⟨l.val - 2, by omega⟩ : Fin m).succ.succ = l := by
      ext; simp; omega
    have hzl : z ⟨l.val - 2, by omega⟩ = ω l := by
      rw [← hsucc, hidx]
    rw [hzl]
    rcases (Finset.mem_filter.mp hl).2 with ⟨ha, hb, hc, hd⟩
    exact ⟨⟨ha, hb⟩, ⟨hc, hd⟩⟩
  · intro l₁ hl₁ l₂ hl₂ heq
    have h1_0 : l₁.val ≠ 0 := fun h => by
      have hlt := (Finset.mem_filter.mp hl₁).2.1
      have hl : l₁ = 0 := Fin.ext h
      rw [hl, h0] at hlt
      exact lt_irrefl _ hlt
    have h1_1 : l₁.val ≠ 1 := fun h => by
      have hlt := (Finset.mem_filter.mp hl₁).2.2.1
      have hl : l₁ = 1 := Fin.ext h
      rw [hl, h1] at hlt
      exact lt_irrefl _ hlt
    have h2_0 : l₂.val ≠ 0 := fun h => by
      have hlt := (Finset.mem_filter.mp hl₂).2.1
      have hl : l₂ = 0 := Fin.ext h
      rw [hl, h0] at hlt
      exact lt_irrefl _ hlt
    have h2_1 : l₂.val ≠ 1 := fun h => by
      have hlt := (Finset.mem_filter.mp hl₂).2.2.1
      have hl : l₂ = 1 := Fin.ext h
      rw [hl, h1] at hlt
      exact lt_irrefl _ hlt
    have hv : l₁.val - 2 = l₂.val - 2 := congrArg Fin.val heq
    exact Fin.ext (by omega)
  · intro l hl
    refine ⟨l.succ.succ, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, hsucc]
      rcases (Finset.mem_filter.mp hl).2 with ⟨⟨ha, hb⟩, ⟨hc, hd⟩⟩
      exact ⟨ha, hb, hc, hd⟩
    · ext; simp

private theorem expected_nullPairIndicator_zero_one (m k : ℕ) :
    (∫ ω : Sample (m + 2), nullPairIndicator k 0 1 ω ∂sampleLaw (m + 2)) =
      ∫ y in (0 : ℝ)..1, ∫ x in (0 : ℝ)..1, (1 - x) * (1 - y) * binomWeight m k (x * y) := by
  classical
  let e₁ := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 2) => NullPoint) 0
  let e₂ := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => NullPoint) 0
  have hmp₁ : MeasurePreserving e₁ (sampleLaw (m + 2))
      ((volume : Measure NullPoint).prod (sampleLaw (m + 1))) :=
    measurePreserving_piFinSuccAbove (fun _ : Fin (m + 2) => (volume : Measure NullPoint)) 0
  have hmp₂ : MeasurePreserving e₂ (sampleLaw (m + 1))
      ((volume : Measure NullPoint).prod (sampleLaw m)) :=
    measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => (volume : Measure NullPoint)) 0
  let g₁ : NullPoint × Sample (m + 1) → ℝ := fun px =>
    nullPairIndicator k 0 1 (e₁.symm px)
  have hg₁_meas : Measurable g₁ :=
    (measurable_nullPairIndicator k 0 1).comp e₁.symm.measurable
  have hg₁_int : Integrable g₁ ((volume : Measure NullPoint).prod (sampleLaw (m + 1))) := by
    rw [← hmp₁.map_eq]
    exact (integrable_map_measure hg₁_meas.aestronglyMeasurable hmp₁.aemeasurable).mpr
      (by simpa [g₁, Function.comp_def] using integrable_nullPairIndicator (n := m + 2) k 0 1)
  have hstep1 : (∫ ω : Sample (m + 2), nullPairIndicator k 0 1 ω ∂sampleLaw (m + 2)) =
      ∫ p : NullPoint, ∫ ω' : Sample (m + 1), g₁ (p, ω') ∂sampleLaw (m + 1) := by
    have hmap := integral_map_of_stronglyMeasurable (μ := sampleLaw (m + 2))
      hmp₁.measurable hg₁_meas.stronglyMeasurable
    rw [hmp₁.map_eq] at hmap
    have hcomp : (fun ω : Sample (m + 2) => g₁ (e₁ ω)) = nullPairIndicator k 0 1 := by
      ext ω; simp [g₁]
    rw [hcomp] at hmap
    rw [← hmap, integral_prod _ hg₁_int]
  rw [hstep1]
  have hstep2 : ∀ p : NullPoint,
      (∫ ω' : Sample (m + 1), g₁ (p, ω') ∂sampleLaw (m + 1)) =
        ∫ q : NullPoint,
          if p.1 < q.1 ∧ p.2 < q.2 then
            binomWeight m k (((q.1 : ℝ) - p.1) * ((q.2 : ℝ) - p.2))
          else 0 := by
    intro p
    let g₂ : NullPoint × Sample m → ℝ := fun qz => g₁ (p, e₂.symm qz)
    have hg₂_meas : Measurable g₂ :=
      hg₁_meas.comp (measurable_const.prodMk e₂.symm.measurable)
    have hg₂_int : Integrable g₂ ((volume : Measure NullPoint).prod (sampleLaw m)) := by
      apply (integrable_const (1 : ℝ)).mono' hg₂_meas.aestronglyMeasurable
      exact Filter.Eventually.of_forall fun qz => by
        dsimp [g₂, g₁, nullPairIndicator]
        split_ifs <;> norm_num
    have hmap2 := integral_map_of_stronglyMeasurable (μ := sampleLaw (m + 1))
      hmp₂.measurable hg₂_meas.stronglyMeasurable
    rw [hmp₂.map_eq] at hmap2
    have hcomp2 : (fun ω' : Sample (m + 1) => g₂ (e₂ ω')) = fun ω' => g₁ (p, ω') := by
      ext ω'; simp [g₂]
    rw [hcomp2] at hmap2
    rw [← hmap2, integral_prod _ hg₂_int]
    apply integral_congr_ae
    refine Filter.Eventually.of_forall fun q => ?_
    have hval : ∀ z : Sample m,
        g₂ (q, z) =
          if p.1 < q.1 ∧ p.2 < q.2 then
            ({z' : Sample m |
              (Finset.univ.filter (fun l : Fin m =>
                z' l ∈ Set.Ioo p.1 q.1 ×ˢ Set.Ioo p.2 q.2)).card = k}).indicator
              (fun _ => (1 : ℝ)) z
          else 0 := by
      intro z
      dsimp [g₂, g₁, nullPairIndicator]
      have h0 : e₁.symm (p, e₂.symm (q, z)) 0 = p :=
        congrArg Prod.fst (e₁.apply_symm_apply (p, e₂.symm (q, z)))
      have hsucc1 : ∀ j : Fin (m + 1),
          e₁.symm (p, e₂.symm (q, z)) j.succ = e₂.symm (q, z) j := fun j =>
        congrArg (fun x => x.2 j) (e₁.apply_symm_apply (p, e₂.symm (q, z)))
      have h1 : e₁.symm (p, e₂.symm (q, z)) 1 = q :=
        (hsucc1 0).trans (congrArg Prod.fst (e₂.apply_symm_apply (q, z)))
      have hsucc : ∀ l : Fin m, e₁.symm (p, e₂.symm (q, z)) l.succ.succ = z l := fun l =>
        (hsucc1 l.succ).trans (congrArg (fun x => x.2 l) (e₂.apply_symm_apply (q, z)))
      rw [h0, h1]
      by_cases hpq : p.1 < q.1 ∧ p.2 < q.2
      · rw [ite_eq_left hpq]
        have hcnt := nullOpenCount_split (e₁.symm (p, e₂.symm (q, z))) p q z h0 h1 hsucc
        simp only [hpq, true_and, hcnt, Set.indicator, Set.mem_ofPred_eq]
      · rw [ite_eq_right hpq, ite_eq_right (fun h => hpq ⟨h.1, h.2.1⟩)]
    simp_rw [hval]
    by_cases hpq : p.1 < q.1 ∧ p.2 < q.2
    · simp_rw [ite_eq_left hpq]
      have hB : MeasurableSet (Set.Ioo p.1 q.1 ×ˢ Set.Ioo p.2 q.2) :=
        measurableSet_Ioo.prod measurableSet_Ioo
      have hset : MeasurableSet
          {z' : Sample m |
            (Finset.univ.filter (fun l : Fin m =>
              z' l ∈ Set.Ioo p.1 q.1 ×ˢ Set.Ioo p.2 q.2)).card = k} := by
        have hcnt_meas : Measurable (fun z' : Sample m =>
            ∑ l : Fin m, if z' l ∈ Set.Ioo p.1 q.1 ×ˢ Set.Ioo p.2 q.2 then (1 : ℕ) else 0) :=
          Finset.measurable_sum Finset.univ fun l _ =>
            Measurable.ite (hB.preimage (measurable_pi_apply l)) measurable_const measurable_const
        have heq : {z' : Sample m |
            (Finset.univ.filter (fun l : Fin m =>
              z' l ∈ Set.Ioo p.1 q.1 ×ˢ Set.Ioo p.2 q.2)).card = k} =
            (fun z' : Sample m =>
              ∑ l : Fin m,
                if z' l ∈ Set.Ioo p.1 q.1 ×ˢ Set.Ioo p.2 q.2 then (1 : ℕ) else 0) ⁻¹' {k} := by
          ext z'; simp [Finset.sum_boole]
        rw [heq]
        exact hcnt_meas (measurableSet_singleton k)
      rw [integral_indicator_const _ hset, smul_eq_mul, mul_one,
        binomial_box_measure m k _ hB, nullBox_measure_real p q hpq.1 hpq.2]
    · simp [hpq]
  simp_rw [hstep2]
  let F : NullPoint × NullPoint → ℝ := fun pq =>
    if pq.1.1 < pq.2.1 ∧ pq.1.2 < pq.2.2 then
      binomWeight m k (((pq.2.1 : ℝ) - pq.1.1) * ((pq.2.2 : ℝ) - pq.1.2))
    else 0
  have hF_meas : Measurable F := by
    have hset : MeasurableSet {pq : NullPoint × NullPoint | pq.1.1 < pq.2.1 ∧ pq.1.2 < pq.2.2} :=
      (measurableSet_lt (by fun_prop) (by fun_prop)).inter
        (measurableSet_lt (by fun_prop) (by fun_prop))
    have hbc : Continuous (fun pq : NullPoint × NullPoint =>
        binomWeight m k (((pq.2.1 : ℝ) - pq.1.1) * ((pq.2.2 : ℝ) - pq.1.2))) :=
      (continuous_binomWeight m k).comp
        (((continuous_subtypeVal.comp (continuous_fst.comp continuous_snd)).sub
          (continuous_subtypeVal.comp (continuous_fst.comp continuous_fst))).mul
        ((continuous_subtypeVal.comp (continuous_snd.comp continuous_snd)).sub
          (continuous_subtypeVal.comp (continuous_snd.comp continuous_fst))))
    exact Measurable.ite hset hbc.measurable measurable_const
  have hF_int : Integrable F ((volume : Measure NullPoint).prod (volume : Measure NullPoint)) := by
    apply (integrable_const (1 : ℝ)).mono' hF_meas.aestronglyMeasurable
    exact Filter.Eventually.of_forall fun pq => by
      dsimp [F]
      split_ifs with hpq
      · have h1 : 0 ≤ (pq.2.1 : ℝ) - pq.1.1 := sub_nonneg.mpr hpq.1.le
        have h2 : 0 ≤ (pq.2.2 : ℝ) - pq.1.2 := sub_nonneg.mpr hpq.2.le
        have h1' : (pq.2.1 : ℝ) - pq.1.1 ≤ 1 := by
          linarith [pq.1.1.property.1, pq.2.1.property.2]
        have h2' : (pq.2.2 : ℝ) - pq.1.2 ≤ 1 := by
          linarith [pq.1.2.property.1, pq.2.2.property.2]
        have ha0 : 0 ≤ ((pq.2.1 : ℝ) - pq.1.1) * ((pq.2.2 : ℝ) - pq.1.2) := mul_nonneg h1 h2
        have ha1 : ((pq.2.1 : ℝ) - pq.1.1) * ((pq.2.2 : ℝ) - pq.1.2) ≤ 1 := by nlinarith
        rw [abs_of_nonneg (binomWeight_nonneg ha0 ha1)]
        exact binomWeight_le_one ha0 ha1
      · simp
  rw [← integral_prod _ hF_int, ← Measure.volume_eq_prod]
  exact integral_nullPair_binomWeight m k

theorem expected_fixedSizeIntervalCount_add_two (D : Diamond) (m k : ℕ) :
    (∫ x, fixedSizeIntervalCount (m + 2) k x ∂D.iidLaw (m + 2)) =
      ((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) *
        ∫ y in (0 : ℝ)..1, ∫ x in (0 : ℝ)..1,
          (1 - x) * (1 - y) * binomWeight m k (x * y) := by
  rw [← (D.sampleMap_preserving (m + 2)).map_eq,
    integral_map_of_stronglyMeasurable (D.sampleMap_preserving (m + 2)).measurable
      (measurable_fixedSizeIntervalCount (m + 2) k).stronglyMeasurable]
  rw [integral_congr_ae (fixedSizeIntervalCount_sampleMap_ae D (m + 2) k)]
  unfold nullIntervalCount
  rw [integral_finsetSum _ (fun ij _ => integrable_nullPairIndicator k ij.1 ij.2)]
  have hconst : ∀ ij ∈ (Finset.univ : Finset (Fin (m + 2))).offDiag,
      (∫ ω : Sample (m + 2), nullPairIndicator k ij.1 ij.2 ω ∂sampleLaw (m + 2)) =
        ∫ y in (0 : ℝ)..1, ∫ x in (0 : ℝ)..1,
          (1 - x) * (1 - y) * binomWeight m k (x * y) := by
    intro ij hij
    rw [expected_nullPairIndicator_perm k ij.1 ij.2 (Finset.mem_offDiag.mp hij).2.2]
    exact expected_nullPairIndicator_zero_one m k
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.offDiag_card,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hcard : (((m + 2) * (m + 2) - (m + 2) : ℕ) : ℝ) =
      ((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) := by
    have hnat : (m + 2) * (m + 2) - (m + 2) = (m + 2) * (m + 1) := by
      have : (m + 2) * (m + 2) = (m + 2) * (m + 1) + (m + 2) := by ring
      omega
    exact_mod_cast hnat
  rw [hcard]

theorem fixedSizeIntervalCount_small {n : ℕ} (hn : n ≤ 1) (k : ℕ) (x : Fin n → Event) :
    fixedSizeIntervalCount n k x = 0 := by
  classical
  unfold fixedSizeIntervalCount
  rw [causalSetIntervalCount_eq_finset_sum]
  apply Finset.sum_eq_zero
  intro a ha
  apply Finset.sum_eq_zero
  intro b hb
  rcases Finset.mem_image.mp ha with ⟨i, _, rfl⟩
  rcases Finset.mem_image.mp hb with ⟨j, _, rfl⟩
  have hij : i = j := Fin.ext (by omega)
  simp [hij]

theorem fixedSizeAction_zero (x : Fin 0 → Event) : fixedSizeAction 0 x = 0 := by
  unfold fixedSizeAction
  rw [causalSetAction2d_eq]
  have h0 : fixedSizeIntervalCount 0 0 x = 0 := fixedSizeIntervalCount_small (by omega) 0 x
  have h1 : fixedSizeIntervalCount 0 1 x = 0 := fixedSizeIntervalCount_small (by omega) 1 x
  have h2 : fixedSizeIntervalCount 0 2 x = 0 := fixedSizeIntervalCount_small (by omega) 2 x
  unfold fixedSizeIntervalCount at h0 h1 h2
  have him : (Finset.univ : Finset (Fin 0)).image x = ∅ := by simp
  rw [him] at h0 h1 h2 ⊢
  simp [h0, h1, h2]

theorem fixedSizeAction_one (x : Fin 1 → Event) : fixedSizeAction 1 x = 1 := by
  unfold fixedSizeAction
  rw [causalSetAction2d_eq]
  have h0 : fixedSizeIntervalCount 1 0 x = 0 := fixedSizeIntervalCount_small (by omega) 0 x
  have h1 : fixedSizeIntervalCount 1 1 x = 0 := fixedSizeIntervalCount_small (by omega) 1 x
  have h2 : fixedSizeIntervalCount 1 2 x = 0 := fixedSizeIntervalCount_small (by omega) 2 x
  unfold fixedSizeIntervalCount at h0 h1 h2
  have him : ((Finset.univ : Finset (Fin 1)).image x).card = 1 := by
    rw [Finset.univ_unique, Finset.image_singleton, Finset.card_singleton]
  rw [him, h0, h1, h2]
  norm_num

theorem expected_fixedSizeAction_zero (D : Diamond) :
    (∫ x, fixedSizeAction 0 x ∂D.iidLaw 0) = 0 := by
  simp_rw [fixedSizeAction_zero]
  simp

theorem expected_fixedSizeAction_one (D : Diamond) :
    (∫ x, fixedSizeAction 1 x ∂D.iidLaw 1) = 1 := by
  simp_rw [fixedSizeAction_one]
  simp

theorem expected_fixedSizeAction_add_two (D : Diamond) (m : ℕ) :
    (∫ x, fixedSizeAction (m + 2) x ∂D.iidLaw (m + 2)) = 1 := by
  have heq : ∀ x : Fin (m + 2) → Event, fixedSizeAction (m + 2) x =
      (((Finset.univ : Finset (Fin (m + 2))).image x).card : ℝ) -
      2 * fixedSizeIntervalCount (m + 2) 0 x +
      4 * fixedSizeIntervalCount (m + 2) 1 x -
      2 * fixedSizeIntervalCount (m + 2) 2 x := fun x => causalSetAction2d_eq _
  have hcard_ae :
      (fun x : Fin (m + 2) → Event =>
        (((Finset.univ : Finset (Fin (m + 2))).image x).card : ℝ))
      =ᵐ[D.iidLaw (m + 2)] fun _ => ((m + 2 : ℕ) : ℝ) := by
    rw [← (D.sampleMap_preserving (m + 2)).map_eq]
    have hmeas : MeasurableSet {x : Fin (m + 2) → Event |
        (((Finset.univ : Finset (Fin (m + 2))).image x).card : ℝ) =
        ((m + 2 : ℕ) : ℝ)} :=
      measurableSet_eq_fun (measurable_fixedSizeCard (m + 2)) measurable_const
    rw [Filter.EventuallyEq, ae_map_iff (D.sampleMap_preserving (m + 2)).aemeasurable hmeas]
    filter_upwards [sample_no_null_ae (m + 2)] with ω hω
    have hinj : Function.Injective (D.sampleMap ω) := by
      intro i j hij
      by_contra hne
      exact hω i j hne (Or.inl (congrArg Prod.fst (D.event_injective hij)))
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  have hint_card : Integrable
      (fun x : Fin (m + 2) → Event =>
        (((Finset.univ : Finset (Fin (m + 2))).image x).card : ℝ))
      (D.iidLaw (m + 2)) :=
    (integrable_const ((m + 2 : ℕ) : ℝ)).congr hcard_ae.symm
  have hint0 : Integrable (fun x => 2 * fixedSizeIntervalCount (m + 2) 0 x) (D.iidLaw (m + 2)) :=
    (integrable_fixedSizeIntervalCount D (m + 2) 0).const_mul 2
  have hint1 : Integrable (fun x => 4 * fixedSizeIntervalCount (m + 2) 1 x) (D.iidLaw (m + 2)) :=
    (integrable_fixedSizeIntervalCount D (m + 2) 1).const_mul 4
  have hint2 : Integrable (fun x => 2 * fixedSizeIntervalCount (m + 2) 2 x) (D.iidLaw (m + 2)) :=
    (integrable_fixedSizeIntervalCount D (m + 2) 2).const_mul 2
  have hint01 : Integrable (fun x =>
      (((Finset.univ : Finset (Fin (m + 2))).image x).card : ℝ) -
      2 * fixedSizeIntervalCount (m + 2) 0 x) (D.iidLaw (m + 2)) :=
    hint_card.sub hint0
  have hint012 : Integrable (fun x =>
      (((Finset.univ : Finset (Fin (m + 2))).image x).card : ℝ) -
      2 * fixedSizeIntervalCount (m + 2) 0 x +
      4 * fixedSizeIntervalCount (m + 2) 1 x) (D.iidLaw (m + 2)) :=
    hint01.add hint1
  simp_rw [heq]
  rw [integral_sub hint012 hint2,
    integral_add hint01 hint1, integral_sub hint_card hint0,
    integral_congr_ae hcard_ae, integral_const, probReal_univ, one_smul,
    integral_const_mul, integral_const_mul, integral_const_mul,
    expected_fixedSizeIntervalCount_add_two D m 0,
    expected_fixedSizeIntervalCount_add_two D m 1,
    expected_fixedSizeIntervalCount_add_two D m 2]
  have hcomb :
      -2 * (∫ y in (0 : ℝ)..1, ∫ x in (0 : ℝ)..1, (1 - x) * (1 - y) * binomWeight m 0 (x * y)) +
      4 * (∫ y in (0 : ℝ)..1, ∫ x in (0 : ℝ)..1, (1 - x) * (1 - y) * binomWeight m 1 (x * y)) -
      2 * (∫ y in (0 : ℝ)..1, ∫ x in (0 : ℝ)..1, (1 - x) * (1 - y) * binomWeight m 2 (x * y)) =
      ∫ y in (0 : ℝ)..1, ∫ x in (0 : ℝ)..1, (1 - x) * (1 - y) * bdKernel2d m (x * y) := by
    have hcont_w : ∀ k : ℕ, Continuous (fun p : ℝ × ℝ =>
        (1 - p.2) * (1 - p.1) * binomWeight m k (p.2 * p.1)) := fun k =>
      ((continuous_const.sub continuous_snd).mul (continuous_const.sub continuous_fst)).mul
        ((continuous_binomWeight m k).comp (continuous_snd.mul continuous_fst))
    have hcont_out : ∀ k : ℕ, Continuous (fun y : ℝ =>
        ∫ x in (0 : ℝ)..1, (1 - x) * (1 - y) * binomWeight m k (x * y)) := fun k =>
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (hcont_w k) 0 1
    have hi0 : IntervalIntegrable (fun y : ℝ =>
        -2 * ∫ x in (0 : ℝ)..1, (1 - x) * (1 - y) * binomWeight m 0 (x * y)) volume 0 1 :=
      ((hcont_out 0).intervalIntegrable 0 1).const_mul (-2)
    have hi1 : IntervalIntegrable (fun y : ℝ =>
        4 * ∫ x in (0 : ℝ)..1, (1 - x) * (1 - y) * binomWeight m 1 (x * y)) volume 0 1 :=
      ((hcont_out 1).intervalIntegrable 0 1).const_mul 4
    have hi2 : IntervalIntegrable (fun y : ℝ =>
        2 * ∫ x in (0 : ℝ)..1, (1 - x) * (1 - y) * binomWeight m 2 (x * y)) volume 0 1 :=
      ((hcont_out 2).intervalIntegrable 0 1).const_mul 2
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add hi0 hi1,
      ← intervalIntegral.integral_sub (hi0.add hi1) hi2]
    apply intervalIntegral.integral_congr
    intro y _
    dsimp only
    have hcx : ∀ k : ℕ, Continuous (fun x : ℝ =>
        (1 - x) * (1 - y) * binomWeight m k (x * y)) := fun k =>
      ((continuous_const.sub continuous_id).mul continuous_const).mul
        ((continuous_binomWeight m k).comp (continuous_id.mul continuous_const))
    have hx0 : IntervalIntegrable (fun x : ℝ =>
        -2 * ((1 - x) * (1 - y) * binomWeight m 0 (x * y))) volume 0 1 :=
      ((hcx 0).intervalIntegrable 0 1).const_mul (-2)
    have hx1 : IntervalIntegrable (fun x : ℝ =>
        4 * ((1 - x) * (1 - y) * binomWeight m 1 (x * y))) volume 0 1 :=
      ((hcx 1).intervalIntegrable 0 1).const_mul 4
    have hx2 : IntervalIntegrable (fun x : ℝ =>
        2 * ((1 - x) * (1 - y) * binomWeight m 2 (x * y))) volume 0 1 :=
      ((hcx 2).intervalIntegrable 0 1).const_mul 2
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add hx0 hx1,
      ← intervalIntegral.integral_sub (hx0.add hx1) hx2]
    apply intervalIntegral.integral_congr
    intro x _
    unfold bdKernel2d
    ring
  have hdouble := integral_bdKernel2d_double m
  have hfact : ((m + 2 : ℕ) : ℝ) -
      2 * (((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) *
        ∫ y in (0 : ℝ)..1, ∫ x in (0 : ℝ)..1, (1 - x) * (1 - y) * binomWeight m 0 (x * y)) +
      4 * (((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) *
        ∫ y in (0 : ℝ)..1, ∫ x in (0 : ℝ)..1, (1 - x) * (1 - y) * binomWeight m 1 (x * y)) -
      2 * (((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) *
        ∫ y in (0 : ℝ)..1, ∫ x in (0 : ℝ)..1, (1 - x) * (1 - y) * binomWeight m 2 (x * y)) =
      ((m + 2 : ℕ) : ℝ) + ((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) *
        (-2 * (∫ y in (0 : ℝ)..1, ∫ x in (0 : ℝ)..1,
            (1 - x) * (1 - y) * binomWeight m 0 (x * y)) +
        4 * (∫ y in (0 : ℝ)..1, ∫ x in (0 : ℝ)..1,
            (1 - x) * (1 - y) * binomWeight m 1 (x * y)) -
        2 * (∫ y in (0 : ℝ)..1, ∫ x in (0 : ℝ)..1,
            (1 - x) * (1 - y) * binomWeight m 2 (x * y))) := by
    ring
  rw [hfact, hcomb, hdouble]
  have hne : ((m : ℝ) + 2) ≠ 0 := by positivity
  push_cast
  field_simp [hne]
  ring

theorem expected_fixedSizeAction_pos (D : Diamond) {n : ℕ} (hn : 1 ≤ n) :
    (∫ x, fixedSizeAction n x ∂D.iidLaw n) = 1 := by
  rcases n with _ | _ | m
  · omega
  · exact expected_fixedSizeAction_one D
  · exact expected_fixedSizeAction_add_two D m

theorem expected_fixedSizeAction (D : Diamond) (n : ℕ) :
    (∫ x, fixedSizeAction n x ∂D.iidLaw n) = if n = 0 then 0 else 1 := by
  cases n with
  | zero => simpa using expected_fixedSizeAction_zero D
  | succ m => simpa using expected_fixedSizeAction_pos D (Nat.succ_pos m)

theorem expected_sprinkledIntervalCount_slice (D : Diamond) (n k : ℕ) :
    (∫ x, sprinkledIntervalCount k (n, x) ∂PoissonSpatial.placementLaw D.law) =
      ∫ y, fixedSizeIntervalCount n k y ∂D.iidLaw n := by
  rw [← (samplePrefix_preserving D n).map_eq,
    integral_map_of_stronglyMeasurable (measurable_samplePrefix n)
      (measurable_fixedSizeIntervalCount n k).stronglyMeasurable]
  rfl

theorem expected_sprinkledAction_slice (D : Diamond) (n : ℕ) :
    (∫ x, sprinkledAction (n, x) ∂PoissonSpatial.placementLaw D.law) =
      if n = 0 then 0 else 1 := by
  rw [← expected_fixedSizeAction D n, ← (samplePrefix_preserving D n).map_eq,
    integral_map_of_stronglyMeasurable (measurable_samplePrefix n)
      (measurable_fixedSizeAction n).stronglyMeasurable]
  rfl

theorem expected_sprinkledIntervalCount (D : Diamond) (r : ℝ≥0) (k : ℕ) :
    (∫ ω, sprinkledIntervalCount k ω ∂poissonLaw D r) =
      (r : ℝ) ^ 2 * ∫ y in (0 : ℝ)..1, ∫ x in (0 : ℝ)..1,
        (1 - x) * (1 - y) * (((r : ℝ) * (x * y)) ^ k / (k.factorial : ℝ) *
          Real.exp (-((r : ℝ) * (x * y)))) := by
  rw [poissonLaw, PoissonSpatial.spatialLaw,
    integral_prod _ (integrable_sprinkledIntervalCount D r k)]
  simp_rw [expected_sprinkledIntervalCount_slice]
  rw [integral_poissonMeasure]
  let g : ℕ → ℝ := fun n =>
    (Real.exp (-(r : ℝ)) * (r : ℝ) ^ n / (n.factorial : ℝ)) *
      (∫ y, fixedSizeIntervalCount n k y ∂D.iidLaw n)
  have hg_sum : Summable g := by
    have hint : Integrable (fun n : ℕ => ∫ y, fixedSizeIntervalCount n k y ∂D.iidLaw n)
        (poissonMeasure r) := by
      have h1 := (integrable_sprinkledIntervalCount D r k).integral_prod_left
      simpa [poissonLaw, PoissonSpatial.spatialLaw, expected_sprinkledIntervalCount_slice] using h1
    rw [integrable_poissonMeasure_iff] at hint
    refine hint.congr fun n => ?_
    have h0 : 0 ≤ ∫ y, fixedSizeIntervalCount n k y ∂D.iidLaw n :=
      integral_nonneg fun y => causalSetIntervalCount_nonneg k _
    rw [Real.norm_of_nonneg h0]
  have hshift := hg_sum.tsum_eq_zero_add.trans
    (congrArg (g 0 + ·) (hg_sum.comp_injective Nat.succ_injective).tsum_eq_zero_add)
  have hg0 : g 0 = 0 := by
    simp [g, fixedSizeIntervalCount_small (show (0 : ℕ) ≤ 1 by omega)]
  have hg1 : g 1 = 0 := by
    simp [g, fixedSizeIntervalCount_small (show (1 : ℕ) ≤ 1 by omega)]
  change (∑' n : ℕ, g n) = _
  rw [hshift]
  dsimp only [Function.comp_apply]
  rw [hg0, hg1, zero_add, zero_add]
  have hterm : (fun m : ℕ => g (m + 2)) = fun m : ℕ =>
      (Real.exp (-(r : ℝ)) * (r : ℝ) ^ (m + 2) / ((m + 2).factorial : ℝ)) *
        (((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) *
          ∫ y in (0 : ℝ)..1, ∫ x in (0 : ℝ)..1,
            (1 - x) * (1 - y) * binomWeight m k (x * y)) := by
    ext m
    dsimp [g]
    rw [expected_fixedSizeIntervalCount_add_two D m k]
  change (∑' m : ℕ, g (m + 2)) = _
  rw [hterm]
  exact tsum_integral_poisson_binomWeight r k

theorem expected_sprinkledAction (D : Diamond) (r : ℝ≥0) :
    (∫ ω, sprinkledAction ω ∂poissonLaw D r) = 1 - Real.exp (-(r : ℝ)) := by
  rw [poissonLaw, PoissonSpatial.spatialLaw,
    integral_prod _ (integrable_sprinkledAction D r)]
  simp_rw [expected_sprinkledAction_slice]
  have hrew : (fun n : ℕ => if n = 0 then (0 : ℝ) else 1) =
      fun n => (1 : ℝ) - ({0} : Set ℕ).indicator (fun _ => (1 : ℝ)) n := by
    ext n
    by_cases hn : n = 0 <;> simp [hn]
  rw [hrew, integral_sub (integrable_const 1)
    ((integrable_const 1).indicator (measurableSet_singleton 0)),
    integral_const, probReal_univ, one_smul,
    integral_indicator_const _ (measurableSet_singleton 0), smul_eq_mul, mul_one,
    poissonMeasure_real_singleton]
  simp

theorem expected_sprinkledAction_bds2011_integral (D : Diamond) (r : ℝ≥0) :
    (∫ ω, sprinkledAction ω ∂poissonLaw D r) =
      (r : ℝ) - 2 * (r : ℝ) ^ 2 *
        ∫ y in (0 : ℝ)..1, ∫ x in (0 : ℝ)..1,
          (1 - x) * (1 - y) * bdsExpKernel ((r : ℝ) * x * y) := by
  rw [expected_sprinkledAction D r, integral_bds2011_kernel (r : ℝ)]

theorem expected_sprinkledAction_density (D : Diamond) (density : ℝ≥0) :
    (∫ ω, sprinkledAction ω ∂poissonLaw D (intensity D density)) =
      1 - Real.exp (-((density : ℝ) * (volume : Measure Event).real D.region)) := by
  rw [expected_sprinkledAction D (intensity D density)]
  rfl

theorem expected_sprinkledAction_finiteVolume (D : Diamond) (density : ℝ≥0) :
    (∫ ω, sprinkledAction ω
      ∂PoissonSpatial.finiteVolumeLaw density ((volume : Measure Event).restrict D.region)) =
      1 - Real.exp (-((density : ℝ) * (volume : Measure Event).real D.region)) := by
  rw [← poissonLaw_eq_finiteVolume D density]
  exact expected_sprinkledAction_density D density

theorem expected_sprinkledAction_given_size (D : Diamond) {r : ℝ≥0} (hr : 0 < r)
    {n : ℕ} (hn : 1 ≤ n) :
    (∫ ω, sprinkledAction ω ∂ProbabilityTheory.cond (poissonLaw D r)
      ({n} ×ˢ (Set.univ : Set (ℕ → Event)))) = 1 := by
  rw [conditional_size_law D hr n, Measure.dirac_prod,
    integral_map_of_stronglyMeasurable (by fun_prop) measurable_sprinkledAction.stronglyMeasurable,
    expected_sprinkledAction_slice D n]
  have hn0 : n ≠ 0 := by omega
  simp [hn0]

theorem size_nonempty_pos {r : ℝ≥0} (hr : 0 < r) : poissonMeasure r (Set.Ici 1) ≠ 0 := by
  have hp : poissonMeasure r {1} ≠ 0 :=
    ne_of_gt (ENNReal.toReal_pos_iff.mp (poissonMeasure_real_singleton_pos 1 hr)).1
  exact ne_of_gt (lt_of_lt_of_le (pos_iff_ne_zero.mpr hp)
    (measure_mono (by intro n hn; simp only [Set.mem_singleton_iff] at hn; subst n; simp)))

theorem expected_sprinkledAction_conditioned_nonempty (D : Diamond) {r : ℝ≥0} (hr : 0 < r) :
    (∫ ω, sprinkledAction ω ∂ProbabilityTheory.cond (poissonLaw D r)
      (Set.Ici 1 ×ˢ (Set.univ : Set (ℕ → Event)))) = 1 := by
  rw [conditional_size_set_law]
  let ν := ProbabilityTheory.cond (poissonMeasure r) (Set.Ici 1)
  let : IsProbabilityMeasure ν := cond_isProbabilityMeasure (size_nonempty_pos hr)
  have h1 : Integrable (fun n : ℕ => (n : ℝ)) ν := by
    have hbase := PoissonCount.integrable_count r
    dsimp [ν, ProbabilityTheory.cond]
    exact (hbase.restrict).smul_measure (ENNReal.inv_ne_top.mpr (size_nonempty_pos hr))
  have h2 : Integrable (fun n : ℕ => (n : ℝ) ^ 2) ν := by
    have hbase := integrable_size_square r
    dsimp [ν, ProbabilityTheory.cond]
    exact (hbase.restrict).smul_measure (ENNReal.inv_ne_top.mpr (size_nonempty_pos hr))
  rw [integral_prod _ (integrable_sprinkledAction_product D ν h1 h2)]
  have he : ∀ᵐ n ∂ν,
      (∫ x, sprinkledAction (n, x) ∂PoissonSpatial.placementLaw D.law) = 1 := by
    filter_upwards [ae_cond_mem (μ := poissonMeasure r) measurableSet_Ici] with n hn
    rw [expected_sprinkledAction_slice D n]
    have hn0 : n ≠ 0 := by
      have : 1 ≤ n := hn
      omega
    simp [hn0]
  rw [integral_congr_ae he]
  simp

theorem region_volume_real_pos (D : Diamond) :
    0 < (volume : Measure Event).real D.region :=
  ENNReal.toReal_pos D.region_volume_ne_zero D.region_volume_ne_top

theorem expected_sprinkledAction_tendsto (D : Diamond) :
    Tendsto
      (fun density : ℝ≥0 =>
        ∫ ω, sprinkledAction ω ∂poissonLaw D (intensity D density))
      atTop (nhds 1) := by
  simp_rw [expected_sprinkledAction_density D]
  have hV : 0 < (volume : Measure Event).real D.region := region_volume_real_pos D
  have hcoe : Tendsto (fun density : ℝ≥0 => (density : ℝ)) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b =>
      ⟨⟨max b 0, le_max_right _ _⟩, fun x hx => le_trans (le_max_left _ _) hx⟩
  have hmul : Tendsto (fun density : ℝ≥0 => (density : ℝ) * (volume : Measure Event).real D.region)
      atTop atTop :=
    Tendsto.atTop_mul_const hV hcoe
  have hneg : Tendsto
      (fun density : ℝ≥0 => -((density : ℝ) * (volume : Measure Event).real D.region))
      atTop atBot :=
    tendsto_neg_atTop_atBot.comp hmul
  have hexp : Tendsto
      (fun density : ℝ≥0 =>
        Real.exp (-((density : ℝ) * (volume : Measure Event).real D.region)))
      atTop (nhds 0) :=
    Real.tendsto_exp_atBot.comp hneg
  simpa using tendsto_const_nhds.sub hexp

theorem expected_sprinkledAction_finiteVolume_tendsto (D : Diamond) :
    Tendsto
      (fun density : ℝ≥0 =>
        ∫ ω, sprinkledAction ω
          ∂PoissonSpatial.finiteVolumeLaw density ((volume : Measure Event).restrict D.region))
      atTop (nhds 1) := by
  simp_rw [← poissonLaw_eq_finiteVolume D]
  exact expected_sprinkledAction_tendsto D

theorem bd2d_glaser_factor_two :
    -bdAlpha 2 = 2 * bdElementCoefficient 2 ∧
    -(bdBeta 2 * glaserCoefficient 2 1) = 2 * bdCoefficient 2 0 ∧
    -(bdBeta 2 * glaserCoefficient 2 2) = 2 * bdCoefficient 2 1 ∧
    -(bdBeta 2 * glaserCoefficient 2 3) = 2 * bdCoefficient 2 2 := by
  have hcd : causalDiamondVolumeCoeff 2 = 1 := by
    unfold causalDiamondVolumeCoeff
    have hsqrt : Real.pi ^ ((1 : ℝ) / 2) = Real.sqrt Real.pi := by
      rw [Real.sqrt_eq_rpow]
    have hg : Real.Gamma ((1 : ℝ) / 2) = Real.sqrt Real.pi := Real.Gamma_one_half_eq
    have hsq_ne : Real.sqrt Real.pi ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr Real.pi_pos)
    norm_num
    rw [hsqrt, hg]
    field_simp [hsq_ne]
  have hGamma1 : Real.Gamma (1 : ℝ) = 1 := Real.Gamma_one
  have hGamma2 : Real.Gamma (2 : ℝ) = 1 := by norm_num
  have hGamma3 : Real.Gamma (3 : ℝ) = 2 := by
    have : (3 : ℝ) = ((2 : ℕ) : ℝ) + 1 := by norm_num
    rw [this, Real.Gamma_nat_eq_factorial]
    norm_num
  have hGamma4 : Real.Gamma (4 : ℝ) = 6 := by
    have : (4 : ℝ) = ((3 : ℕ) : ℝ) + 1 := by norm_num
    rw [this, Real.Gamma_nat_eq_factorial]
    norm_num
  have hGamma5 : Real.Gamma (5 : ℝ) = 24 := by
    have : (5 : ℝ) = ((4 : ℕ) : ℝ) + 1 := by norm_num
    rw [this, Real.Gamma_nat_eq_factorial]
    norm_num
  have halpha : -bdAlpha 2 = 2 := by
    unfold bdAlpha
    rw [hcd]
    norm_num [hGamma2]
  have hbeta : bdBeta 2 = 4 := by
    unfold bdBeta
    rw [hcd]
    norm_num [hGamma1, hGamma2, hGamma3]
  have hg1 : glaserCoefficient 2 1 = 1 := by
    unfold glaserCoefficient
    norm_num [Finset.sum_range_one, hGamma1, hGamma3]
  have hg2 : glaserCoefficient 2 2 = -2 := by
    unfold glaserCoefficient
    norm_num [Finset.sum_range_succ, Finset.sum_range_one, hGamma1, hGamma2, hGamma3, hGamma4]
  have hg3 : glaserCoefficient 2 3 = 1 := by
    unfold glaserCoefficient
    norm_num [Finset.sum_range_succ, Finset.sum_range_one, hGamma1, hGamma2, hGamma3, hGamma4,
      hGamma5]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [halpha]; norm_num [bdElementCoefficient]
  · rw [hbeta, hg1]; norm_num [bdCoefficient, bdCoefficient2d]
  · rw [hbeta, hg2]; norm_num [bdCoefficient, bdCoefficient2d]
  · rw [hbeta, hg3]; norm_num [bdCoefficient, bdCoefficient2d]

theorem expected_bdgAction2d_tendsto (D : Diamond) :
    Tendsto
      (fun density : ℝ≥0 =>
        ∫ ω, 2 * sprinkledAction ω ∂poissonLaw D (intensity D density))
      atTop (nhds 2) := by
  have heq : ∀ density : ℝ≥0,
      (∫ ω, 2 * sprinkledAction ω ∂poissonLaw D (intensity D density)) =
        2 * (∫ ω, sprinkledAction ω ∂poissonLaw D (intensity D density)) := fun density =>
    integral_const_mul 2 sprinkledAction
  simp_rw [heq]
  simpa using (expected_sprinkledAction_tendsto D).const_mul 2

theorem expected_sprinkledAction_per_expected_element_vanishes (D : Diamond) :
    ∀ ε : ℝ, 0 < ε →
      ∃ ρ₀ : ℝ≥0, 0 < ρ₀ ∧ ∀ density : ℝ≥0, ρ₀ ≤ density →
        |∫ ω, sprinkledAction ω ∂poissonLaw D (intensity D density)| ≤
          ε * ((density : ℝ) * (volume : Measure Event).real D.region) := by
  intro ε hε
  have hV : 0 < (volume : Measure Event).real D.region := region_volume_real_pos D
  let t : ℝ := 1 / (ε * (volume : Measure Event).real D.region)
  have ht : 0 < t := by positivity
  refine ⟨⟨t, ht.le⟩, ht, fun density hρ => ?_⟩
  rw [expected_sprinkledAction_density D density]
  have hnonneg : 0 ≤ 1 - Real.exp (-((density : ℝ) * (volume : Measure Event).real D.region)) := by
    have hprod0 : 0 ≤ (density : ℝ) * (volume : Measure Event).real D.region :=
      mul_nonneg density.coe_nonneg hV.le
    linarith [Real.exp_le_one_iff.mpr (neg_nonpos.mpr hprod0)]
  rw [abs_of_nonneg hnonneg]
  have hle1 : 1 - Real.exp (-((density : ℝ) * (volume : Measure Event).real D.region)) ≤ 1 := by
    have := Real.exp_pos (-((density : ℝ) * (volume : Measure Event).real D.region))
    linarith
  have hd : t ≤ (density : ℝ) := hρ
  have hprod : 1 ≤ ε * ((density : ℝ) * (volume : Measure Event).real D.region) := by
    have hmul := mul_le_mul_of_nonneg_left hd (mul_nonneg hε.le hV.le)
    have heq : ε * (volume : Measure Event).real D.region * t = 1 := by
      dsimp [t]
      field_simp [ne_of_gt hε, ne_of_gt hV]
    linarith
  linarith

def symmetricDiamond (L : ℝ) (hL : 0 < L) : Diamond where
  past := (0, 0)
  future := (L, 0)
  timelike := by simp [Chronological, hL]

theorem diamond_region_volume_real (D : Diamond) :
    (volume : Measure Event).real D.region = D.widthU * D.widthV / 2 := by
  have hdet_null : LinearMap.det nullEquiv.toLinearMap = -(1 / 2 : ℝ) := by
    let e : Event ≃ₗ[ℝ] (Fin 2 → ℝ) := (LinearEquiv.finTwoArrow ℝ ℝ).symm
    have hconj : LinearMap.det nullEquiv.toLinearMap =
        LinearMap.det (e.toLinearMap.comp (nullEquiv.toLinearMap.comp e.symm.toLinearMap)) :=
      (LinearMap.det_conj nullEquiv.toLinearMap e).symm
    rw [hconj, ← LinearMap.det_toMatrix (Pi.basisFun ℝ (Fin 2)), Matrix.det_fin_two]
    norm_num [e, nullEquiv, LinearEquiv.finTwoArrow, LinearMap.toMatrix_apply, Pi.basisFun_apply]
  have hdet_scale : LinearMap.det D.scaling.toLinearMap = D.widthU * D.widthV := by
    let e : Event ≃ₗ[ℝ] (Fin 2 → ℝ) := (LinearEquiv.finTwoArrow ℝ ℝ).symm
    have hconj : LinearMap.det D.scaling.toLinearMap =
        LinearMap.det (e.toLinearMap.comp (D.scaling.toLinearMap.comp e.symm.toLinearMap)) :=
      (LinearMap.det_conj D.scaling.toLinearMap e).symm
    rw [hconj, ← LinearMap.det_toMatrix (Pi.basisFun ℝ (Fin 2)), Matrix.det_fin_two]
    norm_num [e, Diamond.scaling, LinearEquiv.finTwoArrow, LinearMap.toMatrix_apply,
      Pi.basisFun_apply]
  have hdet : LinearMap.det D.linearPart.toLinearMap = -(D.widthU * D.widthV / 2) := by
    change LinearMap.det (nullEquiv.toLinearMap.comp D.scaling.toLinearMap) = _
    rw [LinearMap.det_comp, hdet_null, hdet_scale]
    ring
  have habs : |LinearMap.det D.linearPart.toLinearMap| = D.widthU * D.widthV / 2 := by
    rw [hdet, abs_neg, abs_of_pos (by have := D.widthU_pos; have := D.widthV_pos; positivity)]
  let : Measure.IsAddHaarMeasure (volume : Measure Event) := by
    change Measure.IsAddHaarMeasure ((volume : Measure ℝ).prod volume)
    infer_instance
  let k : ℝ≥0∞ := ENNReal.ofReal |(LinearMap.det D.linearPart.toLinearMap)⁻¹|
  have hl : Measure.map D.linearPart (volume : Measure Event) = k • volume :=
    Measure.map_linearMap_addHaar_eq_smul_addHaar volume D.linearPart.isUnit_det'.ne_zero
  have hm : Measure.map D.place (volume : Measure Event) = k • volume := by
    change Measure.map ((fun p : Event => D.past + p) ∘ D.linearPart) volume = _
    have hlin : Measurable D.linearPart :=
      D.linearPart.toContinuousLinearEquiv.continuous.measurable
    rw [← Measure.map_map (show Measurable (fun p : Event => D.past + p) by fun_prop) hlin,
      hl, Measure.map_smul, Measure.IsAddLeftInvariant.map_add_left_eq_self]
    fun_prop
  have hc : Measure.map (fun p : NullPoint => ((p.1 : ℝ), (p.2 : ℝ))) volume =
      (volume : Measure Event).restrict (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) := by
    simpa only [Measure.prod_restrict] using!
      (unitInterval.measurePreserving_subtypeVal.prod
        unitInterval.measurePreserving_subtypeVal).map_eq
  have he : D.event = D.place ∘ (fun p : NullPoint => ((p.1 : ℝ), (p.2 : ℝ))) := rfl
  have h : D.law = k • (volume : Measure Event).restrict D.region := by
    rw [Diamond.law, he, ← Measure.map_map D.measurable_place (by fun_prop), hc,
      ← D.preimage_region, ← Measure.restrict_map D.measurable_place D.region_measurable,
      hm, Measure.restrict_smul]
  have hk : k * volume D.region = 1 := by
    have hh := congrArg (fun μ : Measure Event => μ Set.univ) h
    simpa only [measure_univ, smul_apply, Measure.restrict_apply_univ, smul_eq_mul] using hh.symm
  have hkr : k.toReal * (volume : Measure Event).real D.region = 1 := by
    have h1 := congrArg ENNReal.toReal hk
    rw [ENNReal.toReal_mul, ENNReal.toReal_one] at h1
    exact h1
  have hk_val : k.toReal = (D.widthU * D.widthV / 2)⁻¹ := by
    dsimp [k]
    rw [abs_inv, habs, ENNReal.toReal_ofReal
      (inv_nonneg.mpr (by have := D.widthU_pos; have := D.widthV_pos; positivity))]
  rw [hk_val] at hkr
  have hpos : D.widthU * D.widthV / 2 ≠ 0 := by
    have := D.widthU_pos
    have := D.widthV_pos
    positivity
  have hmul := congrArg ((D.widthU * D.widthV / 2) * ·) hkr
  rw [← mul_assoc, mul_inv_cancel₀ hpos, one_mul, mul_one] at hmul
  exact hmul

theorem symmetricDiamond_volume_real (L : ℝ) (hL : 0 < L) :
    (volume : Measure Event).real (symmetricDiamond L hL).region = L ^ 2 / 2 := by
  rw [diamond_region_volume_real]
  simp [symmetricDiamond, Diamond.widthU, Diamond.widthV, sq]

theorem expected_sprinkledAction_per_volume_vanishes_large_diamond (density : ℝ≥0) :
    ∀ ε : ℝ, 0 < ε →
      ∃ L₀ : ℝ, 0 < L₀ ∧ ∀ (L : ℝ) (hL : 0 < L), L₀ ≤ L →
        |∫ ω, sprinkledAction ω
          ∂poissonLaw (symmetricDiamond L hL) (intensity (symmetricDiamond L hL) density)| ≤
          ε * (volume : Measure Event).real (symmetricDiamond L hL).region := by
  intro ε hε
  let L₀ : ℝ := max 1 (2 / ε)
  have hL₀ : 0 < L₀ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨L₀, hL₀, fun L hL hge => ?_⟩
  rw [expected_sprinkledAction_density, symmetricDiamond_volume_real L hL]
  have hnonneg : 0 ≤ 1 - Real.exp (-((density : ℝ) * (L ^ 2 / 2))) := by
    have hprod0 : 0 ≤ (density : ℝ) * (L ^ 2 / 2) := by
      have := density.coe_nonneg
      positivity
    linarith [Real.exp_le_one_iff.mpr (neg_nonpos.mpr hprod0)]
  rw [abs_of_nonneg hnonneg]
  have hle1 : 1 - Real.exp (-((density : ℝ) * (L ^ 2 / 2))) ≤ 1 := by
    have := Real.exp_pos (-((density : ℝ) * (L ^ 2 / 2)))
    linarith
  have hL1 : 1 ≤ L := le_trans (le_max_left _ _) hge
  have hL2 : 2 / ε ≤ L := le_trans (le_max_right _ _) hge
  have hsq : L ≤ L ^ 2 := by nlinarith
  have hbound : 1 ≤ ε * (L ^ 2 / 2) := by
    have h2 : 2 ≤ ε * L := by
      have hm := mul_le_mul_of_nonneg_left hL2 hε.le
      rw [mul_div_cancel₀ _ (ne_of_gt hε)] at hm
      exact hm
    nlinarith
  linarith

theorem expected_sprinkledAction_zero_density (D : Diamond) :
    (∫ ω, sprinkledAction ω ∂poissonLaw D (intensity D 0)) = 0 := by
  rw [expected_sprinkledAction_density]
  simp

theorem expected_sprinkledAction_bounds (D : Diamond) (r : ℝ≥0) :
    0 ≤ (∫ ω, sprinkledAction ω ∂poissonLaw D r) ∧
    (∫ ω, sprinkledAction ω ∂poissonLaw D r) < 1 := by
  rw [expected_sprinkledAction D r]
  have hexp_pos : 0 < Real.exp (-(r : ℝ)) := Real.exp_pos _
  have hexp_le : Real.exp (-(r : ℝ)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [r.coe_nonneg])
  constructor <;> linarith

theorem fixedSizeAction_timelikeSample_eq_zero (D : Diamond) :
    fixedSizeAction 2 (D.sampleMap timelikeSample) = 0 := by
  classical
  unfold fixedSizeAction
  rw [causalSetAction2d_eq]
  set p0 : Event := D.sampleMap timelikeSample 0
  set p1 : Event := D.sampleMap timelikeSample 1
  have hlt1 : (timelikeSample 0).1 < (timelikeSample 1).1 := by
    change (low : ℝ) < (high : ℝ); norm_num [low, high]
  have hlt2 : (timelikeSample 0).2 < (timelikeSample 1).2 := by
    change (low : ℝ) < (high : ℝ); norm_num [low, high]
  have hne : p0 ≠ p1 := fun h => lt_irrefl _ (by
    have := congrArg Prod.fst (D.event_injective h)
    exact this ▸ hlt1)
  have hp01 : Precedes p0 p1 := (D.event_precedes_iff _ _).mpr ⟨hlt1.le, hlt2.le⟩
  have hnp10 : ¬ Precedes p1 p0 := fun h =>
    not_le_of_gt hlt1 ((D.event_precedes_iff _ _).mp h).1
  have him : (Finset.univ : Finset (Fin 2)).image (D.sampleMap timelikeSample) = {p0, p1} := by
    ext e
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro ⟨i, rfl⟩
      fin_cases i
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rintro (rfl | rfl)
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
  rw [him, Finset.card_pair hne]
  have hcnt : ∀ k : ℕ, causalSetIntervalCount k {p0, p1} = if k = 0 then 1 else 0 := by
    intro k
    rw [causalSetIntervalCount_eq_finset_sum]
    rw [Finset.sum_pair hne, Finset.sum_pair hne, Finset.sum_pair hne]
    have hfilt : ({p0, p1} : Finset Event).filter
        (fun z => z ≠ p0 ∧ z ≠ p1 ∧ Precedes p0 z ∧ Precedes z p1) = ∅ := by
      ext z; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton,
        Finset.notMem_empty, iff_false]
      rintro ⟨rfl | rfl, h1, h2, _, _⟩
      · exact h1 rfl
      · exact h2 rfl
    have h00 : ¬ (Precedes p0 p0 ∧ p0 ≠ p0) := by simp
    have h11 : ¬ (Precedes p1 p1 ∧ p1 ≠ p1) := by simp
    have h10 : ¬ (Precedes p1 p0 ∧ p1 ≠ p0) := fun h => hnp10 h.1
    have h01 : Precedes p0 p1 ∧ p0 ≠ p1 := ⟨hp01, hne⟩
    rw [ite_eq_right h00, ite_eq_left h01, ite_eq_right h10, ite_eq_right h11, hfilt,
      Finset.card_empty]
    by_cases hk : k = 0 <;> simp [hk, Ne.symm]
  rw [hcnt 0, hcnt 1, hcnt 2]
  norm_num

theorem fixedSizeAction_spacelikeSample_eq_two (D : Diamond) :
    fixedSizeAction 2 (D.sampleMap spacelikeSample) = 2 := by
  classical
  unfold fixedSizeAction
  rw [causalSetAction2d_eq]
  set p0 : Event := D.sampleMap spacelikeSample 0
  set p1 : Event := D.sampleMap spacelikeSample 1
  have hlt1 : (spacelikeSample 0).1 < (spacelikeSample 1).1 := by
    change (low : ℝ) < (high : ℝ); norm_num [low, high]
  have hgt2 : (spacelikeSample 1).2 < (spacelikeSample 0).2 := by
    change (low : ℝ) < (high : ℝ); norm_num [low, high]
  have hne : p0 ≠ p1 := fun h => lt_irrefl _ (by
    have := congrArg Prod.fst (D.event_injective h)
    exact this ▸ hlt1)
  have hnp01 : ¬ Precedes p0 p1 := fun h =>
    not_le_of_gt hgt2 ((D.event_precedes_iff _ _).mp h).2
  have hnp10 : ¬ Precedes p1 p0 := fun h =>
    not_le_of_gt hlt1 ((D.event_precedes_iff _ _).mp h).1
  have him : (Finset.univ : Finset (Fin 2)).image (D.sampleMap spacelikeSample) = {p0, p1} := by
    ext e
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro ⟨i, rfl⟩
      fin_cases i
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rintro (rfl | rfl)
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
  rw [him, Finset.card_pair hne]
  have hcnt : ∀ k : ℕ, causalSetIntervalCount k {p0, p1} = 0 := by
    intro k
    rw [causalSetIntervalCount_eq_finset_sum]
    rw [Finset.sum_pair hne, Finset.sum_pair hne, Finset.sum_pair hne]
    have h00 : ¬ (Precedes p0 p0 ∧ p0 ≠ p0) := by simp
    have h11 : ¬ (Precedes p1 p1 ∧ p1 ≠ p1) := by simp
    have h01 : ¬ (Precedes p0 p1 ∧ p0 ≠ p1) := fun h => hnp01 h.1
    have h10 : ¬ (Precedes p1 p0 ∧ p1 ≠ p0) := fun h => hnp10 h.1
    rw [ite_eq_right h00, ite_eq_right h01, ite_eq_right h10, ite_eq_right h11]
    norm_num
  rw [hcnt 0, hcnt 1, hcnt 2]
  norm_num

theorem sprinkledFinset_subset_region_ae (D : Diamond) (r : ℝ≥0) :
    ∀ᵐ ω ∂poissonLaw D r, ∀ p : SprinkledPoint (sprinkledFinset ω), p.val ∈ D.region := by
  filter_upwards [retained_mem_region_ae D r] with ω hω p
  rcases Finset.mem_image.mp p.mem with ⟨i, _, hi⟩
  rw [← hi]
  exact hω i

theorem sprinkledPoint_card_eq_count_ae (D : Diamond) (r : ℝ≥0) :
    ∀ᵐ ω ∂poissonLaw D r,
      @Fintype.card (SprinkledPoint (sprinkledFinset ω)) (sprinkledPointFintype _) = ω.1 := by
  filter_upwards [retained_injective_ae D r] with ω hω
  rw [sprinkledPoint_card, sprinkledFinset, Finset.card_image_of_injective _ hω,
    Finset.card_univ, Fintype.card_fin]

theorem integrable_sprinkledElementCount (D : Diamond) (r : ℝ≥0) :
    Integrable (fun ω : ℕ × (ℕ → Event) => ((sprinkledFinset ω).card : ℝ)) (poissonLaw D r) := by
  have hae : (fun ω : ℕ × (ℕ → Event) => ((sprinkledFinset ω).card : ℝ)) =ᵐ[poissonLaw D r]
      fun ω => (ω.1 : ℝ) := by
    filter_upwards [sprinkledPoint_card_eq_count_ae D r] with ω hω
    rw [← sprinkledPoint_card, hω]
  exact ((PoissonCount.integrable_count r).comp_fst (PoissonSpatial.placementLaw D.law)).congr
    hae.symm

theorem expected_sprinkledElementCount (D : Diamond) (r : ℝ≥0) :
    (∫ ω, ((sprinkledFinset ω).card : ℝ) ∂poissonLaw D r) = (r : ℝ) := by
  have hae : (fun ω : ℕ × (ℕ → Event) => ((sprinkledFinset ω).card : ℝ)) =ᵐ[poissonLaw D r]
      fun ω => (ω.1 : ℝ) := by
    filter_upwards [sprinkledPoint_card_eq_count_ae D r] with ω hω
    rw [← sprinkledPoint_card, hω]
  rw [integral_congr_ae hae, poissonLaw, PoissonSpatial.spatialLaw,
    integral_prod _ ((PoissonCount.integrable_count r).comp_fst _)]
  simp [PoissonCount.integral_count]

theorem expected_sprinkledAction_eq_alternating_sum (D : Diamond) (r : ℝ≥0) :
    (∫ ω, sprinkledAction ω ∂poissonLaw D r) =
      (∫ ω, ((sprinkledFinset ω).card : ℝ) ∂poissonLaw D r) -
      2 * (∫ ω, sprinkledIntervalCount 0 ω ∂poissonLaw D r) +
      4 * (∫ ω, sprinkledIntervalCount 1 ω ∂poissonLaw D r) -
      2 * (∫ ω, sprinkledIntervalCount 2 ω ∂poissonLaw D r) := by
  have hcard := integrable_sprinkledElementCount D r
  have h0 : Integrable (fun ω => 2 * sprinkledIntervalCount 0 ω) (poissonLaw D r) :=
    (integrable_sprinkledIntervalCount D r 0).const_mul 2
  have h1 : Integrable (fun ω => 4 * sprinkledIntervalCount 1 ω) (poissonLaw D r) :=
    (integrable_sprinkledIntervalCount D r 1).const_mul 4
  have h2 : Integrable (fun ω => 2 * sprinkledIntervalCount 2 ω) (poissonLaw D r) :=
    (integrable_sprinkledIntervalCount D r 2).const_mul 2
  have h01 : Integrable (fun ω =>
      ((sprinkledFinset ω).card : ℝ) - 2 * sprinkledIntervalCount 0 ω) (poissonLaw D r) :=
    hcard.sub h0
  have h012 : Integrable (fun ω =>
      ((sprinkledFinset ω).card : ℝ) - 2 * sprinkledIntervalCount 0 ω +
        4 * sprinkledIntervalCount 1 ω) (poissonLaw D r) :=
    h01.add h1
  simp_rw [sprinkledAction_eq]
  rw [integral_sub h012 h2, integral_add h01 h1, integral_sub hcard h0,
    integral_const_mul, integral_const_mul, integral_const_mul]

private theorem twoPoint_fixedSizeAction_cases (x : Fin 2 → Event) (hne : x 0 ≠ x 1) :
    ((Precedes (x 0) (x 1) ∨ Precedes (x 1) (x 0)) → fixedSizeAction 2 x = 0) ∧
    (¬ (Precedes (x 0) (x 1) ∨ Precedes (x 1) (x 0)) → fixedSizeAction 2 x = 2) := by
  classical
  unfold fixedSizeAction
  rw [causalSetAction2d_eq]
  have him : (Finset.univ : Finset (Fin 2)).image x = {x 0, x 1} := by
    ext e
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro ⟨i, rfl⟩
      fin_cases i
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rintro (rfl | rfl)
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
  rw [him, Finset.card_pair hne]
  have hf01 : ({x 0, x 1} : Finset Event).filter
      (fun z => z ≠ x 0 ∧ z ≠ x 1 ∧ Precedes (x 0) z ∧ Precedes z (x 1)) = ∅ := by
    ext z
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton,
      Finset.notMem_empty, iff_false]
    rintro ⟨rfl | rfl, h1, h2, _, _⟩
    · exact h1 rfl
    · exact h2 rfl
  have hf10 : ({x 0, x 1} : Finset Event).filter
      (fun z => z ≠ x 1 ∧ z ≠ x 0 ∧ Precedes (x 1) z ∧ Precedes z (x 0)) = ∅ := by
    ext z
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton,
      Finset.notMem_empty, iff_false]
    rintro ⟨rfl | rfl, h1, h2, _, _⟩
    · exact h2 rfl
    · exact h1 rfl
  have h00 : ¬ (Precedes (x 0) (x 0) ∧ x 0 ≠ x 0) := by simp
  have h11 : ¬ (Precedes (x 1) (x 1) ∧ x 1 ≠ x 1) := by simp
  have hcnt : ∀ k : ℕ, causalSetIntervalCount k {x 0, x 1} =
      if k = 0 ∧ (Precedes (x 0) (x 1) ∨ Precedes (x 1) (x 0)) then 1 else 0 := by
    intro k
    rw [causalSetIntervalCount_eq_finset_sum]
    rw [Finset.sum_pair hne, Finset.sum_pair hne, Finset.sum_pair hne]
    rw [ite_eq_right h00, ite_eq_right h11]
    have hanti : ¬ (Precedes (x 0) (x 1) ∧ Precedes (x 1) (x 0)) := by
      rintro ⟨h1, h2⟩
      rcases (precedes_iff_null (x 0) (x 1)).mp h1 with ⟨a1, a2⟩
      rcases (precedes_iff_null (x 1) (x 0)).mp h2 with ⟨b1, b2⟩
      exact hne (Prod.ext (by linarith) (by linarith))
    by_cases h01 : Precedes (x 0) (x 1)
    · have h10 : ¬ (Precedes (x 1) (x 0) ∧ x 1 ≠ x 0) := fun h => hanti ⟨h01, h.1⟩
      rw [ite_eq_left ⟨h01, hne⟩, ite_eq_right h10, hf01, Finset.card_empty]
      by_cases hk : k = 0 <;> simp [hk, h01, Ne.symm]
    · by_cases h10 : Precedes (x 1) (x 0)
      · have h01' : ¬ (Precedes (x 0) (x 1) ∧ x 0 ≠ x 1) := fun h => h01 h.1
        rw [ite_eq_right h01', ite_eq_left ⟨h10, hne.symm⟩, hf10, Finset.card_empty]
        by_cases hk : k = 0 <;> simp [hk, h10, Ne.symm]
      · have h01' : ¬ (Precedes (x 0) (x 1) ∧ x 0 ≠ x 1) := fun h => h01 h.1
        have h10' : ¬ (Precedes (x 1) (x 0) ∧ x 1 ≠ x 0) := fun h => h10 h.1
        rw [ite_eq_right h01', ite_eq_right h10']
        simp [h01, h10]
  rw [hcnt 0, hcnt 1, hcnt 2]
  constructor
  · intro hc; simp [hc]
  · intro hc; simp [hc]

private theorem iidLaw_two_comparable_real (D : Diamond) :
    (D.iidLaw 2).real
      {x : Fin 2 → Event | Precedes (x 0) (x 1) ∨ Precedes (x 1) (x 0)} = 1 / 2 := by
  have hmp : MeasurePreserving (MeasurableEquiv.piFinTwo (fun _ : Fin 2 => Event))
      (D.iidLaw 2) (D.law.prod D.law) :=
    measurePreserving_piFinTwo (fun _ : Fin 2 => D.law)
  have hpre : (MeasurableEquiv.piFinTwo (fun _ : Fin 2 => Event)) ⁻¹'
      {p : Event × Event | Precedes p.1 p.2 ∨ Precedes p.2 p.1} =
      {x : Fin 2 → Event | Precedes (x 0) (x 1) ∨ Precedes (x 1) (x 0)} := by
    ext x; rfl
  have hm2 : MeasurableSet {p : Event × Event | Precedes p.1 p.2 ∨ Precedes p.2 p.1} := by
    change MeasurableSet ({p : Event × Event | |p.2.2 - p.1.2| ≤ p.2.1 - p.1.1} ∪
      {p : Event × Event | |p.1.2 - p.2.2| ≤ p.1.1 - p.2.1})
    exact (measurableSet_le (by fun_prop) (by fun_prop)).union
      (measurableSet_le (by fun_prop) (by fun_prop))
  rw [measureReal_def, ← hpre, hmp.measure_preimage hm2.nullMeasurableSet, D.law_comparable]
  norm_num

private theorem twoPoint_placement_action_probs (D : Diamond) :
    (PoissonSpatial.placementLaw D.law).real
        {x : ℕ → Event | sprinkledAction (2, x) = 0} = 1 / 2 ∧
    (PoissonSpatial.placementLaw D.law).real
        {x : ℕ → Event | sprinkledAction (2, x) = 2} = 1 / 2 := by
  have hne : ∀ᵐ x ∂PoissonSpatial.placementLaw D.law, x 0 ≠ x 1 :=
    PoissonSpatial.positions_ae_ne D.law (by decide : (0 : ℕ) ≠ 1)
  have hcomp_meas : MeasurableSet
      {x : Fin 2 → Event | Precedes (x 0) (x 1) ∨ Precedes (x 1) (x 0)} :=
    (measurableSet_precedes_pair 0 1).union (measurableSet_precedes_pair 1 0)
  have h0ae : {x : ℕ → Event | sprinkledAction (2, x) = 0} =ᵐ[PoissonSpatial.placementLaw D.law]
      (samplePrefix 2) ⁻¹' {x : Fin 2 → Event | Precedes (x 0) (x 1) ∨ Precedes (x 1) (x 0)} := by
    filter_upwards [hne] with x hx
    change sprinkledAction (2, x) = 0 ↔
      Precedes (samplePrefix 2 x 0) (samplePrefix 2 x 1) ∨
        Precedes (samplePrefix 2 x 1) (samplePrefix 2 x 0)
    rw [sprinkledAction_eq_fixedSize]
    have hcases := twoPoint_fixedSizeAction_cases (samplePrefix 2 x) hx
    by_cases hc : Precedes (samplePrefix 2 x 0) (samplePrefix 2 x 1) ∨
        Precedes (samplePrefix 2 x 1) (samplePrefix 2 x 0)
    · rw [hcases.1 hc]; simp [hc]
    · rw [hcases.2 hc]; simp [hc]
  have h2ae : {x : ℕ → Event | sprinkledAction (2, x) = 2} =ᵐ[PoissonSpatial.placementLaw D.law]
      (samplePrefix 2) ⁻¹' {x : Fin 2 → Event | Precedes (x 0) (x 1) ∨ Precedes (x 1) (x 0)}ᶜ := by
    filter_upwards [hne] with x hx
    change sprinkledAction (2, x) = 2 ↔
      ¬ (Precedes (samplePrefix 2 x 0) (samplePrefix 2 x 1) ∨
        Precedes (samplePrefix 2 x 1) (samplePrefix 2 x 0))
    rw [sprinkledAction_eq_fixedSize]
    have hcases := twoPoint_fixedSizeAction_cases (samplePrefix 2 x) hx
    by_cases hc : Precedes (samplePrefix 2 x 0) (samplePrefix 2 x 1) ∨
        Precedes (samplePrefix 2 x 1) (samplePrefix 2 x 0)
    · rw [hcases.1 hc]; simp [hc]
    · rw [hcases.2 hc]; simp [hc]
  constructor
  · rw [measureReal_congr h0ae, measureReal_def,
      (samplePrefix_preserving D 2).measure_preimage hcomp_meas.nullMeasurableSet,
      ← measureReal_def, iidLaw_two_comparable_real D]
  · rw [measureReal_congr h2ae, measureReal_def,
      (samplePrefix_preserving D 2).measure_preimage hcomp_meas.compl.nullMeasurableSet,
      ← measureReal_def, measureReal_compl hcomp_meas, probReal_univ,
      iidLaw_two_comparable_real D]
    norm_num

theorem sprinkledAction_twoPoint_zero_prob (D : Diamond) (r : ℝ≥0) :
    (poissonLaw D r).real {ω | ω.1 = 2 ∧ sprinkledAction ω = 0} =
      (poissonMeasure r).real {2} / 2 := by
  have heq : {ω : ℕ × (ℕ → Event) | ω.1 = 2 ∧ sprinkledAction ω = 0} =
      ({2} : Set ℕ) ×ˢ {x : ℕ → Event | sprinkledAction (2, x) = 0} := by
    ext ⟨n, x⟩
    simp only [Set.mem_ofPred_eq, Set.mem_prod, Set.mem_singleton_iff]
    constructor
    · rintro ⟨rfl, h⟩; exact ⟨rfl, h⟩
    · rintro ⟨rfl, h⟩; exact ⟨rfl, h⟩
  rw [heq, poissonLaw, PoissonSpatial.spatialLaw, measureReal_prod_prod,
    (twoPoint_placement_action_probs D).1]
  ring

theorem sprinkledAction_twoPoint_two_prob (D : Diamond) (r : ℝ≥0) :
    (poissonLaw D r).real {ω | ω.1 = 2 ∧ sprinkledAction ω = 2} =
      (poissonMeasure r).real {2} / 2 := by
  have heq : {ω : ℕ × (ℕ → Event) | ω.1 = 2 ∧ sprinkledAction ω = 2} =
      ({2} : Set ℕ) ×ˢ {x : ℕ → Event | sprinkledAction (2, x) = 2} := by
    ext ⟨n, x⟩
    simp only [Set.mem_ofPred_eq, Set.mem_prod, Set.mem_singleton_iff]
    constructor
    · rintro ⟨rfl, h⟩; exact ⟨rfl, h⟩
    · rintro ⟨rfl, h⟩; exact ⟨rfl, h⟩
  rw [heq, poissonLaw, PoissonSpatial.spatialLaw, measureReal_prod_prod,
    (twoPoint_placement_action_probs D).2]
  ring

theorem sprinkledAction_twoPoint_fluctuates {D : Diamond} {r : ℝ≥0} (hr : 0 < r) :
    0 < (poissonLaw D r).real {ω | ω.1 = 2 ∧ sprinkledAction ω = 0} ∧
    0 < (poissonLaw D r).real {ω | ω.1 = 2 ∧ sprinkledAction ω = 2} := by
  rw [sprinkledAction_twoPoint_zero_prob D r, sprinkledAction_twoPoint_two_prob D r]
  have hp := poissonMeasure_real_singleton_pos 2 hr
  constructor <;> linarith

theorem expected_sprinkledAction_tilted_control (density : ℝ≥0) :
    (volume : Measure Event).real tiltedDiamond.region = 12 ∧
    (∫ ω, sprinkledAction ω ∂poissonLaw tiltedDiamond (intensity tiltedDiamond density)) =
      1 - Real.exp (-((density : ℝ) * 12)) := by
  have hvol : (volume : Measure Event).real tiltedDiamond.region = 12 := by
    rw [diamond_region_volume_real, tilted_control.1, tilted_control.2.1]
    norm_num
  refine ⟨hvol, ?_⟩
  rw [expected_sprinkledAction_density tiltedDiamond density, hvol]

theorem sprinkledAction_ne_one_prob_pos (D : Diamond) (r : ℝ≥0) :
    0 < (poissonLaw D r).real {ω | sprinkledAction ω ≠ 1} := by
  have hsub : ({0} ×ˢ (Set.univ : Set (ℕ → Event))) ⊆ {ω | sprinkledAction ω ≠ 1} := by
    intro ω hω
    have h0 : ω.1 = 0 := Set.mem_singleton_iff.mp hω.1
    change sprinkledAction ω ≠ 1
    rw [sprinkledAction_eq_fixedSize]
    have hact : fixedSizeAction ω.1 (samplePrefix ω.1 ω.2) = 0 := by
      cases ω with
      | mk n x =>
        dsimp at h0 ⊢
        subst h0
        exact fixedSizeAction_zero _
    rw [hact]
    norm_num
  have hmono : (poissonLaw D r).real ({0} ×ˢ (Set.univ : Set (ℕ → Event))) ≤
      (poissonLaw D r).real {ω | sprinkledAction ω ≠ 1} :=
    measureReal_mono hsub
  have hzero : (poissonLaw D r).real ({0} ×ˢ (Set.univ : Set (ℕ → Event))) =
      Real.exp (-(r : ℝ)) := by
    rw [measureReal_def, size_probability D r 0, ← measureReal_def,
      poissonMeasure_real_singleton]
    simp
  linarith [Real.exp_pos (-(r : ℝ))]

theorem single_realization_controls (D : Diamond) (r : ℝ≥0) :
    fixedSizeAction 2 (D.sampleMap timelikeSample) = 0 ∧
    fixedSizeAction 2 (D.sampleMap spacelikeSample) = 2 ∧
    0 < (poissonLaw D r).real {ω | sprinkledAction ω ≠ 1} :=
  ⟨fixedSizeAction_timelikeSample_eq_zero D,
   fixedSizeAction_spacelikeSample_eq_two D,
   sprinkledAction_ne_one_prob_pos D r⟩

theorem single_realization_controls_pos (D : Diamond) {r : ℝ≥0} (hr : 0 < r) :
    fixedSizeAction 2 (D.sampleMap timelikeSample) = 0 ∧
    fixedSizeAction 2 (D.sampleMap spacelikeSample) = 2 ∧
    0 < (poissonLaw D r).real {ω | ω.1 = 2 ∧ sprinkledAction ω = 0} ∧
    0 < (poissonLaw D r).real {ω | ω.1 = 2 ∧ sprinkledAction ω = 2} :=
  ⟨fixedSizeAction_timelikeSample_eq_zero D,
   fixedSizeAction_spacelikeSample_eq_two D,
   (sprinkledAction_twoPoint_fluctuates (D := D) hr).1,
   (sprinkledAction_twoPoint_fluctuates (D := D) hr).2⟩

def BDAction2dFlatDiamondContinuumLimit : Prop :=
  ∀ D : Diamond,
    (∀ n : ℕ, 1 ≤ n → (∫ x, fixedSizeAction n x ∂D.iidLaw n) = 1) ∧
    (∀ r : ℝ≥0,
      (∫ ω, sprinkledAction ω ∂poissonLaw D r) = 1 - Real.exp (-(r : ℝ))) ∧
    (∀ density : ℝ≥0,
      (∫ ω, sprinkledAction ω ∂poissonLaw D (intensity D density)) =
        1 - Real.exp (-((density : ℝ) * (volume : Measure Event).real D.region))) ∧
    Tendsto
      (fun density : ℝ≥0 =>
        ∫ ω, sprinkledAction ω ∂poissonLaw D (intensity D density))
      atTop (nhds 1) ∧
    Tendsto
      (fun density : ℝ≥0 =>
        ∫ ω, 2 * sprinkledAction ω ∂poissonLaw D (intensity D density))
      atTop (nhds 2) ∧
    (∀ r : ℝ≥0, 0 < r →
      (∫ ω, sprinkledAction ω ∂ProbabilityTheory.cond (poissonLaw D r)
        (Set.Ici 1 ×ˢ (Set.univ : Set (ℕ → Event)))) = 1)

theorem bdAction2d_flat_diamond_continuum_limit : BDAction2dFlatDiamondContinuumLimit :=
  fun D =>
    ⟨fun _ hn => expected_fixedSizeAction_pos D hn,
     expected_sprinkledAction D,
     expected_sprinkledAction_density D,
     expected_sprinkledAction_tendsto D,
     expected_bdgAction2d_tendsto D,
     fun _ hr => expected_sprinkledAction_conditioned_nonempty D hr⟩

assert_no_sorry causalSetAction2d_eq
assert_no_sorry causalSetIntervalCount_eq_finset_sum
assert_no_sorry measurable_sprinkledIntervalCount
assert_no_sorry measurable_sprinkledAction
assert_no_sorry integrable_sprinkledIntervalCount
assert_no_sorry integrable_sprinkledAction
assert_no_sorry expected_fixedSizeIntervalCount_add_two
assert_no_sorry expected_fixedSizeAction_pos
assert_no_sorry expected_sprinkledIntervalCount
assert_no_sorry expected_sprinkledAction
assert_no_sorry expected_sprinkledAction_bds2011_integral
assert_no_sorry expected_sprinkledAction_density
assert_no_sorry expected_sprinkledAction_finiteVolume
assert_no_sorry expected_sprinkledAction_given_size
assert_no_sorry expected_sprinkledAction_conditioned_nonempty
assert_no_sorry expected_sprinkledAction_tendsto
assert_no_sorry expected_sprinkledAction_finiteVolume_tendsto
assert_no_sorry bd2d_glaser_factor_two
assert_no_sorry expected_bdgAction2d_tendsto
assert_no_sorry expected_sprinkledAction_per_expected_element_vanishes
assert_no_sorry diamond_region_volume_real
assert_no_sorry symmetricDiamond_volume_real
assert_no_sorry expected_sprinkledAction_per_volume_vanishes_large_diamond
assert_no_sorry expected_sprinkledAction_zero_density
assert_no_sorry expected_sprinkledAction_bounds
assert_no_sorry sprinkledFinset_subset_region_ae
assert_no_sorry sprinkledPoint_card_eq_count_ae
assert_no_sorry expected_sprinkledElementCount
assert_no_sorry expected_sprinkledAction_eq_alternating_sum
assert_no_sorry sprinkledAction_twoPoint_zero_prob
assert_no_sorry sprinkledAction_twoPoint_two_prob
assert_no_sorry sprinkledAction_twoPoint_fluctuates
assert_no_sorry expected_sprinkledAction_tilted_control
assert_no_sorry single_realization_controls
assert_no_sorry single_realization_controls_pos
assert_no_sorry bdAction2d_flat_diamond_continuum_limit

assert_pure_kernel SprinkledPoint
assert_pure_kernel sprinkledPointCausalSet
assert_pure_kernel causalSetAction2d
assert_pure_kernel causalSetIntervalCount
assert_pure_kernel causalSetAction2d_eq
assert_pure_kernel causalSetIntervalCount_eq_finset_sum
assert_pure_kernel sprinkledFinset
assert_pure_kernel fixedSizeIntervalCount
assert_pure_kernel fixedSizeAction
assert_pure_kernel sprinkledIntervalCount
assert_pure_kernel sprinkledAction
assert_pure_kernel measurable_fixedSizeCard
assert_pure_kernel measurable_fixedSizeIntervalCount
assert_pure_kernel measurable_fixedSizeAction
assert_pure_kernel measurable_sprinkledIntervalCount
assert_pure_kernel measurable_sprinkledAction
assert_pure_kernel integrable_fixedSizeIntervalCount
assert_pure_kernel integrable_fixedSizeAction
assert_pure_kernel integrable_sprinkledIntervalCount
assert_pure_kernel integrable_sprinkledAction
assert_pure_kernel expected_fixedSizeIntervalCount_add_two
assert_pure_kernel expected_fixedSizeAction_zero
assert_pure_kernel expected_fixedSizeAction_one
assert_pure_kernel expected_fixedSizeAction_add_two
assert_pure_kernel expected_fixedSizeAction_pos
assert_pure_kernel expected_fixedSizeAction
assert_pure_kernel expected_sprinkledIntervalCount
assert_pure_kernel expected_sprinkledAction
assert_pure_kernel expected_sprinkledAction_bds2011_integral
assert_pure_kernel expected_sprinkledAction_density
assert_pure_kernel expected_sprinkledAction_finiteVolume
assert_pure_kernel expected_sprinkledAction_given_size
assert_pure_kernel expected_sprinkledAction_conditioned_nonempty
assert_pure_kernel expected_sprinkledAction_tendsto
assert_pure_kernel expected_sprinkledAction_finiteVolume_tendsto
assert_pure_kernel bd2d_glaser_factor_two
assert_pure_kernel expected_bdgAction2d_tendsto
assert_pure_kernel expected_sprinkledAction_per_expected_element_vanishes
assert_pure_kernel symmetricDiamond
assert_pure_kernel diamond_region_volume_real
assert_pure_kernel symmetricDiamond_volume_real
assert_pure_kernel expected_sprinkledAction_per_volume_vanishes_large_diamond
assert_pure_kernel expected_sprinkledAction_zero_density
assert_pure_kernel expected_sprinkledAction_bounds
assert_pure_kernel sprinkledFinset_subset_region_ae
assert_pure_kernel sprinkledPoint_card_eq_count_ae
assert_pure_kernel integrable_sprinkledElementCount
assert_pure_kernel expected_sprinkledElementCount
assert_pure_kernel expected_sprinkledAction_eq_alternating_sum
assert_pure_kernel sprinkledAction_twoPoint_zero_prob
assert_pure_kernel sprinkledAction_twoPoint_two_prob
assert_pure_kernel sprinkledAction_twoPoint_fluctuates
assert_pure_kernel expected_sprinkledAction_tilted_control
assert_pure_kernel fixedSizeAction_timelikeSample_eq_zero
assert_pure_kernel fixedSizeAction_spacelikeSample_eq_two
assert_pure_kernel sprinkledAction_ne_one_prob_pos
assert_pure_kernel single_realization_controls
assert_pure_kernel single_realization_controls_pos
assert_pure_kernel BDAction2dFlatDiamondContinuumLimit
assert_pure_kernel bdAction2d_flat_diamond_continuum_limit

end PhysProof.Pregeometry.BenincasaDowkerTwoDimensionalLimit
