import PhysProof.Physics.QFT.Constructive.WilsonStrongCouplingDecay
import PhysProof.Physics.QFT.Constructive.WilsonOpenPathSelection
import PhysProof.Physics.QFT.Constructive.WilsonReflectedRectangle
import PhysProof.Physics.QFT.Constructive.RectangleHaarPoint
import Mathlib.Util.AssertNoSorry
import PhysProof.Util.AssertPureKernel

/-! Rectangular Wilson loops as a certified M2 observable class — The rectangular Wilson loop observable of any extent `I × J` is a bounded, Borel-measurable. -/

noncomputable section

namespace PhysProof.WilsonLoopClustering

open MeasureTheory ProbabilityTheory WilsonConfiguration WilsonGibbs ActivatedPlaquette
open LatticeRectangle WilsonPlaquetteGraph WilsonActivatedConnectivity
open WilsonActivatedConnectionBound WilsonCovarianceComparison WilsonTorusGauge
open WilsonStrongCouplingDecay WilsonOpenPathSelection WilsonReflectedRectangle
open WilsonRectangleAudit WilsonTorusNondegenerate

variable {N d L : ℕ}

def walkEdges (l : List (Edge d L × Bool)) : Finset (Edge d L) :=
  (l.map Prod.fst).toFinset

theorem mem_walkEdges {l : List (Edge d L × Bool)} {e : Edge d L} :
    e ∈ walkEdges l ↔ ∃ eb ∈ l, eb.1 = e := by
  simp [walkEdges, List.mem_map]

theorem fst_mem_walkEdges {l : List (Edge d L × Bool)} {eb : Edge d L × Bool}
    (h : eb ∈ l) : eb.1 ∈ walkEdges l :=
  mem_walkEdges.mpr ⟨eb, h, rfl⟩

theorem card_walkEdges_le (l : List (Edge d L × Bool)) :
    (walkEdges l).card ≤ l.length := by
  unfold walkEdges
  exact (List.toFinset_card_le (l.map Prod.fst)).trans (by simp)

def rectangleEdges (x : Site d L) (μ ν : Fin d) (I J : ℕ) : Finset (Edge d L) :=
  walkEdges (rectangleLoop x μ ν I J)

theorem mem_rectangleEdges {x : Site d L} {μ ν : Fin d} {I J : ℕ} {e : Edge d L} :
    e ∈ rectangleEdges x μ ν I J ↔ ∃ eb ∈ rectangleLoop x μ ν I J, eb.1 = e :=
  mem_walkEdges

theorem card_rectangleEdges_le (x : Site d L) (μ ν : Fin d) (I J : ℕ) :
    (rectangleEdges x μ ν I J).card ≤ 2 * (I + J) :=
  (card_walkEdges_le _).trans (by rw [rectangleLoop_length])

theorem loopHolonomy_dependsOn_walkEdges (l : List (Edge d L × Bool)) :
    DependsOn (fun U : ConfigSpace N (Edge d L) => loopHolonomy U l)
      (walkEdges l : Set (Edge d L)) := by
  intro U V h
  exact loopHolonomy_eq_of_eqOn (walkEdges l : Set (Edge d L)) U V (fun e he => h e he) l
    (fun eb heb => Finset.mem_coe.mpr (fst_mem_walkEdges heb))

theorem loopObservable_dependsOn_walkEdges (l : List (Edge d L × Bool)) :
    DependsOn (loopObservable (N := N) l) (walkEdges l : Set (Edge d L)) := by
  intro U V h
  have hh : loopHolonomy U l = loopHolonomy V l := loopHolonomy_dependsOn_walkEdges l h
  unfold loopObservable
  rw [hh]

theorem rectangleObservable_dependsOn (x : Site d L) (μ ν : Fin d) (I J : ℕ) :
    DependsOn (loopObservable (N := N) (rectangleLoop x μ ν I J))
      (rectangleEdges x μ ν I J : Set (Edge d L)) :=
  loopObservable_dependsOn_walkEdges _

theorem loopObservable_siteGauge_of_closed (g : Site d L → GaugeGroup N)
    (U : ConfigSpace N (Edge d L)) (l : List (Edge d L × Bool))
    {a : Site d L} (hwalk : IsWalk l a a) :
    loopObservable (N := N) l (siteGauge g U) = loopObservable (N := N) l U := by
  unfold loopObservable
  rw [loopHolonomy_siteGauge g U l hwalk, trace_gauge_conjugate]

theorem rectangleObservable_siteGauge (g : Site d L → GaugeGroup N)
    (U : ConfigSpace N (Edge d L)) (x : Site d L) (μ ν : Fin d) (I J : ℕ) :
    loopObservable (N := N) (rectangleLoop x μ ν I J) (siteGauge g U) =
      loopObservable (N := N) (rectangleLoop x μ ν I J) U :=
  loopObservable_siteGauge_of_closed g U _ (rectangleLoop_isClosed x μ ν I J)

theorem measurable_rectangleObservable [NeZero L] (x : Site d L) (μ ν : Fin d) (I J : ℕ) :
    Measurable (loopObservable (N := N) (rectangleLoop x μ ν I J)) :=
  (continuous_loopObservable _).measurable

theorem abs_rectangleObservable_le_one (x : Site d L) (μ ν : Fin d) (I J : ℕ)
    (U : ConfigSpace N (Edge d L)) :
    |loopObservable (N := N) (rectangleLoop x μ ν I J) U| ≤ 1 :=
  abs_loopObservable_le_one _ U

theorem integral_rectangleObservable_eq_wilsonW [NeZero L]
    (P : Finset (Fin 4 → Edge d L × Bool)) (β : ℝ)
    (x : Site d L) (μ ν : Fin d) (I J : ℕ) :
    (∫ U, loopObservable (N := N) (rectangleLoop x μ ν I J) U ∂wilsonGibbs P β) =
      wilsonW (N := N) P β x μ ν I J := rfl

theorem abs_covariance_rectangles_exponential [NeZero L]
    (x y : Site 4 L) (μ ν μ' ν' : Fin 4) (I J I' J' : ℕ)
    (hST : Disjoint (rectangleEdges x μ ν I J) (rectangleEdges y μ' ν' I' J'))
    (m : ℕ) (hsep : SeparatedAt (rectangleEdges x μ ν I J) (rectangleEdges y μ' ν' I' J') m)
    {β : ℝ} (hβ : 0 < β) (hβsmall : β < 1 / 80) :
    |covariance (loopObservable (N := N) (rectangleLoop x μ ν I J))
        (loopObservable (N := N) (rectangleLoop y μ' ν' I' J'))
        (wilsonGibbs (torusPlaquettes 4 L) β)| ≤
      (12 * ((2 * (I + J) : ℕ) : ℝ) * activationBound (2 * β) /
        (1 - 20 * activationBound (2 * β))) * Real.exp (-decayRate β * (m : ℝ)) := by
  have h := abs_covariance_four_exponential (N := N) _ _ hST m hsep (K := 2 * (I + J))
    (card_rectangleEdges_le x μ ν I J) hβ hβsmall
    (measurable_rectangleObservable _ _ _ _ _) (measurable_rectangleObservable _ _ _ _ _)
    (rectangleObservable_dependsOn _ _ _ _ _) (rectangleObservable_dependsOn _ _ _ _ _)
    zero_le_one zero_le_one (abs_rectangleObservable_le_one _ _ _ _ _)
    (abs_rectangleObservable_le_one _ _ _ _ _)
  simpa only [one_mul] using h

theorem abs_covariance_rectangles_uniform [NeZero L]
    (x y : Site 4 L) (μ ν μ' ν' : Fin 4) (I J I' J' : ℕ)
    (hST : Disjoint (rectangleEdges x μ ν I J) (rectangleEdges y μ' ν' I' J'))
    (m : ℕ) (hsep : SeparatedAt (rectangleEdges x μ ν I J) (rectangleEdges y μ' ν' I' J') m)
    {β : ℝ} (hβ : 0 ≤ β) (hβsmall : β ≤ 1 / 160) :
    |covariance (loopObservable (N := N) (rectangleLoop x μ ν I J))
        (loopObservable (N := N) (rectangleLoop y μ' ν' I' J'))
        (wilsonGibbs (torusPlaquettes 4 L) β)| ≤
      (3 * ((2 * (I + J) : ℕ) : ℝ) / 5) * Real.exp (-Real.log 2 * (m : ℝ)) := by
  have h := abs_covariance_four_uniform (N := N) _ _ hST m hsep (K := 2 * (I + J))
    (card_rectangleEdges_le x μ ν I J) hβ hβsmall
    (measurable_rectangleObservable _ _ _ _ _) (measurable_rectangleObservable _ _ _ _ _)
    (rectangleObservable_dependsOn _ _ _ _ _) (rectangleObservable_dependsOn _ _ _ _ _)
    zero_le_one zero_le_one (abs_rectangleObservable_le_one _ _ _ _ _)
    (abs_rectangleObservable_le_one _ _ _ _ _)
  simpa only [one_mul] using h

theorem loopHolonomy_rectangle_self (U : ConfigSpace N (Edge d L)) (x : Site d L)
    (μ : Fin d) (I J : ℕ) : loopHolonomy U (rectangleLoop x μ μ I J) = 1 := by
  have key : forwardLeg x μ I ++ forwardLeg (shiftBy x μ I) μ J =
      forwardLeg x μ J ++ forwardLeg (shiftBy x μ J) μ I := by
    rw [← forwardLeg_add, ← forwardLeg_add, Nat.add_comm]
  have hk := congrArg (loopHolonomy U) key
  simp only [loopHolonomy_append] at hk
  simp only [rectangleLoop, loopHolonomy_append, loopHolonomy_reverseWalk]
  rw [hk]
  simp

theorem loopHolonomy_rectangle_I_zero (U : ConfigSpace N (Edge d L)) (x : Site d L)
    (μ ν : Fin d) (I : ℕ) : loopHolonomy U (rectangleLoop x μ ν I 0) = 1 := by
  simp [rectangleLoop, loopHolonomy_append, loopHolonomy_reverseWalk, forwardLeg_zero]

theorem loopHolonomy_rectangle_zero_J (U : ConfigSpace N (Edge d L)) (x : Site d L)
    (μ ν : Fin d) (J : ℕ) : loopHolonomy U (rectangleLoop x μ ν 0 J) = 1 := by
  simp [rectangleLoop, loopHolonomy_append, loopHolonomy_reverseWalk, forwardLeg_zero]

theorem loopObservable_eq_one_of_holonomy_one (hN : 0 < N) (l : List (Edge d L × Bool))
    (U : ConfigSpace N (Edge d L)) (h : loopHolonomy U l = 1) :
    loopObservable (N := N) l U = 1 := by
  have : loopObservable (N := N) l U =
      loopObservable (N := N) ([] : List (Edge d L × Bool)) U := by
    simp only [loopObservable, h, loopHolonomy_nil]
  rw [this, loopObservable_nil hN]

theorem loopObservable_rectangle_self (hN : 0 < N) (U : ConfigSpace N (Edge d L))
    (x : Site d L) (μ : Fin d) (I J : ℕ) :
    loopObservable (N := N) (rectangleLoop x μ μ I J) U = 1 :=
  loopObservable_eq_one_of_holonomy_one hN _ U (loopHolonomy_rectangle_self U x μ I J)

theorem covariance_rectangle_self_eq_zero [NeZero L] (hN : 0 < N) (β : ℝ)
    (x : Site d L) (μ : Fin d) (I J : ℕ) (G : ConfigSpace N (Edge d L) → ℝ) :
    covariance (loopObservable (N := N) (rectangleLoop x μ μ I J)) G
      (wilsonGibbs (torusPlaquettes d L) β) = 0 := by
  haveI := wilsonGibbs_isProbability (N := N) (E := Edge d L) (torusPlaquettes d L) β
  have h : loopObservable (N := N) (rectangleLoop x μ μ I J) = fun _ => (1 : ℝ) :=
    funext fun U => loopObservable_rectangle_self hN U x μ I J
  rw [h]
  exact covariance_const_left 1

def fourRectangleA : List (Edge 4 4 × Bool) :=
  rectangleLoop (![0, 0, 0, 0] : Site 4 4) 0 1 2 1

def fourRectangleB : List (Edge 4 4 × Bool) :=
  rectangleLoop (![0, 0, 2, 0] : Site 4 4) 0 1 2 1

theorem four_rectangle_supports_card :
    (walkEdges fourRectangleA).card = 6 ∧ (walkEdges fourRectangleB).card = 6 := by
  decide

theorem four_rectangle_supports_disjoint :
    Disjoint (walkEdges fourRectangleA) (walkEdges fourRectangleB) := by
  decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem four_rectangle_touching_disjoint :
    Disjoint (touching (walkEdges fourRectangleA)) (touching (walkEdges fourRectangleB)) := by
  decide

set_option maxRecDepth 16384 in
theorem four_rectangles_separated_one :
    SeparatedAt (walkEdges fourRectangleA) (walkEdges fourRectangleB) 1 := by
  intro p hp r hr
  have hpr : p ≠ r := by
    intro h
    subst r
    exact Finset.disjoint_left.mp four_rectangle_touching_disjoint hp hr
  exact Order.one_le_iff_pos.mpr ((plaqGraph 4 4).edist_pos_of_ne hpr)

theorem fourRectangleA_hits :
    hits fourRectangleA ((![1, 0, 0, 0] : Site 4 4), 0) = 1 := by
  decide

theorem fourRectangleB_hits :
    hits fourRectangleB ((![1, 0, 2, 0] : Site 4 4), 0) = 1 := by
  decide

theorem four_rectangle_observables_nonconstant :
    (∃ U V, loopObservable (N := 2) fourRectangleA U ≠
      loopObservable (N := 2) fourRectangleA V) ∧
    (∃ U V, loopObservable (N := 2) fourRectangleB U ≠
      loopObservable (N := 2) fourRectangleB V) := by
  constructor
  · refine ⟨1, centerFlip ((![1, 0, 0, 0] : Site 4 4), 0) * 1, ?_⟩
    rw [loopObservable_centerFlip_mul _ _ (by rw [fourRectangleA_hits]; exact odd_one),
      loopObservable_one (by decide)]
    norm_num
  · refine ⟨1, centerFlip ((![1, 0, 2, 0] : Site 4 4), 0) * 1, ?_⟩
    rw [loopObservable_centerFlip_mul _ _ (by rw [fourRectangleB_hits]; exact odd_one),
      loopObservable_one (by decide)]
    norm_num

theorem four_rectangle_variance_pos (β : ℝ) :
    0 < variance (loopObservable (N := 2) fourRectangleA) (wilsonGibbs (torusPlaquettes 4 4) β) ∧
    0 < variance (loopObservable (N := 2) fourRectangleB) (wilsonGibbs (torusPlaquettes 4 4) β) :=
  ⟨variance_wilsonGibbs_pos_of_nonconstant _ β _ (continuous_loopObservable _)
      four_rectangle_observables_nonconstant.1,
    variance_wilsonGibbs_pos_of_nonconstant _ β _ (continuous_loopObservable _)
      four_rectangle_observables_nonconstant.2⟩

theorem four_rectangle_covariance_le_three_tenths :
    |covariance (loopObservable (N := 2) fourRectangleA) (loopObservable (N := 2) fourRectangleB)
      (wilsonGibbs (torusPlaquettes 4 4) (1 / 320))| ≤ 3 / 10 := by
  let q := activationBound (2 * (1 / 320 : ℝ))
  have hq0 : 0 ≤ q := activationBound_nonneg (by norm_num)
  have hq : q ≤ 1 / 80 := by
    dsimp [q]
    exact (activationBound_le_two_mul _).trans (by norm_num)
  have hden : 0 < 1 - 20 * q := by linarith
  have h := abs_covariance_four_geometric (N := 2)
    (walkEdges fourRectangleA) (walkEdges fourRectangleB)
    four_rectangle_supports_disjoint 1 four_rectangles_separated_one (K := 6)
    four_rectangle_supports_card.1.le (by norm_num : (0 : ℝ) ≤ 1 / 320) (by norm_num)
    (continuous_loopObservable _).measurable (continuous_loopObservable _).measurable
    (loopObservable_dependsOn_walkEdges _) (loopObservable_dependsOn_walkEdges _)
    (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : (0 : ℝ) ≤ 1)
    (abs_loopObservable_le_one _) (abs_loopObservable_le_one _)
  apply h.trans
  change 1 * 1 * (12 * (6 : ℝ) * q / (1 - 20 * q)) * (20 * q) ^ 1 ≤ 3 / 10
  rw [pow_one]
  have he : 1 * 1 * (12 * (6 : ℝ) * q / (1 - 20 * q)) * (20 * q) =
      1440 * (q * q) / (1 - 20 * q) := by ring
  rw [he, div_le_iff₀ hden]
  have hq2 : q * q ≤ (1 / 80 : ℝ) * (1 / 80) := mul_self_le_mul_self hq0 hq
  nlinarith

theorem four_rectangle_m2_witness :
    (0 : ℝ) < 1 / 320 ∧
    (walkEdges fourRectangleA).card = 6 ∧
    (walkEdges fourRectangleB).card = 6 ∧
    Disjoint (walkEdges fourRectangleA) (walkEdges fourRectangleB) ∧
    SeparatedAt (walkEdges fourRectangleA) (walkEdges fourRectangleB) 1 ∧
    Continuous (loopObservable (N := 2) fourRectangleA) ∧
    Continuous (loopObservable (N := 2) fourRectangleB) ∧
    DependsOn (loopObservable (N := 2) fourRectangleA) (walkEdges fourRectangleA : Set (Edge 4 4)) ∧
    DependsOn (loopObservable (N := 2) fourRectangleB) (walkEdges fourRectangleB : Set (Edge 4 4)) ∧
    (∀ U, |loopObservable (N := 2) fourRectangleA U| ≤ 1) ∧
    (∀ U, |loopObservable (N := 2) fourRectangleB U| ≤ 1) ∧
    (∀ g U, loopObservable (N := 2) fourRectangleA (siteGauge g U) =
      loopObservable (N := 2) fourRectangleA U) ∧
    (∀ g U, loopObservable (N := 2) fourRectangleB (siteGauge g U) =
      loopObservable (N := 2) fourRectangleB U) ∧
    0 < variance (loopObservable (N := 2) fourRectangleA)
      (wilsonGibbs (torusPlaquettes 4 4) (1 / 320)) ∧
    0 < variance (loopObservable (N := 2) fourRectangleB)
      (wilsonGibbs (torusPlaquettes 4 4) (1 / 320)) ∧
    |covariance (loopObservable (N := 2) fourRectangleA) (loopObservable (N := 2) fourRectangleB)
      (wilsonGibbs (torusPlaquettes 4 4) (1 / 320))| ≤ 3 / 10 :=
  ⟨by norm_num, four_rectangle_supports_card.1, four_rectangle_supports_card.2,
    four_rectangle_supports_disjoint, four_rectangles_separated_one,
    continuous_loopObservable _, continuous_loopObservable _,
    loopObservable_dependsOn_walkEdges _, loopObservable_dependsOn_walkEdges _,
    abs_loopObservable_le_one _, abs_loopObservable_le_one _,
    fun g U => loopObservable_siteGauge_of_closed g U _ (rectangleLoop_isClosed _ 0 1 2 1),
    fun g U => loopObservable_siteGauge_of_closed g U _ (rectangleLoop_isClosed _ 0 1 2 1),
    (four_rectangle_variance_pos _).1, (four_rectangle_variance_pos _).2,
    four_rectangle_covariance_le_three_tenths⟩

theorem four_rectangle_zero_coupling_control :
    0 < variance (loopObservable (N := 2) fourRectangleA) (wilsonGibbs (torusPlaquettes 4 4) 0) ∧
    0 < variance (loopObservable (N := 2) fourRectangleB) (wilsonGibbs (torusPlaquettes 4 4) 0) ∧
    covariance (loopObservable (N := 2) fourRectangleA) (loopObservable (N := 2) fourRectangleB)
      (wilsonGibbs (torusPlaquettes 4 4) 0) = 0 := by
  refine ⟨(four_rectangle_variance_pos 0).1, (four_rectangle_variance_pos 0).2, ?_⟩
  exact covariance_zero_coupling _ _ four_rectangle_supports_disjoint
    (continuous_loopObservable _).measurable (continuous_loopObservable _).measurable
    (loopObservable_dependsOn_walkEdges _) (loopObservable_dependsOn_walkEdges _)
    (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : (0 : ℝ) ≤ 1)
    (abs_loopObservable_le_one _) (abs_loopObservable_le_one _)

example (x : Site 4 4) : (rectangleEdges x 0 1 2 1).card ≤ 6 :=
  card_rectangleEdges_le x 0 1 2 1

example (x : Site 4 4) (μ ν : Fin 4) : (rectangleEdges x μ ν 1 1).card ≤ 4 :=
  card_rectangleEdges_le x μ ν 1 1

example (S T : Finset (Edge 4 4)) : SeparatedAt S T 0 := fun _ _ _ _ => bot_le

example : walkEdges fourRectangleA = rectangleEdges (![0, 0, 0, 0] : Site 4 4) 0 1 2 1 := rfl

example (x : Site 4 4) : loopObservable (N := 2) (rectangleLoop x 1 1 3 2) 1 = 1 :=
  loopObservable_rectangle_self (by decide) 1 x 1 3 2

example : (0 : ℝ) < 1 / 320 ∧ (1 / 320 : ℝ) ≤ 1 / 160 ∧ (1 / 160 : ℝ) < 1 / 80 := by norm_num

assert_no_sorry mem_walkEdges
assert_no_sorry card_walkEdges_le
assert_no_sorry mem_rectangleEdges
assert_no_sorry card_rectangleEdges_le
assert_no_sorry loopHolonomy_dependsOn_walkEdges
assert_no_sorry loopObservable_dependsOn_walkEdges
assert_no_sorry rectangleObservable_dependsOn
assert_no_sorry loopObservable_siteGauge_of_closed
assert_no_sorry rectangleObservable_siteGauge
assert_no_sorry measurable_rectangleObservable
assert_no_sorry abs_rectangleObservable_le_one
assert_no_sorry integral_rectangleObservable_eq_wilsonW
assert_no_sorry abs_covariance_rectangles_exponential
assert_no_sorry abs_covariance_rectangles_uniform
assert_no_sorry loopHolonomy_rectangle_self
assert_no_sorry loopHolonomy_rectangle_I_zero
assert_no_sorry loopHolonomy_rectangle_zero_J
assert_no_sorry loopObservable_eq_one_of_holonomy_one
assert_no_sorry loopObservable_rectangle_self
assert_no_sorry covariance_rectangle_self_eq_zero
assert_no_sorry four_rectangle_supports_card
assert_no_sorry four_rectangle_supports_disjoint
assert_no_sorry four_rectangle_touching_disjoint
assert_no_sorry four_rectangles_separated_one
assert_no_sorry fourRectangleA_hits
assert_no_sorry fourRectangleB_hits
assert_no_sorry four_rectangle_observables_nonconstant
assert_no_sorry four_rectangle_variance_pos
assert_no_sorry four_rectangle_covariance_le_three_tenths
assert_no_sorry four_rectangle_m2_witness
assert_no_sorry four_rectangle_zero_coupling_control

assert_pure_kernel mem_walkEdges
assert_pure_kernel fst_mem_walkEdges
assert_pure_kernel card_walkEdges_le
assert_pure_kernel mem_rectangleEdges
assert_pure_kernel card_rectangleEdges_le
assert_pure_kernel loopHolonomy_dependsOn_walkEdges
assert_pure_kernel loopObservable_dependsOn_walkEdges
assert_pure_kernel rectangleObservable_dependsOn
assert_pure_kernel loopObservable_siteGauge_of_closed
assert_pure_kernel rectangleObservable_siteGauge
assert_pure_kernel measurable_rectangleObservable
assert_pure_kernel abs_rectangleObservable_le_one
assert_pure_kernel integral_rectangleObservable_eq_wilsonW
assert_pure_kernel abs_covariance_rectangles_exponential
assert_pure_kernel abs_covariance_rectangles_uniform
assert_pure_kernel loopHolonomy_rectangle_self
assert_pure_kernel loopHolonomy_rectangle_I_zero
assert_pure_kernel loopHolonomy_rectangle_zero_J
assert_pure_kernel loopObservable_eq_one_of_holonomy_one
assert_pure_kernel loopObservable_rectangle_self
assert_pure_kernel covariance_rectangle_self_eq_zero
assert_pure_kernel four_rectangle_supports_card
assert_pure_kernel four_rectangle_supports_disjoint
assert_pure_kernel four_rectangle_touching_disjoint
assert_pure_kernel four_rectangles_separated_one
assert_pure_kernel fourRectangleA_hits
assert_pure_kernel fourRectangleB_hits
assert_pure_kernel four_rectangle_observables_nonconstant
assert_pure_kernel four_rectangle_variance_pos
assert_pure_kernel four_rectangle_covariance_le_three_tenths
assert_pure_kernel four_rectangle_m2_witness
assert_pure_kernel four_rectangle_zero_coupling_control

end PhysProof.WilsonLoopClustering
