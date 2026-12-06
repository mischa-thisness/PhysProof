import PhysProof.Physics.QFT.Constructive.WilsonPlaquetteBounds
import Mathlib.MeasureTheory.Measure.Prod

/-! A joint Wilson link and activated-plaquette law — Road `road-2026-10-07-001`, unit U3. -/

noncomputable section

namespace PhysProof.WilsonGibbs

open MeasureTheory WilsonConfiguration ActivatedPlaquette
open scoped BigOperators ENNReal

variable {N : ℕ} {E : Type*}

def Activation (P : Finset (Fin 4 → E × Bool)) := {A // A ∈ P.powerset}

instance (P : Finset (Fin 4 → E × Bool)) : Fintype (Activation P) :=
  inferInstanceAs (Fintype ↥P.powerset)

instance (P : Finset (Fin 4 → E × Bool)) : MeasurableSpace (Activation P) := ⊤

instance (P : Finset (Fin 4 → E × Bool)) : MeasurableSingletonClass (Activation P) :=
  ⟨fun _ => trivial⟩

def emptyActivation (P : Finset (Fin 4 → E × Bool)) : Activation P :=
  ⟨∅, Finset.mem_powerset.mpr (Finset.empty_subset P)⟩

def activationWeight (P : Finset (Fin 4 → E × Bool)) (β : ℝ)
    (A : Activation P) (U : ConfigSpace N E) : ℝ :=
  Real.exp (-2 * β) ^ P.card * ∏ p ∈ A.val, activity β (plaqAction p U)

theorem activationWeight_nonneg (P : Finset (Fin 4 → E × Bool))
    {β : ℝ} (hβ : 0 ≤ β) (A : Activation P) (U : ConfigSpace N E) :
    0 ≤ activationWeight P β A U := by
  apply mul_nonneg (pow_nonneg (Real.exp_pos _).le _)
  exact Finset.prod_nonneg fun p _ => activity_plaqAction_nonneg hβ p U

theorem continuous_activationWeight (P : Finset (Fin 4 → E × Bool))
    (β : ℝ) (A : Activation P) :
    Continuous (activationWeight (N := N) P β A) := by
  unfold activationWeight
  apply continuous_const.mul
  apply continuous_finsetProd
  intro p _
  unfold activity
  exact (Real.continuous_exp.comp
    (continuous_const.mul (continuous_const.sub (continuous_plaqAction p)))).sub continuous_const

theorem sum_activationWeight (P : Finset (Fin 4 → E × Bool))
    (β : ℝ) (U : ConfigSpace N E) :
    ∑ A : Activation P, activationWeight P β A U =
      Real.exp (-β * wilsonGibbsAction P U) := by
  rw [exp_neg_wilsonGibbsAction_eq_sum_powerset, Finset.mul_sum]
  exact Finset.sum_coe_sort P.powerset
    (fun A => Real.exp (-2 * β) ^ P.card * ∏ p ∈ A, activity β (plaqAction p U))

section FiniteEdges
variable [Fintype E]

omit [Fintype E] in
theorem measurable_activationDensity [Finite E] (P : Finset (Fin 4 → E × Bool))
    (β : ℝ) (A : Activation P) :
    Measurable (fun U : ConfigSpace N E => ENNReal.ofReal (activationWeight P β A U)) := by
  letI := Fintype.ofFinite E
  exact (continuous_activationWeight P β A).measurable.ennreal_ofReal

omit [Fintype E] in
theorem measurable_activationEmbedding (P : Finset (Fin 4 → E × Bool))
    (A : Activation P) : Measurable (fun U : ConfigSpace N E => (U, A)) :=
  measurable_id.prodMk measurable_const

def activatedJointUnnormalized (P : Finset (Fin 4 → E × Bool)) (β : ℝ) :
    Measure (ConfigSpace N E × Activation P) :=
  Measure.sum fun A : Activation P =>
    ((configMeasure N E).withDensity fun U => ENNReal.ofReal (activationWeight P β A U)).map
      (fun U => (U, A))

def activatedJoint (P : Finset (Fin 4 → E × Bool)) (β : ℝ) :
    Measure (ConfigSpace N E × Activation P) :=
  (ENNReal.ofReal (partitionZ (configMeasure N E) (wilsonGibbsAction P) β))⁻¹ •
    activatedJointUnnormalized P β

omit [Fintype E] in
theorem sum_activationDensity (P : Finset (Fin 4 → E × Bool))
    {β : ℝ} (hβ : 0 ≤ β) (U : ConfigSpace N E) :
    (∑' A : Activation P, ENNReal.ofReal (activationWeight P β A U)) =
      ENNReal.ofReal (Real.exp (-β * wilsonGibbsAction P U)) := by
  rw [tsum_fintype, ← ENNReal.ofReal_sum_of_nonneg
    (fun A _ => activationWeight_nonneg P hβ A U), sum_activationWeight]

theorem activatedJointUnnormalized_fst (P : Finset (Fin 4 → E × Bool))
    {β : ℝ} (hβ : 0 ≤ β) :
    (activatedJointUnnormalized (N := N) P β).map Prod.fst =
      (configMeasure N E).withDensity
        (fun U => ENNReal.ofReal (Real.exp (-β * wilsonGibbsAction P U))) := by
  unfold activatedJointUnnormalized
  rw [Measure.map_sum measurable_fst.aemeasurable]
  simp_rw [Measure.map_map measurable_fst (measurable_activationEmbedding P _)]
  simp only [Function.comp_def, Measure.map_id']
  rw [← withDensity_tsum (fun A => measurable_activationDensity (N := N) P β A)]
  congr 1
  funext U
  rw [ENNReal.tsum_apply]
  exact sum_activationDensity P hβ U

theorem activatedJoint_fst (P : Finset (Fin 4 → E × Bool))
    {β : ℝ} (hβ : 0 ≤ β) :
    (activatedJoint (N := N) P β).map Prod.fst = wilsonGibbs P β := by
  rw [activatedJoint, Measure.map_smul _ measurable_fst.aemeasurable,
    activatedJointUnnormalized_fst P hβ]
  rfl

theorem activatedJointUnnormalized_univ (P : Finset (Fin 4 → E × Bool))
    {β : ℝ} (hβ : 0 ≤ β) :
    activatedJointUnnormalized (N := N) P β Set.univ =
      ENNReal.ofReal (partitionZ (configMeasure N E) (wilsonGibbsAction P) β) := by
  have hm := congrArg (fun μ : Measure (ConfigSpace N E) => μ Set.univ)
    (activatedJointUnnormalized_fst (N := N) P hβ)
  rw [Measure.map_apply measurable_fst MeasurableSet.univ, Set.preimage_univ] at hm
  rw [hm, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
  exact (ofReal_integral_eq_lintegral_ofReal
    (gibbsDensity_integrable _ _ (continuous_wilsonGibbsAction P) β)
    (Filter.Eventually.of_forall fun U => (Real.exp_pos _).le)).symm

theorem activatedJoint_isProbability (P : Finset (Fin 4 → E × Bool))
    {β : ℝ} (hβ : 0 ≤ β) :
    IsProbabilityMeasure (activatedJoint (N := N) P β) := by
  constructor
  rw [activatedJoint, Measure.smul_apply, activatedJointUnnormalized_univ P hβ, smul_eq_mul]
  exact ENNReal.inv_mul_cancel
    (ENNReal.ofReal_pos.mpr (wilsonPartitionZ_pos P β)).ne' ENNReal.ofReal_ne_top

open Classical in
theorem activatedJoint_rectangle (P : Finset (Fin 4 → E × Bool)) (β : ℝ)
    (S : Set (ConfigSpace N E)) (hS : MeasurableSet S) (T : Set (Activation P)) :
    activatedJoint P β (S ×ˢ T) =
      (ENNReal.ofReal (partitionZ (configMeasure N E) (wilsonGibbsAction P) β))⁻¹ *
        ∑ A : Activation P, if A ∈ T then
          ∫⁻ U in S, ENNReal.ofReal (activationWeight P β A U) ∂configMeasure N E
        else 0 := by
  classical
  have hT : MeasurableSet T := trivial
  rw [activatedJoint, Measure.smul_apply, smul_eq_mul, activatedJointUnnormalized,
    Measure.sum_apply _ (hS.prod hT), tsum_fintype]
  congr 1
  apply Finset.sum_congr rfl
  intro A _
  rw [Measure.map_apply (measurable_activationEmbedding P A) (hS.prod hT)]
  by_cases hA : A ∈ T
  · have hp : (fun U : ConfigSpace N E => (U, A)) ⁻¹' (S ×ˢ T) = S := by
      ext U; simp [hA]
    rw [hp, if_pos hA, withDensity_apply _ hS]
  · have hp : (fun U : ConfigSpace N E => (U, A)) ⁻¹' (S ×ˢ T) = ∅ := by
      ext U; simp [hA]
    rw [hp, if_neg hA, measure_empty]

theorem activatedJoint_fiber (P : Finset (Fin 4 → E × Bool)) (β : ℝ)
    (S : Set (ConfigSpace N E)) (hS : MeasurableSet S) (A : Activation P) :
    activatedJoint P β (S ×ˢ {A}) =
      (ENNReal.ofReal (partitionZ (configMeasure N E) (wilsonGibbsAction P) β))⁻¹ *
        ∫⁻ U in S, ENNReal.ofReal (activationWeight P β A U) ∂configMeasure N E := by
  classical
  rw [activatedJoint_rectangle P β S hS]
  simp

omit [Fintype E] in
open Classical in
theorem activationWeight_zero (P : Finset (Fin 4 → E × Bool))
    (A : Activation P) (U : ConfigSpace N E) :
    activationWeight P 0 A U = if A = emptyActivation P then 1 else 0 := by
  classical
  by_cases h : A = emptyActivation P
  · subst A
    rw [if_pos rfl]
    simp [activationWeight, emptyActivation]
  · have hne : A.val ≠ ∅ := by
      intro he
      exact h (Subtype.ext he)
    have hcard : A.val.card ≠ 0 := Finset.card_ne_zero.mpr (Finset.nonempty_iff_ne_empty.mpr hne)
    simp [activationWeight, activity, h, hcard]

theorem activatedJoint_zero (P : Finset (Fin 4 → E × Bool)) :
    activatedJoint (N := N) P 0 =
      (configMeasure N E).map (fun U => (U, emptyActivation P)) := by
  classical
  simp only [activatedJoint, partitionZ, neg_zero, zero_mul, Real.exp_zero,
    integral_const, probReal_univ, smul_eq_mul, mul_one, ENNReal.ofReal_one,
    inv_one, one_smul]
  rw [activatedJointUnnormalized, Measure.sum_fintype]
  rw [Finset.sum_eq_single (emptyActivation P)]
  · simp only [activationWeight_zero, if_true, ENNReal.ofReal_one]
    rw [withDensity_const, one_smul]
  · intro A _ hA
    simp [activationWeight_zero, hA]
  · simp

omit [Fintype E] in
theorem activation_empty_unique (A : Activation (∅ : Finset (Fin 4 → E × Bool))) :
    A = emptyActivation ∅ := by
  apply Subtype.ext
  exact Finset.subset_empty.mp (Finset.mem_powerset.mp A.property)

theorem activatedJoint_empty (β : ℝ) :
    activatedJoint (N := N) (E := E) ∅ β =
      (configMeasure N E).map (fun U => (U, emptyActivation ∅)) := by
  classical
  simp only [activatedJoint, partitionZ, wilsonGibbsAction, Finset.sum_empty,
    mul_zero, Real.exp_zero, integral_const, probReal_univ, smul_eq_mul, mul_one,
    ENNReal.ofReal_one, inv_one, one_smul]
  rw [activatedJointUnnormalized, Measure.sum_fintype]
  rw [Finset.sum_eq_single (emptyActivation ∅)]
  · simp [activationWeight, emptyActivation]
  · intro A _ hA
    exact (hA (activation_empty_unique A)).elim
  · simp

end FiniteEdges

def anchorActive : Activation ({anchorPlaquette} : Finset (Fin 4 → Fin 8 × Bool)) :=
  ⟨{anchorPlaquette}, Finset.mem_powerset.mpr (Finset.Subset.refl _)⟩

theorem anchor_activationWeight_extremes (β : ℝ) :
    activationWeight {anchorPlaquette} β anchorActive (1 : ConfigSpace 2 (Fin 8)) =
        Real.exp (-2 * β) * (Real.exp (2 * β) - 1) ∧
      activationWeight {anchorPlaquette} β anchorActive (centerFlip 0) = 0 := by
  simp only [activationWeight, anchorActive, Finset.card_singleton, pow_one,
    Finset.prod_singleton, su2_anchor_plaqAction_one, su2_anchor_plaqAction_centerFlip,
    activity]
  constructor
  · simp [mul_comm]
  · simp

theorem anchor_activationWeight_pos {β : ℝ} (hβ : 0 < β) :
    0 < activationWeight {anchorPlaquette} β anchorActive (1 : ConfigSpace 2 (Fin 8)) := by
  rw [(anchor_activationWeight_extremes β).1]
  exact mul_pos (Real.exp_pos _) (sub_pos.mpr (Real.one_lt_exp_iff.mpr (by linarith)))

example : IsProbabilityMeasure
    (activatedJoint (N := 2) (E := Fin 8) {anchorPlaquette} (1 / 32)) :=
  activatedJoint_isProbability _ (by norm_num)

example : (activatedJoint (N := 2) (E := Fin 8) {anchorPlaquette} (1 / 32)).map Prod.fst =
    wilsonGibbs {anchorPlaquette} (1 / 32) :=
  activatedJoint_fst _ (by norm_num)

example : 0 < activationWeight {anchorPlaquette} (1 / 32) anchorActive
    (1 : ConfigSpace 2 (Fin 8)) := anchor_activationWeight_pos (by norm_num)

assert_no_sorry activatedJoint_fst
assert_no_sorry activatedJoint_isProbability
assert_no_sorry activatedJoint_rectangle
assert_no_sorry activatedJoint_fiber
assert_no_sorry activatedJoint_zero
assert_no_sorry activatedJoint_empty
assert_pure_kernel activationWeight_nonneg
assert_pure_kernel continuous_activationWeight
assert_pure_kernel sum_activationWeight
assert_pure_kernel measurable_activationEmbedding
assert_pure_kernel sum_activationDensity
assert_pure_kernel measurable_activationDensity
assert_pure_kernel activatedJointUnnormalized_fst
assert_pure_kernel activatedJointUnnormalized_univ
assert_pure_kernel activatedJoint_fst
assert_pure_kernel activatedJoint_isProbability
assert_pure_kernel activatedJoint_rectangle
assert_pure_kernel activatedJoint_fiber
assert_pure_kernel activationWeight_zero
assert_pure_kernel activation_empty_unique
assert_pure_kernel activatedJoint_zero
assert_pure_kernel activatedJoint_empty
assert_pure_kernel anchor_activationWeight_extremes
assert_pure_kernel anchor_activationWeight_pos

end PhysProof.WilsonGibbs
