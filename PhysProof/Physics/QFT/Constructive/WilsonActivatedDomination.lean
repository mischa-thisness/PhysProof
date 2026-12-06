import PhysProof.Physics.QFT.Constructive.WilsonActivatedMeasure

/-! Conditional finite-event bounds for activated Wilson plaquettes — For the actual joint law constructed in `WilsonActivatedMeasure`, at `β ≥ 0`. -/

noncomputable section
namespace PhysProof.WilsonGibbs

open MeasureTheory WilsonConfiguration ActivatedPlaquette
open scoped BigOperators ENNReal

variable {N : ℕ} {E : Type*}

def activationBound (β : ℝ) : ℝ := 1 - Real.exp (-2 * β)

theorem activationBound_nonneg {β : ℝ} (hβ : 0 ≤ β) : 0 ≤ activationBound β := by
  unfold activationBound
  exact sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))

theorem activationBound_lt_one (β : ℝ) : activationBound β < 1 := by
  unfold activationBound
  linarith [Real.exp_pos (-2 * β)]

theorem activationBound_le_two_mul (β : ℝ) : activationBound β ≤ 2 * β :=
  uniformActivation_le_two_mul β

theorem activity_le_activationBound {β : ℝ} (hβ : 0 ≤ β)
    (p : Fin 4 → E × Bool) (U : ConfigSpace N E) :
    activity β (plaqAction p U) ≤
      activationBound β * (1 + activity β (plaqAction p U)) := by
  have hpos : 0 < 1 + activity β (plaqAction p U) := by
    unfold activity
    linarith [Real.exp_pos (β * (2 - plaqAction p U))]
  have h := activationProbability_plaqAction_le_uniform hβ p U
  rw [activationProbability_eq_ratio] at h
  exact (div_le_iff₀ hpos).mp h

def activationOfSubset (P A : Finset (Fin 4 → E × Bool)) (hA : A ⊆ P) : Activation P :=
  ⟨A, Finset.mem_powerset.mpr hA⟩

open Classical in
def insertActivation (P : Finset (Fin 4 → E × Bool)) (p : Fin 4 → E × Bool)
    (hp : p ∈ P) (A : Activation P) : Activation P :=
  activationOfSubset P (insert p A.val)
    (Finset.insert_subset hp (Finset.mem_powerset.mp A.property))

theorem activationWeight_insert (P : Finset (Fin 4 → E × Bool))
    (p : Fin 4 → E × Bool) (hp : p ∈ P) (A : Activation P) (hpA : p ∉ A.val)
    (β : ℝ) (U : ConfigSpace N E) :
    activationWeight P β (insertActivation P p hp A) U =
      activationWeight P β A U * activity β (plaqAction p U) := by
  classical
  simp only [activationWeight, insertActivation, activationOfSubset, Finset.prod_insert hpA]
  ring

theorem activationWeight_insert_le (P : Finset (Fin 4 → E × Bool))
    (p : Fin 4 → E × Bool) (hp : p ∈ P) (A : Activation P) (hpA : p ∉ A.val)
    {β : ℝ} (hβ : 0 ≤ β) (U : ConfigSpace N E) :
    activationWeight P β (insertActivation P p hp A) U ≤
      activationBound β * (activationWeight P β A U +
        activationWeight P β (insertActivation P p hp A) U) := by
  rw [activationWeight_insert P p hp A hpA]
  have h := mul_le_mul_of_nonneg_left (activity_le_activationBound hβ p U)
    (activationWeight_nonneg P hβ A U)
  nlinarith

section FiniteEdges
variable [Fintype E]

theorem activatedJoint_single_plaquette (P : Finset (Fin 4 → E × Bool))
    (p : Fin 4 → E × Bool) (hp : p ∈ P) (A : Activation P) (hpA : p ∉ A.val)
    {β : ℝ} (hβ : 0 ≤ β) (S : Set (ConfigSpace N E)) (hS : MeasurableSet S) :
    activatedJoint P β (S ×ˢ {insertActivation P p hp A}) ≤
      ENNReal.ofReal (activationBound β) *
        (activatedJoint P β (S ×ˢ {A}) +
          activatedJoint P β (S ×ˢ {insertActivation P p hp A})) := by
  have hpoint (U : ConfigSpace N E) :=
    ENNReal.ofReal_le_ofReal (activationWeight_insert_le P p hp A hpA hβ U)
  simp only [ENNReal.ofReal_mul (activationBound_nonneg hβ),
    ENNReal.ofReal_add (activationWeight_nonneg P hβ A _)
      (activationWeight_nonneg P hβ (insertActivation P p hp A) _)] at hpoint
  have hint := lintegral_mono (μ := (configMeasure N E).restrict S) hpoint
  rw [lintegral_const_mul _ ((measurable_activationDensity P β A).fun_add
      (measurable_activationDensity P β (insertActivation P p hp A))),
    lintegral_add_left (measurable_activationDensity P β A)] at hint
  simp only [activatedJoint_fiber P β S hS]
  calc
    _ ≤ _ := mul_le_mul_right hint
      ((ENNReal.ofReal (partitionZ (configMeasure N E) (wilsonGibbsAction P) β))⁻¹)
    _ = _ := by ring

end FiniteEdges

theorem sum_powerset_prescribed_outside {α M : Type*} [DecidableEq α] [AddCommMonoid M]
    (P R B : Finset α) (hR : R ⊆ P) (hB : B ⊆ P \ R) (f : Finset α → M) :
    (∑ A ∈ P.powerset with A \ R = B, f A) = ∑ C ∈ R.powerset, f (B ∪ C) := by
  classical
  have hBR : Disjoint B R := Finset.disjoint_left.mpr fun x hxB hxR =>
    (Finset.mem_sdiff.mp (hB hxB)).2 hxR
  have hBP : B ⊆ P := hB.trans Finset.sdiff_subset
  have hsdiff (C : Finset α) (hC : C ⊆ R) : (B ∪ C) \ R = B := by
    rw [Finset.union_sdiff_distrib, Finset.sdiff_eq_self_of_disjoint hBR,
      Finset.sdiff_eq_empty_iff_subset.mpr hC, Finset.union_empty]
  have hinter (C : Finset α) (hC : C ⊆ R) : (B ∪ C) ∩ R = C := by
    rw [Finset.union_inter_distrib_right, Finset.disjoint_iff_inter_eq_empty.mp hBR,
      Finset.inter_eq_left.mpr hC, Finset.empty_union]
  symm
  refine Finset.sum_bij' (fun C _ => B ∪ C) (fun A _ => A ∩ R) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
  · intro C hC
    exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
      (Finset.union_subset hBP ((Finset.mem_powerset.mp hC).trans hR)),
      hsdiff C (Finset.mem_powerset.mp hC)⟩
  · intro A _
    exact Finset.mem_powerset.mpr Finset.inter_subset_right
  · intro C hC
    exact hinter C (Finset.mem_powerset.mp hC)
  · intro A hA
    have hc : A \ R = B := (Finset.mem_filter.mp hA).2
    change B ∪ (A ∩ R) = A
    rw [← hc, Finset.sdiff_union_inter]

theorem prod_activity_le_activationBound (R : Finset (Fin 4 → E × Bool))
    {β : ℝ} (hβ : 0 ≤ β) (U : ConfigSpace N E) :
    (∏ p ∈ R, activity β (plaqAction p U)) ≤
      activationBound β ^ R.card * ∏ p ∈ R, (1 + activity β (plaqAction p U)) := by
  calc _ ≤ ∏ p ∈ R, (activationBound β * (1 + activity β (plaqAction p U))) :=
      Finset.prod_le_prod₀ (fun p _ => activity_plaqAction_nonneg hβ p U)
        (fun p _ => activity_le_activationBound hβ p U)
    _ = _ := by rw [Finset.prod_mul_distrib, Finset.prod_const]

open Classical in
theorem sum_activationWeight_outside (P R B : Finset (Fin 4 → E × Bool))
    (hR : R ⊆ P) (hB : B ⊆ P \ R) (β : ℝ) (U : ConfigSpace N E) :
    (∑ A : Activation P, if A.val \ R = B then activationWeight P β A U else 0) =
      (Real.exp (-2 * β) ^ P.card * ∏ p ∈ B, activity β (plaqAction p U)) *
        ∏ p ∈ R, (1 + activity β (plaqAction p U)) := by
  classical
  change (∑ A : ↥P.powerset, if A.val \ R = B then
    Real.exp (-2 * β) ^ P.card * ∏ p ∈ A.val, activity β (plaqAction p U) else 0) = _
  rw [Finset.sum_coe_sort P.powerset (fun A => if A \ R = B then
    Real.exp (-2 * β) ^ P.card * ∏ p ∈ A, activity β (plaqAction p U) else 0),
    ← Finset.sum_filter, sum_powerset_prescribed_outside P R B hR hB]
  have hBR : Disjoint B R := Finset.disjoint_left.mpr fun x hxB hxR =>
    (Finset.mem_sdiff.mp (hB hxB)).2 hxR
  calc
    _ = ∑ C ∈ R.powerset,
        (Real.exp (-2 * β) ^ P.card * ∏ p ∈ B, activity β (plaqAction p U)) *
          ∏ p ∈ C, activity β (plaqAction p U) := by
      apply Finset.sum_congr rfl
      intro C hC
      rw [Finset.prod_union (hBR.mono_right (Finset.mem_powerset.mp hC))]
      ring
    _ = _ := by rw [← Finset.mul_sum, ← Finset.prod_one_add]

open Classical in
theorem activationWeight_prescribed_le (P R B : Finset (Fin 4 → E × Bool))
    (hR : R ⊆ P) (hB : B ⊆ P \ R) {β : ℝ} (hβ : 0 ≤ β)
    (U : ConfigSpace N E) :
    activationWeight P β
        (activationOfSubset P (B ∪ R) (Finset.union_subset (hB.trans Finset.sdiff_subset) hR)) U ≤
      activationBound β ^ R.card *
        ∑ A : Activation P, if A.val \ R = B then activationWeight P β A U else 0 := by
  classical
  rw [sum_activationWeight_outside P R B hR hB]
  have hBR : Disjoint B R := Finset.disjoint_left.mpr fun x hxB hxR =>
    (Finset.mem_sdiff.mp (hB hxB)).2 hxR
  have hc : 0 ≤ Real.exp (-2 * β) ^ P.card * ∏ p ∈ B, activity β (plaqAction p U) :=
    mul_nonneg (pow_nonneg (Real.exp_pos _).le _)
      (Finset.prod_nonneg fun p _ => activity_plaqAction_nonneg hβ p U)
  have h := mul_le_mul_of_nonneg_left (prod_activity_le_activationBound R hβ U) hc
  unfold activationWeight activationOfSubset
  rw [Finset.prod_union hBR]
  nlinarith

section FiniteEdges
variable [Fintype E]

open Classical in
theorem activatedJoint_rectangle_integral (P : Finset (Fin 4 → E × Bool))
    {β : ℝ} (hβ : 0 ≤ β) (S : Set (ConfigSpace N E)) (hS : MeasurableSet S)
    (T : Set (Activation P)) :
    activatedJoint P β (S ×ˢ T) =
      (ENNReal.ofReal (partitionZ (configMeasure N E) (wilsonGibbsAction P) β))⁻¹ *
        ∫⁻ U in S, ENNReal.ofReal
          (∑ A : Activation P, if A ∈ T then activationWeight P β A U else 0)
          ∂configMeasure N E := by
  classical
  rw [activatedJoint_rectangle P β S hS]
  congr 1
  have hn (U : ConfigSpace N E) (A : Activation P) :
      0 ≤ if A ∈ T then activationWeight P β A U else 0 := by
    split_ifs
    · exact activationWeight_nonneg P hβ A U
    · exact le_rfl
  simp_rw [ENNReal.ofReal_sum_of_nonneg (fun A _ => hn _ A)]
  simp_rw [apply_ite ENNReal.ofReal, ENNReal.ofReal_zero]
  rw [lintegral_finsetSum _ (fun A _ => ?_)]
  · apply Finset.sum_congr rfl
    intro A _
    by_cases hA : A ∈ T <;> simp [hA]
  · by_cases hA : A ∈ T
    · simpa [hA] using measurable_activationDensity (N := N) P β A
    · simp only [hA, ↓reduceIte]; exact measurable_const

open Classical in
theorem activatedJoint_prescribed_outside (P R B : Finset (Fin 4 → E × Bool))
    (hR : R ⊆ P) (hB : B ⊆ P \ R) {β : ℝ} (hβ : 0 ≤ β)
    (S : Set (ConfigSpace N E)) (hS : MeasurableSet S) :
    activatedJoint P β (S ×ˢ
      {activationOfSubset P (B ∪ R) (Finset.union_subset (hB.trans Finset.sdiff_subset) hR)}) ≤
      ENNReal.ofReal (activationBound β) ^ R.card *
        activatedJoint P β (S ×ˢ {A : Activation P | A.val \ R = B}) := by
  classical
  have hpoint (U : ConfigSpace N E) :=
    ENNReal.ofReal_le_ofReal (activationWeight_prescribed_le P R B hR hB hβ U)
  simp only [ENNReal.ofReal_mul (pow_nonneg (activationBound_nonneg hβ) _),
    ENNReal.ofReal_pow (activationBound_nonneg hβ)] at hpoint
  have hint := lintegral_mono (μ := (configMeasure N E).restrict S) hpoint
  rw [lintegral_const_mul' _ _ (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)] at hint
  rw [activatedJoint_fiber P β S hS, activatedJoint_rectangle_integral P hβ S hS]
  simp only [Set.mem_setOf_eq]
  calc
    _ ≤ _ := mul_le_mul_right hint
      ((ENNReal.ofReal (partitionZ (configMeasure N E) (wilsonGibbsAction P) β))⁻¹)
    _ = _ := by ring

omit [Fintype E] in
open Classical in
theorem prescribed_outside_event (P R B : Finset (Fin 4 → E × Bool))
    (hR : R ⊆ P) (hB : B ⊆ P \ R) :
    {A : Activation P | A.val \ R = B ∧ R ⊆ A.val} =
      {activationOfSubset P (B ∪ R) (Finset.union_subset (hB.trans Finset.sdiff_subset) hR)} := by
  classical
  ext A
  simp only [Set.mem_setOf_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hA, hRA⟩
    apply Subtype.ext
    change A.val = B ∪ R
    rw [← hA, Finset.sdiff_union_of_subset hRA]
  · intro hA
    subst A
    change (B ∪ R) \ R = B ∧ R ⊆ B ∪ R
    have hBR : Disjoint B R := Finset.disjoint_left.mpr fun x hxB hxR =>
      (Finset.mem_sdiff.mp (hB hxB)).2 hxR
    constructor
    · rw [Finset.union_sdiff_distrib, Finset.sdiff_eq_self_of_disjoint hBR,
        Finset.sdiff_self, Finset.union_empty]
    · exact Finset.subset_union_right

open Classical in
theorem activatedJoint_prescribed_cylinder (P R B : Finset (Fin 4 → E × Bool))
    (hR : R ⊆ P) (hB : B ⊆ P \ R) {β : ℝ} (hβ : 0 ≤ β)
    (S : Set (ConfigSpace N E)) (hS : MeasurableSet S) :
    activatedJoint P β (S ×ˢ {A : Activation P | A.val \ R = B ∧ R ⊆ A.val}) ≤
      ENNReal.ofReal (activationBound β) ^ R.card *
        activatedJoint P β (S ×ˢ {A : Activation P | A.val \ R = B}) := by
  rw [prescribed_outside_event P R B hR hB]
  exact activatedJoint_prescribed_outside P R B hR hB hβ S hS

end FiniteEdges

theorem sum_powerset_containing {α M : Type*} [DecidableEq α] [AddCommMonoid M]
    (P R : Finset α) (hR : R ⊆ P) (f : Finset α → M) :
    (∑ A ∈ P.powerset with R ⊆ A, f A) = ∑ B ∈ (P \ R).powerset, f (R ∪ B) := by
  classical
  symm
  refine Finset.sum_bij' (fun B _ => R ∪ B) (fun A _ => A \ R) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
  · intro B hB
    exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
      (Finset.union_subset hR ((Finset.mem_powerset.mp hB).trans Finset.sdiff_subset)),
      Finset.subset_union_left⟩
  · intro A hA
    have hAP := Finset.mem_powerset.mp (Finset.mem_filter.mp hA).1
    exact Finset.mem_powerset.mpr fun x hx =>
      Finset.mem_sdiff.mpr ⟨hAP (Finset.mem_sdiff.mp hx).1, (Finset.mem_sdiff.mp hx).2⟩
  · intro B hB
    have hRB : Disjoint R B := Finset.disjoint_right.mpr fun x hxB hxR =>
      (Finset.mem_sdiff.mp (Finset.mem_powerset.mp hB hxB)).2 hxR
    exact Finset.union_sdiff_cancel_left hRB
  · intro A hA
    exact Finset.union_sdiff_of_subset (Finset.mem_filter.mp hA).2

open Classical in
theorem sum_activationWeight_containing (P R : Finset (Fin 4 → E × Bool))
    (hR : R ⊆ P) (β : ℝ) (U : ConfigSpace N E) :
    (∑ A : Activation P, if R ⊆ A.val then activationWeight P β A U else 0) =
      (Real.exp (-2 * β) ^ P.card * ∏ p ∈ R, activity β (plaqAction p U)) *
        ∏ p ∈ P \ R, (1 + activity β (plaqAction p U)) := by
  classical
  change (∑ A : ↥P.powerset, if R ⊆ A.val then
    Real.exp (-2 * β) ^ P.card * ∏ p ∈ A.val, activity β (plaqAction p U) else 0) = _
  rw [Finset.sum_coe_sort P.powerset (fun A => if R ⊆ A then
    Real.exp (-2 * β) ^ P.card * ∏ p ∈ A, activity β (plaqAction p U) else 0),
    ← Finset.sum_filter, sum_powerset_containing P R hR]
  calc
    _ = ∑ B ∈ (P \ R).powerset,
        (Real.exp (-2 * β) ^ P.card * ∏ p ∈ R, activity β (plaqAction p U)) *
          ∏ p ∈ B, activity β (plaqAction p U) := by
      apply Finset.sum_congr rfl
      intro B hB
      have hRB : Disjoint R B := Finset.disjoint_right.mpr fun x hxB hxR =>
        (Finset.mem_sdiff.mp (Finset.mem_powerset.mp hB hxB)).2 hxR
      rw [Finset.prod_union hRB]
      ring
    _ = _ := by rw [← Finset.mul_sum, ← Finset.prod_one_add]

theorem sum_activationWeight_product (P : Finset (Fin 4 → E × Bool))
    (β : ℝ) (U : ConfigSpace N E) :
    (∑ A : Activation P, activationWeight P β A U) =
      Real.exp (-2 * β) ^ P.card * ∏ p ∈ P, (1 + activity β (plaqAction p U)) := by
  classical
  change (∑ A : ↥P.powerset,
    Real.exp (-2 * β) ^ P.card * ∏ p ∈ A.val, activity β (plaqAction p U)) = _
  rw [Finset.sum_coe_sort P.powerset (fun A =>
    Real.exp (-2 * β) ^ P.card * ∏ p ∈ A, activity β (plaqAction p U)),
    ← Finset.mul_sum, ← Finset.prod_one_add]

open Classical in
theorem sum_activationWeight_containing_le (P R : Finset (Fin 4 → E × Bool))
    (hR : R ⊆ P) {β : ℝ} (hβ : 0 ≤ β) (U : ConfigSpace N E) :
    (∑ A : Activation P, if R ⊆ A.val then activationWeight P β A U else 0) ≤
      activationBound β ^ R.card * ∑ A : Activation P, activationWeight P β A U := by
  classical
  rw [sum_activationWeight_containing P R hR, sum_activationWeight_product]
  have hP : P = R ∪ (P \ R) := (Finset.union_sdiff_of_subset hR).symm
  have hsplit : (∏ p ∈ P, (1 + activity β (plaqAction p U))) =
      (∏ p ∈ R, (1 + activity β (plaqAction p U))) *
        ∏ p ∈ P \ R, (1 + activity β (plaqAction p U)) := by
    conv_lhs => rw [hP]
    exact Finset.prod_union disjoint_sdiff_self_right
  rw [hsplit]
  have hc : 0 ≤ Real.exp (-2 * β) ^ P.card *
      ∏ p ∈ P \ R, (1 + activity β (plaqAction p U)) :=
    mul_nonneg (pow_nonneg (Real.exp_pos _).le _)
      (Finset.prod_nonneg fun p _ => add_nonneg zero_le_one (activity_plaqAction_nonneg hβ p U))
  have h := mul_le_mul_of_nonneg_left (prod_activity_le_activationBound R hβ U) hc
  nlinarith

section FiniteEdges
variable [Fintype E]

open Classical in
theorem activatedJoint_prescribed_links (P R : Finset (Fin 4 → E × Bool))
    (hR : R ⊆ P) {β : ℝ} (hβ : 0 ≤ β)
    (S : Set (ConfigSpace N E)) (hS : MeasurableSet S) :
    activatedJoint P β (S ×ˢ {A : Activation P | R ⊆ A.val}) ≤
      ENNReal.ofReal (activationBound β) ^ R.card * activatedJoint P β (S ×ˢ Set.univ) := by
  classical
  have hpoint (U : ConfigSpace N E) :=
    ENNReal.ofReal_le_ofReal (sum_activationWeight_containing_le P R hR hβ U)
  simp only [ENNReal.ofReal_mul (pow_nonneg (activationBound_nonneg hβ) _),
    ENNReal.ofReal_pow (activationBound_nonneg hβ)] at hpoint
  have hint := lintegral_mono (μ := (configMeasure N E).restrict S) hpoint
  rw [lintegral_const_mul' _ _ (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)] at hint
  rw [activatedJoint_rectangle_integral P hβ S hS,
    activatedJoint_rectangle_integral P hβ S hS]
  simp only [Set.mem_univ, ↓reduceIte, Set.mem_setOf_eq]
  simpa only [mul_assoc, mul_left_comm, mul_comm] using
    mul_le_mul_right hint
      ((ENNReal.ofReal (partitionZ (configMeasure N E) (wilsonGibbsAction P) β))⁻¹)

open Classical in
theorem activatedJoint_prescribed (P R : Finset (Fin 4 → E × Bool))
    (hR : R ⊆ P) {β : ℝ} (hβ : 0 ≤ β) :
    activatedJoint (N := N) P β (Set.univ ×ˢ {A : Activation P | R ⊆ A.val}) ≤
      ENNReal.ofReal (activationBound β) ^ R.card := by
  have h := activatedJoint_prescribed_links (N := N) P R hR hβ Set.univ MeasurableSet.univ
  letI := activatedJoint_isProbability (N := N) P hβ
  simpa only [Set.univ_prod_univ, measure_univ, mul_one] using h

end FiniteEdges

section Controls
variable [Fintype E]

open Classical in
theorem activatedJoint_prescribed_cylinder_of_zero (P R B : Finset (Fin 4 → E × Bool))
    (hR : R ⊆ P) (hB : B ⊆ P \ R) {β : ℝ} (hβ : 0 ≤ β)
    (S : Set (ConfigSpace N E)) (hS : MeasurableSet S)
    (hz : activatedJoint P β (S ×ˢ {A : Activation P | A.val \ R = B}) = 0) :
    activatedJoint P β (S ×ˢ {A : Activation P | A.val \ R = B ∧ R ⊆ A.val}) = 0 := by
  have hle := activatedJoint_prescribed_cylinder P R B hR hB hβ S hS
  rw [hz, mul_zero] at hle
  exact hle.antisymm zero_le

open Classical in
theorem activatedJoint_prescribed_zero (P R : Finset (Fin 4 → E × Bool))
    (hR : R ⊆ P) (hne : R.Nonempty) :
    activatedJoint (N := N) P 0 (Set.univ ×ˢ {A : Activation P | R ⊆ A.val}) = 0 := by
  apply le_antisymm _ bot_le
  have h := activatedJoint_prescribed (N := N) P R hR (le_refl 0)
  simpa [activationBound, Finset.card_ne_zero.mpr hne] using h

theorem activatedJoint_prescribed_empty (P : Finset (Fin 4 → E × Bool))
    {β : ℝ} (hβ : 0 ≤ β) :
    activatedJoint (N := N) P β
      (Set.univ ×ˢ {A : Activation P | (∅ : Finset (Fin 4 → E × Bool)) ⊆ A.val}) = 1 := by
  letI := activatedJoint_isProbability (N := N) P hβ
  simp

end Controls

example (β : ℝ) :
    activationProbability β (plaqAction (N := 2) anchorPlaquette 1) = activationBound β ∧
      activity β (plaqAction (N := 2) anchorPlaquette (centerFlip 0)) = 0 :=
  su2_anchor_activation_extremes β

example : activatedJoint (N := 2) {anchorPlaquette} 0
    (Set.univ ×ˢ {A : Activation {anchorPlaquette} | anchorPlaquette ∈ A.val}) = 0 := by
  simpa using activatedJoint_prescribed_zero (N := 2) {anchorPlaquette} {anchorPlaquette}
    (Finset.Subset.refl _) (Finset.singleton_nonempty _)

example : activatedJoint (N := 2) (E := Fin 8) ∅ (1 / 32)
    (Set.univ ×ˢ {A : Activation ∅ | (∅ : Finset (Fin 4 → Fin 8 × Bool)) ⊆ A.val}) = 1 :=
  activatedJoint_prescribed_empty _ (by norm_num)

example (β : ℝ) :
    activatedJoint (N := 2) {anchorPlaquette} β
      ((∅ : Set (ConfigSpace 2 (Fin 8))) ×ˢ {anchorActive}) = 0 := by simp

example {β : ℝ} (hβ : 0 ≤ β) :
    activatedJoint (N := 2) {anchorPlaquette} β
      (Set.univ ×ˢ {A : Activation {anchorPlaquette} |
        [anchorPlaquette, anchorPlaquette].toFinset ⊆ A.val}) ≤
      ENNReal.ofReal (activationBound β) := by
  simpa using activatedJoint_prescribed (N := 2) {anchorPlaquette} {anchorPlaquette}
    (Finset.Subset.refl _) hβ

def shiftedAnchorPlaquette : Fin 4 → Fin 8 × Bool :=
  ![((4 : Fin 8), true), ((5 : Fin 8), true),
    ((6 : Fin 8), false), ((7 : Fin 8), false)]

theorem anchor_ne_shifted : anchorPlaquette ≠ shiftedAnchorPlaquette := by decide

example {β : ℝ} (hβ : 0 ≤ β) :
    activatedJoint (N := 2) {anchorPlaquette, shiftedAnchorPlaquette} β
      (Set.univ ×ˢ {A : Activation {anchorPlaquette, shiftedAnchorPlaquette} |
        {anchorPlaquette, shiftedAnchorPlaquette} ⊆ A.val}) ≤
      ENNReal.ofReal (activationBound β) ^ 2 := by
  simpa [anchor_ne_shifted] using activatedJoint_prescribed (N := 2)
    {anchorPlaquette, shiftedAnchorPlaquette} {anchorPlaquette, shiftedAnchorPlaquette}
    (Finset.Subset.refl _) hβ

example : activationBound (1 / 32) ≤ 1 / 16 :=
  (activationBound_le_two_mul _).trans (by norm_num)

assert_no_sorry activatedJoint_single_plaquette
assert_no_sorry activatedJoint_prescribed_cylinder
assert_no_sorry activatedJoint_prescribed_links
assert_no_sorry activatedJoint_prescribed
assert_no_sorry activatedJoint_prescribed_cylinder_of_zero
assert_no_sorry activatedJoint_prescribed_zero
assert_no_sorry activatedJoint_prescribed_empty
assert_pure_kernel activationBound_nonneg
assert_pure_kernel activationBound_lt_one
assert_pure_kernel activationBound_le_two_mul
assert_pure_kernel activity_le_activationBound
assert_pure_kernel activationWeight_insert
assert_pure_kernel activationWeight_insert_le
assert_pure_kernel activatedJoint_single_plaquette
assert_pure_kernel sum_powerset_prescribed_outside
assert_pure_kernel prod_activity_le_activationBound
assert_pure_kernel sum_activationWeight_outside
assert_pure_kernel activationWeight_prescribed_le
assert_pure_kernel activatedJoint_rectangle_integral
assert_pure_kernel activatedJoint_prescribed_outside
assert_pure_kernel prescribed_outside_event
assert_pure_kernel activatedJoint_prescribed_cylinder
assert_pure_kernel sum_powerset_containing
assert_pure_kernel sum_activationWeight_containing
assert_pure_kernel sum_activationWeight_product
assert_pure_kernel sum_activationWeight_containing_le
assert_pure_kernel activatedJoint_prescribed_links
assert_pure_kernel activatedJoint_prescribed
assert_pure_kernel activatedJoint_prescribed_cylinder_of_zero
assert_pure_kernel activatedJoint_prescribed_zero
assert_pure_kernel activatedJoint_prescribed_empty
assert_pure_kernel anchor_ne_shifted

end PhysProof.WilsonGibbs
