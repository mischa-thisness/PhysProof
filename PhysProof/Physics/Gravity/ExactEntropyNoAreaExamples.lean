import PhysProof.Physics.Gravity.ExactEntropyNoArea
import PhysProof.Physics.Gravity.PlateEntropyExample

/-! What the No-Area Result Needs — One shared secret per line across the plates obeys the exact rules and keeps an area term because sharing never fades. Counting walls keeps one because no common bound holds for all parts of a layer. -/

open Set Filter Topology PhysProof.Gravity.BentSlices PhysProof.Gravity.ExactEntropyOneDimension
  PhysProof.Gravity.PlateEntropy PhysProof.Gravity.PlateEntropyExample
  PhysProof.Gravity.ExactEntropyNoArea

noncomputable section

namespace PhysProof.Gravity.ExactEntropyNoAreaExamples

section

variable {T : Type*}

open Classical in
def oneSecret (A : Set T) : ℝ := if A.Nonempty then 1 else 0

theorem oneSecret_nonneg (A : Set T) : 0 ≤ oneSecret A := by
  unfold oneSecret
  split_ifs <;> norm_num

theorem oneSecret_le (A : Set T) : oneSecret A ≤ 1 := by
  unfold oneSecret
  split_ifs <;> norm_num

theorem oneSecret_of_nonempty {A : Set T} (h : A.Nonempty) : oneSecret A = 1 := ite_eq_left h

theorem oneSecret_empty : oneSecret (∅ : Set T) = 0 := ite_eq_right Set.not_nonempty_empty

theorem oneSecret_image {T' : Type*} (g : T → T') (A : Set T) :
    oneSecret (g '' A) = oneSecret A := by
  rcases A.eq_empty_or_nonempty with rfl | h
  · rw [image_empty, oneSecret_empty, oneSecret_empty]
  · rw [oneSecret_of_nonempty (h.image g), oneSecret_of_nonempty h]

end

theorem isFlatEntropy_oneSecret {E : Type*} [NormedAddCommGroup E] {P : Set (Set E)}
    (hP : ∅ ∈ P) (B : ℝ → ℝ × E → ℝ × E) : IsFlatEntropy P B oneSecret where
  nonneg := oneSecret_nonneg
  strongSubadditive τ v _ _ X _ Y _ _ _ := by
    simp only [sliceIn, oneSecret_image]
    rcases X.eq_empty_or_nonempty with rfl | hX
    · rw [empty_union, empty_inter, add_comm]
    rcases Y.eq_empty_or_nonempty with rfl | hY
    · rw [union_empty, inter_empty]
    rw [oneSecret_of_nonempty hX, oneSecret_of_nonempty hY, oneSecret_of_nonempty hX.inl]
    linarith [oneSecret_le (X ∩ Y)]
  bending τ σ _ _ _ _ X _ _ := by simp only [sliceIn, oneSecret_image]
  shift a A := oneSecret_image _ A
  boost η A := oneSecret_image _ A
  empty_mem := hP
  empty := oneSecret_empty
  flat τ _ X _ := by simp only [sliceIn, oneSecret_image]

def secretPerLine : Set (ℝ × Volume) → ℝ := pileUp (pileUp oneSecret)

theorem isRegion_empty : IsRegion ∅ := by simpa using isRegion_Ioo 0 0

theorem isFlatEntropy_line :
    IsFlatEntropy {X | IsRegion X} boosted (oneSecret : Set (ℝ × ℝ) → ℝ) :=
  isFlatEntropy_oneSecret isRegion_empty _

theorem isExactEntropyIn_secretPerLine : IsExactEntropyIn plates movingFrame secretPerLine :=
  (isFlatEntropy_pileUp (isFlatEntropy_pileUp isFlatEntropy_line)).toIsExactEntropyIn

theorem secretPerLine_plate {X : Set ℝ} (hX : IsRegion X) {l m : ℝ} (hl : 0 ≤ l) (hm : 0 ≤ m) :
    secretPerLine (sliceIn 0 (plate X l m)) = oneSecret X * (l * m) := by
  have h1 := pileUp_block (isFlatEntropy_pileUp isFlatEntropy_line) (T := 0) continuous_zero
    (X := block X (Ioo 0 l)) ⟨X, hX, 0, l, rfl⟩ hm
  have h2 := pileUp_block isFlatEntropy_line (T := 0) continuous_zero (X := X) hX hl
  have h3 : oneSecret (sliceIn 0 X) = oneSecret X := oneSecret_image _ X
  rw [h2, h3] at h1
  rw [secretPerLine, plate, h1]
  ring

theorem isAreaDensity_secretPerLine {a b : ℝ} (hab : a < b) :
    IsAreaDensity secretPerLine (Ioo a b) 1 := by
  have h (l m : ℕ) : secretPerLine (sliceIn 0 (plate (Ioo a b) (l + 1) (m + 1))) =
      (l + 1) * (m + 1) := by
    rw [secretPerLine_plate (isRegion_Ioo a b) (by positivity) (by positivity),
      oneSecret_of_nonempty (nonempty_Ioo.mpr hab), one_mul]
  refine ⟨fun l => l + 1, fun l => tendsto_const_nhds.congr fun m => ?_,
    tendsto_const_nhds.congr fun l => ?_⟩
  · rw [h, mul_div_cancel_right₀ _ (by positivity)]
  · rw [div_self (by positivity)]

theorem fading_is_needed : IsExactEntropyIn plates movingFrame secretPerLine ∧
    FinitePerArea secretPerLine 1 1 ∧ ∀ a b, a < b → IsAreaDensity secretPerLine (Ioo a b) 1 := by
  refine ⟨isExactEntropyIn_secretPerLine, fun X hX _ l m => ?_,
    fun a b hab => isAreaDensity_secretPerLine hab⟩
  rw [secretPerLine_plate hX (by positivity) (by positivity), mul_assoc]
  exact mul_le_mul_of_nonneg_right (oneSecret_le X) (by positivity)

theorem common_bound_is_needed : IsExactEntropyIn plates movingFrame wallsCrossed ∧
    PlateSharingFades wallsCrossed ∧ (∀ X, IsRegion X → ∃ K, ∀ l m : ℕ,
      wallsCrossed (sliceIn 0 (plate X (l + 1) (m + 1))) ≤ K * (l + 1) * (m + 1)) ∧
    ∀ a b, a < b → IsAreaDensity wallsCrossed (Ioo a b) 2 := by
  refine ⟨isExactEntropyIn_wallsCrossed, fun δ hδ => ?_, fun X hX => ⟨(frontier X).ncard,
    fun l m => ?_⟩, fun a b hab => isAreaDensity_wallsCrossed_Ioo hab⟩
  · obtain ⟨a, b, c, d, hab, hbc, hcd, h⟩ := correlationsFade_edgeCount δ hδ
    have h1 := isAreaDensity_wallsCrossed (isRegion_Ioo a b)
    have h2 := isAreaDensity_wallsCrossed (isRegion_Ioo c d)
    have h3 := isAreaDensity_wallsCrossed ((isRegion_Ioo a b).union (isRegion_Ioo c d))
    refine ⟨a, b, c, d, _, _, _, hab, hbc, hcd, h1, h2, h3, ?_⟩
    have h0 (Y : Set ℝ) (hY : IsOpen Y) := edgeCount_slice (τ := 0) continuous_zero hY
    rwa [mutualInformation, h0 _ isOpen_Ioo, h0 _ isOpen_Ioo, h0 _ (isOpen_Ioo.union isOpen_Ioo)]
      at h
  · rw [wallsCrossed_plate hX (by positivity) (by positivity), mul_assoc]

theorem other_entropy_is_allowed :
    IsExactEntropyIn plates movingFrame (oneSecret : Set (ℝ × Volume) → ℝ) ∧
    FinitePerArea oneSecret 1 1 ∧ PlateSharingFades oneSecret ∧
      ∀ A : Set (ℝ × Volume), A.Nonempty → oneSecret A = 1 := by
  have h0 (X : Set ℝ) : IsAreaDensity oneSecret X 0 := by
    refine ⟨fun _ => 0, fun l => ?_, by simp⟩
    exact squeeze_zero (fun m => div_nonneg (oneSecret_nonneg _) (by positivity))
      (fun m => div_le_div_of_nonneg_right (oneSecret_le _) (by positivity))
      tendsto_one_div_add_atTop_nhds_zero_nat
  refine ⟨(isFlatEntropy_oneSecret (P := plates)
    ⟨∅, ⟨∅, isRegion_empty, 0, 0, by ext; simp [block]⟩, 0, 0, by ext; simp [block]⟩
      movingFrame).toIsExactEntropyIn, fun X _ _ l m => (oneSecret_le _).trans ?_,
    fun δ hδ => ⟨0, 1, 2, 3, 0, 0, 0, by norm_num, by norm_num, by norm_num, h0 _, h0 _, h0 _,
      by simpa using hδ⟩, fun A => oneSecret_of_nonempty⟩
  rw [one_mul]
  exact one_le_mul_of_one_le_of_one_le (by simp) (by simp)

assert_no_sorry common_bound_is_needed
assert_pure_kernel fading_is_needed
assert_pure_kernel common_bound_is_needed
assert_pure_kernel other_entropy_is_allowed

end PhysProof.Gravity.ExactEntropyNoAreaExamples
