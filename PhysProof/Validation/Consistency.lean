import PhysProof.Validation.Measurement
import PhysProof.Util.AssertPureKernel

/-! Consistency Predicate — Measurement containment predicates and `PriorRegime` classification. -/

set_option linter.style.longLine false
namespace PhysProof

inductive PriorRegime where
  | DirectPriorFree
  | ConditionalBranch
  | GlobalFitQuarantined
  | HistoricalBenchQuarantined
deriving DecidableEq, Repr

def PriorRegime.isRegistryAdmissible : PriorRegime → Bool
  | .DirectPriorFree => true
  | .ConditionalBranch => true
  | .GlobalFitQuarantined => false
  | .HistoricalBenchQuarantined => false

class PriorRegimeOf (α : Type*) where
  priorRegime : PriorRegime
  priorNote : String := ""

theorem PriorRegime.directPriorFree_admissible :
    PriorRegime.DirectPriorFree.isRegistryAdmissible = true :=
  rfl

theorem PriorRegime.conditionalBranch_admissible :
    PriorRegime.ConditionalBranch.isRegistryAdmissible = true :=
  rfl

theorem PriorRegime.globalFitQuarantined_not_admissible :
    PriorRegime.GlobalFitQuarantined.isRegistryAdmissible = false :=
  rfl

theorem PriorRegime.historicalBenchQuarantined_not_admissible :
    PriorRegime.HistoricalBenchQuarantined.isRegistryAdmissible = false :=
  rfl

theorem PriorRegime.ne_globalFitQuarantined_of_admissible {r : PriorRegime}
    (h : r.isRegistryAdmissible = true) : r ≠ PriorRegime.GlobalFitQuarantined := by
  intro hEq
  rw [hEq] at h
  cases h

theorem PriorRegime.ne_historicalBenchQuarantined_of_admissible {r : PriorRegime}
    (h : r.isRegistryAdmissible = true) : r ≠ PriorRegime.HistoricalBenchQuarantined := by
  intro hEq
  rw [hEq] at h
  cases h

noncomputable def Measurement.consistentWith (m : Measurement) (bound : Set ℝ) : Prop :=
  m.interval ⊆ bound

theorem Measurement.consistentWith_Icc_iff (m : Measurement) (lo hi : ℝ) :
    m.consistentWith (Set.Icc lo hi) ↔
    lo ≤ (m.value : ℝ) - m.uncertainty ∧ (m.value : ℝ) + m.uncertainty ≤ hi :=
  Set.Icc_subset_Icc_iff m.interval_nonempty

theorem Measurement.consistentWith_Icc (m : Measurement) (lo hi : ℝ)
    (hlo : lo ≤ (m.value : ℝ) - m.uncertainty)
    (hhi : (m.value : ℝ) + m.uncertainty ≤ hi) :
    m.consistentWith (Set.Icc lo hi) :=
  Set.Icc_subset_Icc hlo hhi

theorem Measurement.consistentWith_mono {m : Measurement} {B1 B2 : Set ℝ}
    (h : m.consistentWith B1) (hsub : B1 ⊆ B2) :
    m.consistentWith B2 :=
  Set.Subset.trans h hsub

noncomputable def Measurement.disjointFrom (m₁ m₂ : Measurement) : Prop :=
  Disjoint m₁.interval m₂.interval

noncomputable def Measurement.dimensionallyDisjointFrom (m₁ m₂ : Measurement) : Prop :=
  m₁.dimension = m₂.dimension ∧ Disjoint m₁.interval m₂.interval

theorem Measurement.dimensionallyDisjointFrom_of_disjointFrom (m₁ m₂ : Measurement)
    (hdim : m₁.dimension = m₂.dimension) (hd : m₁.disjointFrom m₂) :
    m₁.dimensionallyDisjointFrom m₂ :=
  ⟨hdim, hd⟩

theorem Measurement.disjointFrom_of_upper_lt_lower (m₁ m₂ : Measurement)
    (h : (m₁.value : ℝ) + m₁.uncertainty < (m₂.value : ℝ) - m₂.uncertainty) :
    m₁.disjointFrom m₂ := by
  rw [Measurement.disjointFrom, Set.disjoint_iff]
  intro x ⟨hx₁, hx₂⟩
  simp [Measurement.interval, Set.mem_Icc] at hx₁ hx₂
  linarith

theorem Measurement.disjointFrom_of_upper_lt_lower' (m₁ m₂ : Measurement)
    (h : (m₂.value : ℝ) + m₂.uncertainty < (m₁.value : ℝ) - m₁.uncertainty) :
    m₁.disjointFrom m₂ := by
  rw [Measurement.disjointFrom, Set.disjoint_iff]
  intro x ⟨hx₁, hx₂⟩
  simp [Measurement.interval, Set.mem_Icc] at hx₁ hx₂
  linarith

theorem Measurement.no_common_value_of_disjoint (m₁ m₂ : Measurement)
    (hd : m₁.disjointFrom m₂) :
    ¬∃ x : ℝ, x ∈ m₁.interval ∧ x ∈ m₂.interval := by
  intro ⟨x, hx₁, hx₂⟩
  have := Set.disjoint_iff.mp hd (Set.mem_inter hx₁ hx₂)
  exact this

private def testMeasurement : Measurement where
  experimentName := "test"
  source := "test"
  doi := ""
  year := 2024
  value := 2
  uncertainty := 1
  uncertainty_nonneg := by norm_num
  dimension := Dimension.dimensionless

example : testMeasurement.consistentWith (Set.Icc 0 5) := by
  rw [Measurement.consistentWith_Icc_iff]
  simp [testMeasurement]
  norm_num

example : testMeasurement.consistentWith (Set.Icc (-1) 4) :=
  Measurement.consistentWith_Icc _ _ _
    (by simp [testMeasurement])
    (by simp [testMeasurement]; norm_num)

private def precisionMeasurement : Measurement where
  experimentName := "precision test"
  source := "test"
  doi := ""
  year := 2024
  value := 242 / 100
  uncertainty := 20 / 100
  uncertainty_nonneg := by norm_num
  dimension := Dimension.dimensionless

example : precisionMeasurement.consistentWith (Set.Icc 0 5) := by
  rw [Measurement.consistentWith_Icc_iff]
  simp [precisionMeasurement]
  norm_num

theorem consistency_additive_propagation_matches_derived
    (m₁ m₂ : Measurement) (hdim : m₁.dimension = m₂.dimension) (lo₁ hi₁ lo₂ hi₂ : ℝ)
    (h₁ : m₁.consistentWith (Set.Icc lo₁ hi₁))
    (h₂ : m₂.consistentWith (Set.Icc lo₂ hi₂)) :
    (m₁.addValues m₂ hdim).consistentWith (Set.Icc (lo₁ + lo₂) (hi₁ + hi₂)) ∧
    (m₁.subValues m₂ hdim).consistentWith (Set.Icc (lo₁ - hi₂) (hi₁ - lo₂)) := by
  rw [Measurement.consistentWith_Icc_iff] at h₁ h₂
  rw [Measurement.consistentWith_Icc_iff, Measurement.consistentWith_Icc_iff]
  simp only [Measurement.addValues, Measurement.subValues]
  push_cast
  exact ⟨⟨by linarith [h₁.1, h₂.1], by linarith [h₁.2, h₂.2]⟩,
         ⟨by linarith [h₁.1, h₂.2], by linarith [h₁.2, h₂.1]⟩⟩

theorem consistency_disjoint_gap_matches_derived
    (m₁ m₂ : Measurement)
    (hgap : (m₁.uncertainty : ℝ) + m₂.uncertainty < (m₂.value : ℝ) - m₁.value) :
    m₁.disjointFrom m₂ ∧ ¬∃ x : ℝ, x ∈ m₁.interval ∧ x ∈ m₂.interval := by
  have hlt : (m₁.value : ℝ) + m₁.uncertainty < (m₂.value : ℝ) - m₂.uncertainty := by linarith
  have hdisj : m₁.disjointFrom m₂ := Measurement.disjointFrom_of_upper_lt_lower m₁ m₂ hlt
  exact ⟨hdisj, Measurement.no_common_value_of_disjoint m₁ m₂ hdisj⟩

theorem consistency_precision_enclosure_matches_derived :
    precisionMeasurement.value - precisionMeasurement.uncertainty = 111 / 50 ∧
    precisionMeasurement.value + precisionMeasurement.uncertainty = 131 / 50 ∧
    precisionMeasurement.consistentWith (Set.Icc (111 / 50 : ℝ) (131 / 50)) ∧
    (testMeasurement.addValues precisionMeasurement).consistentWith
      (Set.Icc (161 / 50 : ℝ) (281 / 50)) := by
  refine ⟨by simp [precisionMeasurement]; norm_num,
          by simp [precisionMeasurement]; norm_num, ?_, ?_⟩
  · exact Measurement.consistentWith_Icc _ _ _
      (by simp [precisionMeasurement]; norm_num)
      (by simp [precisionMeasurement]; norm_num)
  · exact Measurement.consistentWith_Icc _ _ _
      (by simp [Measurement.addValues, testMeasurement, precisionMeasurement]; norm_num)
      (by simp [Measurement.addValues, testMeasurement, precisionMeasurement]; norm_num)

theorem consistency_scale_and_sub_propagation_matches_derived :
    (Measurement.scaleValue (1 / 2) precisionMeasurement).value -
      (Measurement.scaleValue (1 / 2) precisionMeasurement).uncertainty = 111 / 100 ∧
    (Measurement.scaleValue (1 / 2) precisionMeasurement).value +
      (Measurement.scaleValue (1 / 2) precisionMeasurement).uncertainty = 131 / 100 ∧
    (Measurement.scaleValue (1 / 2) precisionMeasurement).consistentWith
      (Set.Icc (111 / 100 : ℝ) (131 / 100)) ∧
    (precisionMeasurement.subValues testMeasurement).consistentWith
      (Set.Icc (-39 / 50 : ℝ) (81 / 50)) := by
  refine ⟨by simp [Measurement.scaleValue, precisionMeasurement]; norm_num,
          by simp [Measurement.scaleValue, precisionMeasurement]; norm_num, ?_, ?_⟩
  · exact Measurement.consistentWith_Icc _ _ _
      (by simp [Measurement.scaleValue, precisionMeasurement]; norm_num)
      (by simp [Measurement.scaleValue, precisionMeasurement]; norm_num)
  · exact Measurement.consistentWith_Icc _ _ _
      (by simp [Measurement.subValues, precisionMeasurement, testMeasurement]; norm_num)
      (by simp [Measurement.subValues, precisionMeasurement, testMeasurement]; norm_num)

theorem consistency_window_width_and_symm_disjoint_matches_derived
    (m m₁ m₂ : Measurement) (lo hi : ℝ)
    (hcons : m.consistentWith (Set.Icc lo hi))
    (hsymm : (m₂.value : ℝ) + m₂.uncertainty < (m₁.value : ℝ) - m₁.uncertainty) :
    ((m.value : ℝ) + m.uncertainty) - ((m.value : ℝ) - m.uncertainty) = 2 * m.uncertainty ∧
    2 * (m.uncertainty : ℝ) ≤ hi - lo ∧
    m₁.disjointFrom m₂ ∧
    ¬∃ x : ℝ, x ∈ m₁.interval ∧ x ∈ m₂.interval := by
  rw [Measurement.consistentWith_Icc_iff] at hcons
  have hdisj : m₁.disjointFrom m₂ := Measurement.disjointFrom_of_upper_lt_lower' m₁ m₂ hsymm
  exact ⟨by ring, by linarith [hcons.1, hcons.2], hdisj,
         Measurement.no_common_value_of_disjoint m₁ m₂ hdisj⟩

theorem consistency_reflection_and_neg_disjoint_matches_derived :
    (∀ (m : Measurement) (lo hi : ℝ),
      m.consistentWith (Set.Icc lo hi) →
      (Measurement.scaleValue (-1) m).consistentWith (Set.Icc (-hi) (-lo))) ∧
    (Measurement.scaleValue (-1) precisionMeasurement).value -
      (Measurement.scaleValue (-1) precisionMeasurement).uncertainty = -131 / 50 ∧
    (Measurement.scaleValue (-1) precisionMeasurement).value +
      (Measurement.scaleValue (-1) precisionMeasurement).uncertainty = -111 / 50 ∧
    (Measurement.scaleValue (-1) precisionMeasurement).consistentWith
      (Set.Icc (-131 / 50 : ℝ) (-111 / 50)) ∧
    (Measurement.scaleValue (-1) testMeasurement).disjointFrom precisionMeasurement := by
  refine ⟨?_,
          by simp [Measurement.scaleValue, precisionMeasurement]; norm_num,
          by simp [Measurement.scaleValue, precisionMeasurement]; norm_num,
          ?_, ?_⟩
  · intro m lo hi h
    rw [Measurement.consistentWith_Icc_iff] at h ⊢
    simp only [Measurement.scaleValue]
    have habs : |(-1 : ℚ)| = 1 := by norm_num
    rw [habs]
    push_cast
    exact ⟨by linarith [h.2], by linarith [h.1]⟩
  · exact Measurement.consistentWith_Icc _ _ _
      (by simp [Measurement.scaleValue, precisionMeasurement]; norm_num)
      (by simp [Measurement.scaleValue, precisionMeasurement]; norm_num)
  · exact Measurement.disjointFrom_of_upper_lt_lower _ _
      (by simp [Measurement.scaleValue, testMeasurement, precisionMeasurement]; norm_num)

theorem consistency_convex_average_enclosure_matches_derived :
    (∀ (m₁ m₂ : Measurement) (hdim : m₁.dimension = m₂.dimension) (lo₁ hi₁ lo₂ hi₂ : ℝ),
      m₁.consistentWith (Set.Icc lo₁ hi₁) →
      m₂.consistentWith (Set.Icc lo₂ hi₂) →
      (Measurement.scaleValue (1 / 2) (m₁.addValues m₂ hdim)).consistentWith
        (Set.Icc ((lo₁ + lo₂) / 2) ((hi₁ + hi₂) / 2))) ∧
    (Measurement.scaleValue (1 / 2) (testMeasurement.addValues precisionMeasurement)).value =
      221 / 100 ∧
    (Measurement.scaleValue (1 / 2) (testMeasurement.addValues precisionMeasurement)).uncertainty =
      3 / 5 ∧
    (Measurement.scaleValue (1 / 2) (testMeasurement.addValues precisionMeasurement)).consistentWith
      (Set.Icc (161 / 100 : ℝ) (281 / 100)) := by
  refine ⟨?_,
          by simp [Measurement.scaleValue, Measurement.addValues, testMeasurement, precisionMeasurement]; norm_num,
          by simp [Measurement.scaleValue, Measurement.addValues, testMeasurement, precisionMeasurement]; norm_num,
          ?_⟩
  · intro m₁ m₂ hdim lo₁ hi₁ lo₂ hi₂ h₁ h₂
    rw [Measurement.consistentWith_Icc_iff] at h₁ h₂ ⊢
    simp only [Measurement.scaleValue, Measurement.addValues]
    have habs : |(1 / 2 : ℚ)| = 1 / 2 := by norm_num
    rw [habs]
    push_cast
    exact ⟨by linarith [h₁.1, h₂.1], by linarith [h₁.2, h₂.2]⟩
  · exact Measurement.consistentWith_Icc _ _ _
      (by simp [Measurement.scaleValue, Measurement.addValues, testMeasurement, precisionMeasurement]; norm_num)
      (by simp [Measurement.scaleValue, Measurement.addValues, testMeasurement, precisionMeasurement]; norm_num)

theorem consistency_w16_difference_disjoint_and_interval_span_matches_derived :
    (testMeasurement.subValues precisionMeasurement).value -
      (testMeasurement.subValues precisionMeasurement).uncertainty = -81 / 50 ∧
    (testMeasurement.subValues precisionMeasurement).value +
      (testMeasurement.subValues precisionMeasurement).uncertainty = 39 / 50 ∧
    2 * (testMeasurement.subValues precisionMeasurement).uncertainty = 12 / 5 ∧
    (testMeasurement.subValues precisionMeasurement).consistentWith
      (Set.Icc (-81 / 50 : ℝ) (39 / 50)) ∧
    (Measurement.scaleValue (-1) precisionMeasurement).disjointFrom
      (testMeasurement.subValues precisionMeasurement) := by
  refine ⟨by simp [Measurement.subValues, testMeasurement, precisionMeasurement]; norm_num,
          by simp [Measurement.subValues, testMeasurement, precisionMeasurement]; norm_num,
          by simp [Measurement.subValues, testMeasurement, precisionMeasurement]; norm_num,
          ?_, ?_⟩
  · exact Measurement.consistentWith_Icc _ _ _
      (by simp [Measurement.subValues, testMeasurement, precisionMeasurement]; norm_num)
      (by simp [Measurement.subValues, testMeasurement, precisionMeasurement]; norm_num)
  · exact Measurement.disjointFrom_of_upper_lt_lower _ _
      (by simp [Measurement.subValues, Measurement.scaleValue, testMeasurement, precisionMeasurement]; norm_num)

theorem consistency_w16_three_quarter_weighted_blend_matches_derived :
    (∀ (m₁ m₂ : Measurement) (hdim : m₁.dimension = m₂.dimension) (lo₁ hi₁ lo₂ hi₂ : ℝ),
      m₁.consistentWith (Set.Icc lo₁ hi₁) →
      m₂.consistentWith (Set.Icc lo₂ hi₂) →
      ((Measurement.scaleValue (1 / 4) m₁).addValues
        (Measurement.scaleValue (3 / 4) m₂) hdim).consistentWith
        (Set.Icc ((lo₁ + 3 * lo₂) / 4) ((hi₁ + 3 * hi₂) / 4))) ∧
    ((Measurement.scaleValue (1 / 4) testMeasurement).addValues
      (Measurement.scaleValue (3 / 4) precisionMeasurement)).value = 463 / 200 ∧
    ((Measurement.scaleValue (1 / 4) testMeasurement).addValues
      (Measurement.scaleValue (3 / 4) precisionMeasurement)).uncertainty = 2 / 5 ∧
    ((Measurement.scaleValue (1 / 4) testMeasurement).addValues
      (Measurement.scaleValue (3 / 4) precisionMeasurement)).consistentWith
      (Set.Icc (383 / 200 : ℝ) (543 / 200)) := by
  refine ⟨?_,
          by simp [Measurement.scaleValue, Measurement.addValues, testMeasurement, precisionMeasurement]; norm_num,
          by simp [Measurement.scaleValue, Measurement.addValues, testMeasurement, precisionMeasurement]; norm_num,
          ?_⟩
  · intro m₁ m₂ hdim lo₁ hi₁ lo₂ hi₂ h₁ h₂
    rw [Measurement.consistentWith_Icc_iff] at h₁ h₂ ⊢
    simp only [Measurement.scaleValue, Measurement.addValues]
    have habs1 : |(1 / 4 : ℚ)| = 1 / 4 := by norm_num
    have habs3 : |(3 / 4 : ℚ)| = 3 / 4 := by norm_num
    rw [habs1, habs3]
    push_cast
    exact ⟨by linarith [h₁.1, h₂.1], by linarith [h₁.2, h₂.2]⟩
  · exact Measurement.consistentWith_Icc _ _ _
      (by simp [Measurement.scaleValue, Measurement.addValues, testMeasurement, precisionMeasurement]; norm_num)
      (by simp [Measurement.scaleValue, Measurement.addValues, testMeasurement, precisionMeasurement]; norm_num)

theorem consistency_w20_two_thirds_weighted_blend_matches_derived :
    (∀ (m₁ m₂ : Measurement) (hdim : m₁.dimension = m₂.dimension) (lo₁ hi₁ lo₂ hi₂ : ℝ),
      m₁.consistentWith (Set.Icc lo₁ hi₁) →
      m₂.consistentWith (Set.Icc lo₂ hi₂) →
      ((Measurement.scaleValue (2 / 3) m₁).addValues
        (Measurement.scaleValue (1 / 3) m₂) hdim).consistentWith
        (Set.Icc ((2 * lo₁ + lo₂) / 3) ((2 * hi₁ + hi₂) / 3))) ∧
    ((Measurement.scaleValue (2 / 3) testMeasurement).addValues
      (Measurement.scaleValue (1 / 3) precisionMeasurement)).value = 107 / 50 ∧
    ((Measurement.scaleValue (2 / 3) testMeasurement).addValues
      (Measurement.scaleValue (1 / 3) precisionMeasurement)).uncertainty = 11 / 15 ∧
    ((Measurement.scaleValue (2 / 3) testMeasurement).addValues
      (Measurement.scaleValue (1 / 3) precisionMeasurement)).consistentWith
      (Set.Icc (211 / 150 : ℝ) (431 / 150)) := by
  refine ⟨?_,
          by simp [Measurement.scaleValue, Measurement.addValues, testMeasurement, precisionMeasurement]; norm_num,
          by simp [Measurement.scaleValue, Measurement.addValues, testMeasurement, precisionMeasurement]; norm_num,
          ?_⟩
  · intro m₁ m₂ hdim lo₁ hi₁ lo₂ hi₂ h₁ h₂
    rw [Measurement.consistentWith_Icc_iff] at h₁ h₂ ⊢
    simp only [Measurement.scaleValue, Measurement.addValues]
    have habs2 : |(2 / 3 : ℚ)| = 2 / 3 := by norm_num
    have habs1 : |(1 / 3 : ℚ)| = 1 / 3 := by norm_num
    rw [habs2, habs1]
    push_cast
    exact ⟨by linarith [h₁.1, h₂.1], by linarith [h₁.2, h₂.2]⟩
  · exact Measurement.consistentWith_Icc _ _ _
      (by simp [Measurement.scaleValue, Measurement.addValues, testMeasurement, precisionMeasurement]; norm_num)
      (by simp [Measurement.scaleValue, Measurement.addValues, testMeasurement, precisionMeasurement]; norm_num)

theorem consistency_w20_double_minus_triple_disjoint_matches_derived :
    ((Measurement.scaleValue 2 testMeasurement).subValues
      (Measurement.scaleValue 3 precisionMeasurement)).value = -163 / 50 ∧
    ((Measurement.scaleValue 2 testMeasurement).subValues
      (Measurement.scaleValue 3 precisionMeasurement)).uncertainty = 13 / 5 ∧
    ((Measurement.scaleValue 2 testMeasurement).subValues
      (Measurement.scaleValue 3 precisionMeasurement)).consistentWith
      (Set.Icc (-293 / 50 : ℝ) (-33 / 50)) ∧
    ((Measurement.scaleValue 2 testMeasurement).subValues
      (Measurement.scaleValue 3 precisionMeasurement)).disjointFrom precisionMeasurement := by
  refine ⟨by simp [Measurement.scaleValue, Measurement.subValues, testMeasurement, precisionMeasurement]; norm_num,
          by simp [Measurement.scaleValue, Measurement.subValues, testMeasurement, precisionMeasurement]; norm_num,
          ?_, ?_⟩
  · exact Measurement.consistentWith_Icc _ _ _
      (by simp [Measurement.scaleValue, Measurement.subValues, testMeasurement, precisionMeasurement]; norm_num)
      (by simp [Measurement.scaleValue, Measurement.subValues, testMeasurement, precisionMeasurement]; norm_num)
  · exact Measurement.disjointFrom_of_upper_lt_lower _ _
      (by simp [Measurement.scaleValue, Measurement.subValues, testMeasurement, precisionMeasurement]; norm_num)

theorem consistency_w24_three_fifths_weighted_blend_matches_derived :
    (∀ (m₁ m₂ : Measurement) (hdim : m₁.dimension = m₂.dimension) (lo₁ hi₁ lo₂ hi₂ : ℝ),
      m₁.consistentWith (Set.Icc lo₁ hi₁) →
      m₂.consistentWith (Set.Icc lo₂ hi₂) →
      ((Measurement.scaleValue (3 / 5) m₁).addValues (Measurement.scaleValue (2 / 5) m₂) hdim).consistentWith
        (Set.Icc ((3 / 5 : ℝ) * lo₁ + (2 / 5 : ℝ) * lo₂) ((3 / 5 : ℝ) * hi₁ + (2 / 5 : ℝ) * hi₂))) ∧
    ((Measurement.scaleValue (3 / 5) testMeasurement).addValues
      (Measurement.scaleValue (2 / 5) precisionMeasurement)).value = 271 / 125 ∧
    ((Measurement.scaleValue (3 / 5) testMeasurement).addValues
      (Measurement.scaleValue (2 / 5) precisionMeasurement)).uncertainty = 17 / 25 ∧
    ((Measurement.scaleValue (3 / 5) testMeasurement).addValues
      (Measurement.scaleValue (2 / 5) precisionMeasurement)).consistentWith
      (Set.Icc (186 / 125 : ℝ) (356 / 125)) := by
  refine ⟨?_,
          by simp [Measurement.scaleValue, Measurement.addValues, testMeasurement, precisionMeasurement]; norm_num,
          by simp [Measurement.scaleValue, Measurement.addValues, testMeasurement, precisionMeasurement]; norm_num,
          ?_⟩
  · intro m₁ m₂ hdim lo₁ hi₁ lo₂ hi₂ h₁ h₂
    rw [Measurement.consistentWith_Icc_iff] at h₁ h₂ ⊢
    simp only [Measurement.scaleValue, Measurement.addValues]
    have habs3 : |(3 / 5 : ℚ)| = 3 / 5 := by norm_num
    have habs2 : |(2 / 5 : ℚ)| = 2 / 5 := by norm_num
    rw [habs3, habs2]
    push_cast
    exact ⟨by linarith [h₁.1, h₂.1], by linarith [h₁.2, h₂.2]⟩
  · exact Measurement.consistentWith_Icc _ _ _
      (by simp [Measurement.scaleValue, Measurement.addValues, testMeasurement, precisionMeasurement]; norm_num)
      (by simp [Measurement.scaleValue, Measurement.addValues, testMeasurement, precisionMeasurement]; norm_num)

theorem consistency_w24_triple_minus_quadruple_disjoint_matches_derived :
    ((Measurement.scaleValue 3 testMeasurement).subValues
      (Measurement.scaleValue 4 precisionMeasurement)).value = -92 / 25 ∧
    ((Measurement.scaleValue 3 testMeasurement).subValues
      (Measurement.scaleValue 4 precisionMeasurement)).uncertainty = 19 / 5 ∧
    ((Measurement.scaleValue 3 testMeasurement).subValues
      (Measurement.scaleValue 4 precisionMeasurement)).consistentWith
      (Set.Icc (-187 / 25 : ℝ) (3 / 25)) ∧
    ((Measurement.scaleValue 3 testMeasurement).subValues
      (Measurement.scaleValue 4 precisionMeasurement)).disjointFrom precisionMeasurement := by
  refine ⟨by simp [Measurement.scaleValue, Measurement.subValues, testMeasurement, precisionMeasurement]; norm_num,
          by simp [Measurement.scaleValue, Measurement.subValues, testMeasurement, precisionMeasurement]; norm_num,
          ?_, ?_⟩
  · exact Measurement.consistentWith_Icc _ _ _
      (by simp [Measurement.scaleValue, Measurement.subValues, testMeasurement, precisionMeasurement]; norm_num)
      (by simp [Measurement.scaleValue, Measurement.subValues, testMeasurement, precisionMeasurement]; norm_num)
  · exact Measurement.disjointFrom_of_upper_lt_lower _ _
      (by simp [Measurement.scaleValue, Measurement.subValues, testMeasurement, precisionMeasurement]; norm_num)

theorem consistency_w28_four_fifths_weighted_blend_matches_derived :
    (∀ (m₁ m₂ : Measurement) (hdim : m₁.dimension = m₂.dimension) (lo₁ hi₁ lo₂ hi₂ : ℝ),
      m₁.consistentWith (Set.Icc lo₁ hi₁) →
      m₂.consistentWith (Set.Icc lo₂ hi₂) →
      ((Measurement.scaleValue (4 / 5) m₁).addValues (Measurement.scaleValue (1 / 5) m₂) hdim).consistentWith
        (Set.Icc ((4 / 5 : ℝ) * lo₁ + (1 / 5 : ℝ) * lo₂) ((4 / 5 : ℝ) * hi₁ + (1 / 5 : ℝ) * hi₂))) ∧
    ((Measurement.scaleValue (4 / 5) testMeasurement).addValues
      (Measurement.scaleValue (1 / 5) precisionMeasurement)).value = 521 / 250 ∧
    ((Measurement.scaleValue (4 / 5) testMeasurement).addValues
      (Measurement.scaleValue (1 / 5) precisionMeasurement)).uncertainty = 21 / 25 ∧
    ((Measurement.scaleValue (4 / 5) testMeasurement).addValues
      (Measurement.scaleValue (1 / 5) precisionMeasurement)).consistentWith
      (Set.Icc (311 / 250 : ℝ) (731 / 250)) := by
  refine ⟨?_,
          by simp [Measurement.scaleValue, Measurement.addValues, testMeasurement, precisionMeasurement]; norm_num,
          by simp [Measurement.scaleValue, Measurement.addValues, testMeasurement, precisionMeasurement]; norm_num,
          ?_⟩
  · intro m₁ m₂ hdim lo₁ hi₁ lo₂ hi₂ h₁ h₂
    rw [Measurement.consistentWith_Icc_iff] at h₁ h₂ ⊢
    simp only [Measurement.scaleValue, Measurement.addValues]
    have habs4 : |(4 / 5 : ℚ)| = 4 / 5 := by norm_num
    have habs1 : |(1 / 5 : ℚ)| = 1 / 5 := by norm_num
    rw [habs4, habs1]
    push_cast
    exact ⟨by linarith [h₁.1, h₂.1], by linarith [h₁.2, h₂.2]⟩
  · exact Measurement.consistentWith_Icc _ _ _
      (by simp [Measurement.scaleValue, Measurement.addValues, testMeasurement, precisionMeasurement]; norm_num)
      (by simp [Measurement.scaleValue, Measurement.addValues, testMeasurement, precisionMeasurement]; norm_num)

theorem consistency_w28_quadruple_minus_quintuple_disjoint_matches_derived :
    ((Measurement.scaleValue 4 testMeasurement).subValues
      (Measurement.scaleValue 5 precisionMeasurement)).value = -41 / 10 ∧
    ((Measurement.scaleValue 4 testMeasurement).subValues
      (Measurement.scaleValue 5 precisionMeasurement)).uncertainty = 5 ∧
    ((Measurement.scaleValue 4 testMeasurement).subValues
      (Measurement.scaleValue 5 precisionMeasurement)).consistentWith
      (Set.Icc (-91 / 10 : ℝ) (9 / 10)) ∧
    ((Measurement.scaleValue 4 testMeasurement).subValues
      (Measurement.scaleValue 5 precisionMeasurement)).disjointFrom precisionMeasurement := by
  refine ⟨by simp [Measurement.scaleValue, Measurement.subValues, testMeasurement, precisionMeasurement]; norm_num,
          by simp [Measurement.scaleValue, Measurement.subValues, testMeasurement, precisionMeasurement]; norm_num,
          ?_, ?_⟩
  · exact Measurement.consistentWith_Icc _ _ _
      (by simp [Measurement.scaleValue, Measurement.subValues, testMeasurement, precisionMeasurement]; norm_num)
      (by simp [Measurement.scaleValue, Measurement.subValues, testMeasurement, precisionMeasurement]; norm_num)
  · exact Measurement.disjointFrom_of_upper_lt_lower _ _
      (by simp [Measurement.scaleValue, Measurement.subValues, testMeasurement, precisionMeasurement]; norm_num)

theorem consistency_w32_five_sixths_blend_matches_derived :
    (∀ (m₁ m₂ : Measurement) (hdim : m₁.dimension = m₂.dimension) (lo₁ hi₁ lo₂ hi₂ : ℝ),
      m₁.consistentWith (Set.Icc lo₁ hi₁) →
      m₂.consistentWith (Set.Icc lo₂ hi₂) →
      ((Measurement.scaleValue (5 / 6) m₁).addValues (Measurement.scaleValue (1 / 6) m₂) hdim).consistentWith
        (Set.Icc ((5 / 6 : ℝ) * lo₁ + (1 / 6 : ℝ) * lo₂) ((5 / 6 : ℝ) * hi₁ + (1 / 6 : ℝ) * hi₂))) ∧
    ((Measurement.scaleValue (5 / 6) testMeasurement).addValues
      (Measurement.scaleValue (1 / 6) precisionMeasurement)).value = 207 / 100 ∧
    ((Measurement.scaleValue (5 / 6) testMeasurement).addValues
      (Measurement.scaleValue (1 / 6) precisionMeasurement)).uncertainty = 13 / 15 ∧
    ((Measurement.scaleValue (5 / 6) testMeasurement).addValues
      (Measurement.scaleValue (1 / 6) precisionMeasurement)).consistentWith
      (Set.Icc (361 / 300 : ℝ) (881 / 300)) := by
  refine ⟨?_,
          by simp [Measurement.scaleValue, Measurement.addValues, testMeasurement, precisionMeasurement]; norm_num,
          by simp [Measurement.scaleValue, Measurement.addValues, testMeasurement, precisionMeasurement]; norm_num,
          ?_⟩
  · intro m₁ m₂ hdim lo₁ hi₁ lo₂ hi₂ h₁ h₂
    rw [Measurement.consistentWith_Icc_iff] at h₁ h₂ ⊢
    simp only [Measurement.scaleValue, Measurement.addValues]
    have habs5 : |(5 / 6 : ℚ)| = 5 / 6 := by norm_num
    have habs1 : |(1 / 6 : ℚ)| = 1 / 6 := by norm_num
    rw [habs5, habs1]
    push_cast
    exact ⟨by linarith [h₁.1, h₂.1], by linarith [h₁.2, h₂.2]⟩
  · exact Measurement.consistentWith_Icc _ _ _
      (by simp [Measurement.scaleValue, Measurement.addValues, testMeasurement, precisionMeasurement]; norm_num)
      (by simp [Measurement.scaleValue, Measurement.addValues, testMeasurement, precisionMeasurement]; norm_num)

theorem consistency_w32_quintuple_minus_sextuple_matches_derived :
    ((Measurement.scaleValue 5 testMeasurement).subValues
      (Measurement.scaleValue 6 precisionMeasurement)).value = -113 / 25 ∧
    ((Measurement.scaleValue 5 testMeasurement).subValues
      (Measurement.scaleValue 6 precisionMeasurement)).uncertainty = 31 / 5 ∧
    ((Measurement.scaleValue 5 testMeasurement).subValues
      (Measurement.scaleValue 6 precisionMeasurement)).consistentWith
      (Set.Icc (-268 / 25 : ℝ) (42 / 25)) ∧
    ((Measurement.scaleValue 5 testMeasurement).subValues
      (Measurement.scaleValue 6 precisionMeasurement)).disjointFrom precisionMeasurement := by
  refine ⟨by simp [Measurement.scaleValue, Measurement.subValues, testMeasurement, precisionMeasurement]; norm_num,
          by simp [Measurement.scaleValue, Measurement.subValues, testMeasurement, precisionMeasurement]; norm_num,
          ?_, ?_⟩
  · exact Measurement.consistentWith_Icc _ _ _
      (by simp [Measurement.scaleValue, Measurement.subValues, testMeasurement, precisionMeasurement]; norm_num)
      (by simp [Measurement.scaleValue, Measurement.subValues, testMeasurement, precisionMeasurement]; norm_num)
  · exact Measurement.disjointFrom_of_upper_lt_lower _ _
      (by simp [Measurement.scaleValue, Measurement.subValues, testMeasurement, precisionMeasurement]; norm_num)

assert_pure_kernel consistency_additive_propagation_matches_derived
assert_pure_kernel consistency_disjoint_gap_matches_derived
assert_pure_kernel consistency_precision_enclosure_matches_derived
assert_pure_kernel consistency_scale_and_sub_propagation_matches_derived
assert_pure_kernel consistency_window_width_and_symm_disjoint_matches_derived
assert_pure_kernel consistency_reflection_and_neg_disjoint_matches_derived
assert_pure_kernel consistency_convex_average_enclosure_matches_derived
assert_pure_kernel consistency_w16_difference_disjoint_and_interval_span_matches_derived
assert_pure_kernel consistency_w16_three_quarter_weighted_blend_matches_derived
assert_pure_kernel consistency_w20_two_thirds_weighted_blend_matches_derived
assert_pure_kernel consistency_w20_double_minus_triple_disjoint_matches_derived
assert_pure_kernel consistency_w24_three_fifths_weighted_blend_matches_derived
assert_pure_kernel consistency_w24_triple_minus_quadruple_disjoint_matches_derived
assert_pure_kernel consistency_w28_four_fifths_weighted_blend_matches_derived
assert_pure_kernel consistency_w28_quadruple_minus_quintuple_disjoint_matches_derived
assert_pure_kernel consistency_w32_five_sixths_blend_matches_derived
assert_pure_kernel PriorRegime.directPriorFree_admissible
assert_pure_kernel PriorRegime.conditionalBranch_admissible
assert_pure_kernel PriorRegime.globalFitQuarantined_not_admissible
assert_pure_kernel PriorRegime.historicalBenchQuarantined_not_admissible
assert_pure_kernel PriorRegime.ne_globalFitQuarantined_of_admissible
assert_pure_kernel PriorRegime.ne_historicalBenchQuarantined_of_admissible
assert_pure_kernel consistency_w32_quintuple_minus_sextuple_matches_derived

end PhysProof
