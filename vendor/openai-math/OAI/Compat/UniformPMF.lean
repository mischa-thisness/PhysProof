module

public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.Probability.ProbabilityMassFunction.Integrals
public import Mathlib.Data.Fintype.Card
public import Mathlib.SetTheory.Cardinal.Finite

@[expose] public section

namespace OAI.Compat

open MeasureTheory Set
open scoped ENNReal BigOperators Classical

noncomputable def uniformOfFintype (α : Type*) [Fintype α] [Nonempty α] : PMF α :=
  PMF.ofFintype (fun _ => (Fintype.card α : ℝ≥0∞)⁻¹) (by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
      (ENNReal.natCast_ne_top _))

@[simp]
theorem uniformOfFintype_apply (α : Type*) [Fintype α] [Nonempty α] (a : α) :
    uniformOfFintype α a = (Fintype.card α : ℝ≥0∞)⁻¹ := rfl

theorem toOuterMeasure_uniformOfFintype_apply (α : Type*) [Fintype α] [Nonempty α] (s : Set α) :
    (uniformOfFintype α).toOuterMeasure s =
      (Nat.card s : ℝ≥0∞) / (Fintype.card α : ℝ≥0∞) := by
  rw [PMF.toOuterMeasure_apply]
  have h1 : (∑' x : α, s.indicator (uniformOfFintype α) x) =
      ∑ x : α, s.indicator (fun _ => (Fintype.card α : ℝ≥0∞)⁻¹) x := by
    rw [tsum_fintype]
    rfl
  rw [h1]
  have h2 : (∑ x : α, s.indicator (fun _ => (Fintype.card α : ℝ≥0∞)⁻¹) x) =
      (Finset.univ.filter (· ∈ s)).card • (Fintype.card α : ℝ≥0∞)⁻¹ := by
    rw [← Finset.sum_const, Finset.sum_filter]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hx : x ∈ s <;> simp [hx]
  rw [h2, nsmul_eq_mul, div_eq_mul_inv]
  congr 1
  have hcard : Nat.card s = (Finset.univ.filter (· ∈ s)).card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_ofFinset (Finset.univ.filter (· ∈ s)) (by simp)]
  exact_mod_cast hcard.symm

noncomputable def uniformOfFinset {α : Type*} (s : Finset α) (hs : s.Nonempty) : PMF α :=
  PMF.ofFinset (fun a => if a ∈ s then (s.card : ℝ≥0∞)⁻¹ else 0) s (by
    rw [Finset.sum_congr rfl (fun a ha => ite_eq_left ha), Finset.sum_const, nsmul_eq_mul]
    exact ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr hs.card_ne_zero)
      (ENNReal.natCast_ne_top _)) (fun a ha => ite_eq_right ha)

@[simp]
theorem uniformOfFinset_apply {α : Type*} (s : Finset α) (hs : s.Nonempty) (a : α) :
    uniformOfFinset s hs a = if a ∈ s then (s.card : ℝ≥0∞)⁻¹ else 0 := rfl

theorem toMeasure_uniformOfFinset_apply {α : Type*} [MeasurableSpace α]
    (s : Finset α) (hs : s.Nonempty) {t : Set α} (ht : MeasurableSet t) :
    (uniformOfFinset s hs).toMeasure t =
      ((s.filter (· ∈ t)).card : ℝ≥0∞) / (s.card : ℝ≥0∞) := by
  rw [PMF.toMeasure_apply_eq_toOuterMeasure_apply _ ht, PMF.toOuterMeasure_apply]
  have hsum : (∑' a : α, t.indicator (uniformOfFinset s hs) a) =
      ∑ a ∈ s, t.indicator (uniformOfFinset s hs) a := by
    apply tsum_eq_sum
    intro a ha
    by_cases hat : a ∈ t
    · simp [hat, ha]
    · simp [hat]
  rw [hsum, div_eq_mul_inv, ← nsmul_eq_mul, ← Finset.sum_const, Finset.sum_filter]
  refine Finset.sum_congr rfl fun a ha => ?_
  by_cases hat : a ∈ t <;> simp [ha, hat]

end OAI.Compat
