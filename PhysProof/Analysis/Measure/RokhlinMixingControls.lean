import Mathlib.Topology.Baire.BaireMeasurable
import Mathlib.Topology.Baire.LocallyCompactRegular
import PhysProof.Analysis.Measure.RokhlinMixingBridge

/-! Rokhlin Mixing Controls — Mixing of all orders fails for an infinite measure that mixes in pairs, and for the identity map on a fair coin. An infinite measure that mixes takes only the values 0 and ∞. -/

noncomputable section

namespace PhysProof.Analysis.Measure.RokhlinMixingControls

open MeasureTheory Set Filter Topology OAI.Rokhlin
open scoped ENNReal

abbrev ProgressionFree : Type := {x : ℤ → Bool //
  ∀ a d : ℤ, d ≠ 0 → x a = true → x (a + d) = true → x (a + 2 * d) = false}

theorem isClosed_progressionFree : IsClosed {x : ℤ → Bool |
    ∀ a d : ℤ, d ≠ 0 → x a = true → x (a + d) = true → x (a + 2 * d) = false} := by
  have h : ∀ a d : ℤ, d ≠ 0 → IsClosed {x : ℤ → Bool |
      x a = true → x (a + d) = true → x (a + 2 * d) = false} := fun a d _ =>
    (isClosed_discrete
      {(p, q, r) : Bool × Bool × Bool | p = true → q = true → r = false}).preimage
      (f := fun x : ℤ → Bool => (x a, x (a + d), x (a + 2 * d))) (by fun_prop)
  simp only [ofPred_forall] at h ⊢
  exact isClosed_iInter fun a => isClosed_iInter fun d => isClosed_iInter fun hd => h a d hd

theorem compactSpace_progressionFree : CompactSpace ProgressionFree :=
  isCompact_iff_compactSpace.1 isClosed_progressionFree.isCompact

attribute [local instance] compactSpace_progressionFree

theorem continuous_coord (i : ℤ) : Continuous fun x : ProgressionFree => x.val i :=
  (continuous_apply i).comp continuous_subtypeVal

def shiftBy (n : ℤ) : ProgressionFree ≃ₜ ProgressionFree where
  toFun x := ⟨fun i => x.val (i + n), fun a d hd h1 h2 =>
    (congrArg x.val (by ring : a + 2 * d + n = a + n + 2 * d)).trans
      (x.property (a + n) d hd h1 ((congrArg x.val (by ring : a + n + d = a + d + n)).trans h2))⟩
  invFun x := ⟨fun i => x.val (i - n), fun a d hd h1 h2 =>
    (congrArg x.val (by ring : a + 2 * d - n = a - n + 2 * d)).trans
      (x.property (a - n) d hd h1 ((congrArg x.val (by ring : a - n + d = a + d - n)).trans h2))⟩
  left_inv x := Subtype.ext (funext fun i => congrArg x.val (by ring : i - n + n = i))
  right_inv x := Subtype.ext (funext fun i => congrArg x.val (by ring : i + n - n = i))
  continuous_toFun := (continuous_pi fun i => continuous_coord (i + n)).subtype_mk _
  continuous_invFun := (continuous_pi fun i => continuous_coord (i - n)).subtype_mk _

theorem shiftBy_apply (n : ℤ) (x : ProgressionFree) (i : ℤ) :
    (shiftBy n x).val i = x.val (i + n) := rfl

theorem shiftBy_add (m n : ℤ) :
    (shiftBy (m + n) : ProgressionFree → ProgressionFree) = shiftBy m ∘ shiftBy n :=
  funext fun x => Subtype.ext (funext fun i => congrArg x.val (by ring : i + (m + n) = i + m + n))

theorem shiftBy_zero : (shiftBy 0 : ProgressionFree → ProgressionFree) = id :=
  funext fun x => Subtype.ext (funext fun i => congrArg x.val (add_zero i))

def shift : ProgressionFree ≃ᵐ ProgressionFree := (shiftBy 1).toMeasurableEquiv

theorem timeMap_eq (n : ℤ) : timeMap shift n = shiftBy n := by
  have h1 : timeMap shift 1 = shiftBy 1 := by
    funext x
    simp [timeMap, shift]
  have hm : timeMap shift (-1) = shiftBy (-1) := by
    funext x
    have h := timeMap_inv_apply shift 1 (shiftBy (-1) x)
    rwa [h1, ← Function.comp_apply (f := shiftBy 1), ← shiftBy_add, add_neg_cancel, shiftBy_zero,
      id] at h
  induction n using Int.induction_on with
  | zero => rw [timeMap_zero, shiftBy_zero]
  | succ n ih => rw [timeMap_add, ih, h1, shiftBy_add]
  | pred n ih => rw [sub_eq_add_neg, timeMap_add, ih, hm, shiftBy_add]

theorem isMeagre_preimage (n : ℤ) (s : Set ProgressionFree) :
    IsMeagre (shiftBy n ⁻¹' s) ↔ IsMeagre s := by
  refine ⟨fun h => ?_,
    fun h => h.preimage_of_isOpenMap (shiftBy n).continuous (shiftBy n).isOpenMap⟩
  have h' := h.preimage_of_isOpenMap (shiftBy n).symm.continuous (shiftBy n).symm.isOpenMap
  rwa [← preimage_comp, (shiftBy n).self_comp_symm, preimage_id] at h'

theorem isMeagre_congr {s t : Set ProgressionFree} (h : s =ᶠ[residual ProgressionFree] t)
    (hs : IsMeagre s) : IsMeagre t := by
  have h1 : ∀ᶠ x in residual ProgressionFree, x ∉ s := hs
  have h2 : ∀ᶠ x in residual ProgressionFree, x ∉ t := by
    filter_upwards [h.mem_iff, h1] with x hx hxs hxt
    exact hxs (hx.2 hxt)
  exact h2

open Classical in
def meagreMeasure : Measure ProgressionFree :=
  Measure.ofMeasurable (fun s _ => if IsMeagre s then 0 else ⊤) (ite_eq_left IsMeagre.empty) (by
    intro f _ _
    by_cases h : ∀ i, IsMeagre (f i)
    · simp [h, isMeagre_iUnion h]
    · push Not at h
      obtain ⟨i, hi⟩ := h
      rw [ite_eq_right fun h => hi (h.mono (subset_iUnion f i))]
      exact (tsum_eq_top_of_eq_top ⟨i, ite_eq_right hi⟩).symm)

theorem meagreMeasure_eq_zero {s : Set ProgressionFree} (hs : MeasurableSet s)
    (h : IsMeagre s) : meagreMeasure s = 0 := by
  rw [meagreMeasure, Measure.ofMeasurable_apply s hs, ite_eq_left h]

theorem meagreMeasure_eq_top {s : Set ProgressionFree} (hs : MeasurableSet s)
    (h : ¬ IsMeagre s) : meagreMeasure s = ⊤ := by
  rw [meagreMeasure, Measure.ofMeasurable_apply s hs, ite_eq_right h]

theorem measurePreserving_shift : MeasurePreserving shift meagreMeasure meagreMeasure := by
  refine ⟨shift.measurable, Measure.ext fun s hs => ?_⟩
  rw [Measure.map_apply shift.measurable hs]
  by_cases h : IsMeagre s
  · rw [meagreMeasure_eq_zero hs h,
      meagreMeasure_eq_zero (shift.measurable hs) ((isMeagre_preimage 1 s).2 h)]
  · rw [meagreMeasure_eq_top hs h,
      meagreMeasure_eq_top (shift.measurable hs) fun h' => h ((isMeagre_preimage 1 s).1 h')]

theorem window {U : Set ProgressionFree} (hU : IsOpen U) {u : ProgressionFree} (hu : u ∈ U) :
    ∃ r : ℕ, ∀ x : ProgressionFree, (∀ i : ℤ, i.natAbs ≤ r → x.val i = u.val i) → x ∈ U := by
  obtain ⟨U', hU', rfl⟩ := isOpen_induced_iff.1 hU
  obtain ⟨I, w, hw, hsub⟩ := isOpen_pi_iff.1 hU' u.val hu
  refine ⟨I.sup Int.natAbs, fun x hx => hsub fun i hi => ?_⟩
  rw [hx i (Finset.le_sup (f := Int.natAbs) hi)]
  exact (hw i hi).2

theorem meet {U V : Set ProgressionFree} (hU : IsOpen U) (hUn : U.Nonempty) (hV : IsOpen V)
    (hVn : V.Nonempty) :
    ∃ N : ℕ, ∀ n : ℤ, N ≤ n.natAbs → (U ∩ shiftBy n ⁻¹' V).Nonempty := by
  obtain ⟨u, hu⟩ := hUn
  obtain ⟨v, hv⟩ := hVn
  obtain ⟨r, hr⟩ := window hU hu
  obtain ⟨s, hs⟩ := window hV hv
  refine ⟨4 * (r + s) + 1, fun n hn => ?_⟩
  let z : ℤ → Bool := fun i =>
    if i.natAbs ≤ r then u.val i else if (i - n).natAbs ≤ s then v.val (i - n) else false
  have hone : ∀ i, z i = true → (i.natAbs ≤ r ∧ u.val i = true) ∨
      ((i - n).natAbs ≤ s ∧ v.val (i - n) = true) := by
    intro i hi
    by_cases h1 : i.natAbs ≤ r
    · exact Or.inl ⟨h1, by simpa [z, h1] using hi⟩
    · by_cases h2 : (i - n).natAbs ≤ s
      · exact Or.inr ⟨h2, by simpa [z, h1, h2] using hi⟩
      · simp [z, h1, h2] at hi
  have hz : ∀ a d : ℤ, d ≠ 0 → z a = true → z (a + d) = true → z (a + 2 * d) = false := by
    intro a d hd h0 h1
    by_contra h2
    rw [Bool.not_eq_false] at h2
    rcases hone _ h0 with ⟨k0, l0⟩ | ⟨k0, l0⟩ <;> rcases hone _ h1 with ⟨k1, l1⟩ | ⟨k1, l1⟩ <;>
      rcases hone _ h2 with ⟨k2, l2⟩ | ⟨k2, l2⟩
    · rw [u.property a d hd l0 l1] at l2
      cases l2
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · rw [show a + d - n = a - n + d by ring] at l1
      rw [show a + 2 * d - n = a - n + 2 * d by ring, v.property (a - n) d hd l0 l1] at l2
      cases l2
  refine ⟨⟨z, hz⟩, hr _ fun i hi => ?_, hs _ fun i hi => ?_⟩
  · simp [z, hi]
  · have h1 : ¬ (i + n).natAbs ≤ r := by omega
    change z (i + n) = v.val i
    simp [z, h1, hi]

theorem measure_eq_zero_or_top_of_isMixing {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {T : Ω ≃ᵐ Ω} (h : IsMixing μ T) (hμ : μ univ = ⊤) {A : Set Ω} (hA : MeasurableSet A) :
    μ A = 0 ∨ μ A = ⊤ := by
  have hne : (comap Int.natAbs atTop).NeBot := atTop_neBot.comap_of_surj Int.natAbs_surjective
  have h1 := h A univ hA MeasurableSet.univ
  simp only [preimage_univ, inter_univ, hμ] at h1
  have h2 : μ A = μ A * ⊤ := tendsto_nhds_unique tendsto_const_nhds h1
  by_contra! h3
  exact h3.2 (h2.trans (ENNReal.mul_top h3.1))

theorem isMixing_shift : IsMixing meagreMeasure shift := by
  intro A B hA hB
  have hAB : ∀ n, MeasurableSet (A ∩ timeMap shift n ⁻¹' B) := fun n =>
    hA.inter (timeMap_measurable shift n hB)
  by_cases ha : IsMeagre A
  · have h : ∀ n, meagreMeasure (A ∩ timeMap shift n ⁻¹' B) = 0 := fun n =>
      meagreMeasure_eq_zero (hAB n) (ha.mono inter_subset_left)
    simp only [h, meagreMeasure_eq_zero hA ha, zero_mul]
    exact tendsto_const_nhds
  by_cases hb : IsMeagre B
  · have h : ∀ n, meagreMeasure (A ∩ timeMap shift n ⁻¹' B) = 0 := fun n => by
      refine meagreMeasure_eq_zero (hAB n) (IsMeagre.mono inter_subset_right ?_)
      rw [timeMap_eq]
      exact (isMeagre_preimage n B).2 hb
    simp only [h, meagreMeasure_eq_zero hB hb, mul_zero]
    exact tendsto_const_nhds
  obtain ⟨U, hU, hAU⟩ := hA.residualEq_isOpen
  obtain ⟨V, hV, hBV⟩ := hB.residualEq_isOpen
  have hUn : U.Nonempty := nonempty_of_not_isMeagre fun h => ha (isMeagre_congr hAU.symm h)
  have hVn : V.Nonempty := nonempty_of_not_isMeagre fun h => hb (isMeagre_congr hBV.symm h)
  obtain ⟨N, hN⟩ := meet hU hUn hV hVn
  rw [meagreMeasure_eq_top hA ha, meagreMeasure_eq_top hB hb, ENNReal.top_mul_top]
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [preimage_mem_comap (Ici_mem_atTop N)] with n hn
  refine (meagreMeasure_eq_top (hAB n) fun h => ?_).symm
  refine not_isMeagre_of_isOpen (hU.inter (hV.preimage (shiftBy n).continuous)) (hN n hn)
    (isMeagre_congr ?_ h)
  rw [timeMap_eq]
  exact hAU.inter (hBV.filter_mono
    (tendsto_residual_of_isOpenMap (shiftBy n).continuous (shiftBy n).isOpenMap))

theorem not_mixingOfOrder_three_shift : ¬ MixingOfOrder meagreMeasure shift 3 := by
  intro h
  let A : Set ProgressionFree := {x | x.val 0 = true}
  have hAo : IsOpen A := by
    have h : IsOpen ((fun x : ProgressionFree => x.val 0) ⁻¹' {true}) :=
      (isOpen_discrete _).preimage (continuous_coord 0)
    exact h
  let one : ProgressionFree := ⟨fun i => decide (i = 0), fun a d hd h1 h2 => by
    simp only [decide_eq_true_eq, decide_eq_false_iff_not] at *
    omega⟩
  have hAt : meagreMeasure A = ⊤ := meagreMeasure_eq_top hAo.measurableSet
    (not_isMeagre_of_isOpen hAo ⟨one, by simp [A, one]⟩)
  have h1 := h (fun _ => A) fun _ => hAo.measurableSet
  rw [Finset.prod_const, hAt, Finset.card_univ, Fintype.card_fin,
    ENNReal.top_pow (by norm_num)] at h1
  obtain ⟨g, hg⟩ := eventually_atTop.1 (h1.eventually (lt_mem_nhds ENNReal.zero_lt_top))
  let m : ℕ+ := Finset.univ.sup' ⟨⟨0, by norm_num⟩, Finset.mem_univ _⟩ g
  have hm : ∀ j, g j ≤ m := fun j => Finset.le_sup' g (Finset.mem_univ j)
  refine (hg (fun _ => m) hm).ne' ?_
  convert measure_empty (μ := meagreMeasure)
  refine eq_empty_of_forall_notMem fun x hx => ?_
  rw [mem_iInter] at hx
  have hl : ∀ i : Fin 3, x.val (i.val * m) = true := by
    intro i
    have h2 := hx i
    rw [timeMap_eq] at h2
    have h3 : x.val (0 + (layoutTime (k := 3) (fun _ => m) i : ℤ)) = true := h2
    have h4 : (layoutTime (k := 3) (fun _ => m) i : ℤ) = i.val * m := by
      have h5 : layoutTime (k := 3) (fun _ => m) i =
          ∑ j : Fin 2, if j.val < i.val then (m : ℕ) else 0 := rfl
      rw [h5, Fin.sum_univ_two]
      fin_cases i <;> simp [two_mul]
    rwa [h4, zero_add] at h3
  have e0 := hl 0
  have e1 := hl 1
  have e2 := hl 2
  have h6 := x.property 0 m (by exact_mod_cast m.ne_zero) (by simpa using e0) (by simpa using e1)
  rw [show (0 : ℤ) + 2 * m = ((2 : Fin 3).val : ℤ) * m by simp, e2] at h6
  cases h6

theorem mixing_all_finite_orders_needs_probability_measure :
    ¬ ∀ {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) (T : Ω ≃ᵐ Ω),
      MeasurePreserving T μ μ → IsMixing μ T → ∀ k : ℕ, 3 ≤ k → MixingOfOrder μ T k :=
  fun h => not_mixingOfOrder_three_shift
    (h meagreMeasure shift measurePreserving_shift isMixing_shift 3 le_rfl)

def coin : Measure Bool :=
  (2⁻¹ : ℝ≥0∞) • Measure.dirac true + (2⁻¹ : ℝ≥0∞) • Measure.dirac false

theorem isProbabilityMeasure_coin : IsProbabilityMeasure coin :=
  ⟨by simp [coin, ENNReal.inv_two_add_inv_two]⟩

theorem coin_true : coin {true} = 2⁻¹ := by simp [coin]

theorem mixing_all_finite_orders_needs_mixing :
    ¬ ∀ {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (T : Ω ≃ᵐ Ω),
      MeasurePreserving T μ μ → ∀ k : ℕ, 3 ≤ k → MixingOfOrder μ T k := by
  intro h
  have := isProbabilityMeasure_coin
  have h1 := h coin (MeasurableEquiv.refl Bool) (MeasurePreserving.id coin) 3 le_rfl
    (fun _ => {true}) (fun _ => MeasurableSet.singleton true)
  have ht : ∀ n : ℤ, timeMap (MeasurableEquiv.refl Bool) n = id := by
    intro n
    have : ((MeasurableEquiv.refl Bool).toEquiv : Equiv.Perm Bool) = 1 := rfl
    unfold timeMap
    rw [this, one_zpow]
    rfl
  simp only [ht, Set.preimage_id, Set.iInter_const, coin_true] at h1
  have h2 := tendsto_nhds_unique h1 tendsto_const_nhds
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h2
  have h3 := congrArg ENNReal.toReal h2
  norm_num [ENNReal.toReal_pow, ENNReal.toReal_inv] at h3

assert_pure_kernel measure_eq_zero_or_top_of_isMixing
assert_pure_kernel isMixing_shift
assert_pure_kernel not_mixingOfOrder_three_shift
assert_pure_kernel mixing_all_finite_orders_needs_probability_measure
assert_pure_kernel mixing_all_finite_orders_needs_mixing

end PhysProof.Analysis.Measure.RokhlinMixingControls
