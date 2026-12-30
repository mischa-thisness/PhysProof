import PhysProof.Physics.Gravity.BoxEntropyExamples

/-! An Entropy With a Surface Factor Above Zero — One example meets all assumptions of the surface law at once and has a factor above zero, so they don't contradict each other. It singles out one moment and isn't a model of nature. -/

open Set Filter Topology MeasureTheory PhysProof.Gravity.CellEntropyBound
  PhysProof.Gravity.CellEntropyLimitedFrames PhysProof.Gravity.CellEntropyExamples
  PhysProof.Gravity.BoxEntropy PhysProof.Gravity.LargeBoxEntropy
  PhysProof.Gravity.OneSurfaceFactor PhysProof.Gravity.BoxEntropyExamples
open scoped ENNReal

noncomputable section

namespace PhysProof.Gravity.SurfaceFactorExample

def near (ε : ℝ) (R : Set (Fin 4 → ℝ)) : Set Space := {x | ∃ t, |t| ≤ ε ∧ event t x ∈ R}

def repairedPairs (ε : ℝ) (A : Set (Fin 4 → ℝ)) : ℝ≥0∞ :=
  ⨅ (p : Set Space × Set (Fin 4 → ℝ))
    (_ : p.1 ∈ blocks ∧ SameObservers A (slice 0 p.1 ∪ p.2)),
      ENNReal.ofReal (neighbourPairs ε p.1) + 6 * volume (near ε p.2)

theorem repairedPairs_le {ε : ℝ} {A : Set (Fin 4 → ℝ)} {Y : Set Space} {R : Set (Fin 4 → ℝ)}
    (hY : Y ∈ blocks) (h : SameObservers A (slice 0 Y ∪ R)) :
    repairedPairs ε A ≤ ENNReal.ofReal (neighbourPairs ε Y) + 6 * volume (near ε R) :=
  iInf₂_le (f := fun (p : Set Space × Set (Fin 4 → ℝ)) _ =>
    ENNReal.ofReal (neighbourPairs ε p.1) + 6 * volume (near ε p.2)) (Y, R) ⟨hY, h⟩

theorem near_union (ε : ℝ) (R Q : Set (Fin 4 → ℝ)) : near ε (R ∪ Q) = near ε R ∪ near ε Q := by
  ext x
  simp only [near, mem_union, mem_ofPred_eq]
  grind

theorem repairedPairs_union_le (ε : ℝ) (A B : Set (Fin 4 → ℝ)) :
    repairedPairs ε (A ∪ B) ≤ repairedPairs ε A + repairedPairs ε B := by
  have hE := neighbourPairs_isBlockEntropy ε
  conv_rhs => simp only [repairedPairs, ENNReal.iInf_add, ENNReal.add_iInf]
  refine le_iInf₂ fun p hp => le_iInf₂ fun q hq => ?_
  have h1 : SameObservers (A ∪ B) (slice 0 (q.1 ∪ p.1) ∪ (q.2 ∪ p.2)) := fun e w hw => by
    rw [slice_zero_union]
    simp only [meets_union, hq.2 e w hw, hp.2 e w hw]
    tauto
  refine (repairedPairs_le (union_mem_blocks hq.1 hp.1) h1).trans ?_
  have h2 : ENNReal.ofReal (neighbourPairs ε (q.1 ∪ p.1)) ≤
      ENNReal.ofReal (neighbourPairs ε q.1) + ENNReal.ofReal (neighbourPairs ε p.1) := by
    rw [← ENNReal.ofReal_add (hE.nonneg _ hq.1) (hE.nonneg _ hp.1)]
    have h3 := hE.strongSubadditive _ hq.1 _ hp.1
    have h4 := hE.nonneg _ (inter_mem_blocks hq.1 hp.1)
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have h3 : volume (near ε (q.2 ∪ p.2)) ≤ volume (near ε q.2) + volume (near ε p.2) := by
    rw [near_union]
    exact measure_union_le _ _
  calc _ ≤ ENNReal.ofReal (neighbourPairs ε q.1) + ENNReal.ofReal (neighbourPairs ε p.1) +
        6 * (volume (near ε q.2) + volume (near ε p.2)) := by gcongr
    _ = _ := by ring

theorem repairedPairs_congr {ε : ℝ} {A A' : Set (Fin 4 → ℝ)} (h : SameObservers A A') :
    repairedPairs ε A = repairedPairs ε A' := by
  have h1 : ∀ p : Set Space × Set (Fin 4 → ℝ), (p.1 ∈ blocks ∧
      SameObservers A (slice 0 p.1 ∪ p.2)) ↔ (p.1 ∈ blocks ∧
        SameObservers A' (slice 0 p.1 ∪ p.2)) := fun p =>
    and_congr_right fun _ => ⟨fun hB e w hw => (h e w hw).symm.trans (hB e w hw),
      fun hB e w hw => (h e w hw).trans (hB e w hw)⟩
  simp only [repairedPairs, h1]

theorem volume_near_cell_le {ε : ℝ} (hε : 0 < ε) (i : Fin 3) (η : ℝ) (a : Fin 4 → ℝ)
    {A : Set (Fin 4 → ℝ)} (hA : A ⊆ slice 0 (cell ε)) :
    volume (near ε ((· + a) '' (boostAlong i η '' A))) ≤ ENNReal.ofReal (6 * ε ^ 3) := by
  set N := near ε ((· + a) '' (boostAlong i η '' A)) with hN
  have key : ∀ x ∈ N, ∃ s ∈ Ico 0 ε, |Real.sinh η * s + a 0| ≤ ε ∧
      x i = Real.cosh η * s + a i.succ ∧ ∀ j ≠ i, x j - a j.succ ∈ Ico 0 ε := by
    rintro x ⟨t, ht, _, ⟨e, he, rfl⟩, hx⟩
    obtain ⟨y, hy, rfl⟩ := hA he
    have h0 := congrFun hx 0
    have h1 (j : Fin 3) := congrFun hx j.succ
    simp only [Pi.add_apply, event_zero, event_succ, boostAlong_zero, Pi.zero_apply, mul_zero,
      zero_add] at h0 h1
    refine ⟨y i, hy i, by rwa [h0], ?_, fun j hj => ?_⟩
    · rw [← h1 i, boostAlong_self]
      simp [event_zero, event_succ]
    · rw [← h1 j, boostAlong_other hj, event_succ, add_sub_cancel_right]
      exact hy j
  rcases N.eq_empty_or_nonempty with h | ⟨y, hy⟩
  · rw [h, measure_empty]
    exact zero_le
  obtain ⟨r, hr, hr1, hr2, -⟩ := key y hy
  let p : Fin 3 → ℝ := fun j => if j = i then y i - 3 * ε else a j.succ
  let q : Fin 3 → ℝ := fun j => if j = i then y i + 3 * ε else a j.succ + ε
  have hsub : N ⊆ cuboid p q := fun x hx j => by
    obtain ⟨s, hs, hs1, hs2, hs3⟩ := key x hx
    by_cases hj : j = i
    · subst hj
      simp only [p, q, ite_true]
      have h1 : |Real.sinh η * (s - r)| ≤ 2 * ε := by
        rw [abs_le] at hs1 hr1 ⊢
        constructor <;> linarith [hs1.1, hs1.2, hr1.1, hr1.2]
      have h2 : |s - r| < ε := by
        rw [abs_lt]
        constructor <;> linarith [hs.1, hs.2, hr.1, hr.2]
      have h3 : Real.cosh η ≤ 1 + |Real.sinh η| := by
        have h4 := Real.cosh_sq η
        have h5 := sq_abs (Real.sinh η)
        have h6 := abs_nonneg (Real.sinh η)
        nlinarith [Real.cosh_pos η]
      have h4 : |x j - y j| < 3 * ε := by
        rw [hs2, hr2, show Real.cosh η * s + a j.succ - (Real.cosh η * r + a j.succ) =
          Real.cosh η * (s - r) by ring, abs_mul, abs_of_pos (Real.cosh_pos η)]
        rw [abs_mul] at h1
        nlinarith [abs_nonneg (s - r)]
      rw [abs_lt] at h4
      constructor <;> linarith [h4.1, h4.2]
    · have h1 := hs3 j hj
      simp only [p, q, hj, ite_false]
      constructor <;> linarith [h1.1, h1.2]
  refine (measure_mono hsub).trans ?_
  have h := volume_box p q Ico (fun x y => Real.volume_Ico) fun x y => measurableSet_Ico
  change volume (cuboid p q) = _ at h
  rw [h, ← ENNReal.ofReal_prod_of_nonneg fun j _ => ?_]
  · refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), Finset.prod_congr rfl
      (g := fun _ => ε) fun j hj => by simp [p, q, Finset.ne_of_mem_erase hj]]
    simp [p, q]
    ring
  · by_cases hj : j = i <;> simp [p, q, hj] <;> linarith

theorem isCellEntropyUpTo_repairedPairs {ε : ℝ} (hε : 0 < ε) (Γ : ℝ) :
    IsCellEntropyUpTo (repairedPairs ε) ε (ENNReal.ofReal (36 * ε ^ 3)) Γ where
  subadditive A B _ := repairedPairs_union_le ε A B
  bending X τ v hv hτ hedge := repairedPairs_congr (sameObservers_bend hv hτ hedge)
  cell_le i η _ a A hA := by
    refine (repairedPairs_le (Y := ∅) (R := (· + a) '' (boostAlong i η '' A)) empty_mem_blocks
      fun e w _ => by simp [slice]).trans ?_
    have h0 : neighbourPairs ε ∅ = 0 := by simp [neighbourPairs, cutPairs]
    rw [h0, ENNReal.ofReal_zero, zero_add]
    refine (mul_le_mul_right (volume_near_cell_le hε i η a hA) 6).trans_eq ?_
    rw [show (6 : ℝ≥0∞) = ENNReal.ofReal 6 by simp, ← ENNReal.ofReal_mul (by norm_num)]
    congr 1
    ring

theorem event_add_smul (t s r : ℝ) (x y : Space) :
    event t x + r • event s y = event (t + r * s) (x + r • y) := by
  funext j
  refine Fin.cases ?_ (fun j => ?_) j <;> simp [event_zero, event_succ]

theorem event_mem_slice_zero {X : Set Space} {t : ℝ} {x : Space} :
    event t x ∈ slice 0 X ↔ t = 0 ∧ x ∈ X := by
  rw [mem_slice_zero]
  rfl

theorem timelike_event {t : ℝ} {x : Space} (h : ‖x‖ < |t|) :
    lorentzInner (event t x) (event t x) < 0 := by
  have h1 := lorentzInner_event_sub t 0 x 0
  rw [event_origin, sub_zero, sub_zero, sub_zero] at h1
  rw [h1, sub_neg, ← sq_abs t]
  exact pow_lt_pow_left₀ h (norm_nonneg x) two_ne_zero

section

variable {ε : ℝ} {X Y : Set Space} {R : Set (Fin 4 → ℝ)}

theorem subset_of_sameObservers (h : SameObservers (slice 0 X) (slice 0 Y ∪ R)) : Y ⊆ X :=
  fun y hy => by
    obtain ⟨s, hs⟩ := (h (event 0 y) (event 1 0) (timelike_event (by simp))).mpr
      ⟨0, Or.inl (by simpa using event_mem_slice_zero.mpr ⟨rfl, hy⟩)⟩
    rw [event_add_smul, event_mem_slice_zero] at hs
    simpa using hs.2

theorem mem_near (h : SameObservers (slice 0 X) (slice 0 Y ∪ R)) {x x' : Space} (hx : x ∈ X)
    (hxY : x ∉ Y) (hx' : x' ∉ X) (hd : ‖x - x'‖ ≤ ε) : x ∈ near ε R := by
  obtain ⟨s, hs⟩ := (h (event 0 x) (event 1 0) (timelike_event (by simp))).mp
    ⟨0, by simpa using event_mem_slice_zero.mpr ⟨rfl, hx⟩⟩
  rw [event_add_smul] at hs
  simp only [zero_add, mul_one, smul_zero, add_zero] at hs
  have hR : event s x ∈ R := hs.resolve_left fun h1 => hxY (event_mem_slice_zero.mp h1).2
  refine ⟨s, ?_, hR⟩
  by_contra! hlt
  obtain ⟨r, hr⟩ := (h (event s x) (event s (x - x')) (timelike_event (hd.trans_lt hlt))).mpr
    ⟨0, Or.inr (by simpa using hR)⟩
  rw [event_add_smul, event_mem_slice_zero] at hr
  have hs0 : s ≠ 0 := fun h0 => by
    rw [h0, abs_zero] at hlt
    exact absurd ((norm_nonneg _).trans hd) (not_le.mpr hlt)
  have hr1 : r = -1 := by
    have h1 : s * (r + 1) = 0 := by linarith [hr.1]
    linarith [(mul_eq_zero.mp h1).resolve_left hs0]
  refine hx' ?_
  have h2 := hr.2
  rwa [hr1, neg_one_smul, neg_sub, add_sub_cancel] at h2

theorem ofReal_cutPairs {a : Space} (hX : X ∈ blocks) :
    ENNReal.ofReal (cutPairs a X) = volume (symmDiff X ((· + a) '' X)) := by
  rw [cutPairs, ofReal_measureReal (measure_ne_top_of_subset symmDiff_subset_union
    (volume_ne_top_of_mem_blocks (union_mem_blocks hX (shift_mem_blocks a hX))))]

theorem cutPairs_le (h : SameObservers (slice 0 X) (slice 0 Y ∪ R)) (hX : X ∈ blocks)
    (hY : Y ∈ blocks) {a : Space} (ha : ‖a‖ ≤ ε) :
    ENNReal.ofReal (cutPairs a X) ≤ ENNReal.ofReal (cutPairs a Y) + 2 * volume (near ε R) := by
  have hYX := subset_of_sameObservers h
  rw [ofReal_cutPairs hX, ofReal_cutPairs hY]
  have hsub : symmDiff X ((· + a) '' X) ⊆
      symmDiff Y ((· + a) '' Y) ∪ (near ε R ∪ (· + a) '' near ε R) := by
    rintro z (⟨hz, hz'⟩ | ⟨⟨w, hw, rfl⟩, hz⟩)
    · have h1 : z - a ∉ X := fun h1 => hz' ⟨z - a, h1, sub_add_cancel z a⟩
      by_cases hzY : z ∈ Y
      · refine Or.inl (Or.inl ⟨hzY, ?_⟩)
        rintro ⟨w, hw, rfl⟩
        exact h1 (by simpa using hYX hw)
      · exact Or.inr (Or.inl (mem_near h hz hzY h1 (by simpa using ha)))
    · by_cases hwY : w ∈ Y
      · exact Or.inl (Or.inr ⟨⟨w, hwY, rfl⟩, fun h1 => hz (hYX h1)⟩)
      · exact Or.inr (Or.inr ⟨w, mem_near h hw hwY hz (by simpa using ha), rfl⟩)
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
  gcongr
  refine (measure_union_le _ _).trans_eq ?_
  rw [image_add_right, measure_preimage_add_right, two_mul]

theorem neighbourPairs_le (hε : 0 < ε) (h : SameObservers (slice 0 X) (slice 0 Y ∪ R))
    (hX : X ∈ blocks) (hY : Y ∈ blocks) : ENNReal.ofReal (neighbourPairs ε X) ≤
      ENNReal.ofReal (neighbourPairs ε Y) + 6 * volume (near ε R) := by
  have h0 (Z : Set Space) (i : Fin 3) : 0 ≤ cutPairs (EuclideanSpace.single i ε) Z :=
    measureReal_nonneg
  rw [neighbourPairs, neighbourPairs, ENNReal.ofReal_sum_of_nonneg fun i _ => h0 X i,
    ENNReal.ofReal_sum_of_nonneg fun i _ => h0 Y i]
  have h1 (i : Fin 3) := cutPairs_le (ε := ε) h hX hY (a := EuclideanSpace.single i ε)
    (by simp [abs_of_pos hε])
  refine (Finset.sum_le_sum fun i _ => h1 i).trans_eq ?_
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← mul_assoc]
  norm_num

theorem atRest_repairedPairs (hε : 0 < ε) (hX : X ∈ blocks) :
    atRest (repairedPairs ε) X = neighbourPairs ε X := by
  have h0 := (neighbourPairs_isBlockEntropy ε).nonneg X hX
  have h1 : repairedPairs ε (slice 0 X) = ENNReal.ofReal (neighbourPairs ε X) := by
    refine le_antisymm ?_ (le_iInf₂ fun p hp => neighbourPairs_le hε hp.2 hX hp.1)
    refine (repairedPairs_le (R := ∅) hX fun e w _ => by simp).trans_eq ?_
    simp [near]
  rw [atRest, h1, ENNReal.toReal_ofReal h0]

end

theorem surface_law_with_factor {ε : ℝ} (hε : 0 < ε) :
    ∃ (S : Set (Fin 4 → ℝ) → ℝ≥0∞) (S₀ : ℝ≥0∞), S₀ ≠ ⊤ ∧ (∀ Γ, IsCellEntropyUpTo S ε S₀ Γ) ∧
      IsBlockEntropy (atRest S) ∧ ShareFadesAcross (atRest S) ε 0 ∧
        SameInAllDirections (atRest S) ∧ HasSurfaceFactor (atRest S) ε := by
  have h {X : Set Space} (hX : X ∈ blocks) := atRest_repairedPairs hε hX
  have hbox (L : Fin 3 → ℝ) : atRest (repairedPairs ε) (box L) = neighbourPairs ε (box L) :=
    h (cuboid_mem_blocks 0 L)
  have hE := neighbourPairs_isBlockEntropy ε
  refine ⟨repairedPairs ε, _, ENNReal.ofReal_ne_top, isCellEntropyUpTo_repairedPairs hε, ?_, ?_,
    fun L σ => ?_, fun L hL => ?_⟩
  · refine ⟨fun X hX => ?_, fun X hX Y hY => ?_, fun X hX Y hY hXY => ?_, fun a X hX => ?_⟩
    · rw [h hX]
      exact hE.nonneg X hX
    · rw [h hX, h hY, h (union_mem_blocks hX hY), h (inter_mem_blocks hX hY)]
      exact hE.strongSubadditive X hX Y hY
    · rw [h hX, h hY, h (union_mem_blocks hX hY)]
      exact hE.triangle X hX Y hY hXY
    · rw [h hX, h (shift_mem_blocks a hX)]
      exact hE.shift a X hX
  · intro L i u v u' v' hL h1 h2 h3
    have hb := slab_mem_blocks L i
    have h4 := neighbourPairs_shareFadesAcross hε L i u v u' v' hL h1 h2 h3
    rw [shared, slab_union] at h4 ⊢
    rwa [h (hb u v), h (hb u' v'), h (union_mem_blocks (hb u v) (hb u' v'))]
  · rw [hbox, hbox]
    exact neighbourPairs_sameInAllDirections hε L σ
  · refine (Asymptotics.isLittleO_zero _ _).congr' ?_ .rfl
    filter_upwards [eventually_le_smul hL ε] with t ht
    rw [hbox]
    exact (sub_eq_zero.mpr (neighbourPairs_box hε ht)).symm

assert_no_sorry surface_law_with_factor
assert_pure_kernel surface_law_with_factor

end PhysProof.Gravity.SurfaceFactorExample
