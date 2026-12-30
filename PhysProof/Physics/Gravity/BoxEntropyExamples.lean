import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import PhysProof.Physics.Gravity.LargeBoxEntropy

/-! Which Assumptions the Surface Law Needs — Pairs of neighbours meet all four and give the surface. Volume breaks only the growth limit, a power of volume only the rule on separate bodies, pairs in one direction only equal directions. -/

open Set Filter Topology Asymptotics MeasureTheory PhysProof.Gravity.CellEntropyBound
  PhysProof.Gravity.CellEntropyExamples PhysProof.Gravity.BoxEntropy
  PhysProof.Gravity.LargeBoxEntropy

noncomputable section

namespace PhysProof.Gravity.BoxEntropyExamples

theorem volume_real_cuboid (a b : Fin 3 → ℝ) :
    volume.real (cuboid a b) = ∏ j, max (b j - a j) 0 := by
  have h := volume_box a b Ico (fun x y => Real.volume_Ico) fun x y => measurableSet_Ico
  change volume (cuboid a b) = _ at h
  rw [Measure.real, h, ENNReal.toReal_prod]
  exact Finset.prod_congr rfl fun j _ => ENNReal.toReal_ofReal'

theorem measurableSet_cuboid (a b : Fin 3 → ℝ) : MeasurableSet (cuboid a b) := by
  have h : cuboid a b = ⋂ j, (fun x : Space => x j) ⁻¹' Ico (a j) (b j) := by
    ext x
    simp [cuboid]
  rw [h]
  exact MeasurableSet.iInter fun j =>
    (EuclideanSpace.proj j : Space →L[ℝ] ℝ).continuous.measurable measurableSet_Ico

theorem volume_cuboid_ne_top (a b : Fin 3 → ℝ) : volume (cuboid a b) ≠ ⊤ := by
  have h := volume_box a b Ico (fun x y => Real.volume_Ico) fun x y => measurableSet_Ico
  change volume (cuboid a b) = _ at h
  rw [h]
  exact ENNReal.prod_ne_top fun j _ => ENNReal.ofReal_ne_top

theorem measurableSet_of_mem_blocks {X : Set Space} (hX : X ∈ blocks) : MeasurableSet X := by
  obtain ⟨F, rfl⟩ := hX
  exact Finset.measurableSet_biUnion F fun p _ => measurableSet_cuboid p.1 p.2

theorem volume_ne_top_of_mem_blocks {X : Set Space} (hX : X ∈ blocks) : volume X ≠ ⊤ := by
  obtain ⟨F, rfl⟩ := hX
  exact (measure_biUnion_lt_top F.finite_toSet fun p _ =>
    (volume_cuboid_ne_top p.1 p.2).lt_top).ne

theorem shift_cuboid (a : Space) (p q : Fin 3 → ℝ) :
    (· + a) '' cuboid p q = cuboid (fun j => p j + a j) (fun j => q j + a j) := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩ j
    have := hy j
    simp only [PiLp.add_apply]
    constructor <;> linarith
  · intro hx
    refine ⟨x - a, fun j => ?_, by simp⟩
    have := hx j
    simp only [PiLp.sub_apply]
    constructor <;> linarith

theorem shift_mem_blocks (a : Space) {X : Set Space} (hX : X ∈ blocks) :
    (· + a) '' X ∈ blocks := by
  classical
  obtain ⟨F, rfl⟩ := hX
  refine ⟨F.image fun p => (fun j => p.1 j + a j, fun j => p.2 j + a j), ?_⟩
  rw [image_iUnion₂, Finset.set_biUnion_finset_image]
  exact iUnion₂_congr fun p _ => shift_cuboid a p.1 p.2

theorem volume_real_shift (a : Space) (X : Set Space) :
    volume.real ((· + a) '' X) = volume.real X := by
  rw [Measure.real, Measure.real, image_add_right, measure_preimage_add_right]

def cutPairs (a : Space) (X : Set Space) : ℝ := volume.real (symmDiff X ((· + a) '' X))

def neighbourPairs (ε : ℝ) (X : Set Space) : ℝ :=
  ∑ i : Fin 3, cutPairs (EuclideanSpace.single i ε) X

theorem cutPairs_isBlockEntropy (a : Space) : IsBlockEntropy (cutPairs a) where
  nonneg _ _ := measureReal_nonneg
  strongSubadditive X hX Y hY := by
    have mX := measurableSet_of_mem_blocks hX
    have mY := measurableSet_of_mem_blocks hY
    have mX' := measurableSet_of_mem_blocks (shift_mem_blocks a hX)
    have mY' := measurableSet_of_mem_blocks (shift_mem_blocks a hY)
    have fX := volume_ne_top_of_mem_blocks (union_mem_blocks hX (shift_mem_blocks a hX))
    have fY := volume_ne_top_of_mem_blocks (union_mem_blocks hY (shift_mem_blocks a hY))
    have fXY : volume (X ∪ (· + a) '' X ∪ (Y ∪ (· + a) '' Y)) ≠ ⊤ :=
      (measure_union_lt_top fX.lt_top fY.lt_top).ne
    have h0 : (· + a) '' (X ∩ Y) = (· + a) '' X ∩ (· + a) '' Y :=
      image_inter (add_left_injective a)
    rw [cutPairs, cutPairs, cutPairs, cutPairs, image_union, h0]
    generalize (· + a) '' X = X' at *
    generalize (· + a) '' Y = Y' at *
    rw [← measureReal_union_add_inter ((mX.inter mY).symmDiff (mX'.inter mY'))
        (measure_ne_top_of_subset (fun x hx => ?_) fXY)
        (measure_ne_top_of_subset (fun x hx => ?_) fXY),
      ← measureReal_union_add_inter (mY.symmDiff mY')
        (measure_ne_top_of_subset (fun x hx => ?_) fXY)
        (measure_ne_top_of_subset (fun x hx => ?_) fXY)]
    · refine add_le_add (measureReal_mono (fun x hx => ?_)
        (measure_ne_top_of_subset (fun x hx => ?_) fXY))
        (measureReal_mono (fun x hx => ?_) (measure_ne_top_of_subset (fun x hx => ?_) fXY)) <;>
      · simp only [mem_union, mem_inter_iff, mem_symmDiff] at hx ⊢
        tauto
    all_goals
      simp only [mem_union, mem_inter_iff, mem_symmDiff] at hx ⊢
      tauto
  triangle X hX Y hY hXY := by
    have fX := volume_ne_top_of_mem_blocks (union_mem_blocks hX (shift_mem_blocks a hX))
    have fY := volume_ne_top_of_mem_blocks (union_mem_blocks hY (shift_mem_blocks a hY))
    have fXY : volume (X ∪ (· + a) '' X ∪ (Y ∪ (· + a) '' Y)) ≠ ⊤ :=
      (measure_union_lt_top fX.lt_top fY.lt_top).ne
    have hXY' : Disjoint ((· + a) '' X) ((· + a) '' Y) :=
      (disjoint_image_iff (add_left_injective a)).mpr hXY
    rw [cutPairs, cutPairs, cutPairs, image_union]
    generalize (· + a) '' X = X' at *
    generalize (· + a) '' Y = Y' at *
    refine (measureReal_mono (fun x hx => ?_) (measure_ne_top_of_subset (fun x hx => ?_) fXY)).trans
      (measureReal_union_le (symmDiff (X ∪ Y) (X' ∪ Y')) (symmDiff Y Y'))
    · have h1 : x ∈ X → x ∉ Y := fun h h' => hXY.le_bot ⟨h, h'⟩
      have h2 : x ∈ X' → x ∉ Y' := fun h h' => hXY'.le_bot ⟨h, h'⟩
      simp only [mem_union, mem_symmDiff] at hx ⊢
      tauto
    · simp only [mem_union, mem_symmDiff] at hx ⊢
      tauto
  shift b X hX := by
    have h : (· + a) '' ((· + b) '' X) = (· + b) '' ((· + a) '' X) := by
      simp only [image_image, add_right_comm]
    rw [cutPairs, h, ← image_symmDiff (add_left_injective b), volume_real_shift, cutPairs]

theorem cutPairs_union {a : Space} {X Y : Set Space} (hX : X ∈ blocks) (hY : Y ∈ blocks)
    (h : ∀ x ∈ X, ∀ y ∈ Y, ‖a‖ < ‖x - y‖) :
    cutPairs a (X ∪ Y) = cutPairs a X + cutPairs a Y := by
  have mY := measurableSet_of_mem_blocks hY
  have mY' := measurableSet_of_mem_blocks (shift_mem_blocks a hY)
  have fX := volume_ne_top_of_mem_blocks (union_mem_blocks hX (shift_mem_blocks a hX))
  have fY := volume_ne_top_of_mem_blocks (union_mem_blocks hY (shift_mem_blocks a hY))
  have h1 (x : Space) : x ∈ X → x ∉ Y := fun hx hy => by
    have := h x hx x hy
    rw [sub_self, norm_zero] at this
    exact absurd this (norm_nonneg a).not_gt
  have h2 (x : Space) : x ∈ X → x ∉ (· + a) '' Y := by
    rintro hx ⟨y, hy, rfl⟩
    have := h _ hx y hy
    simp at this
  have h3 (x : Space) : x ∈ (· + a) '' X → x ∉ Y := by
    rintro ⟨y, hy, rfl⟩ hx
    have := h y hy _ hx
    simp at this
  have h4 (x : Space) : x ∈ (· + a) '' X → x ∉ (· + a) '' Y := by
    rintro ⟨y, hy, rfl⟩ ⟨z, hz, hyz⟩
    exact h1 y hy (add_right_cancel hyz ▸ hz)
  rw [cutPairs, cutPairs, cutPairs, image_union, ← measureReal_union _ (mY.symmDiff mY')
    (measure_ne_top_of_subset symmDiff_subset_union fX)
    (measure_ne_top_of_subset symmDiff_subset_union fY)]
  · congr 1
    ext x
    have := h1 x
    have := h2 x
    have := h3 x
    have := h4 x
    simp only [mem_union, mem_symmDiff]
    tauto
  · refine Set.disjoint_left.mpr fun x hx hx' => ?_
    have := h1 x
    have := h2 x
    have := h3 x
    have := h4 x
    simp only [mem_symmDiff] at hx hx'
    tauto

theorem cutPairs_box {ε : ℝ} (hε : 0 < ε) (i : Fin 3) (L : Fin 3 → ℝ) :
    cutPairs (EuclideanSpace.single i ε) (box L) =
      2 * ∏ j, (if j = i then max (min (L j) ε) 0 else max (L j) 0) := by
  have h1 : box L \ ((· + (EuclideanSpace.single i ε : Space)) '' box L) =
      cuboid 0 (Function.update L i (min (L i) ε)) := by
    rw [box, shift_cuboid]
    ext x
    constructor
    · rintro ⟨hx, hx'⟩ j
      by_cases hj : j = i
      · subst hj
        refine ⟨(hx j).1, ?_⟩
        rw [Function.update_self, lt_min_iff]
        refine ⟨(hx j).2, ?_⟩
        by_contra! h
        refine hx' fun k => ?_
        by_cases hk : k = j
        · subst hk
          have := hx k
          simp
          constructor <;> linarith
        · simpa [hk] using hx k
      · simpa [hj] using hx j
    · intro hx
      have hi := hx i
      rw [Function.update_self, lt_min_iff] at hi
      refine ⟨fun j => ?_, fun hx' => ?_⟩
      · by_cases hj : j = i
        · subst hj
          exact ⟨hi.1, hi.2.1⟩
        · simpa [hj] using hx j
      · have := (hx' i).1
        simp at this
        linarith [hi.2.2]
  have h2 : ((· + (EuclideanSpace.single i ε : Space)) '' box L) \ box L =
      cuboid (Function.update 0 i (max (L i) ε)) (Function.update L i (L i + ε)) := by
    rw [box, shift_cuboid]
    ext x
    constructor
    · rintro ⟨hx, hx'⟩ j
      by_cases hj : j = i
      · subst hj
        have hj := hx j
        simp at hj
        rw [Function.update_self, Function.update_self, max_le_iff]
        refine ⟨⟨?_, hj.1⟩, hj.2⟩
        by_contra! h
        refine hx' fun k => ?_
        by_cases hk : k = j
        · subst hk
          exact ⟨hε.le.trans hj.1, h⟩
        · simpa [hk] using hx k
      · simpa [hj] using hx j
    · intro hx
      have hi := hx i
      rw [Function.update_self, Function.update_self, max_le_iff] at hi
      refine ⟨fun j => ?_, fun hx' => ?_⟩
      · by_cases hj : j = i
        · subst hj
          simp
          exact ⟨hi.1.2, hi.2⟩
        · simpa [hj] using hx j
      · linarith [(hx' i).2, hi.1.1]
  have m1 : MeasurableSet (box L) := measurableSet_cuboid 0 L
  have f1 : volume (box L) ≠ ⊤ := volume_cuboid_ne_top 0 L
  have m2 : MeasurableSet ((· + (EuclideanSpace.single i ε : Space)) '' box L) :=
    measurableSet_of_mem_blocks
    (shift_mem_blocks (EuclideanSpace.single i ε) (cuboid_mem_blocks 0 L))
  have h3 := measureReal_symmDiff_eq (μ := volume) m1 m2 f1
    (volume_ne_top_of_mem_blocks (shift_mem_blocks _ (cuboid_mem_blocks 0 L)))
  refine h3.trans ?_
  rw [h1, h2, volume_real_cuboid, volume_real_cuboid, two_mul]
  congr 1
  · refine Finset.prod_congr rfl fun j _ => ?_
    by_cases hj : j = i
    · subst hj
      simp
    · simp [hj]
  · refine Finset.prod_congr rfl fun j _ => ?_
    by_cases hj : j = i
    · subst hj
      simp only [Function.update_self, ite_true]
      rcases le_total (L j) ε with h | h
      · rw [max_eq_right h, min_eq_left h, add_sub_cancel_right]
      · rw [max_eq_left h, min_eq_right h, add_sub_cancel_left]
    · simp [hj]

theorem neighbourPairs_isBlockEntropy (ε : ℝ) : IsBlockEntropy (neighbourPairs ε) where
  nonneg X hX := Finset.sum_nonneg fun i _ => (cutPairs_isBlockEntropy _).nonneg X hX
  strongSubadditive X hX Y hY := by
    rw [neighbourPairs, neighbourPairs, neighbourPairs, neighbourPairs, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ => (cutPairs_isBlockEntropy _).strongSubadditive X hX Y hY
  triangle X hX Y hY hXY := by
    rw [neighbourPairs, neighbourPairs, neighbourPairs, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ => (cutPairs_isBlockEntropy _).triangle X hX Y hY hXY
  shift a X hX := Finset.sum_congr rfl fun i _ => (cutPairs_isBlockEntropy _).shift a X hX

theorem neighbourPairs_union {ε : ℝ} {X Y : Set Space} (hX : X ∈ blocks) (hY : Y ∈ blocks)
    (h : ∀ x ∈ X, ∀ y ∈ Y, |ε| < ‖x - y‖) :
    neighbourPairs ε (X ∪ Y) = neighbourPairs ε X + neighbourPairs ε Y := by
  rw [neighbourPairs, neighbourPairs, neighbourPairs, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => cutPairs_union hX hY (by simpa using h)

theorem neighbourPairs_shareLittleApart (ε : ℝ) : ShareLittleApart (neighbourPairs ε) := by
  rintro X hX Y hY ⟨d, hd, hXY⟩
  refine (isLittleO_zero _ _).congr' ?_ .rfl
  filter_upwards [eventually_gt_atTop 0, eventually_gt_atTop (|ε| / d)] with t ht ht'
  rw [grown_union, neighbourPairs_union (grown_mem_blocks ht hX) (grown_mem_blocks ht hY),
    sub_self]
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
  change |ε| < ‖t • x - t • y‖
  rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos ht]
  exact ((div_lt_iff₀ hd).mp ht').trans_le (mul_le_mul_of_nonneg_left (hXY x hx y hy) ht.le)

theorem neighbourPairs_sameInAllDirections {ε : ℝ} (hε : 0 < ε) :
    SameInAllDirections (neighbourPairs ε) := fun L σ => by
  rw [neighbourPairs, neighbourPairs,
    ← Equiv.sum_comp σ fun i => cutPairs (EuclideanSpace.single i ε) (box L)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [cutPairs_box hε, cutPairs_box hε, ← Equiv.prod_comp σ fun j =>
    if j = σ i then max (min (L j) ε) 0 else max (L j) 0]
  simp only [σ.injective.eq_iff, Function.comp_apply]

theorem neighbourPairs_box {ε : ℝ} (hε : 0 < ε) {L : Fin 3 → ℝ} (hL : ∀ j, ε ≤ L j) :
    neighbourPairs ε (box L) = ε * wallArea L := by
  have h0 (j : Fin 3) : max (L j) 0 = L j := max_eq_left (hε.le.trans (hL j))
  have h1 (j : Fin 3) : max (min (L j) ε) 0 = ε := by
    rw [min_eq_right (hL j), max_eq_left hε.le]
  rw [neighbourPairs, Finset.sum_congr rfl fun i _ => cutPairs_box hε i L]
  simp only [h0, h1, Fin.sum_univ_three, Fin.prod_univ_three, wallArea]
  simp
  ring

theorem neighbourPairs_meets_all {ε : ℝ} (hε : 0 < ε) :
    IsBlockEntropy (neighbourPairs ε) ∧ WallBounded (neighbourPairs ε) ε ε ∧
      ShareLittleApart (neighbourPairs ε) ∧ SameInAllDirections (neighbourPairs ε) ∧
        ∀ L : Fin 3 → ℝ, (∀ j, ε ≤ L j) → neighbourPairs ε (box L) = ε * wallArea L :=
  ⟨neighbourPairs_isBlockEntropy ε, fun _ hL => (neighbourPairs_box hε hL).le,
    neighbourPairs_shareLittleApart ε, neighbourPairs_sameInAllDirections hε,
    fun _ hL => neighbourPairs_box hε hL⟩

def volumePower (p : ℝ) (X : Set Space) : ℝ := volume.real X ^ p

theorem rpow_submodular {p a b c : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) : (a + b + c) ^ p + a ^ p ≤ (a + b) ^ p + (a + c) ^ p := by
  rcases (add_nonneg hb hc).eq_or_lt with h | h
  · obtain rfl : b = 0 := by linarith
    obtain rfl : c = 0 := by linarith
    simp
  · have hf := (Real.concaveOn_rpow hp hp').2 (x := a) (y := a + b + c) ha
      (by simp only [mem_Ici]; positivity)
    have h1 := hf (a := c / (b + c)) (b := b / (b + c)) (by positivity) (by positivity)
      (by field_simp; ring)
    have h2 := hf (a := b / (b + c)) (b := c / (b + c)) (by positivity) (by positivity)
      (by field_simp)
    simp only [smul_eq_mul] at h1 h2
    rw [show c / (b + c) * a + b / (b + c) * (a + b + c) = a + b by field_simp; ring] at h1
    rw [show b / (b + c) * a + c / (b + c) * (a + b + c) = a + c by field_simp; ring] at h2
    have h3 : c / (b + c) + b / (b + c) = 1 := by field_simp; ring
    have h4 : (c / (b + c) + b / (b + c)) * a ^ p + (c / (b + c) + b / (b + c)) * (a + b + c) ^ p ≤
        (a + b) ^ p + (a + c) ^ p := by linarith
    rw [h3] at h4
    linarith

theorem volumePower_isBlockEntropy {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) :
    IsBlockEntropy (volumePower p) where
  nonneg _ _ := Real.rpow_nonneg measureReal_nonneg p
  strongSubadditive X hX Y hY := by
    have mY := measurableSet_of_mem_blocks hY
    have mX := measurableSet_of_mem_blocks hX
    have fX := volume_ne_top_of_mem_blocks hX
    have fY := volume_ne_top_of_mem_blocks hY
    have h1 := measureReal_inter_add_sdiff (μ := volume) (s := X) mY fX
    have h2 := measureReal_inter_add_sdiff (μ := volume) (s := Y) mX fY
    have h3 := measureReal_union_add_inter (μ := volume) (s := X) mY fX fY
    rw [inter_comm Y X] at h2
    have h4 := rpow_submodular hp hp' (measureReal_nonneg (μ := volume) (s := X ∩ Y))
      (measureReal_nonneg (μ := volume) (s := X \ Y))
      (measureReal_nonneg (μ := volume) (s := Y \ X))
    rw [h1, h2, show volume.real X + volume.real (Y \ X) = volume.real (X ∪ Y) by linarith] at h4
    exact h4
  triangle X hX Y hY _ := by
    refine le_add_of_le_of_nonneg (Real.rpow_le_rpow measureReal_nonneg
      (measureReal_mono subset_union_left
        (volume_ne_top_of_mem_blocks (union_mem_blocks hX hY))) hp)
      (Real.rpow_nonneg measureReal_nonneg p)
  shift a X _ := by rw [volumePower, volume_real_shift, volumePower]

theorem volume_real_box {L : Fin 3 → ℝ} (hL : ∀ j, 0 ≤ L j) :
    volume.real (box L) = L 0 * L 1 * L 2 := by
  rw [box, volume_real_cuboid, Fin.prod_univ_three]
  simp [hL]

theorem volumePower_sameInAllDirections (p : ℝ) : SameInAllDirections (volumePower p) :=
  fun L σ => by
    rw [volumePower, volumePower, box, box, volume_real_cuboid, volume_real_cuboid]
    exact congrArg (· ^ p) (Equiv.prod_comp σ fun j => max (L j - 0) 0)

theorem volumePower_box {p : ℝ} {L : Fin 3 → ℝ} (hL : ∀ j, 0 ≤ L j) :
    volumePower p (box L) = (L 0 * L 1 * L 2) ^ p := by
  rw [volumePower, volume_real_box hL]

theorem volume_shareLittleApart : ShareLittleApart (volumePower 1) := by
  rintro X hX Y hY ⟨d, hd, hXY⟩
  refine (isLittleO_zero _ _).congr' ?_ .rfl
  filter_upwards [eventually_gt_atTop 0] with t ht
  have h : Disjoint (grown t X) (grown t Y) := by
    refine Set.disjoint_left.mpr ?_
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hxy⟩
    have h1 := hXY x hx y hy
    rw [smul_right_injective Space ht.ne' hxy, sub_self, norm_zero] at h1
    linarith
  rw [grown_union, volumePower, volumePower, volumePower, Real.rpow_one, Real.rpow_one,
    Real.rpow_one, measureReal_union h (measurableSet_of_mem_blocks (grown_mem_blocks ht hY))
      (volume_ne_top_of_mem_blocks (grown_mem_blocks ht hX))
      (volume_ne_top_of_mem_blocks (grown_mem_blocks ht hY)), sub_self]

theorem volumePower_wallBounded {ε : ℝ} (hε : 0 < ε) :
    WallBounded (volumePower (2 / 3)) ε 1 := fun L hL => by
  have h0 := hε.trans_le (hL 0)
  have h1 := hε.trans_le (hL 1)
  have h2 := hε.trans_le (hL 2)
  have h3 : 0 < L 1 * L 2 := by positivity
  have h4 : 0 < L 0 * L 2 := by positivity
  have h5 : 0 < L 0 * L 1 := by positivity
  rw [volumePower_box fun j => (hε.trans_le (hL j)).le, one_mul, wallArea,
    show (2 / 3 : ℝ) = 2 * (1 / 3) by norm_num, Real.rpow_mul (by positivity),
    ← Real.rpow_le_rpow_iff (z := 3) (by positivity) (by positivity) (by norm_num),
    ← Real.rpow_mul (by positivity)]
  norm_num
  nlinarith [mul_pos h3 h4, mul_pos h3 h5, mul_pos h4 h5, mul_pos (mul_pos h3 h4) h5,
    pow_pos h3 3, pow_pos h4 3, pow_pos h5 3, mul_pos (mul_pos h3 h4) h3,
    mul_pos (mul_pos h3 h4) h4, mul_pos (mul_pos h3 h5) h3, mul_pos (mul_pos h3 h5) h5,
    mul_pos (mul_pos h4 h5) h4, mul_pos (mul_pos h4 h5) h5]

def FollowsSurface (s : Set Space → ℝ) : Prop :=
  ∀ L M : Fin 3 → ℝ, (∀ j, 0 < L j) → (∀ j, 0 < M j) → (fun t : ℝ =>
    s (box (t • L)) * wallArea M - s (box (t • M)) * wallArea L) =o[atTop] fun t => t ^ 2

theorem not_followsSurface_volumePower {p : ℝ} (hp : p = 2 / 3 ∨ p = 1) :
    ¬ FollowsSurface (volumePower p) := by
  intro h
  have h1 := (h 1 ![8, 1, 1] (fun j => by simp)
    (fun j => by fin_cases j <;> simp)).tendsto_div_nhds_zero
  have h2 : ∀ᶠ t : ℝ in atTop, (volumePower p (box (t • (1 : Fin 3 → ℝ))) * wallArea ![8, 1, 1] -
      volumePower p (box (t • ![8, 1, 1])) * wallArea 1) / t ^ 2 ∉ Metric.ball 0 1 := by
    filter_upwards [eventually_ge_atTop 1] with t ht
    have h0 : 0 < t := by linarith
    rw [volumePower_box (fun j => by simpa using h0.le),
      volumePower_box (fun j => by fin_cases j <;> simp <;> positivity)]
    simp only [wallArea, Pi.smul_apply, Pi.one_apply, smul_eq_mul, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, mem_ball_zero_iff, Real.norm_eq_abs, not_lt]
    rcases hp with rfl | rfl
    · have h3 : (t * 1 * (t * 1) * (t * 1)) ^ (2 / 3 : ℝ) = t ^ 2 := by
        rw [show t * 1 * (t * 1) * (t * 1) = t ^ (3 : ℝ) by norm_num; ring,
          ← Real.rpow_mul h0.le]
        norm_num
      have h4 : (t * 8 * (t * 1) * (t * 1)) ^ (2 / 3 : ℝ) = 4 * t ^ 2 := by
        rw [show t * 8 * (t * 1) * (t * 1) = (2 * t) ^ (3 : ℝ) by norm_num; ring,
          ← Real.rpow_mul (by positivity)]
        norm_num
        ring
      rw [h3, h4]
      field_simp
      norm_num
    · rw [Real.rpow_one, Real.rpow_one, le_abs]
      right
      rw [← neg_div, le_div_iff₀ (by positivity)]
      nlinarith [pow_pos h0 2, mul_le_mul_of_nonneg_left ht (pow_pos h0 2).le]
  have h3 := h1.eventually (Metric.ball_mem_nhds 0 one_pos)
  obtain ⟨t, h4, h5⟩ := (h2.and h3).exists
  exact h4 h5

theorem volume_breaks_only_wall_bound :
    IsBlockEntropy (volumePower 1) ∧ ShareLittleApart (volumePower 1) ∧
      SameInAllDirections (volumePower 1) ∧ (∀ ε C, ¬ WallBounded (volumePower 1) ε C) ∧
        ¬ FollowsSurface (volumePower 1) := by
  have h1 := volumePower_isBlockEntropy zero_le_one le_rfl
  have h2 := not_followsSurface_volumePower (Or.inr rfl)
  exact ⟨h1, volume_shareLittleApart, volumePower_sameInAllDirections 1, fun ε C h =>
    h2 fun L M hL hM => large_boxes_follow_surface h1 h volume_shareLittleApart
      (volumePower_sameInAllDirections 1) hL hM, h2⟩

theorem volume_power_breaks_only_shared_information {ε : ℝ} (hε : 0 < ε) :
    IsBlockEntropy (volumePower (2 / 3)) ∧ WallBounded (volumePower (2 / 3)) ε 1 ∧
      SameInAllDirections (volumePower (2 / 3)) ∧ ¬ ShareLittleApart (volumePower (2 / 3)) ∧
        ¬ FollowsSurface (volumePower (2 / 3)) := by
  have h1 := volumePower_isBlockEntropy (p := 2 / 3) (by norm_num) (by norm_num)
  have h2 := not_followsSurface_volumePower (Or.inl rfl)
  exact ⟨h1, volumePower_wallBounded hε, volumePower_sameInAllDirections _, fun h =>
    h2 fun L M hL hM => large_boxes_follow_surface h1 (volumePower_wallBounded hε) h
      (volumePower_sameInAllDirections _) hL hM, h2⟩

theorem one_direction_breaks_only_equal_directions {ε : ℝ} (hε : 0 < ε) :
    let s := cutPairs (EuclideanSpace.single 0 ε)
    IsBlockEntropy s ∧ WallBounded s ε ε ∧ ShareLittleApart s ∧ ¬ SameInAllDirections s ∧
      ¬ FollowsSurface s := by
  intro s
  have h1 : IsBlockEntropy s := cutPairs_isBlockEntropy _
  have hbox {L : Fin 3 → ℝ} (hL : ∀ j, ε ≤ L j) : s (box L) = 2 * (ε * L 1 * L 2) := by
    have h0 (j : Fin 3) : 0 ≤ L j := hε.le.trans (hL j)
    simp only [s]
    rw [cutPairs_box hε, Fin.prod_univ_three]
    simp [h0, hL, hε.le]
  have h2 : WallBounded s ε ε := fun L hL => by
    have h3 := hε.trans_le (hL 0)
    have h4 := hε.trans_le (hL 1)
    have h5 := hε.trans_le (hL 2)
    rw [hbox hL, wallArea]
    have h6 : 0 ≤ ε * (2 * (L 0 * L 2 + L 0 * L 1)) := by positivity
    linarith
  have h3 : ShareLittleApart s := by
    rintro X hX Y hY ⟨d, hd, hXY⟩
    refine (isLittleO_zero _ _).congr' ?_ .rfl
    filter_upwards [eventually_gt_atTop 0, eventually_gt_atTop (ε / d)] with t ht ht'
    simp only [s]
    rw [grown_union, cutPairs_union (grown_mem_blocks ht hX) (grown_mem_blocks ht hY),
      sub_self]
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    change _ < ‖t • x - t • y‖
    rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos ht]
    refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_left (hXY x hx y hy) ht.le)
    simpa [abs_of_pos hε] using (div_lt_iff₀ hd).mp ht'
  have h4 : ¬ FollowsSurface s := fun h => by
    have h5 := (h 1 ![8, 1, 1] (fun j => by simp)
      (fun j => by fin_cases j <;> simp)).tendsto_div_nhds_zero
    have h6 : ∀ᶠ t : ℝ in atTop, (s (box (t • (1 : Fin 3 → ℝ))) * wallArea ![8, 1, 1] -
        s (box (t • ![8, 1, 1])) * wallArea 1) / t ^ 2 = 56 * ε := by
      filter_upwards [eventually_ge_atTop ε] with t ht
      have h0 : 0 < t := hε.trans_le ht
      rw [hbox (fun j => by simpa using ht),
        hbox (fun j => by fin_cases j <;> simp <;> linarith)]
      simp only [wallArea, Pi.smul_apply, Pi.one_apply, smul_eq_mul, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val]
      field_simp
      norm_num
    have h7 := tendsto_nhds_unique (h5.congr' h6) tendsto_const_nhds
    linarith
  exact ⟨h1, h2, h3, fun h => h4 fun L M hL hM => large_boxes_follow_surface h1 h2 h3 h hL hM, h4⟩

assert_pure_kernel neighbourPairs_meets_all
assert_pure_kernel volume_breaks_only_wall_bound
assert_pure_kernel volume_power_breaks_only_shared_information
assert_pure_kernel one_direction_breaks_only_equal_directions

end PhysProof.Gravity.BoxEntropyExamples
