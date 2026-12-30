import PhysProof.Physics.Gravity.BoxEntropy
import PhysProof.Physics.Gravity.CellEntropyLimitedFrames

/-! Entropy of Large Boxes Follows Their Surface — If cells hold bounded entropy in every frame, quantum rules hold, directions are alike and enlarged facing boxes share little, all assumed, large boxes' entropies compare like surfaces. -/

open Set Filter Topology Asymptotics PhysProof.Gravity.CellEntropyBound
  PhysProof.Gravity.CellEntropyLimitedFrames PhysProof.Gravity.BoxEntropy
open scoped ENNReal

noncomputable section

namespace PhysProof.Gravity.LargeBoxEntropy

def grown (t : ℝ) (X : Set Space) : Set Space := (fun x => t • x) '' X

theorem grown_union (t : ℝ) (X Y : Set Space) : grown t (X ∪ Y) = grown t X ∪ grown t Y :=
  image_union _ _ _

theorem grown_inter {t : ℝ} (ht : 0 < t) (X Y : Set Space) :
    grown t (X ∩ Y) = grown t X ∩ grown t Y :=
  image_inter fun _ _ h => smul_right_injective Space ht.ne' h

theorem grown_cuboid {t : ℝ} (ht : 0 < t) (a b : Fin 3 → ℝ) :
    grown t (cuboid a b) = cuboid (t • a) (t • b) := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩ j
    exact ⟨mul_le_mul_of_nonneg_left (hy j).1 ht.le, mul_lt_mul_of_pos_left (hy j).2 ht⟩
  · intro hx
    refine ⟨t⁻¹ • x, fun j => ?_, smul_inv_smul₀ ht.ne' x⟩
    have h1 : t * a j ≤ x j := (hx j).1
    have h2 : x j < t * b j := (hx j).2
    simp only [PiLp.smul_apply, smul_eq_mul]
    exact ⟨(le_inv_mul_iff₀ ht).mpr h1, (inv_mul_lt_iff₀ ht).mpr h2⟩

theorem grown_box {t : ℝ} (ht : 0 < t) (L : Fin 3 → ℝ) : grown t (box L) = box (t • L) := by
  rw [box, grown_cuboid ht, smul_zero, box]

theorem grown_mem_blocks {t : ℝ} (ht : 0 < t) {X : Set Space} (hX : X ∈ blocks) :
    grown t X ∈ blocks := by
  classical
  obtain ⟨F, rfl⟩ := hX
  refine ⟨F.image fun p => (t • p.1, t • p.2), ?_⟩
  rw [grown, image_iUnion₂, Finset.set_biUnion_finset_image]
  exact iUnion₂_congr fun p _ => grown_cuboid ht p.1 p.2

theorem grown_shift (t : ℝ) (a : Space) (X : Set Space) :
    grown t ((· + a) '' X) = (· + t • a) '' grown t X := by
  simp only [grown, image_image, smul_add]

theorem grown_slab {t : ℝ} (ht : 0 < t) (L : Fin 3 → ℝ) (i : Fin 3) (u v : ℝ) :
    grown t (slab L i (Ico u v)) = slab (t • L) i (Ico (t * u) (t * v)) := by
  rw [slab_Ico, slab_Ico, grown_cuboid ht]
  congr 1 <;> ext j <;> by_cases hj : j = i <;> simp [hj]

def ShareLittleAcross (s : Set Space → ℝ) : Prop :=
  ∀ (L : Fin 3 → ℝ) (i : Fin 3) (u v u' v' : ℝ), (∀ j ≠ i, 0 < L j) → u < v → v < u' → u' < v' →
    (fun t : ℝ => shared s (t • L) i (t * u) (t * v) (t * u') (t * v')) =o[atTop] fun t => t ^ 2

def WallBounded (s : Set Space → ℝ) (ε C : ℝ) : Prop :=
  ∀ L : Fin 3 → ℝ, (∀ j, ε ≤ L j) → s (box L) ≤ C * wallArea L

section

variable {s : Set Space → ℝ} {ε C : ℝ}

theorem empty_mem_blocks : (∅ : Set Space) ∈ blocks := ⟨∅, by simp⟩

theorem shifted_box (a b : Fin 3 → ℝ) :
    (· + (WithLp.toLp 2 a : Space)) '' box (b - a) = cuboid a b := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩ j
    have h1 : 0 ≤ y j := (hy j).1
    have h2 : y j < b j - a j := (hy j).2
    simp only [PiLp.add_apply]
    constructor <;> linarith
  · intro hx
    refine ⟨x - WithLp.toLp 2 a, fun j => ?_, by simp⟩
    have h1 := hx j
    simp only [PiLp.sub_apply, Pi.zero_apply, Pi.sub_apply]
    constructor <;> linarith

theorem wallArea_smul (t : ℝ) (L : Fin 3 → ℝ) : wallArea (t • L) = t ^ 2 * wallArea L := by
  simp only [wallArea, Pi.smul_apply, smul_eq_mul]
  ring

theorem eventually_le_smul {L : Fin 3 → ℝ} (hL : ∀ j, 0 < L j) (ε : ℝ) :
    ∀ᶠ t : ℝ in atTop, ∀ j, ε ≤ (t • L) j := by
  refine eventually_all.mpr fun j => ?_
  filter_upwards [eventually_ge_atTop (ε / L j)] with t ht
  exact (div_le_iff₀ (hL j)).mp ht

theorem exists_growth_bound (hs : IsBlockEntropy s) (hw : WallBounded s ε C) {X : Set Space}
    (hX : X ∈ blocks) : ∃ K, ∀ᶠ t : ℝ in atTop, s (grown t X) ≤ K * t ^ 2 := by
  classical
  have h0 : ∃ K, ∀ᶠ t : ℝ in atTop, s (grown t ∅) ≤ K * t ^ 2 := by
    refine ⟨s ∅, ?_⟩
    filter_upwards [eventually_ge_atTop 1] with t ht
    rw [grown, image_empty]
    have h1 := hs.nonneg ∅ empty_mem_blocks
    have h2 : 1 ≤ t ^ 2 := one_le_pow₀ ht
    nlinarith
  obtain ⟨F, rfl⟩ := hX
  induction F using Finset.induction_on with
  | empty => simpa using h0
  | insert p F _ ih =>
    obtain ⟨K, hK⟩ := ih
    have h1 : ∃ K, ∀ᶠ t : ℝ in atTop, s (grown t (cuboid p.1 p.2)) ≤ K * t ^ 2 := by
      by_cases hp : ∀ j, p.1 j < p.2 j
      · refine ⟨C * wallArea (p.2 - p.1), ?_⟩
        filter_upwards [eventually_gt_atTop 0,
          eventually_le_smul (L := p.2 - p.1) (fun j => sub_pos.mpr (hp j)) ε] with t ht h2
        have h3 := hw _ h2
        rw [wallArea_smul] at h3
        rw [grown_cuboid ht, ← shifted_box, hs.shift _ (box _) (cuboid_mem_blocks _ _),
          ← smul_sub]
        linarith
      · have h2 : cuboid p.1 p.2 = ∅ := by
          push Not at hp
          obtain ⟨j, hj⟩ := hp
          refine eq_empty_of_forall_notMem fun x hx => ?_
          linarith [(hx j).1, (hx j).2]
        rw [h2]
        exact h0
    obtain ⟨K', hK'⟩ := h1
    refine ⟨K' + K, ?_⟩
    filter_upwards [hK, hK', eventually_gt_atTop 0] with t h2 h3 ht
    have hb1 := grown_mem_blocks ht (cuboid_mem_blocks p.1 p.2)
    have hb2 := grown_mem_blocks ht (X := ⋃ q ∈ F, cuboid q.1 q.2) ⟨F, rfl⟩
    have h4 := hs.strongSubadditive _ hb1 _ hb2
    have h5 := hs.nonneg _ (inter_mem_blocks hb1 hb2)
    rw [Finset.set_biUnion_insert, grown_union]
    linarith

def perSquare (s : Set Space → ℝ) (X : Set Space) (t : ℝ) : ℝ := s (grown t X) / t ^ 2

def largeScale (s : Set Space → ℝ) (ω : Ultrafilter ℝ) (X : Set Space) : ℝ :=
  limUnder (ω : Filter ℝ) (perSquare s X)

theorem tendsto_largeScale (hs : IsBlockEntropy s) (hw : WallBounded s ε C) {ω : Ultrafilter ℝ}
    (hω : (ω : Filter ℝ) ≤ atTop) {X : Set Space} (hX : X ∈ blocks) :
    Tendsto (perSquare s X) ω (𝓝 (largeScale s ω X)) := by
  obtain ⟨K, hK⟩ := exists_growth_bound hs hw hX
  have h1 : ∀ᶠ t in (ω : Filter ℝ), perSquare s X t ∈ Icc 0 K := by
    filter_upwards [hω hK, hω (eventually_gt_atTop 0)] with t h2 ht
    have h3 : 0 < t ^ 2 := by positivity
    exact ⟨div_nonneg (hs.nonneg _ (grown_mem_blocks ht hX)) h3.le, (div_le_iff₀ h3).mpr h2⟩
  obtain ⟨l, -, hl⟩ := isCompact_Icc.ultrafilter_le_nhds' (ω.map (perSquare s X)) h1
  exact tendsto_nhds_limUnder ⟨l, hl⟩

theorem isBlockEntropy_largeScale (hs : IsBlockEntropy s) (hw : WallBounded s ε C)
    {ω : Ultrafilter ℝ} (hω : (ω : Filter ℝ) ≤ atTop) : IsBlockEntropy (largeScale s ω) where
  nonneg X hX := by
    refine ge_of_tendsto (tendsto_largeScale hs hw hω hX) ?_
    filter_upwards [hω (eventually_gt_atTop 0)] with t ht
    exact div_nonneg (hs.nonneg _ (grown_mem_blocks ht hX)) (sq_nonneg t)
  strongSubadditive X hX Y hY := by
    refine le_of_tendsto_of_tendsto
      ((tendsto_largeScale hs hw hω (union_mem_blocks hX hY)).add
        (tendsto_largeScale hs hw hω (inter_mem_blocks hX hY)))
      ((tendsto_largeScale hs hw hω hX).add (tendsto_largeScale hs hw hω hY)) ?_
    filter_upwards [hω (eventually_gt_atTop 0)] with t ht
    rw [perSquare, perSquare, perSquare, perSquare, ← add_div, ← add_div, grown_union,
      grown_inter ht]
    exact div_le_div_of_nonneg_right
      (hs.strongSubadditive _ (grown_mem_blocks ht hX) _ (grown_mem_blocks ht hY)) (sq_nonneg t)
  triangle X hX Y hY hXY := by
    refine le_of_tendsto_of_tendsto (tendsto_largeScale hs hw hω hX)
      ((tendsto_largeScale hs hw hω (union_mem_blocks hX hY)).add
        (tendsto_largeScale hs hw hω hY)) ?_
    filter_upwards [hω (eventually_gt_atTop 0)] with t ht
    rw [perSquare, perSquare, perSquare, ← add_div, grown_union]
    refine div_le_div_of_nonneg_right (hs.triangle _ (grown_mem_blocks ht hX) _
      (grown_mem_blocks ht hY) ?_) (sq_nonneg t)
    rw [disjoint_iff_inter_eq_empty, ← grown_inter ht, disjoint_iff_inter_eq_empty.mp hXY, grown,
      image_empty]
  shift a X hX := by
    have hX' : (· + a) '' X ∈ blocks := by
      obtain ⟨F, rfl⟩ := hX
      classical
      refine ⟨F.image fun p => (p.1 + WithLp.ofLp a, p.2 + WithLp.ofLp a), ?_⟩
      rw [image_iUnion₂, Finset.set_biUnion_finset_image]
      refine iUnion₂_congr fun p _ => ?_
      ext x
      constructor
      · rintro ⟨y, hy, rfl⟩ j
        have := hy j
        simp only [PiLp.add_apply, Pi.add_apply]
        constructor <;> linarith
      · intro hx
        refine ⟨x - a, fun j => ?_, by simp⟩
        have := hx j
        simp only [Pi.add_apply] at this
        simp only [PiLp.sub_apply]
        constructor <;> linarith
    refine tendsto_nhds_unique_of_eventuallyEq (tendsto_largeScale hs hw hω hX')
      (tendsto_largeScale hs hw hω hX) ?_
    filter_upwards [hω (eventually_gt_atTop 0)] with t ht
    rw [perSquare, perSquare, grown_shift, hs.shift _ _ (grown_mem_blocks ht hX)]

theorem shareNothingAcross_largeScale (hs : IsBlockEntropy s) (hw : WallBounded s ε C)
    (hl : ShareLittleAcross s) {ω : Ultrafilter ℝ} (hω : (ω : Filter ℝ) ≤ atTop) :
    ShareNothingAcross (largeScale s ω) := fun L i u v u' v' hL h h' h'' => by
  have hb := slab_mem_blocks L i
  have h1 := ((tendsto_largeScale hs hw hω (hb u v)).add
    (tendsto_largeScale hs hw hω (hb u' v'))).sub
      (tendsto_largeScale hs hw hω (union_mem_blocks (hb u v) (hb u' v')))
  have h2 := (hl L i u v u' v' hL h h' h'').tendsto_div_nhds_zero.mono_left hω
  rw [← slab_union] at h1
  refine tendsto_nhds_unique (h1.congr' ?_) h2
  filter_upwards [hω (eventually_gt_atTop 0)] with t ht
  rw [perSquare, perSquare, perSquare, ← add_div, ← sub_div, slab_union, grown_union,
    grown_slab ht, grown_slab ht, ← slab_union, shared]

theorem exists_largeScale_eq (hs : IsBlockEntropy s) (hw : WallBounded s ε C)
    (hl : ShareLittleAcross s) (ht : SameInAllDirections s) {ω : Ultrafilter ℝ}
    (hω : (ω : Filter ℝ) ≤ atTop) : ∃ k, 0 ≤ k ∧ ∀ L : Fin 3 → ℝ, (∀ j, 0 < L j) →
      largeScale s ω (box L) = k * wallArea L := by
  refine entropy_box_eq_wallArea (isBlockEntropy_largeScale hs hw hω)
    (shareNothingAcross_largeScale hs hw hl hω) (fun L σ => ?_) (C := C) fun L hL => ?_
  · refine tendsto_nhds_unique_of_eventuallyEq
      (tendsto_largeScale hs hw hω (cuboid_mem_blocks 0 (L ∘ σ)))
      (tendsto_largeScale hs hw hω (cuboid_mem_blocks 0 L)) ?_
    filter_upwards [hω (eventually_gt_atTop 0)] with t h0
    change s (grown t (box (L ∘ σ))) / t ^ 2 = s (grown t (box L)) / t ^ 2
    rw [grown_box h0, grown_box h0, ← ht (t • L) σ]
    rfl
  · refine le_of_tendsto (tendsto_largeScale hs hw hω (cuboid_mem_blocks 0 L)) ?_
    filter_upwards [hω (eventually_gt_atTop 0), hω (eventually_le_smul hL ε)] with t h0 h1
    have h2 := hw _ h1
    rw [wallArea_smul] at h2
    change s (grown t (box L)) / t ^ 2 ≤ _
    rw [grown_box h0, div_le_iff₀ (by positivity)]
    linarith

theorem large_boxes_follow_surface (hs : IsBlockEntropy s) (hw : WallBounded s ε C)
    (hl : ShareLittleAcross s) (ht : SameInAllDirections s) {L M : Fin 3 → ℝ}
    (hL : ∀ j, 0 < L j) (hM : ∀ j, 0 < M j) :
    (fun t : ℝ => s (box (t • L)) * wallArea M - s (box (t • M)) * wallArea L)
      =o[atTop] fun t => t ^ 2 := by
  refine (isLittleO_iff_tendsto' ?_).mpr (tendsto_iff_ultrafilter _ _ _ |>.mpr fun ω hω => ?_)
  · filter_upwards [eventually_gt_atTop 0] with t h0 h1
    exact absurd h1 (by positivity)
  obtain ⟨k, -, hk⟩ := exists_largeScale_eq hs hw hl ht hω
  have h1 := ((tendsto_largeScale hs hw hω (cuboid_mem_blocks 0 L)).mul_const (wallArea M)).sub
    ((tendsto_largeScale hs hw hω (cuboid_mem_blocks 0 M)).mul_const (wallArea L))
  change Tendsto _ _ (𝓝 (largeScale s ω (box L) * _ - largeScale s ω (box M) * _)) at h1
  rw [hk L hL, hk M hM, show k * wallArea L * wallArea M - k * wallArea M * wallArea L = 0 by ring]
    at h1
  refine h1.congr' ?_
  filter_upwards [hω (eventually_gt_atTop 0)] with t h0
  change s (grown t (box L)) / t ^ 2 * _ - s (grown t (box M)) / t ^ 2 * _ = _
  rw [grown_box h0, grown_box h0]
  ring

theorem relative_error_vanishes (hs : IsBlockEntropy s) (hw : WallBounded s ε C)
    (hl : ShareLittleAcross s) (ht : SameInAllDirections s) {L M : Fin 3 → ℝ}
    (hL : ∀ j, 0 < L j) (hM : ∀ j, 0 < M j) {c : ℝ} (hc : 0 < c)
    (hpos : ∀ᶠ t : ℝ in atTop, c * t ^ 2 ≤ s (box (t • M))) :
    (fun t : ℝ => s (box (t • L)) * wallArea M - s (box (t • M)) * wallArea L)
      =o[atTop] fun t => s (box (t • M)) := by
  refine (large_boxes_follow_surface hs hw hl ht hL hM).trans_isBigO (.of_bound c⁻¹ ?_)
  filter_upwards [hpos] with t h
  have h1 : c * t ^ 2 ≤ |s (box (t • M))| := h.trans (le_abs_self _)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg t)]
  exact (le_inv_mul_iff₀ hc).mpr h1

end

def atRest (S : Set (Fin 4 → ℝ) → ℝ≥0∞) (X : Set Space) : ℝ := (S (slice 0 X)).toReal

section

variable {S : Set (Fin 4 → ℝ) → ℝ≥0∞} {ε : ℝ} {S₀ : ℝ≥0∞}

theorem spacelike_of_ne {x y : Space} (h : x ≠ y) :
    Spacelike (event 0 x) (event 0 y) := by
  rw [spacelike_event_iff, sub_zero, abs_zero]
  exact norm_pos_iff.mpr (sub_ne_zero.mpr h)

theorem slice_zero_union (X Y : Set Space) : slice 0 (X ∪ Y) = slice 0 X ∪ slice 0 Y :=
  image_union _ _ _

theorem entropy_faces_le (hS : ∀ Γ, IsCellEntropyUpTo S ε S₀ Γ) (hε : 0 < ε) {L : Fin 3 → ℝ}
    (hL : ∀ j, 0 < L j) :
    S (slice 0 (box L \ room L)) ≤ wallCount L ε * S₀ := by
  let s : Finset (Σ _ : Fin 3, Fin 3 → ℕ) := Finset.univ.sigma fun i => wallCells L ε i
  have hcard : s.card ≤ wallCount L ε := by
    have h : 2 * s.card = wallCount L ε := by
      simp only [s, Finset.card_sigma, wallCells, Fintype.card_piFinset, wallCount,
        Fin.sum_univ_three, Fin.prod_univ_three]
      simp
    omega
  have hroom : (WithLp.toLp 2 fun j => L j / 2 : Space) ∈ room L := fun j => by
    have := hL j
    constructor <;> simp <;> linarith
  have hne : s.Nonempty :=
    ⟨⟨0, _⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ _, floor_mem_wallCells hε hroom 0⟩⟩
  refine (le_card_mul_of_covered (S₀ := S₀) (hS 1).subadditive hne
    (P := fun p => tile (Real.tanh 0) 0 0 0 ε p.1 p.2) ?_ ?_ ?_).trans ?_
  · rintro ⟨i, k⟩ -
    exact entropy_tile_le (hS 1) (by simp) (by simpa using hε) 0 0 i k
  · rintro _ ⟨x, -, rfl⟩ _ ⟨y, -, rfl⟩ hne
    exact spacelike_of_ne fun h => hne (by rw [h])
  · rintro _ ⟨x, ⟨hx, hx'⟩, rfl⟩
    obtain ⟨i, hi⟩ : ∃ i, x i = 0 := by
      by_contra! h
      exact hx' fun j => ⟨lt_of_le_of_ne (hx j).1 (h j).symm, (hx j).2⟩
    refine mem_iUnion₂.mpr ⟨⟨i, fun j => if j = i then 0 else ⌊x j / ε⌋₊⟩, ?_, ?_⟩
    · refine Finset.mem_sigma.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [wallCells, Fintype.mem_piFinset]
      intro j
      by_cases h : j = i
      · simp [h]
      · simp only [h, ite_false, Finset.mem_range]
        refine (Nat.floor_lt (div_nonneg (hx j).1 hε.le)).mpr ?_
        exact (div_lt_div_of_pos_right (hx j).2 hε).trans_le (Nat.le_ceil _)
    · refine ⟨by simp [event_zero], by simp [event_succ, hi], by simp [event_succ, hi],
        fun j hj => ?_⟩
      simp only [event_succ, hj, ite_false]
      exact ⟨(le_div_iff₀ hε).mp (Nat.floor_le (div_nonneg (hx j).1 hε.le)),
        (div_lt_iff₀ hε).mp (Nat.lt_floor_add_one _)⟩
  · gcongr

theorem entropy_box_le (hS : ∀ Γ, IsCellEntropyUpTo S ε S₀ Γ) (hε : 0 < ε) {L : Fin 3 → ℝ}
    (hL : ∀ j, 0 < L j) : S (slice 0 (box L)) ≤ 2 * wallCount L ε * S₀ := by
  have hsub : room L ⊆ box L := fun x hx j => ⟨(hx j).1.le, (hx j).2⟩
  have hroom : S (slice 0 (room L)) ≤ wallCount L ε * S₀ := by
    refine entropy_room_le_of_fast_frames (hS (max 1 (L 0 / ε))) hε (le_max_left _ _) hL
      (l := 0) ?_
    have h1 := (div_le_iff₀ hε).mp (le_max_right 1 (L 0 / ε))
    have h2 : 0 < max 1 (L 0 / ε) := lt_max_of_lt_left one_pos
    have h3 : 0 < max 1 (L 0 / ε) * ε := by positivity
    linarith
  have h := (hS 1).subadditive (slice 0 (room L)) (slice 0 (box L \ room L)) (by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    exact spacelike_of_ne fun h => hy.2 (h ▸ hx))
  rw [← slice_zero_union, union_sdiff_cancel hsub] at h
  refine (h.trans (add_le_add hroom (entropy_faces_le hS hε hL))).trans_eq ?_
  ring

theorem entropy_ne_top_of_isBounded (hS : ∀ Γ, IsCellEntropyUpTo S ε S₀ Γ) (hε : 0 < ε)
    (hS₀ : S₀ ≠ ⊤) {X : Set Space} (hX : Bornology.IsBounded X) : S (slice 0 X) ≠ ⊤ := by
  obtain ⟨R, hR⟩ := hX.exists_norm_le
  let s : Finset (Fin 3 → ℕ) := Fintype.piFinset fun _ => Finset.range (⌊2 * |R| / ε⌋₊ + 1)
  have hne : s.Nonempty := ⟨0, by simp [s]⟩
  have hk (k : Fin 3 → ℕ) : ∀ A ⊆ slice 0 {x : Space | ∀ j, k j * ε - |R| ≤ x j ∧
      x j < (k j + 1) * ε - |R|}, S A ≤ S₀ := by
    intro A hA
    let a : Fin 4 → ℝ := Fin.cons 0 fun j => k j * ε - |R|
    have h := (hS 1).cell_le 0 0 (by simp) a ((· - a) '' A) (by
      rintro _ ⟨e, he, rfl⟩
      obtain ⟨x, hx, rfl⟩ := hA he
      refine mem_slice_zero.mpr ⟨by simp [a, event_zero], fun j => ?_⟩
      have := hx j
      simp only [a, Pi.sub_apply, event_succ, Fin.cons_succ]
      constructor <;> linarith)
    have h0 : boostAlong 0 0 = id := by
      funext e j
      refine Fin.cases ?_ (fun j => ?_) j
      · simp [boostAlong_zero]
      · by_cases hj : j = 0
        · subst hj
          rw [boostAlong_self]
          simp
        · simp [boostAlong_other hj]
    rwa [h0, image_id, image_image, show (fun e => e - a + a) = id from
      funext fun e => sub_add_cancel e a, image_id] at h
  refine ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.natCast_ne_top s.card) hS₀)
    (le_card_mul_of_covered (hS 1).subadditive hne (fun k _ => hk k) ?_ ?_)
  · rintro _ ⟨x, -, rfl⟩ _ ⟨y, -, rfl⟩ hne
    exact spacelike_of_ne fun h => hne (by rw [h])
  · rintro _ ⟨x, hx, rfl⟩
    have h1 (j : Fin 3) : |x j| ≤ |R| :=
      ((PiLp.norm_apply_le x j).trans (hR x hx)).trans (le_abs_self R)
    refine mem_iUnion₂.mpr ⟨fun j => ⌊(x j + |R|) / ε⌋₊, ?_, x, fun j => ?_, rfl⟩
    · refine Fintype.mem_piFinset.mpr fun j => Finset.mem_range_succ_iff.mpr ?_
      refine Nat.floor_mono (div_le_div_of_nonneg_right ?_ hε.le)
      linarith [le_abs_self (x j), h1 j]
    · have h2 : 0 ≤ x j + |R| := by linarith [neg_abs_le (x j), h1 j]
      have h3 := (le_div_iff₀ hε).mp (Nat.floor_le (div_nonneg h2 hε.le))
      have h4 := (div_lt_iff₀ hε).mp (Nat.lt_floor_add_one ((x j + |R|) / ε))
      constructor <;> linarith

theorem wallBounded_atRest (hS : ∀ Γ, IsCellEntropyUpTo S ε S₀ Γ) (hε : 0 < ε) (hS₀ : S₀ ≠ ⊤) :
    WallBounded (atRest S) ε (8 / ε ^ 2 * S₀.toReal) := fun L hL => by
  have hL0 : ∀ j, 0 < L j := fun j => hε.trans_le (hL j)
  have h1 := ENNReal.toReal_mono (ENNReal.mul_ne_top (by finiteness) hS₀)
    (entropy_box_le hS hε hL0)
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofNat] at h1
  have h2 := mul_le_mul_of_nonneg_right (wallCount_le hε hL) S₀.toReal_nonneg
  refine h1.trans ?_
  calc 2 * (wallCount L ε : ℝ) * S₀.toReal = 2 * (wallCount L ε * S₀.toReal) := by ring
    _ ≤ 2 * (4 * wallArea L / ε ^ 2 * S₀.toReal) := by linarith
    _ = 8 / ε ^ 2 * S₀.toReal * wallArea L := by ring

theorem entropy_follows_surface (hε : 0 < ε) (hS₀ : S₀ ≠ ⊤)
    (hcell : ∀ Γ, IsCellEntropyUpTo S ε S₀ Γ) (hquantum : IsBlockEntropy (atRest S))
    (hshare : ShareLittleAcross (atRest S)) (hturn : SameInAllDirections (atRest S))
    {L M : Fin 3 → ℝ} (hL : ∀ j, 0 < L j) (hM : ∀ j, 0 < M j) :
    (fun t : ℝ => atRest S (box (t • L)) * wallArea M - atRest S (box (t • M)) * wallArea L)
      =o[atTop] fun t => t ^ 2 :=
  large_boxes_follow_surface hquantum (wallBounded_atRest hcell hε hS₀) hshare hturn hL hM

end

assert_no_sorry entropy_follows_surface
assert_pure_kernel large_boxes_follow_surface
assert_pure_kernel relative_error_vanishes
assert_pure_kernel entropy_box_le
assert_pure_kernel entropy_ne_top_of_isBounded
assert_pure_kernel entropy_follows_surface

end PhysProof.Gravity.LargeBoxEntropy
