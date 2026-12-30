import PhysProof.Physics.Gravity.LargeBoxEntropy

/-! No Edge or Corner Entropy — If facing boxes share nothing and entropy obeys the quantum rules everywhere alike, all assumed, a box's edges and corners add nothing; a growth limit on large boxes alone also removes the volume term. -/

open Set Filter Topology PhysProof.Gravity.CellEntropyBound PhysProof.Gravity.BoxEntropy
  PhysProof.Gravity.LargeBoxEntropy

noncomputable section

namespace PhysProof.Gravity.BoxEntropyNoEdges

def low (i j : Fin 3) (y z : ℝ) : Fin 3 → ℝ := fun m => if m = i then 0 else if m = j then y else z

def high (i j : Fin 3) (l y z : ℝ) : Fin 3 → ℝ :=
  fun m => if m = i then l else if m = j then y else z

def beam (i j : Fin 3) (l y y' z z' : ℝ) : Set Space := cuboid (low i j y z) (high i j l y' z')

theorem beam_mem_blocks (i j : Fin 3) (l y y' z z' : ℝ) : beam i j l y y' z z' ∈ blocks :=
  cuboid_mem_blocks _ _

theorem mem_beam {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) {l y y' z z' : ℝ}
    {x : Space} : x ∈ beam i j l y y' z z' ↔
      (0 ≤ x i ∧ x i < l) ∧ (y ≤ x j ∧ x j < y') ∧ (z ≤ x k ∧ x k < z') := by
  have hall : ∀ m : Fin 3, m = i ∨ m = j ∨ m = k := by omega
  constructor
  · intro h
    have h1 := h i
    have h2 := h j
    have h3 := h k
    simp only [low, high, ite_true, hij.symm, hik.symm, hjk.symm, ite_false] at h1 h2 h3
    exact ⟨h1, h2, h3⟩
  · rintro ⟨h1, h2, h3⟩ m
    rcases hall m with rfl | rfl | rfl
    · simpa [low, high] using h1
    · simpa [low, high, hij.symm] using h2
    · simpa [low, high, hik.symm, hjk.symm] using h3

section

variable {s : Set Space → ℝ}

theorem entropy_beam (hs : IsBlockEntropy s) (i j : Fin 3) (l y y' z z' : ℝ) :
    s (beam i j l y y' z z') = s (box (high i j l (y' - y) (z' - z))) := by
  rw [beam, ← shifted_box, hs.shift _ (box _) (cuboid_mem_blocks 0 _)]
  congr 2
  funext m
  simp only [Pi.sub_apply, low, high]
  split_ifs <;> ring

theorem entropy_two_beams (hs : IsBlockEntropy s) (hn : ShareNothingAcross s) {i j k : Fin 3}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) {l w : ℝ} (hl : 0 < l) (hw : 0 < w) (z : ℝ) :
    s (beam i j l 0 w z (z + w) ∪ beam i j l (2 * w) (3 * w) z (z + w)) =
      2 * s (box (high i j l w w)) := by
  have hall : ∀ m : Fin 3, m = i ∨ m = j ∨ m = k := by omega
  let L : Fin 3 → ℝ := fun m => if m = i then l else w
  have hsl (u v : ℝ) (x : Space) : x ∈ slab L j (Ico u v) ↔
      (0 ≤ x i ∧ x i < l) ∧ (u ≤ x j ∧ x j < v) ∧ (0 ≤ x k ∧ x k < w) := by
    constructor
    · rintro ⟨h1, h2⟩
      have h3 := h2 i hij
      have h4 := h2 k hjk.symm
      simp only [L, ite_true, hik.symm, ite_false] at h3 h4
      exact ⟨h3, h1, h4⟩
    · rintro ⟨h1, h2, h3⟩
      refine ⟨h2, fun m hm => ?_⟩
      rcases hall m with rfl | rfl | rfl
      · simpa [L] using h1
      · exact absurd rfl hm
      · simpa [L, hik.symm] using h3
  have hb := slab_mem_blocks L j
  have hsh (u v : ℝ) : (· + (EuclideanSpace.single k z : Space)) '' slab L j (Ico u v) =
      beam i j l u v z (z + w) := by
    ext x
    rw [mem_beam hij hik hjk]
    constructor
    · rintro ⟨y, hy, rfl⟩
      rw [hsl] at hy
      simp [hik, hjk] at hy ⊢
      exact ⟨hy.1, hy.2.1, hy.2.2.1, by linarith [hy.2.2.2]⟩
    · intro hx
      refine ⟨x - EuclideanSpace.single k z, (hsl _ _ _).mpr ?_, by simp⟩
      simp [hik, hjk] at hx ⊢
      exact ⟨hx.1, hx.2.1, hx.2.2.1, by linarith [hx.2.2.2]⟩
  have h1 := hn L j 0 w (2 * w) (3 * w) (fun m _ => by simp only [L]; split_ifs <;> assumption)
    hw (by linarith) (by linarith)
  rw [shared, slab_union, ← hs.shift (EuclideanSpace.single k z) _ (hb 0 w),
    ← hs.shift (EuclideanSpace.single k z) _ (hb (2 * w) (3 * w)),
    ← hs.shift (EuclideanSpace.single k z) _ (union_mem_blocks (hb 0 w) (hb (2 * w) (3 * w))),
    image_union, hsh, hsh, entropy_beam hs, entropy_beam hs, show 3 * w - 2 * w = w by ring,
    sub_zero, add_sub_cancel_left] at h1
  linarith

theorem two_loops (hs : IsBlockEntropy s) (hn : ShareNothingAcross s) {i j k : Fin 3}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) {l w : ℝ} (hl : 0 < l) (hw : 0 < w) :
    6 * s (box (high i j l w w)) ≤
      3 * s (box (high i j l (3 * w) w)) + 2 * s (box (high i j l w (5 * w))) := by
  set H1 := beam i j l 0 (3 * w) 0 w with hH1
  set H2 := beam i j l 0 (3 * w) (4 * w) (4 * w + w) with hH2
  set H3 := beam i j l 0 (3 * w) (2 * w) (2 * w + w) with hH3
  set V1 := beam i j l 0 w 0 (5 * w) with hV1
  set V2 := beam i j l (2 * w) (3 * w) 0 (5 * w) with hV2
  have b := beam_mem_blocks i j l
  have bu := @union_mem_blocks
  have e1 : H1 ∩ V1 = beam i j l 0 w 0 w := by
    ext x
    simp only [hH1, hV1, mem_inter_iff, mem_beam hij hik hjk]
    constructor
    · rintro ⟨⟨a, b, c⟩, ⟨a', b', c'⟩⟩
      exact ⟨a, b', c⟩
    · rintro ⟨a, b, c⟩
      exact ⟨⟨a, ⟨b.1, by linarith⟩, c⟩, a, b, c.1, by linarith⟩
  have e2 : (H1 ∪ V1) ∩ V2 = beam i j l (2 * w) (3 * w) 0 w := by
    ext x
    simp only [hH1, hV1, hV2, mem_inter_iff, mem_union, mem_beam hij hik hjk]
    constructor
    · rintro ⟨⟨a, b, c⟩ | ⟨a, b, c⟩, ⟨a', b', c'⟩⟩
      · exact ⟨a, b', c⟩
      · linarith
    · rintro ⟨a, b, c⟩
      exact ⟨Or.inl ⟨a, ⟨by linarith, by linarith⟩, c⟩, a, b, c.1, by linarith⟩
  have e3 : (H1 ∪ V1 ∪ V2) ∩ H2 = beam i j l 0 w (4 * w) (4 * w + w) ∪
      beam i j l (2 * w) (3 * w) (4 * w) (4 * w + w) := by
    ext x
    simp only [hH1, hV1, hV2, hH2, mem_inter_iff, mem_union, mem_beam hij hik hjk]
    constructor
    · rintro ⟨(⟨a, b, c⟩ | ⟨a, b, c⟩) | ⟨a, b, c⟩, ⟨a', b', c'⟩⟩
      · linarith
      · exact Or.inl ⟨a, b, c'⟩
      · exact Or.inr ⟨a, b, c'⟩
    · rintro (⟨a, b, c⟩ | ⟨a, b, c⟩)
      · exact ⟨Or.inl (Or.inr ⟨a, b, by linarith, by linarith⟩), a, ⟨b.1, by linarith⟩, c⟩
      · exact ⟨Or.inr ⟨a, b, by linarith, by linarith⟩, a, ⟨by linarith, b.2⟩, c⟩
  have e4 : (H1 ∪ V1 ∪ V2 ∪ H2) ∩ H3 = beam i j l 0 w (2 * w) (2 * w + w) ∪
      beam i j l (2 * w) (3 * w) (2 * w) (2 * w + w) := by
    ext x
    simp only [hH1, hV1, hV2, hH2, hH3, mem_inter_iff, mem_union, mem_beam hij hik hjk]
    constructor
    · rintro ⟨((⟨a, b, c⟩ | ⟨a, b, c⟩) | ⟨a, b, c⟩) | ⟨a, b, c⟩, ⟨a', b', c'⟩⟩
      · linarith
      · exact Or.inl ⟨a, b, c'⟩
      · exact Or.inr ⟨a, b, c'⟩
      · linarith
    · rintro (⟨a, b, c⟩ | ⟨a, b, c⟩)
      · exact ⟨Or.inl (Or.inl (Or.inr ⟨a, b, by linarith, by linarith⟩)), a, ⟨b.1, by linarith⟩, c⟩
      · exact ⟨Or.inl (Or.inr ⟨a, b, by linarith, by linarith⟩), a, ⟨by linarith, b.2⟩, c⟩
  have t1 := hs.strongSubadditive H1 (b _ _ _ _) V1 (b _ _ _ _)
  have t2 := hs.strongSubadditive (H1 ∪ V1) (bu (b _ _ _ _) (b _ _ _ _)) V2 (b _ _ _ _)
  have t3 := hs.strongSubadditive (H1 ∪ V1 ∪ V2) (bu (bu (b _ _ _ _) (b _ _ _ _)) (b _ _ _ _)) H2
    (b _ _ _ _)
  have t4 := hs.strongSubadditive (H1 ∪ V1 ∪ V2 ∪ H2)
    (bu (bu (bu (b _ _ _ _) (b _ _ _ _)) (b _ _ _ _)) (b _ _ _ _)) H3 (b _ _ _ _)
  have t5 := hs.nonneg (H1 ∪ V1 ∪ V2 ∪ H2 ∪ H3)
    (bu (bu (bu (bu (b _ _ _ _) (b _ _ _ _)) (b _ _ _ _)) (b _ _ _ _)) (b _ _ _ _))
  rw [e1] at t1
  rw [e2] at t2
  rw [e3, entropy_two_beams hs hn hij hik hjk hl hw] at t3
  rw [e4, entropy_two_beams hs hn hij hik hjk hl hw] at t4
  simp only [hH1, hH2, hH3, hV1, hV2] at t1 t2 t3 t4 t5
  simp only [entropy_beam hs, sub_zero, add_sub_cancel_left, show 3 * w - 2 * w = w by ring]
    at t1 t2 t3 t4
  linarith

theorem nonneg_at_zero {p q r : ℝ} (h : ∀ t, 0 < t → 0 ≤ p * t ^ 2 + q * t + r) : 0 ≤ r := by
  have hp : Continuous fun t : ℝ => p * t ^ 2 + q * t + r := by fun_prop
  have h1 := hp.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (a := (0 : ℝ)) (s := Ioi 0))
  have h2 := ge_of_tendsto h1 (by filter_upwards [self_mem_nhdsWithin] with t ht using h t ht)
  simpa using h2

theorem thin_beam_eq_zero (hs : IsBlockEntropy s) (hn : ShareNothingAcross s) {i j k : Fin 3}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) {l a b d r : ℝ} (hl : 0 < l)
    (h : ∀ y z, 0 < y → 0 < z → s (box (high i j l y z)) = a * (y * z) + b * y + d * z + r) :
    r = 0 := by
  refine le_antisymm (neg_nonneg.mp (nonneg_at_zero (p := 13 * a) (q := 5 * b + 7 * d)
    fun w hw => ?_)) (nonneg_at_zero (p := a) (q := b + d) fun w hw => ?_)
  · have h1 := two_loops hs hn hij hik hjk hl hw
    rw [h w w hw hw, h (3 * w) w (by positivity) hw, h w (5 * w) hw (by positivity)] at h1
    linarith
  · have h1 := hs.nonneg _ (cuboid_mem_blocks 0 (high i j l w w))
    change 0 ≤ s (box _) at h1
    rw [h w w hw hw] at h1
    linarith

theorem no_edges_no_corners (hs : IsBlockEntropy s) (hn : ShareNothingAcross s) :
    ∃ (v : ℝ) (a : Fin 3 → ℝ), ∀ L : Fin 3 → ℝ, (∀ j, 0 < L j) →
      s (box L) = v * (L 0 * L 1 * L 2) + (a 0 * (L 1 * L 2) + a 1 * (L 0 * L 2) +
        a 2 * (L 0 * L 1)) := by
  obtain ⟨v, a, e, c, h⟩ := entropy_box_eq hs hn
  have hpos (i j : Fin 3) {l y z : ℝ} (h1 : 0 < l) (h2 : 0 < y) (h3 : 0 < z) :
      ∀ m, 0 < high i j l y z m := fun m => by
    simp only [high]
    split_ifs <;> assumption
  have hz (i : Fin 3) {l : ℝ} (hl : 0 < l) : c + e i * l = 0 := by
    fin_cases i
    · refine thin_beam_eq_zero hs hn (i := 0) (j := 1) (k := 2) (by decide) (by decide) (by decide)
        (a := v * l + a 0) (b := a 2 * l + e 1) (d := a 1 * l + e 2) hl fun y z hy hz => ?_
      rw [h _ (hpos 0 1 hl hy hz)]
      simp [high]
      ring
    · refine thin_beam_eq_zero hs hn (i := 1) (j := 0) (k := 2) (by decide) (by decide) (by decide)
        (a := v * l + a 1) (b := a 2 * l + e 0) (d := a 0 * l + e 2) hl fun y z hy hz => ?_
      rw [h _ (hpos 1 0 hl hy hz)]
      simp [high]
      ring
    · refine thin_beam_eq_zero hs hn (i := 2) (j := 0) (k := 1) (by decide) (by decide) (by decide)
        (a := v * l + a 2) (b := a 1 * l + e 0) (d := a 0 * l + e 1) hl fun y z hy hz => ?_
      rw [h _ (hpos 2 0 hl hy hz)]
      simp [high]
      ring
  have he (i : Fin 3) : e i = 0 := by linarith [hz i one_pos, hz i two_pos]
  have hc : c = 0 := by linarith [hz 0 one_pos, hz 0 two_pos]
  refine ⟨v, a, fun L hL => ?_⟩
  rw [h L hL, he 0, he 1, he 2, hc]
  ring

theorem volume_term_eq_zero {v A C ε : ℝ}
    (h : ∀ t, 0 < t → ε ≤ t → 0 ≤ v * t + A ∧ v * t + A ≤ C) : v = 0 := by
  by_contra hne
  have hv : 0 < |v| := abs_pos.mpr hne
  set t := max (max ε 1) ((|A| + |C| + 1) / |v|)
  have h1 := h t (lt_max_of_lt_left (lt_max_of_lt_right one_pos))
    ((le_max_left _ _).trans (le_max_left _ _))
  have h2 := (div_le_iff₀ hv).mp (le_max_right (max ε 1) ((|A| + |C| + 1) / |v|))
  change _ ≤ t * |v| at h2
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · rw [abs_of_neg hlt] at h2
    linarith [h1.1, le_abs_self A, abs_nonneg C]
  · rw [abs_of_pos hgt] at h2
    linarith [h1.2, neg_abs_le A, le_abs_self C]

theorem surface_of_wallBounded (hs : IsBlockEntropy s) (hn : ShareNothingAcross s) {ε C : ℝ}
    (hw : WallBounded s ε C) : ∃ a : Fin 3 → ℝ, (∀ i, 0 ≤ a i) ∧
      ∀ L : Fin 3 → ℝ, (∀ j, 0 < L j) →
        s (box L) = a 0 * (L 1 * L 2) + a 1 * (L 0 * L 2) + a 2 * (L 0 * L 1) := by
  obtain ⟨v, a, h⟩ := no_edges_no_corners hs hn
  have hv : v = 0 := volume_term_eq_zero (A := a 0 + a 1 + a 2) (C := 6 * C) (ε := ε)
    fun t ht ht' => by
      have h1 := hw (fun _ => t) fun _ => ht'
      have h2 := hs.nonneg _ (cuboid_mem_blocks 0 fun _ => t)
      change 0 ≤ s (box _) at h2
      rw [h _ fun _ => ht] at h1 h2
      simp only [wallArea] at h1
      have h3 : 0 < t ^ 2 := by positivity
      exact ⟨(mul_nonneg_iff_of_pos_left h3).mp (by linarith),
        le_of_mul_le_mul_left (a := t ^ 2) (by linarith) h3⟩
  refine entropy_box_eq_surface hs hn (C := |a 0| + |a 1| + |a 2|) fun L hL => ?_
  rw [h L hL, hv, wallArea]
  have h0 : 0 < L 1 * L 2 := mul_pos (hL 1) (hL 2)
  have h1 : 0 < L 0 * L 2 := mul_pos (hL 0) (hL 2)
  have h2 : 0 < L 0 * L 1 := mul_pos (hL 0) (hL 1)
  have k0 := mul_le_mul_of_nonneg_right (le_abs_self (a 0)) h0.le
  have k1 := mul_le_mul_of_nonneg_right (le_abs_self (a 1)) h1.le
  have k2 := mul_le_mul_of_nonneg_right (le_abs_self (a 2)) h2.le
  have m (i : Fin 3) : 0 ≤ |a i| * (L 1 * L 2) ∧ 0 ≤ |a i| * (L 0 * L 2) ∧
      0 ≤ |a i| * (L 0 * L 1) := ⟨by positivity, by positivity, by positivity⟩
  linarith [m 0, m 1, m 2, (m 0).1, (m 0).2.1, (m 0).2.2, (m 1).1, (m 1).2.1, (m 1).2.2,
    (m 2).1, (m 2).2.1, (m 2).2.2]

theorem wallArea_of_wallBounded (hs : IsBlockEntropy s) (hn : ShareNothingAcross s)
    (ht : SameInAllDirections s) {ε C : ℝ} (hw : WallBounded s ε C) :
    ∃ k, 0 ≤ k ∧ ∀ L : Fin 3 → ℝ, (∀ j, 0 < L j) → s (box L) = k * wallArea L := by
  obtain ⟨a, ha, h⟩ := surface_of_wallBounded hs hn hw
  refine entropy_box_eq_wallArea hs hn ht (C := a 0 + a 1 + a 2) fun L hL => ?_
  rw [h L hL, wallArea]
  have h0 : 0 < L 1 * L 2 := mul_pos (hL 1) (hL 2)
  have h1 : 0 < L 0 * L 2 := mul_pos (hL 0) (hL 2)
  have h2 : 0 < L 0 * L 1 := mul_pos (hL 0) (hL 1)
  have m (i : Fin 3) := And.intro (mul_nonneg (ha i) h0.le)
    (And.intro (mul_nonneg (ha i) h1.le) (mul_nonneg (ha i) h2.le))
  linarith [(m 0).1, (m 0).2.1, (m 0).2.2, (m 1).1, (m 1).2.1, (m 1).2.2,
    (m 2).1, (m 2).2.1, (m 2).2.2]

end

assert_no_sorry wallArea_of_wallBounded
assert_pure_kernel no_edges_no_corners
assert_pure_kernel surface_of_wallBounded
assert_pure_kernel wallArea_of_wallBounded

end PhysProof.Gravity.BoxEntropyNoEdges
