import PhysProof.Physics.Gravity.BoxEntropyGrid

/-! When the Surface Factor Is Above Zero — With the quantum rules and fading sharing, both assumed, the entropy per wall area of large boxes is zero only if no block of space has any entropy. One box with some entropy forces a number above zero. -/

open Set Filter Topology Asymptotics PhysProof.Gravity.CellEntropyBound
  PhysProof.Gravity.CellEntropyLimitedFrames PhysProof.Gravity.BoxEntropy
  PhysProof.Gravity.LargeBoxEntropy PhysProof.Gravity.BoxEntropyNoEdges
  PhysProof.Gravity.OneSurfaceFactor PhysProof.Gravity.BoxEntropyGrid
open scoped ENNReal

noncomputable section

namespace PhysProof.Gravity.PositiveSurfaceFactor

section

variable {s : Set Space → ℝ} {ε σ : ℝ} {η : ℝ → ℝ}

theorem box_mono (hs : IsBlockEntropy s) {L L' : Fin 3 → ℝ} (hL : ∀ j, 0 < L j)
    (h : ∀ j, L j ≤ L' j) : s (box L) ≤ s (box L') := by
  have h1 (M : Fin 3 → ℝ) (i : Fin 3) {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
      s (box (Function.update M i x)) ≤ s (box (Function.update M i y)) := by
    rw [← slab_eq_box, ← slab_eq_box]
    exact slab_mono hs M i hx hxy
  have h2 := h1 ![0, L 1, L 2] 0 (hL 0) (h 0)
  have h3 := h1 ![L' 0, 0, L 2] 1 (hL 1) (h 1)
  have h4 := h1 ![L' 0, L' 1, 0] 2 (hL 2) (h 2)
  have u0 : ∀ x y z : ℝ, Function.update ![0, y, z] 0 x = ![x, y, z] := fun x y z => by
    ext j; fin_cases j <;> simp
  have u1 : ∀ x y z : ℝ, Function.update ![x, 0, z] 1 y = ![x, y, z] := fun x y z => by
    ext j; fin_cases j <;> simp
  have u2 : ∀ x y z : ℝ, Function.update ![x, y, 0] 2 z = ![x, y, z] := fun x y z => by
    ext j; fin_cases j <;> simp
  have e (M : Fin 3 → ℝ) : M = ![M 0, M 1, M 2] := by ext j; fin_cases j <;> rfl
  rw [u0, u0] at h2
  rw [u1, u1] at h3
  rw [u2, u2] at h4
  rw [e L, e L']
  exact h2.trans (h3.trans h4)

theorem tendsto_box (h : HasSurfaceFactor s σ) {L : Fin 3 → ℝ} (hL : ∀ j, 0 < L j) :
    Tendsto (fun t : ℝ => s (box (t • L)) / t ^ 2) atTop (𝓝 (σ * wallArea L)) := by
  have h1 := (h L hL).tendsto_div_nhds_zero.add_const (σ * wallArea L)
  rw [zero_add] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  rw [wallArea_smul]
  field_simp
  ring

theorem cube_le_of_plates (hs : IsBlockEntropy s) (hε : 0 < ε) (hf : ShareFadesAcross s ε η)
    (h : HasSurfaceFactor s σ) {w g g' M : ℝ} (hw : ε ≤ w) (hg : ε ≤ g) (hg' : ε ≤ g')
    (hM : 1 ≤ M) : s (box fun _ => w) ≤ |η g| * w ^ 2 + 2 * ((w + g) * w * |η g'|) +
      8 * σ * ((w + g) * (w + g')) * (1 + 2 * M⁻¹) := by
  have hM0 : 0 < M := by linarith
  have hw0 : 0 < w := hε.trans_le hw
  have hP : 0 < w + g := by linarith
  have hP' : 0 < w + g' := by linarith
  set α := M / (w + g) with hα
  set β := M / (w + g') with hβ
  have h1 : Tendsto (fun t : ℝ => (⌊α * t⌋₊ : ℝ) / t) atTop (𝓝 α) :=
    tendsto_nat_floor_mul_div_atTop (by positivity)
  have h2 : Tendsto (fun t : ℝ => (⌊β * t⌋₊ : ℝ) / t) atTop (𝓝 β) :=
    tendsto_nat_floor_mul_div_atTop (by positivity)
  have h3 := tendsto_box h (L := ![M, M, 1]) fun j => by fin_cases j <;> simp [hM0]
  have h4 := tendsto_box h (L := ![M, 1, M]) fun j => by fin_cases j <;> simp [hM0]
  have h5 := tendsto_box h (L := ![1, M, M]) fun j => by fin_cases j <;> simp [hM0]
  have h6 := (h1.mul h2).mul_const (s (box fun _ => w))
  have h7 := (((h1.mul h2).mul_const (|η g| * w ^ 2)).add
    (h2.mul_const (2 * (|η g'| * (M * w))))).add (((h3.const_mul 1).add (h4.const_mul 1)).add
      (h5.const_mul 2))
  have h8 := le_of_tendsto_of_tendsto h6 h7 (by
    filter_upwards [eventually_ge_atTop w] with t ht
    have ht0 : 0 < t := hw0.trans_le ht
    have hX : w ≤ M * t := ht.trans (le_mul_of_one_le_left ht0.le hM)
    have k1 := square_grid_le hs hε hf (i := 0) (j := 1) (k := 2) (by decide) (by decide)
      (by decide) (X := M * t) hw hw hg (by positivity)
    have k2 := square_grid_le hs hε hf (i := 1) (j := 0) (k := 2) (by decide) (by decide)
      (by decide) (X := M * t) (hw.trans hX) hw hg' (by positivity)
    have k3 := square_grid_le hs hε hf (i := 2) (j := 0) (k := 1) (by decide) (by decide)
      (by decide) (X := M * t) (hw.trans hX) hw hg' (by positivity)
    rw [show M * t / (w + g) = α * t by rw [hα]; ring] at k1
    rw [show M * t / (w + g') = β * t by rw [hβ]; ring] at k2 k3
    rw [show high 0 1 w w w = fun _ => w by ext j; fin_cases j <;> rfl,
      show high 0 1 w (M * t) w = high 1 0 (M * t) w w by ext j; fin_cases j <;> rfl,
      show high 0 1 w w (M * t) = high 2 0 (M * t) w w by ext j; fin_cases j <;> rfl] at k1
    have hX0 : 0 < M * t := by positivity
    have hc := (mul_comm M t).le
    have ht1 : w ≤ t * 1 := by rwa [mul_one]
    have p1 : s (box (high 1 0 (M * t) (M * t) w)) ≤ s (box (t • ![M, M, 1])) := by
      refine box_mono hs (fun j => ?_) fun j => ?_ <;> fin_cases j
      exacts [hX0, hX0, hw0, hc, hc, ht1]
    have p2 : s (box (high 1 0 (M * t) w (M * t))) ≤ s (box (t • ![1, M, M])) := by
      refine box_mono hs (fun j => ?_) fun j => ?_ <;> fin_cases j
      exacts [hw0, hX0, hX0, ht1, hc, hc]
    have p3 : s (box (high 2 0 (M * t) (M * t) w)) ≤ s (box (t • ![M, 1, M])) := by
      refine box_mono hs (fun j => ?_) fun j => ?_ <;> fin_cases j
      exacts [hX0, hw0, hX0, hc, ht1, hc]
    have p4 : s (box (high 2 0 (M * t) w (M * t))) ≤ s (box (t • ![1, M, M])) := by
      refine box_mono hs (fun j => ?_) fun j => ?_ <;> fin_cases j
      exacts [hw0, hX0, hX0, ht1, hc, hc]
    set n : ℝ := (⌊α * t⌋₊ : ℝ)
    set n' : ℝ := (⌊β * t⌋₊ : ℝ)
    have hn' : 0 ≤ n' := Nat.cast_nonneg _
    have k4 := mul_le_mul_of_nonneg_left k1 hn'
    have k5 : n * n' * s (box fun _ => w) ≤ n * n' * (|η g| * w ^ 2) +
        n' * t * (2 * (|η g'| * (M * w))) + (1 * s (box (t • ![M, M, 1])) +
          1 * s (box (t • ![M, 1, M])) + 2 * s (box (t • ![1, M, M]))) := by
      linarith
    have k6 := div_le_div_of_nonneg_right k5 (sq_nonneg t)
    refine le_trans (le_of_eq ?_) (k6.trans (le_of_eq ?_))
    · field_simp
    · field_simp)
  simp only [wallArea, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h8
  have h9 := mul_le_mul_of_nonneg_left h8
    (show 0 ≤ (w + g) * (w + g') / M ^ 2 by positivity)
  refine le_trans (le_of_eq ?_) (h9.trans (le_of_eq ?_))
  · rw [hα, hβ]
    field_simp
  · rw [hα, hβ]
    field_simp
    ring

theorem cube_le (hs : IsBlockEntropy s) (hε : 0 < ε) (hf : ShareFadesAcross s ε η)
    (h : HasSurfaceFactor s σ) {w g g' : ℝ} (hw : ε ≤ w) (hg : ε ≤ g) (hg' : ε ≤ g') :
    s (box fun _ => w) ≤ |η g| * w ^ 2 + 2 * ((w + g) * w * |η g'|) +
      8 * σ * ((w + g) * (w + g')) := by
  have h1 : Tendsto (fun M : ℝ => |η g| * w ^ 2 + 2 * ((w + g) * w * |η g'|) +
      8 * σ * ((w + g) * (w + g')) * (1 + 2 * M⁻¹)) atTop (𝓝 (|η g| * w ^ 2 +
        2 * ((w + g) * w * |η g'|) + 8 * σ * ((w + g) * (w + g')) * (1 + 2 * 0))) :=
    (((tendsto_inv_atTop_zero.const_mul 2).const_add 1).const_mul _).const_add _
  rw [mul_zero, add_zero, mul_one] at h1
  exact ge_of_tendsto h1 (by
    filter_upwards [eventually_ge_atTop 1] with M hM
      using cube_le_of_plates hs hε hf h hw hg hg' hM)

theorem cube_eq_zero (hs : IsBlockEntropy s) (hε : 0 < ε) (hf : ShareFadesAcross s ε η)
    (hη : Tendsto η atTop (𝓝 0)) (h : HasSurfaceFactor s 0) {w : ℝ} (hw : ε ≤ w) :
    s (box fun _ => w) = 0 := by
  refine le_antisymm ?_ (hs.nonneg _ (cuboid_mem_blocks 0 fun _ => w))
  have hη' : Tendsto (fun g => |η g|) atTop (𝓝 0) := by simpa using hη.abs
  have h1 (g : ℝ) (hg : ε ≤ g) : s (box fun _ => w) ≤ |η g| * w ^ 2 := by
    have h2 := ((hη'.const_mul ((w + g) * w)).const_mul 2).const_add (|η g| * w ^ 2)
    rw [mul_zero, mul_zero, add_zero] at h2
    refine ge_of_tendsto h2 ?_
    filter_upwards [eventually_ge_atTop ε] with g' hg'
    simpa using cube_le hs hε hf h hw hg hg'
  have h3 := hη'.mul_const (w ^ 2)
  rw [zero_mul] at h3
  exact ge_of_tendsto h3 (by filter_upwards [eventually_ge_atTop ε] with g hg using h1 g hg)

theorem box_eq_zero (hs : IsBlockEntropy s) (hε : 0 < ε) (hf : ShareFadesAcross s ε η)
    (hη : Tendsto η atTop (𝓝 0)) (h : HasSurfaceFactor s 0) {L : Fin 3 → ℝ}
    (hL : ∀ j, 0 < L j) : s (box L) = 0 := by
  refine le_antisymm ?_ (hs.nonneg _ (cuboid_mem_blocks 0 L))
  have h1 (j : Fin 3) : L j ≤ ε + (L 0 + L 1 + L 2) := by
    have h0 := hL 0
    have h1 := hL 1
    have h2 := hL 2
    fin_cases j <;> simp <;> linarith
  rw [← cube_eq_zero hs hε hf hη h (w := ε + (L 0 + L 1 + L 2))
    (by linarith [hL 0, hL 1, hL 2])]
  exact box_mono hs hL h1

theorem entropy_empty (hs : IsBlockEntropy s)
    (h : ∀ L : Fin 3 → ℝ, (∀ j, 0 < L j) → s (box L) = 0) : s ∅ = 0 := by
  have hb := slab_mem_blocks (fun _ => 1) 0
  have h1 := hs.strongSubadditive _ (hb 0 1) _ (hb 1 2)
  have h2 : s (slab (fun _ => 1) 0 (Ico 0 1)) = 0 := by
    rw [slab_eq_box]
    exact h _ fun j => by fin_cases j <;> simp
  have h3 : slab (fun _ => 1) 0 (Ico 0 1) ∩ slab (fun _ => 1) 0 (Ico 1 2) = (∅ : Set Space) := by
    rw [← slab_inter, Ico_inter_Ico]
    ext x
    simp [slab]
  rw [entropy_slab_eq hs _ 0 1 2, show (2 : ℝ) - 1 = 1 by norm_num, h2, h3] at h1
  linarith [hs.nonneg ∅ empty_mem_blocks, hs.nonneg _ (union_mem_blocks (hb 0 1) (hb 1 2))]

theorem factor_eq_zero_iff (hs : IsBlockEntropy s) (hε : 0 < ε) (hf : ShareFadesAcross s ε η)
    (hη : Tendsto η atTop (𝓝 0)) (h : HasSurfaceFactor s σ) :
    σ = 0 ↔ ∀ X ∈ blocks, s X = 0 := by
  classical
  constructor
  · rintro rfl
    have h1 := fun L hL => box_eq_zero hs hε hf hη h (L := L) hL
    have h2 := entropy_empty hs h1
    have h3 (a b : Fin 3 → ℝ) : s (cuboid a b) = 0 := by
      by_cases hab : ∀ j, a j < b j
      · rw [← shifted_box, hs.shift _ (box _) (cuboid_mem_blocks 0 _)]
        exact h1 _ fun j => sub_pos.mpr (hab j)
      · obtain ⟨j, hj⟩ := not_forall.mp hab
        rw [show cuboid a b = ∅ from eq_empty_of_forall_notMem fun x hx =>
          hj ((hx j).1.trans_lt (hx j).2), h2]
    rintro _ ⟨F, rfl⟩
    induction F using Finset.induction_on with
    | empty => simpa using h2
    | insert p F hp ih =>
      rw [Finset.set_biUnion_insert]
      have h4 := union_le hs (cuboid_mem_blocks p.1 p.2) (Y := ⋃ q ∈ F, cuboid q.1 q.2) ⟨F, rfl⟩
      rw [h3, ih, add_zero] at h4
      exact le_antisymm h4 (hs.nonneg _ (union_mem_blocks (cuboid_mem_blocks _ _) ⟨F, rfl⟩))
  · intro h0
    have h1 := tendsto_box h (L := fun _ => 1) fun _ => one_pos
    have h2 : (fun t : ℝ => s (box (t • fun _ => 1)) / t ^ 2) = fun _ => 0 := by
      ext t
      rw [box, h0 _ (cuboid_mem_blocks 0 _), zero_div]
    rw [h2] at h1
    have h3 := tendsto_nhds_unique tendsto_const_nhds h1
    simp only [wallArea] at h3
    linarith

theorem factor_nonneg (hs : IsBlockEntropy s) (h : HasSurfaceFactor s σ) : 0 ≤ σ := by
  have h1 := ge_of_tendsto (tendsto_box h (L := fun _ => 1) fun _ => one_pos)
    (.of_forall fun t => div_nonneg (hs.nonneg _ (cuboid_mem_blocks 0 _)) (sq_nonneg t))
  simp only [wallArea] at h1
  linarith

theorem factor_pos_iff (hs : IsBlockEntropy s) (hε : 0 < ε) (hf : ShareFadesAcross s ε η)
    (hη : Tendsto η atTop (𝓝 0)) (h : HasSurfaceFactor s σ) :
    0 < σ ↔ ∃ X ∈ blocks, 0 < s X := by
  constructor
  · intro h0
    by_contra! h1
    exact h0.ne' ((factor_eq_zero_iff hs hε hf hη h).mpr fun X hX =>
      le_antisymm (h1 X hX) (hs.nonneg X hX))
  · rintro ⟨X, hX, h0⟩
    refine (factor_nonneg hs h).lt_of_ne fun h1 => h0.ne' ?_
    exact (factor_eq_zero_iff hs hε hf hη h).mp h1.symm X hX

theorem factor_pos_of_shared (hs : IsBlockEntropy s) (hε : 0 < ε) (hf : ShareFadesAcross s ε η)
    (hη : Tendsto η atTop (𝓝 0)) (h : HasSurfaceFactor s σ) {X Y : Set Space} (hX : X ∈ blocks)
    (hY : Y ∈ blocks) (h0 : 0 < s X + s Y - s (X ∪ Y)) : 0 < σ := by
  refine (factor_pos_iff hs hε hf hη h).mpr ?_
  by_contra! h1
  linarith [h1 X hX, h1 Y hY, hs.nonneg _ (union_mem_blocks hX hY)]

theorem factor_ge (hs : IsBlockEntropy s) (hε : 0 < ε) (hf : ShareFadesAcross s ε η)
    (h : HasSurfaceFactor s σ) {w g : ℝ} (hw : ε ≤ w) (hg : ε ≤ g) :
    (s (box fun _ => w) - |η g| * (w * (3 * w + 2 * g))) / (8 * (w + g) ^ 2) ≤ σ := by
  have h1 := cube_le hs hε hf h hw hg hg
  rw [div_le_iff₀ (by have := hε.trans_le hw; have := hε.trans_le hg; positivity)]
  linarith

end

theorem entropy_has_positive_factor {S : Set (Fin 4 → ℝ) → ℝ≥0∞} {ε : ℝ} {S₀ : ℝ≥0∞}
    {η : ℝ → ℝ} (hε : 0 < ε) (hS₀ : S₀ ≠ ⊤) (hcell : ∀ Γ, IsCellEntropyUpTo S ε S₀ Γ)
    (hquantum : IsBlockEntropy (atRest S)) (hshare : ShareFadesAcross (atRest S) ε η)
    (hη : Tendsto η atTop (𝓝 0)) (hturn : SameInAllDirections (atRest S))
    (hsome : ∃ X ∈ blocks, 0 < atRest S X) :
    ∃ σ, 0 < σ ∧ σ ≤ 8 / ε ^ 2 * S₀.toReal ∧ HasSurfaceFactor (atRest S) σ := by
  obtain ⟨σ, -, h1, h2⟩ := entropy_has_factor hε hS₀ hcell hquantum hshare hη hturn
  exact ⟨σ, (factor_pos_iff hquantum hε hshare hη h2).mpr hsome, h1, h2⟩

assert_no_sorry entropy_has_positive_factor
assert_pure_kernel cube_le
assert_pure_kernel factor_eq_zero_iff
assert_pure_kernel factor_pos_iff
assert_pure_kernel factor_pos_of_shared
assert_pure_kernel factor_ge
assert_pure_kernel entropy_has_positive_factor

end PhysProof.Gravity.PositiveSurfaceFactor
