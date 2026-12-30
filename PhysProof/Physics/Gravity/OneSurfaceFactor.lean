import PhysProof.Physics.Gravity.LargeBoxEntropy

/-! One Surface Factor for All Large Boxes — If what two facing boxes share, per area, fades with their distance, assumed with the other rules, then entropy per surface settles to one number for every shape and can't drift with size. -/

open Set Filter Topology Asymptotics PhysProof.Gravity.CellEntropyBound
  PhysProof.Gravity.CellEntropyLimitedFrames PhysProof.Gravity.BoxEntropy
  PhysProof.Gravity.LargeBoxEntropy
open scoped ENNReal

noncomputable section

namespace PhysProof.Gravity.OneSurfaceFactor

def ShareFadesAcross (s : Set Space → ℝ) (ε : ℝ) (η : ℝ → ℝ) : Prop :=
  ∀ (L : Fin 3 → ℝ) (i : Fin 3) (u v u' v' : ℝ), (∀ j ≠ i, ε ≤ L j) → ε ≤ v - u → ε ≤ u' - v →
    ε ≤ v' - u' → shared s L i u v u' v' ≤ η (u' - v) * ∏ j ∈ Finset.univ.erase i, L j

def HasSurfaceFactor (s : Set Space → ℝ) (σ : ℝ) : Prop :=
  ∀ L : Fin 3 → ℝ, (∀ j, 0 < L j) →
    (fun t : ℝ => s (box (t • L)) - σ * wallArea (t • L)) =o[atTop] fun t => t ^ 2

section

variable {s : Set Space → ℝ} {ε C : ℝ} {η : ℝ → ℝ}

theorem ShareFadesAcross.shareLittleAcross (hf : ShareFadesAcross s ε η) (hs : IsBlockEntropy s)
    (hη : Tendsto η atTop (𝓝 0)) : ShareLittleAcross s := fun L i u v u' v' hL h h' h'' => by
  have h1 : Tendsto (fun t : ℝ => η (t * (u' - v)) * ∏ j ∈ Finset.univ.erase i, L j) atTop
      (𝓝 0) := by
    simpa using (hη.comp (tendsto_id.atTop_mul_const (sub_pos.mpr h'))).mul_const
      (∏ j ∈ Finset.univ.erase i, L j)
  refine (isLittleO_iff_tendsto' ?_).mpr (squeeze_zero' ?_ ?_ h1)
  · filter_upwards [eventually_gt_atTop 0] with t h0 h2
    exact absurd h2 (by positivity)
  · exact .of_forall fun t => div_nonneg (shared_nonneg hs _ _ _ _ _ _) (sq_nonneg t)
  · have h2 (x : ℝ) (hx : 0 < x) : ∀ᶠ t : ℝ in atTop, ε ≤ t * x := by
      filter_upwards [eventually_ge_atTop (ε / x)] with t ht using (div_le_iff₀ hx).mp ht
    have h3 : ∀ᶠ t : ℝ in atTop, ∀ j, j ≠ i → ε ≤ (t • L) j := eventually_all.mpr fun j => by
      by_cases hj : j = i
      · exact .of_forall fun t h => absurd hj h
      · filter_upwards [h2 _ (hL j hj)] with t ht _ using ht
    filter_upwards [eventually_gt_atTop 0, h3, h2 _ (sub_pos.mpr h), h2 _ (sub_pos.mpr h'),
      h2 _ (sub_pos.mpr h'')] with t h0 h4 h5 h6 h7
    rw [div_le_iff₀ (by positivity)]
    have h8 := hf (t • L) i (t * u) (t * v) (t * u') (t * v') h4 (by linarith) (by linarith)
      (by linarith)
    rw [← mul_sub] at h8
    refine h8.trans_eq ?_
    simp only [Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
    ring

theorem tile_le {f : ℝ → ℝ} {a w e : ℝ} (hε : 0 < ε) (ha : ε ≤ a) (hw : ε ≤ w) (he : 0 ≤ e)
    (hmono : ∀ x y, 0 < x → x ≤ y → f x ≤ f y) (h0 : ∀ x, 0 ≤ f x)
    (hcut : ∀ b, ε ≤ b → f a + f b ≤ f (a + w + b) + e) {U : ℝ} (hU : 0 ≤ U) :
    ⌊U / (a + w)⌋₊ * (f a - e) ≤ f U := by
  have key : ∀ n : ℕ, (n + 1) * f a ≤ f ((n + 1) * a + n * w) + n * e := fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
      have h1 : 0 ≤ (n : ℝ) * a := by have := hε.trans_le ha; positivity
      have h2 : 0 ≤ (n : ℝ) * w := by have := hε.trans_le hw; positivity
      have h3 := hcut ((n + 1) * a + n * w) (by linarith)
      rw [show a + w + ((n + 1) * a + n * w) = ((n + 1 : ℕ) + 1) * a + (n + 1 : ℕ) * w by
        push_cast; ring] at h3
      push_cast at h3 ih ⊢
      linarith
  have haw : 0 < a + w := by linarith
  rcases Nat.eq_zero_or_pos ⌊U / (a + w)⌋₊ with h | h
  · rw [h, Nat.cast_zero, zero_mul]
    exact h0 U
  · obtain ⟨n, hn⟩ : ∃ n, ⌊U / (a + w)⌋₊ = n + 1 := ⟨_, (Nat.succ_pred_eq_of_pos h).symm⟩
    have h1 := (le_div_iff₀ haw).mp (Nat.floor_le (div_nonneg hU haw.le))
    rw [hn] at h1 ⊢
    push_cast at h1 ⊢
    have h2 : 0 ≤ (n : ℝ) * w := by have := hε.trans_le hw; positivity
    have h3 : 0 ≤ (n : ℝ) * a := by have := hε.trans_le ha; positivity
    have h4 := hmono ((n + 1) * a + n * w) U (by linarith) (by linarith)
    linarith [key n]

theorem slab_tile_le (hs : IsBlockEntropy s) (hε : 0 < ε) (hf : ShareFadesAcross s ε η)
    {L : Fin 3 → ℝ} {i : Fin 3} (hL : ∀ j ≠ i, ε ≤ L j) {a w U : ℝ} (ha : ε ≤ a) (hw : ε ≤ w)
    (hU : 0 ≤ U) :
    ⌊U / (a + w)⌋₊ * (s (slab L i (Ico 0 a)) - (s (slab L i (Ico 0 w)) +
      |η w| * ∏ j ∈ Finset.univ.erase i, L j)) ≤ s (slab L i (Ico 0 U)) := by
  have h0 : ∀ x, 0 ≤ s (slab L i (Ico 0 x)) := fun x => hs.nonneg _ (slab_mem_blocks L i _ _)
  have hface : 0 ≤ ∏ j ∈ Finset.univ.erase i, L j :=
    Finset.prod_nonneg fun j hj => hε.le.trans (hL j (Finset.ne_of_mem_erase hj))
  refine tile_le (f := fun x => s (slab L i (Ico 0 x))) hε ha hw
    (add_nonneg (h0 w) (mul_nonneg (abs_nonneg _) hface))
    (fun x y hx hxy => slab_mono hs L i hx hxy) h0 (fun b hb => ?_) hU
  have h1 := hf L i 0 a (a + w) (a + w + b) hL (by linarith) (by linarith) (by linarith)
  rw [shared, entropy_slab_eq hs L i (a + w), show a + w - a = w by ring,
    show a + w + b - (a + w) = b by ring] at h1
  have h2 := slab_cut hs L i (hε.trans_le ha) (hε.trans_le hw) (hε.trans_le hb)
  have h3 := mul_le_mul_of_nonneg_right (le_abs_self (η w)) hface
  linarith

theorem plate_le (hs : IsBlockEntropy s) (hε : 0 < ε) (hw : WallBounded s ε C)
    (hf : ShareFadesAcross s ε η) {t N U V : ℝ} (ht : ε ≤ t) (hN : 1 ≤ N) (hU : t ≤ U)
    (hV : t ≤ V) :
    ⌊U / (N * t + t)⌋₊ * (⌊U / (N * t + t)⌋₊ * (s (box ![N * t, N * t, t]) -
      (2 * C * (2 * N + 1) + |η t| * N) * t ^ 2) - (2 * C * (2 * U * t + t ^ 2) + |η t| * (U * t)))
      ≤ s (box ![U, U, V]) := by
  have ht0 : 0 < t := hε.trans_le ht
  have hNt : t ≤ N * t := le_mul_of_one_le_left ht0.le hN
  have e0 : Finset.univ.erase (0 : Fin 3) = {1, 2} := by decide
  have e1 : Finset.univ.erase (1 : Fin 3) = {0, 2} := by decide
  have h1 := slab_tile_le hs hε hf (L := ![0, N * t, t]) (i := 0) (a := N * t) (w := t) (U := U)
    (fun j hj => by fin_cases j <;> simp at hj ⊢ <;> linarith) (ht.trans hNt) ht
    (ht0.le.trans hU)
  have h2 := slab_tile_le hs hε hf (L := ![U, 0, t]) (i := 1) (a := N * t) (w := t) (U := U)
    (fun j hj => by fin_cases j <;> simp at hj ⊢ <;> linarith) (ht.trans hNt) ht
    (ht0.le.trans hU)
  have h3 := slab_mono hs ![U, U, 0] 2 ht0 hV
  rw [e0] at h1
  rw [e1] at h2
  simp only [slab_eq_box, Finset.prod_pair (show (1 : Fin 3) ≠ 2 by decide),
    Finset.prod_pair (show (0 : Fin 3) ≠ 2 by decide)] at h1 h2 h3
  have u0 : ∀ x y z : ℝ, Function.update ![0, y, z] 0 x = ![x, y, z] := fun x y z => by
    ext j; fin_cases j <;> simp
  have u1 : ∀ x y z : ℝ, Function.update ![x, 0, z] 1 y = ![x, y, z] := fun x y z => by
    ext j; fin_cases j <;> simp
  have u2 : ∀ x y z : ℝ, Function.update ![x, y, 0] 2 z = ![x, y, z] := fun x y z => by
    ext j; fin_cases j <;> simp
  rw [u0, u0, u0] at h1
  rw [u1, u1, u1] at h2
  rw [u2, u2] at h3
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h1 h2
  have h4 := hw ![t, N * t, t] fun j => by fin_cases j <;> simp <;> linarith
  have h5 := hw ![U, t, t] fun j => by fin_cases j <;> simp <;> linarith
  simp only [wallArea, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h4 h5
  set n : ℝ := (⌊U / (N * t + t)⌋₊ : ℝ) with hn
  have hn0 : 0 ≤ n := Nat.cast_nonneg _
  refine le_trans ?_ (h2.trans h3)
  refine mul_le_mul_of_nonneg_left ?_ hn0
  have h6 : n * (s (box ![N * t, N * t, t]) -
      (2 * C * (2 * N + 1) + |η t| * N) * t ^ 2) ≤ s (box ![U, N * t, t]) := by
    refine le_trans (mul_le_mul_of_nonneg_left ?_ hn0) h1
    nlinarith
  nlinarith

theorem le_factor (hs : IsBlockEntropy s) (hε : 0 < ε) (hw : WallBounded s ε C)
    (hf : ShareFadesAcross s ε η) {ω : Ultrafilter ℝ} (hω : (ω : Filter ℝ) ≤ atTop) {k : ℝ}
    (hk : ∀ L : Fin 3 → ℝ, (∀ j, 0 < L j) → largeScale s ω (box L) = k * wallArea L)
    {t N : ℝ} (ht : ε ≤ t) (hN : 1 ≤ N) :
    s (box ![N * t, N * t, t]) - (2 * C * (2 * N + 1) + |η t| * N) * t ^ 2 -
      (4 * C + |η t|) * (N + 1) * t ^ 2 ≤ 2 * k * (N + 1) ^ 2 * t ^ 2 := by
  have ht0 : 0 < t := hε.trans_le ht
  have hd : 0 < N * t + t := by positivity
  set A := s (box ![N * t, N * t, t]) - (2 * C * (2 * N + 1) + |η t| * N) * t ^ 2 with hA
  have key : ∀ M : ℝ, 1 ≤ M → A - (4 * C + |η t|) * (N + 1) * t ^ 2 ≤
      2 * k * (N + 1) ^ 2 * t ^ 2 * (1 + 2 * M⁻¹) := fun M hM => by
    have hM0 : 0 < M := by linarith
    set α := M / (N * t + t) with hα
    have hα0 : 0 < α := by positivity
    have h1 : Tendsto (fun u : ℝ => (⌊α * u⌋₊ : ℝ) / u) ω (𝓝 α) :=
      (tendsto_nat_floor_mul_div_atTop hα0.le).mono_left hω
    have h2 : Tendsto (fun u : ℝ => t ^ 2 * u⁻¹) ω (𝓝 (t ^ 2 * 0)) :=
      (tendsto_inv_atTop_zero.mono_left hω).const_mul _
    have h3 := h1.mul ((h1.mul_const A).sub
      (((h2.const_add (2 * M * t)).const_mul (2 * C)).add_const (|η t| * (M * t))))
    have hbox : ∀ j, 0 < (![M, M, 1] : Fin 3 → ℝ) j := fun j => by fin_cases j <;> simp [hM0]
    have h4 := tendsto_largeScale hs hw hω (cuboid_mem_blocks 0 ![M, M, 1])
    change Tendsto _ _ (𝓝 (largeScale s ω (box ![M, M, 1]))) at h4
    rw [hk _ hbox] at h4
    have h5 := le_of_tendsto_of_tendsto h3 h4 (by
      filter_upwards [hω (eventually_ge_atTop t)] with u hu
      have hu0 : 0 < u := ht0.trans_le hu
      have h6 := plate_le hs hε hw hf ht hN (U := M * u) (V := u)
        (hu.trans (le_mul_of_one_le_left hu0.le hM)) hu
      change _ ≤ s (grown u (box ![M, M, 1])) / u ^ 2
      rw [grown_box hu0, le_div_iff₀ (by positivity),
        show u • (![M, M, 1] : Fin 3 → ℝ) = ![M * u, M * u, u] by
          ext j; fin_cases j <;> simp [mul_comm]]
      refine le_trans (le_of_eq ?_) h6
      rw [show M * u / (N * t + t) = α * u by rw [hα]; ring, ← hA]
      field_simp)
    simp only [wallArea, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h5
    have h7 := mul_le_mul_of_nonneg_left h5 (show 0 ≤ ((N * t + t) / M) ^ 2 by positivity)
    refine le_trans (le_of_eq ?_) (h7.trans (le_of_eq ?_))
    · rw [hα]
      field_simp
      ring
    · field_simp
      ring
  have h8 : Tendsto (fun M : ℝ => 2 * k * (N + 1) ^ 2 * t ^ 2 * (1 + 2 * M⁻¹)) atTop
      (𝓝 (2 * k * (N + 1) ^ 2 * t ^ 2 * (1 + 2 * 0))) :=
    ((tendsto_inv_atTop_zero.const_mul 2).const_add 1).const_mul _
  rw [mul_zero, add_zero, mul_one] at h8
  exact ge_of_tendsto h8 (by filter_upwards [eventually_ge_atTop 1] with M hM using key M hM)

theorem factor_le_factor (hs : IsBlockEntropy s) (hε : 0 < ε) (hw : WallBounded s ε C)
    (hf : ShareFadesAcross s ε η) (hη : Tendsto η atTop (𝓝 0)) {ω ω' : Ultrafilter ℝ}
    (hω : (ω : Filter ℝ) ≤ atTop) (hω' : (ω' : Filter ℝ) ≤ atTop) {k k' : ℝ}
    (hk : ∀ L : Fin 3 → ℝ, (∀ j, 0 < L j) → largeScale s ω (box L) = k * wallArea L)
    (hk' : ∀ L : Fin 3 → ℝ, (∀ j, 0 < L j) → largeScale s ω' (box L) = k' * wallArea L) :
    k ≤ k' := by
  have hη' : Tendsto (fun t => |η t|) ω (𝓝 0) := by
    simpa using (hη.mono_left hω).abs
  have key : ∀ N : ℝ, 1 ≤ N →
      k * (1 + 2 * N⁻¹) - C * (4 * N⁻¹ + 3 * N⁻¹ ^ 2) - k' * (1 + N⁻¹) ^ 2 ≤ 0 := fun N hN => by
    have hN0 : 0 < N := by linarith
    have hbox : ∀ j, 0 < (![N, N, 1] : Fin 3 → ℝ) j := fun j => by fin_cases j <;> simp [hN0]
    have h1 := tendsto_largeScale hs hw hω (cuboid_mem_blocks 0 ![N, N, 1])
    change Tendsto _ _ (𝓝 (largeScale s ω (box ![N, N, 1]))) at h1
    rw [hk _ hbox] at h1
    have h2 := (h1.sub ((hη'.mul_const N).const_add (2 * C * (2 * N + 1)))).sub
      ((hη'.const_add (4 * C)).mul_const (N + 1))
    have h3 := le_of_tendsto h2 (b := 2 * k' * (N + 1) ^ 2) (by
      filter_upwards [hω (eventually_ge_atTop ε)] with t ht
      have ht0 : 0 < t := hε.trans_le ht
      have h4 := le_factor hs hε hw hf hω' hk' ht hN
      have h5 : 0 < t ^ 2 := by positivity
      change s (grown t (box ![N, N, 1])) / t ^ 2 - _ - _ ≤ _
      rw [grown_box ht0, show t • (![N, N, 1] : Fin 3 → ℝ) = ![N * t, N * t, t] by
          ext j; fin_cases j <;> simp [mul_comm]]
      refine le_of_mul_le_mul_right ?_ h5
      refine le_trans (le_of_eq ?_) h4
      field_simp)
    simp only [wallArea, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h3
    have h6 := mul_le_mul_of_nonneg_left (sub_nonpos.mpr h3) (show 0 ≤ N⁻¹ ^ 2 / 2 by positivity)
    refine le_trans (le_of_eq ?_) (h6.trans_eq (mul_zero _))
    field_simp
    ring
  have h0 : Tendsto (fun N : ℝ => N⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have h7 : Tendsto (fun N : ℝ => k * (1 + 2 * N⁻¹) - C * (4 * N⁻¹ + 3 * N⁻¹ ^ 2) - k' * (1 + N⁻¹) ^ 2)
      atTop (𝓝 (k * (1 + 2 * 0) - C * (4 * 0 + 3 * 0 ^ 2) - k' * (1 + 0) ^ 2)) :=
    ((((h0.const_mul 2).const_add 1).const_mul k).sub
      (((h0.const_mul 4).add ((h0.pow 2).const_mul 3)).const_mul C)).sub
      (((h0.const_add 1).pow 2).const_mul k')
  have h8 := le_of_tendsto h7 (by filter_upwards [eventually_ge_atTop 1] with N hN using key N hN)
  linarith

theorem largeScale_of_hasSurfaceFactor (hs : IsBlockEntropy s) (hw : WallBounded s ε C) {σ : ℝ}
    (h : HasSurfaceFactor s σ) {ω : Ultrafilter ℝ} (hω : (ω : Filter ℝ) ≤ atTop)
    (L : Fin 3 → ℝ) (hL : ∀ j, 0 < L j) : largeScale s ω (box L) = σ * wallArea L := by
  have h1 := ((h L hL).tendsto_div_nhds_zero.mono_left hω).add_const (σ * wallArea L)
  rw [zero_add] at h1
  refine tendsto_nhds_unique (tendsto_largeScale hs hw hω (cuboid_mem_blocks 0 L)) (h1.congr' ?_)
  filter_upwards [hω (eventually_gt_atTop 0)] with t ht
  change _ = s (grown t (box L)) / t ^ 2
  rw [grown_box ht, wallArea_smul]
  field_simp
  ring

theorem exists_factor (hs : IsBlockEntropy s) (hε : 0 < ε) (hw : WallBounded s ε C)
    (hf : ShareFadesAcross s ε η) (hη : Tendsto η atTop (𝓝 0)) (ht : SameInAllDirections s) :
    ∃ σ, 0 ≤ σ ∧ σ ≤ C ∧ HasSurfaceFactor s σ := by
  have hl := hf.shareLittleAcross hs hη
  have h0 : ((Ultrafilter.of atTop : Ultrafilter ℝ) : Filter ℝ) ≤ atTop := Ultrafilter.of_le _
  obtain ⟨σ, hσ, h⟩ := exists_largeScale_eq hs hw hl ht h0
  refine ⟨σ, hσ, ?_, fun L hL => ?_⟩
  · have h1 := tendsto_largeScale hs hw h0 (cuboid_mem_blocks 0 1)
    change Tendsto _ _ (𝓝 (largeScale s _ (box 1))) at h1
    rw [h 1 fun j => one_pos] at h1
    have h2 := le_of_tendsto h1 (b := C * wallArea 1) (by
      filter_upwards [h0 (eventually_gt_atTop 0), h0 (eventually_ge_atTop ε)] with t h2 h3
      change s (grown t (box 1)) / t ^ 2 ≤ _
      have h4 := hw (t • 1) fun j => by simpa using h3
      rw [wallArea_smul] at h4
      rw [grown_box h2, div_le_iff₀ (by positivity)]
      linarith)
    simp only [wallArea, Pi.one_apply] at h2
    linarith
  · refine (isLittleO_iff_tendsto' ?_).mpr (tendsto_iff_ultrafilter _ _ _ |>.mpr fun ω hω => ?_)
    · filter_upwards [eventually_gt_atTop 0] with t h1 h2
      exact absurd h2 (by positivity)
    obtain ⟨k, -, hk⟩ := exists_largeScale_eq hs hw hl ht hω
    have hkσ : k = σ := le_antisymm (factor_le_factor hs hε hw hf hη hω h0 hk h)
      (factor_le_factor hs hε hw hf hη h0 hω h hk)
    have h1 := (tendsto_largeScale hs hw hω (cuboid_mem_blocks 0 L)).sub_const (σ * wallArea L)
    change Tendsto _ _ (𝓝 (largeScale s ω (box L) - _)) at h1
    rw [hk L hL, hkσ, sub_self] at h1
    refine h1.congr' ?_
    filter_upwards [hω (eventually_gt_atTop 0)] with t h2
    change s (grown t (box L)) / t ^ 2 - _ = _
    rw [grown_box h2, wallArea_smul]
    field_simp

theorem factor_unique (hs : IsBlockEntropy s) (hw : WallBounded s ε C) {σ σ' : ℝ}
    (h : HasSurfaceFactor s σ) (h' : HasSurfaceFactor s σ') : σ = σ' := by
  have h0 : ((Ultrafilter.of atTop : Ultrafilter ℝ) : Filter ℝ) ≤ atTop := Ultrafilter.of_le _
  have h1 := largeScale_of_hasSurfaceFactor hs hw h h0 1 fun j => one_pos
  rw [largeScale_of_hasSurfaceFactor hs hw h' h0 1 fun j => one_pos] at h1
  simp only [wallArea, Pi.one_apply] at h1
  linarith

theorem plate_le_two_mul_factor (hs : IsBlockEntropy s) (hε : 0 < ε) (hw : WallBounded s ε C)
    (hf : ShareFadesAcross s ε η) {σ : ℝ} (h : HasSurfaceFactor s σ) {t c : ℝ} (ht : ε ≤ t)
    (hc : ∃ᶠ N : ℝ in atTop, c * (N * t) ^ 2 ≤ s (box ![N * t, N * t, t])) : c ≤ 2 * σ := by
  have ht0 : 0 < t := hε.trans_le ht
  have h0 : ((Ultrafilter.of atTop : Ultrafilter ℝ) : Filter ℝ) ≤ atTop := Ultrafilter.of_le _
  have hk := largeScale_of_hasSurfaceFactor hs hw h h0
  have h1 : Tendsto (fun N : ℝ => N⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have h2 : Tendsto (fun N : ℝ => 2 * σ * (1 + N⁻¹) ^ 2 + 2 * C * (2 * N⁻¹ + N⁻¹ ^ 2) +
      |η t| * N⁻¹ + (4 * C + |η t|) * (N⁻¹ + N⁻¹ ^ 2)) atTop (𝓝 (2 * σ * (1 + 0) ^ 2 +
        2 * C * (2 * 0 + 0 ^ 2) + |η t| * 0 + (4 * C + |η t|) * (0 + 0 ^ 2))) :=
    ((((h1.const_add 1).pow 2).const_mul _).add (((h1.const_mul 2).add (h1.pow 2)).const_mul _)
      |>.add (h1.const_mul _)).add ((h1.add (h1.pow 2)).const_mul _)
  refine le_of_not_gt fun hlt => ?_
  have h3 := (tendsto_order.mp h2).2 c (by linarith)
  obtain ⟨N, h4, h5, hN⟩ := (hc.and_eventually (h3.and (eventually_ge_atTop 1))).exists
  have hN0 : 0 < N := by linarith
  have h6 := le_factor hs hε hw hf h0 hk ht hN
  have h7 := mul_lt_mul_of_pos_right h5 (show 0 < (N * t) ^ 2 by positivity)
  have h8 : (2 * σ * (1 + N⁻¹) ^ 2 + 2 * C * (2 * N⁻¹ + N⁻¹ ^ 2) + |η t| * N⁻¹ +
      (4 * C + |η t|) * (N⁻¹ + N⁻¹ ^ 2)) * (N * t) ^ 2 = 2 * σ * (N + 1) ^ 2 * t ^ 2 +
        (2 * C * (2 * N + 1) + |η t| * N) * t ^ 2 + (4 * C + |η t|) * (N + 1) * t ^ 2 := by
    field_simp
    ring
  linarith

end

theorem entropy_has_factor {S : Set (Fin 4 → ℝ) → ℝ≥0∞} {ε : ℝ} {S₀ : ℝ≥0∞} {η : ℝ → ℝ}
    (hε : 0 < ε) (hS₀ : S₀ ≠ ⊤) (hcell : ∀ Γ, IsCellEntropyUpTo S ε S₀ Γ)
    (hquantum : IsBlockEntropy (atRest S)) (hshare : ShareFadesAcross (atRest S) ε η)
    (hη : Tendsto η atTop (𝓝 0)) (hturn : SameInAllDirections (atRest S)) :
    ∃ σ, 0 ≤ σ ∧ σ ≤ 8 / ε ^ 2 * S₀.toReal ∧ HasSurfaceFactor (atRest S) σ :=
  exists_factor hquantum hε (wallBounded_atRest hcell hε hS₀) hshare hη hturn

assert_no_sorry entropy_has_factor
assert_pure_kernel exists_factor
assert_pure_kernel factor_unique
assert_pure_kernel plate_le_two_mul_factor
assert_pure_kernel entropy_has_factor

end PhysProof.Gravity.OneSurfaceFactor
