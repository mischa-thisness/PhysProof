import PhysProof.Physics.Gravity.LargeBoxEntropy

/-! One Surface Factor for All Large Boxes — If what two facing boxes share, per area, fades with their distance, assumed with the other rules, then entropy per surface settles to one number for every shape and can't drift with size. -/

open Set Filter Topology Asymptotics PhysProof.Gravity.CellEntropyBound
  PhysProof.Gravity.BoxEntropy PhysProof.Gravity.LargeBoxEntropy

noncomputable section

namespace PhysProof.Gravity.OneSurfaceFactor

def ShareFadesAcross (s : Set Space → ℝ) (ε : ℝ) (η : ℝ → ℝ) : Prop :=
  ∀ (L : Fin 3 → ℝ) (i : Fin 3) (a w b : ℝ), (∀ j ≠ i, ε ≤ L j) → ε ≤ a → ε ≤ w → ε ≤ b →
    s (slab L i (Ico 0 a)) + s (slab L i (Ico 0 b)) -
      s (slab L i (Ico 0 a ∪ Ico (a + w) (a + w + b))) ≤ η w * ∏ j ∈ Finset.univ.erase i, L j

section

variable {s : Set Space → ℝ} {ε C : ℝ} {η : ℝ → ℝ}

theorem slab_strongSubadditive (hs : IsBlockEntropy s) (L : Fin 3 → ℝ) (i : Fin 3) {x y z : ℝ}
    (hx : z ≤ x) (hy : z ≤ y) (hz : 0 < z) :
    s (slab L i (Ico 0 (x + y - z))) + s (slab L i (Ico 0 z)) ≤
      s (slab L i (Ico 0 x)) + s (slab L i (Ico 0 y)) := by
  have hb := slab_mem_blocks L i
  have h1 := hs.strongSubadditive _ (hb 0 x) _ (hb (x - z) (x - z + y))
  have e1 : Ico 0 x ∪ Ico (x - z) (x - z + y) = Ico 0 (x - z + y) := by
    ext t
    simp only [mem_union, mem_Ico]
    constructor
    · rintro (⟨h, h'⟩ | ⟨h, h'⟩) <;> constructor <;> linarith
    · rintro ⟨h, h'⟩
      rcases lt_or_ge t x with h2 | h2
      · exact Or.inl ⟨h, h2⟩
      · exact Or.inr ⟨by linarith, h'⟩
  rw [← slab_union, ← slab_inter, e1, Ico_inter_Ico] at h1
  rw [entropy_slab_eq hs L i (x - z) (x - z + y),
    show (0 : ℝ) ⊔ (x - z) = x - z from max_eq_right (by linarith),
    show x ⊓ (x - z + y) = x from min_eq_left (by linarith), entropy_slab_eq hs L i (x - z) x,
    show x - (x - z) = z by ring, show x - z + y - (x - z) = y by ring,
    show x - z + y = x + y - z by ring] at h1
  exact h1

theorem slab_mono (hs : IsBlockEntropy s) (L : Fin 3 → ℝ) (i : Fin 3) {x y : ℝ} (hx : 0 < x)
    (hxy : x ≤ y) : s (slab L i (Ico 0 x)) ≤ s (slab L i (Ico 0 y)) :=
  mono_of_strongSubadditive (f := fun x => s (slab L i (Ico 0 x)))
    (fun _ _ => hs.nonneg _ (slab_mem_blocks L i _ _))
    (fun _ _ _ hz h1 h2 => slab_strongSubadditive hs L i h1 h2 hz) hx hxy

theorem slab_cut (hs : IsBlockEntropy s) (L : Fin 3 → ℝ) (i : Fin 3) {a w b : ℝ} (ha : 0 < a)
    (hw : 0 < w) (hb' : 0 < b) : s (slab L i (Ico 0 a ∪ Ico (a + w) (a + w + b))) ≤
      s (slab L i (Ico 0 (a + w + b))) + s (slab L i (Ico 0 w)) := by
  have hb := slab_mem_blocks L i
  have h1 := hs.triangle _ (union_mem_blocks (hb 0 a) (hb (a + w) (a + w + b))) _
    (hb a (a + w)) (by
      rw [Set.disjoint_left]
      rintro x (hx | hx) hx'
      · exact absurd hx.1.2 (not_lt.mpr hx'.1.1)
      · exact absurd hx'.1.2 (not_lt.mpr hx.1.1))
  have e1 : (Ico 0 a ∪ Ico (a + w) (a + w + b)) ∪ Ico a (a + w) = Ico 0 (a + w + b) := by
    rw [union_right_comm, Ico_union_Ico_eq_Ico ha.le (by linarith),
      Ico_union_Ico_eq_Ico (by linarith) (by linarith)]
  rwa [← slab_union, ← slab_union, e1, entropy_slab_eq hs L i a (a + w),
    show a + w - a = w by ring] at h1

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
  have h1 := hf L i a w b hL ha hw hb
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

theorem one_factor (hs : IsBlockEntropy s) (hε : 0 < ε) (hw : WallBounded s ε C)
    (hl : ShareLittleApart s) (ht : SameInAllDirections s)
    (hf : ShareFadesAcross s ε η) (hη : Tendsto η atTop (𝓝 0)) :
    ∃ σ, 0 ≤ σ ∧ ∀ L : Fin 3 → ℝ, (∀ j, 0 < L j) →
      Tendsto (fun t : ℝ => s (box (t • L)) / t ^ 2) atTop (𝓝 (σ * wallArea L)) := by
  have h0 : ((Ultrafilter.of atTop : Ultrafilter ℝ) : Filter ℝ) ≤ atTop := Ultrafilter.of_le _
  obtain ⟨σ, hσ, h⟩ := exists_largeScale_eq hs hw hl ht h0
  refine ⟨σ, hσ, fun L hL => tendsto_iff_ultrafilter _ _ _ |>.mpr fun ω hω => ?_⟩
  obtain ⟨k, -, hk⟩ := exists_largeScale_eq hs hw hl ht hω
  have hkσ : k = σ := le_antisymm (factor_le_factor hs hε hw hf hη hω h0 hk h)
    (factor_le_factor hs hε hw hf hη h0 hω h hk)
  have h1 := tendsto_largeScale hs hw hω (cuboid_mem_blocks 0 L)
  change Tendsto _ _ (𝓝 (largeScale s ω (box L))) at h1
  rw [hk L hL, hkσ] at h1
  refine h1.congr' ?_
  filter_upwards [hω (eventually_gt_atTop 0)] with t h2
  change s (grown t (box L)) / t ^ 2 = _
  rw [grown_box h2]

end

assert_no_sorry one_factor
assert_pure_kernel one_factor

end PhysProof.Gravity.OneSurfaceFactor
