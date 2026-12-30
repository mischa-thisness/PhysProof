import PhysProof.Physics.Gravity.BoxEntropyNoEdges
import PhysProof.Physics.Gravity.OneSurfaceFactor

/-! Entropy of a Grid of Beams — Crossing beams form a grid whose crossings lie far apart. With the quantum rules and fading sharing, both assumed, this bounds the entropy of one crossing by that of the long beams, shared over many crossings. -/

open Set PhysProof.Gravity.CellEntropyBound PhysProof.Gravity.BoxEntropy
  PhysProof.Gravity.LargeBoxEntropy PhysProof.Gravity.BoxEntropyNoEdges
  PhysProof.Gravity.OneSurfaceFactor

noncomputable section

namespace PhysProof.Gravity.BoxEntropyGrid

def prism (i j k : Fin 3) (l : ℝ) (I J : Set ℝ) : Set Space :=
  {x | (0 ≤ x i ∧ x i < l) ∧ x j ∈ I ∧ x k ∈ J}

def comb (P b : ℝ) : ℕ → Set ℝ
  | 0 => Ico 0 b
  | n + 1 => comb P b n ∪ Ico ((n + 1) * P) ((n + 1) * P + b)

theorem comb_subset {P b : ℝ} (hP : 0 ≤ P) (n : ℕ) : comb P b n ⊆ Ico 0 (n * P + b) := by
  induction n with
  | zero => simp [comb]
  | succ n ih =>
    rintro x (hx | hx)
    · have h1 := ih hx
      push_cast
      exact ⟨h1.1, by linarith [h1.2]⟩
    · have h1 : 0 ≤ ((n : ℝ) + 1) * P := by positivity
      push_cast
      exact ⟨h1.trans hx.1, hx.2⟩

theorem prism_union_left (i j k : Fin 3) (l : ℝ) (I I' J : Set ℝ) :
    prism i j k l (I ∪ I') J = prism i j k l I J ∪ prism i j k l I' J := by
  ext x
  simp only [prism, mem_union, mem_ofPred_eq]
  tauto

theorem prism_union_right (i j k : Fin 3) (l : ℝ) (I J J' : Set ℝ) :
    prism i j k l I (J ∪ J') = prism i j k l I J ∪ prism i j k l I J' := by
  ext x
  simp only [prism, mem_union, mem_ofPred_eq]
  tauto

section

variable {s : Set Space → ℝ} {i j k : Fin 3}

theorem prism_Ico (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (l y y' z z' : ℝ) :
    prism i j k l (Ico y y') (Ico z z') = beam i j l y y' z z' := by
  ext x
  rw [mem_beam hij hik hjk]
  rfl

theorem prism_mem_blocks (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (l y y' z z' : ℝ) :
    prism i j k l (Ico y y') (Ico z z') ∈ blocks :=
  prism_Ico hij hik hjk l y y' z z' ▸ beam_mem_blocks i j l y y' z z'

theorem rows_mem_blocks (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (l y y' P b : ℝ) (n : ℕ) :
    prism i j k l (Ico y y') (comb P b n) ∈ blocks := by
  induction n with
  | zero => exact prism_mem_blocks hij hik hjk l y y' 0 b
  | succ n ih =>
    rw [comb, prism_union_right]
    exact union_mem_blocks ih (prism_mem_blocks hij hik hjk l y y' _ _)

theorem columns_mem_blocks (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (l z z' Q a : ℝ) (m : ℕ) :
    prism i j k l (comb Q a m) (Ico z z') ∈ blocks := by
  induction m with
  | zero => exact prism_mem_blocks hij hik hjk l 0 a z z'
  | succ m ih =>
    rw [comb, prism_union_left]
    exact union_mem_blocks ih (prism_mem_blocks hij hik hjk l _ _ z z')

theorem entropy_prism (hs : IsBlockEntropy s) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (l y y' z z' : ℝ) : s (prism i j k l (Ico y y') (Ico z z')) =
      s (box (high i j l (y' - y) (z' - z))) := by
  rw [prism_Ico hij hik hjk, entropy_beam hs]

theorem union_le (hs : IsBlockEntropy s) {X Y : Set Space} (hX : X ∈ blocks) (hY : Y ∈ blocks) :
    s (X ∪ Y) ≤ s X + s Y := by
  linarith [hs.strongSubadditive X hX Y hY, hs.nonneg _ (inter_mem_blocks hX hY)]

theorem shared_mono (hs : IsBlockEntropy s) {A A' B : Set Space} (hA : A ∈ blocks)
    (hA' : A' ∈ blocks) (hB : B ∈ blocks) (h : A ⊆ A') (hd : Disjoint A' B) :
    s A + s B - s (A ∪ B) ≤ s A' + s B - s (A' ∪ B) := by
  have h1 := hs.strongSubadditive (A ∪ B) (union_mem_blocks hA hB) A' hA'
  rw [union_right_comm, union_eq_self_of_subset_left h, union_inter_distrib_right,
    inter_eq_self_of_subset_left h, inter_comm B, hd.inter_eq, union_empty] at h1
  linarith

theorem prism_shift (hs : IsBlockEntropy s) (hij : i ≠ j) (hjk : j ≠ k) (l y a : ℝ) {J : Set ℝ}
    (hJ : prism i j k l (Ico 0 a) J ∈ blocks) :
    s (prism i j k l (Ico y (y + a)) J) = s (prism i j k l (Ico 0 a) J) := by
  rw [← hs.shift (EuclideanSpace.single j y) _ hJ]
  congr 1
  ext x
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨x - EuclideanSpace.single j y, ⟨?_, ?_, ?_⟩, by simp⟩
    · simpa [hij] using h1
    · simp only [PiLp.sub_apply, PiLp.single_apply, ite_true, mem_Ico]
      exact ⟨by linarith [h2.1], by linarith [h2.2]⟩
    · simpa [hjk.symm] using h3
  · rintro ⟨x, ⟨h1, h2, h3⟩, rfl⟩
    refine ⟨?_, ?_, ?_⟩
    · simpa [hij] using h1
    · simp only [PiLp.add_apply, PiLp.single_apply, ite_true, mem_Ico]
      exact ⟨by linarith [h2.1], by linarith [h2.2]⟩
    · simpa [hjk.symm] using h3

theorem slab_eq_prism (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (l a : ℝ) (J : Set ℝ) :
    slab (high i j l a 0) k J = prism i j k l (Ico 0 a) J := by
  have hall : ∀ m : Fin 3, m = i ∨ m = j ∨ m = k := by omega
  ext x
  constructor
  · rintro ⟨h1, h2⟩
    have h3 := h2 i hik
    have h4 := h2 j hjk
    simp only [high, ite_true, hij.symm, ite_false] at h3 h4
    exact ⟨h3, h4, h1⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h3, fun m hm => ?_⟩
    rcases hall m with rfl | rfl | rfl
    · simpa [high] using h1
    · simpa [high, hij.symm] using h2
    · exact absurd rfl hm

theorem column_ge {ε : ℝ} {η : ℝ → ℝ} (hs : IsBlockEntropy s) (hε : 0 < ε)
    (hf : ShareFadesAcross s ε η) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) {l a b g : ℝ}
    (hl : ε ≤ l) (ha : ε ≤ a) (hb : ε ≤ b) (hg : ε ≤ g) (y : ℝ) (n : ℕ) :
    (n + 1) * s (box (high i j l a b)) - n * (η g * (l * a)) ≤
      s (prism i j k l (Ico y (y + a)) (comb (b + g) b n)) := by
  have hall : ∀ m : Fin 3, m = i ∨ m = j ∨ m = k := by omega
  have hR := rows_mem_blocks hij hik hjk l 0 a (b + g) b
  have hC := prism_mem_blocks hij hik hjk l 0 a
  rw [prism_shift hs hij hjk l y a (hR n)]
  induction n with
  | zero =>
    rw [comb, entropy_prism hs hij hik hjk, sub_zero, sub_zero]
    simp
  | succ n ih =>
    have hP : 0 ≤ b + g := by linarith
    have hn : 0 ≤ (n : ℝ) * (b + g) := by positivity
    set u := ((n : ℝ) + 1) * (b + g) with hu
    have hu' : u = n * (b + g) + b + g := by rw [hu]; ring
    have h1 := shared_mono hs (hR n) (hC 0 (n * (b + g) + b)) (hC u (u + b))
      (fun x hx => ⟨hx.1, hx.2.1, comb_subset hP n hx.2.2⟩) (by
        rw [Set.disjoint_left]
        rintro x ⟨-, -, h2⟩ ⟨-, -, h3⟩
        linarith [h2.2, h3.1])
    have h2 := hf (high i j l a 0) k 0 (n * (b + g) + b) u (u + b) (fun m hm => by
        rcases hall m with rfl | rfl | rfl
        · simpa [high] using hl
        · simpa [high, hij.symm] using ha
        · exact absurd rfl hm) (by linarith) (by linarith) (by linarith)
    have e1 : Finset.univ.erase k = {i, j} := by
      ext m
      simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_insert,
        Finset.mem_singleton]
      omega
    rw [shared, slab_union, slab_eq_prism hij hik hjk, slab_eq_prism hij hik hjk, e1,
      Finset.prod_pair hij, show u - (n * (b + g) + b) = g by linarith] at h2
    simp only [high, ite_true, hij.symm, ite_false] at h2
    have h3 : s (prism i j k l (Ico 0 a) (Ico u (u + b))) = s (box (high i j l a b)) := by
      rw [entropy_prism hs hij hik hjk, sub_zero, add_sub_cancel_left]
    rw [h3] at h1 h2
    rw [comb, prism_union_right]
    push_cast
    linarith

theorem rows_le (hs : IsBlockEntropy s) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (l X P b : ℝ) (n : ℕ) : s (prism i j k l (Ico 0 X) (comb P b n)) ≤
      (n + 1) * s (box (high i j l X b)) := by
  induction n with
  | zero =>
    rw [comb, entropy_prism hs hij hik hjk, sub_zero, sub_zero]
    simp
  | succ n ih =>
    have h1 := union_le hs (rows_mem_blocks hij hik hjk l 0 X P b n)
      (prism_mem_blocks hij hik hjk l 0 X ((n + 1) * P) ((n + 1) * P + b))
    rw [entropy_prism hs hij hik hjk, sub_zero, add_sub_cancel_left] at h1
    rw [comb, prism_union_right]
    push_cast
    linarith

theorem grid_le {ε : ℝ} {η : ℝ → ℝ} (hs : IsBlockEntropy s) (hε : 0 < ε)
    (hf : ShareFadesAcross s ε η) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) {l a b g X Y : ℝ}
    (hl : ε ≤ l) (ha : ε ≤ a) (hb : ε ≤ b) (hg : ε ≤ g) (m n : ℕ)
    (hX : m * (a + g) + a ≤ X) (hY : n * (b + g) + b ≤ Y) :
    (m + 1) * ((n + 1) * s (box (high i j l a b)) - n * (η g * (l * a))) ≤
      (n + 1) * s (box (high i j l X b)) + (m + 1) * s (box (high i j l a Y)) := by
  set c := (n + 1) * s (box (high i j l a b)) - n * (η g * (l * a)) with hc
  set R := prism i j k l (Ico 0 X) (comb (b + g) b n) with hR
  have hRb : R ∈ blocks := rows_mem_blocks hij hik hjk l 0 X (b + g) b n
  have hP : 0 ≤ b + g := by linarith
  have hQ : 0 ≤ a + g := by linarith
  have hcross (y : ℝ) (h0 : 0 ≤ y) (h1 : y + a ≤ X) :
      R ∩ prism i j k l (Ico y (y + a)) (Ico 0 Y) =
        prism i j k l (Ico y (y + a)) (comb (b + g) b n) := by
    ext x
    constructor
    · rintro ⟨⟨h2, h3, h4⟩, h5, h6, h7⟩
      exact ⟨h2, h6, h4⟩
    · rintro ⟨h2, h3, h4⟩
      have h5 := comb_subset hP n h4
      exact ⟨⟨h2, ⟨h0.trans h3.1, h3.2.trans_le h1⟩, h4⟩, h2, h3, h5.1, h5.2.trans_le hY⟩
  have key : ∀ m' : ℕ, m' * (a + g) + a ≤ X →
      s (R ∪ prism i j k l (comb (a + g) a m') (Ico 0 Y)) + (m' + 1) * c ≤
        s R + (m' + 1) * s (box (high i j l a Y)) := fun m' => by
    induction m' with
    | zero =>
      intro h
      have h1 := hs.strongSubadditive R hRb _ (prism_mem_blocks hij hik hjk l 0 (0 + a) 0 Y)
      rw [hcross 0 le_rfl (by simpa using h), entropy_prism hs hij hik hjk, sub_zero, sub_zero]
        at h1
      have h2 := column_ge hs hε hf hij hik hjk hl ha hb hg 0 n
      rw [zero_add] at h1 h2
      rw [comb]
      simp only [Nat.cast_zero, zero_add, one_mul]
      linarith
    | succ m' ih =>
      intro h
      push_cast at h ih ⊢
      have h0 : 0 ≤ (m' : ℝ) * (a + g) := by positivity
      have h1 := ih (by linarith)
      set y := ((m' : ℝ) + 1) * (a + g) with hy
      have hy' : y = m' * (a + g) + a + g := by rw [hy]; ring
      set W := prism i j k l (comb (a + g) a m') (Ico 0 Y) with hW
      have hWb : W ∈ blocks := columns_mem_blocks hij hik hjk l 0 Y (a + g) a m'
      have h2 := hs.strongSubadditive (R ∪ W) (union_mem_blocks hRb hWb) _
        (prism_mem_blocks hij hik hjk l y (y + a) 0 Y)
      have hd : W ∩ prism i j k l (Ico y (y + a)) (Ico 0 Y) = ∅ := by
        rw [← disjoint_iff_inter_eq_empty, Set.disjoint_left]
        rintro x ⟨-, h3, -⟩ ⟨-, h4, -⟩
        linarith [(comb_subset hQ m' h3).2, h4.1]
      rw [union_inter_distrib_right, hd, union_empty, hcross y (by linarith) h,
        entropy_prism hs hij hik hjk, sub_zero, add_sub_cancel_left] at h2
      have h3 := column_ge hs hε hf hij hik hjk hl ha hb hg y n
      rw [comb, prism_union_left, ← union_assoc]
      linarith
  have h1 := key m hX
  have h2 := rows_le hs hij hik hjk l X (b + g) b n
  have h3 := hs.nonneg _
    (union_mem_blocks hRb (columns_mem_blocks hij hik hjk l 0 Y (a + g) a m))
  linarith

theorem square_grid_le {ε : ℝ} {η : ℝ → ℝ} (hs : IsBlockEntropy s) (hε : 0 < ε)
    (hf : ShareFadesAcross s ε η) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) {l w g X : ℝ}
    (hl : ε ≤ l) (hw : ε ≤ w) (hg : ε ≤ g) (hX : 0 ≤ X) :
    ⌊X / (w + g)⌋₊ * s (box (high i j l w w)) ≤ ⌊X / (w + g)⌋₊ * (|η g| * (l * w)) +
      (s (box (high i j l X w)) + s (box (high i j l w X))) := by
  have h0 := hs.nonneg _ (cuboid_mem_blocks 0 (high i j l X w))
  have h0' := hs.nonneg _ (cuboid_mem_blocks 0 (high i j l w X))
  change 0 ≤ s (box _) at h0 h0'
  have hP : 0 < w + g := by linarith
  rcases Nat.eq_zero_or_pos ⌊X / (w + g)⌋₊ with h | h
  · rw [h]
    simp only [Nat.cast_zero, zero_mul, zero_add]
    linarith
  · obtain ⟨n, hn⟩ : ∃ n, ⌊X / (w + g)⌋₊ = n + 1 := ⟨_, (Nat.succ_pred_eq_of_pos h).symm⟩
    have h1 := (le_div_iff₀ hP).mp (Nat.floor_le (div_nonneg hX hP.le))
    rw [hn] at h1 ⊢
    push_cast at h1 ⊢
    have h2 : (n : ℝ) * (w + g) + w ≤ X := by linarith
    have h3 := grid_le hs hε hf hij hik hjk hl hw hw hg n n h2 h2
    rw [← mul_add] at h3
    have h4 := le_of_mul_le_mul_left h3 (by positivity)
    have h5 : 0 ≤ l * w := mul_nonneg (hε.le.trans hl) (hε.le.trans hw)
    have h6 := mul_le_mul_of_nonneg_right (le_abs_self (η g)) h5
    have h7 : (n : ℝ) * (η g * (l * w)) ≤ (n + 1) * (|η g| * (l * w)) := by
      have h8 : 0 ≤ |η g| * (l * w) := by positivity
      have h9 := mul_le_mul_of_nonneg_left h6 (Nat.cast_nonneg (α := ℝ) n)
      linarith
    linarith

end

assert_no_sorry square_grid_le
assert_pure_kernel grid_le
assert_pure_kernel square_grid_le

end PhysProof.Gravity.BoxEntropyGrid
