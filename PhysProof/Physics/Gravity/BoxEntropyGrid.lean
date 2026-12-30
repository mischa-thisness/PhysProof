import PhysProof.Physics.Gravity.OneSurfaceFactor

/-! Entropy of a Lattice of Boxes — Three families of plates cross in a lattice of boxes that lie far apart. If the quantum rules hold and sharing fades, the entropy of one such box is bounded by that of the plates, shared over many boxes. -/

open Set Function PhysProof.Gravity.CellEntropyBound PhysProof.Gravity.BoxEntropy
  PhysProof.Gravity.LargeBoxEntropy PhysProof.Gravity.OneSurfaceFactor

noncomputable section

namespace PhysProof.Gravity.BoxEntropyGrid

def comb (P b : ℝ) : ℕ → Set ℝ
  | 0 => Ico 0 b
  | n + 1 => comb P b n ∪ Ico ((n + 1) * P) ((n + 1) * P + b)

def tri (I : Fin 3 → Set ℝ) : Set Space := {x | ∀ j, x j ∈ I j}

inductive IsBars : Set ℝ → Prop
  | ico (a b : ℝ) : IsBars (Ico a b)
  | union {A B : Set ℝ} (hA : IsBars A) (hB : IsBars B) : IsBars (A ∪ B)

theorem isBars_comb (P b : ℝ) (n : ℕ) : IsBars (comb P b n) := by
  induction n with
  | zero => exact .ico 0 b
  | succ n ih => exact ih.union (.ico _ _)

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

theorem mem_tri_update {I : Fin 3 → Set ℝ} {d : Fin 3} {A : Set ℝ} {x : Space} :
    x ∈ tri (update I d A) ↔ x d ∈ A ∧ ∀ j ≠ d, x j ∈ I j := by
  constructor
  · intro h
    exact ⟨by simpa using h d, fun j hj => by simpa [hj] using h j⟩
  · rintro ⟨h1, h2⟩ j
    by_cases hj : j = d
    · subst hj
      simpa using h1
    · simpa [hj] using h2 j hj

theorem tri_update_union (I : Fin 3 → Set ℝ) (d : Fin 3) (A B : Set ℝ) :
    tri (update I d (A ∪ B)) = tri (update I d A) ∪ tri (update I d B) := by
  ext x
  rw [mem_union, mem_tri_update, mem_tri_update, mem_tri_update, mem_union]
  tauto

theorem tri_Ico (a b : Fin 3 → ℝ) : (tri fun j => Ico (a j) (b j)) = cuboid a b := rfl

theorem slab_eq_tri (M : Fin 3 → ℝ) (d : Fin 3) (J : Set ℝ) :
    slab M d J = tri (update (fun j => Ico 0 (M j)) d J) := by
  ext x
  rw [mem_tri_update]
  rfl

theorem tri_mem_blocks {I : Fin 3 → Set ℝ} (hI : ∀ j, IsBars (I j)) : tri I ∈ blocks := by
  have step (d : Fin 3) (I : Fin 3 → Set ℝ) {A : Set ℝ} (hA : IsBars A)
      (h : ∀ a b, tri (update I d (Ico a b)) ∈ blocks) : tri (update I d A) ∈ blocks := by
    induction hA with
    | ico a b => exact h a b
    | union _ _ h1 h2 =>
      rw [tri_update_union]
      exact union_mem_blocks h1 h2
  rw [← update_eq_self 0 I]
  refine step 0 I (hI 0) fun a a' => ?_
  rw [← update_eq_self 1 (update I 0 _)]
  refine step 1 _ (by simpa using hI 1) fun b b' => ?_
  rw [← update_eq_self 2 (update (update I 0 _) 1 _)]
  refine step 2 _ (by simpa using hI 2) fun c c' => ?_
  rw [show update (update (update I 0 (Ico a a')) 1 (Ico b b')) 2 (Ico c c') =
    fun j => Ico ((![a, b, c] : Fin 3 → ℝ) j) ((![a', b', c'] : Fin 3 → ℝ) j) by
      ext1 j; fin_cases j <;> simp, tri_Ico]
  exact cuboid_mem_blocks _ _

section

variable {s : Set Space → ℝ}

theorem union_le (hs : IsBlockEntropy s) {X Y : Set Space} (hX : X ∈ blocks) (hY : Y ∈ blocks) :
    s (X ∪ Y) ≤ s X + s Y := by
  linarith [hs.strongSubadditive X hX Y hY, hs.nonneg _ (inter_mem_blocks hX hY)]

theorem inter_le (hs : IsBlockEntropy s) {X Y : Set Space} (hX : X ∈ blocks) (hY : Y ∈ blocks) :
    s (X ∩ Y) ≤ s X + s Y := by
  linarith [hs.strongSubadditive X hX Y hY, hs.nonneg _ (union_mem_blocks hX hY)]

theorem shared_mono (hs : IsBlockEntropy s) {A A' B : Set Space} (hA : A ∈ blocks)
    (hA' : A' ∈ blocks) (hB : B ∈ blocks) (h : A ⊆ A') (hd : Disjoint A' B) :
    s A + s B - s (A ∪ B) ≤ s A' + s B - s (A' ∪ B) := by
  have h1 := hs.strongSubadditive (A ∪ B) (union_mem_blocks hA hB) A' hA'
  rw [union_right_comm, union_eq_self_of_subset_left h, union_inter_distrib_right,
    inter_eq_self_of_subset_left h, inter_comm B, hd.inter_eq, union_empty] at h1
  linarith

theorem entropy_tri_shift (hs : IsBlockEntropy s) {I : Fin 3 → Set ℝ} (hI : ∀ j, IsBars (I j))
    (d : Fin 3) (u b : ℝ) :
    s (tri (update I d (Ico u (u + b)))) = s (tri (update I d (Ico 0 b))) := by
  have hb : tri (update I d (Ico 0 b)) ∈ blocks := tri_mem_blocks fun j => by
    by_cases hj : j = d
    · subst hj
      simpa using IsBars.ico 0 b
    · simpa [hj] using hI j
  rw [← hs.shift (EuclideanSpace.single d u) _ hb]
  congr 1
  ext x
  constructor
  · intro hx
    obtain ⟨h1, h2⟩ := mem_tri_update.mp hx
    refine ⟨x - EuclideanSpace.single d u, mem_tri_update.mpr ⟨?_, fun j hj => ?_⟩, by simp⟩
    · simp only [PiLp.sub_apply, PiLp.single_apply, ite_true, mem_Ico]
      exact ⟨by linarith [h1.1], by linarith [h1.2]⟩
    · simpa [hj] using h2 j hj
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨h1, h2⟩ := mem_tri_update.mp hx
    refine mem_tri_update.mpr ⟨?_, fun j hj => ?_⟩
    · simp only [PiLp.add_apply, PiLp.single_apply, ite_true, mem_Ico]
      exact ⟨by linarith [h1.1], by linarith [h1.2]⟩
    · simpa [hj] using h2 j hj

theorem isBars_update {I : Fin 3 → Set ℝ} (hI : ∀ j, IsBars (I j)) (d : Fin 3) {A : Set ℝ}
    (hA : IsBars A) (j : Fin 3) : IsBars (update I d A j) := by
  by_cases hj : j = d
  · subst hj
    simpa using hA
  · simpa [hj] using hI j

theorem row_le (hs : IsBlockEntropy s) {I : Fin 3 → Set ℝ} (hI : ∀ j, IsBars (I j)) (d : Fin 3)
    (P b : ℝ) (n : ℕ) :
    s (tri (update I d (comb P b n))) ≤ (n + 1) * s (tri (update I d (Ico 0 b))) := by
  induction n with
  | zero => simp [comb]
  | succ n ih =>
    have h1 := union_le hs (tri_mem_blocks (isBars_update hI d (isBars_comb P b n)))
      (tri_mem_blocks (isBars_update hI d (.ico ((n + 1) * P) ((n + 1) * P + b))))
    rw [entropy_tri_shift hs hI] at h1
    rw [comb, tri_update_union]
    push_cast
    linarith

theorem row_ge {ε : ℝ} {η : ℝ → ℝ} (hs : IsBlockEntropy s) (hε : 0 < ε)
    (hf : ShareFadesAcross s ε η) {I : Fin 3 → Set ℝ} (hI : ∀ j, IsBars (I j)) (d : Fin 3)
    {M : Fin 3 → ℝ} (hM : ∀ j ≠ d, ε ≤ M j) (hIM : ∀ j ≠ d, I j ⊆ Ico 0 (M j)) {b g : ℝ}
    (hb : ε ≤ b) (hg : ε ≤ g) (n : ℕ) :
    (n + 1) * s (tri (update I d (Ico 0 b))) - n * (η g * ∏ j ∈ Finset.univ.erase d, M j) ≤
      s (tri (update I d (comb (b + g) b n))) := by
  induction n with
  | zero => simp [comb]
  | succ n ih =>
    have hP : 0 ≤ b + g := by linarith
    have hn : 0 ≤ (n : ℝ) * (b + g) := by positivity
    set u := ((n : ℝ) + 1) * (b + g) with hu
    have hu' : u = n * (b + g) + b + g := by rw [hu]; ring
    set A := tri (update I d (comb (b + g) b n)) with hA
    set B := tri (update I d (Ico u (u + b))) with hB
    set A' := slab M d (Ico 0 (n * (b + g) + b)) with hA'
    set B' := slab M d (Ico u (u + b)) with hB'
    have hAb : A ∈ blocks := tri_mem_blocks (isBars_update hI d (isBars_comb _ b n))
    have hBb : B ∈ blocks := tri_mem_blocks (isBars_update hI d (.ico _ _))
    have hAA : A ⊆ A' := fun x hx => by
      obtain ⟨h1, h2⟩ := mem_tri_update.mp hx
      exact ⟨comb_subset hP n h1, fun j hj => hIM j hj (h2 j hj)⟩
    have hBB : B ⊆ B' := fun x hx => by
      obtain ⟨h1, h2⟩ := mem_tri_update.mp hx
      exact ⟨h1, fun j hj => hIM j hj (h2 j hj)⟩
    have hd : Disjoint A' B' := by
      rw [Set.disjoint_left]
      rintro x ⟨h1, -⟩ ⟨h2, -⟩
      linarith [h1.2, h2.1]
    have h1 := shared_mono hs hAb (slab_mem_blocks M d _ _) hBb hAA (hd.mono_right hBB)
    have h2 := shared_mono hs hBb (slab_mem_blocks M d _ _) (slab_mem_blocks M d 0 _) hBB hd.symm
    have h3 := hf M d 0 (n * (b + g) + b) u (u + b) hM (by linarith) (by linarith) (by linarith)
    rw [shared, slab_union, show u - (n * (b + g) + b) = g by linarith] at h3
    rw [union_comm B, union_comm B'] at h2
    have h4 : s B = s (tri (update I d (Ico 0 b))) := entropy_tri_shift hs hI d u b
    rw [comb, tri_update_union]
    push_cast
    linarith

theorem update_zero (a b c x : Set ℝ) : update ![a, b, c] 0 x = ![x, b, c] := by
  ext1 j; fin_cases j <;> simp

theorem update_one (a b c x : Set ℝ) : update ![a, b, c] 1 x = ![a, x, c] := by
  ext1 j; fin_cases j <;> simp

theorem update_two (a b c x : Set ℝ) : update ![a, b, c] 2 x = ![a, b, x] := by
  ext1 j; fin_cases j <;> simp

theorem isBars_three {A B C : Set ℝ} (hA : IsBars A) (hB : IsBars B) (hC : IsBars C)
    (j : Fin 3) : IsBars ((![A, B, C] : Fin 3 → Set ℝ) j) := by
  fin_cases j
  exacts [hA, hB, hC]

theorem tri_eq_box (a b c : ℝ) : tri ![Ico 0 a, Ico 0 b, Ico 0 c] = box ![a, b, c] := by
  rw [box, ← tri_Ico]
  congr 1
  ext1 j; fin_cases j <;> simp

theorem lattice_le {ε : ℝ} {η : ℝ → ℝ} (hs : IsBlockEntropy s) (hε : 0 < ε)
    (hf : ShareFadesAcross s ε η) {a b c p q r X Y Z : ℝ} (ha : ε ≤ a) (hb : ε ≤ b) (hc : ε ≤ c)
    (hp : ε ≤ p) (hq : ε ≤ q) (hr : ε ≤ r) (l m n : ℕ) (hX : l * (a + p) + a ≤ X)
    (hY : m * (b + q) + b ≤ Y) (hZ : n * (c + r) + c ≤ Z) :
    (l + 1) * ((m + 1) * ((n + 1) * s (box ![a, b, c]) - n * (η r * (a * b))) -
        m * (η q * (a * Z))) - l * (η p * (Y * Z)) ≤
      (l + 1) * s (box ![a, Y, Z]) + (m + 1) * s (box ![X, b, Z]) +
        (n + 1) * s (box ![X, Y, c]) := by
  set A := comb (a + p) a l with hA
  set B := comb (b + q) b m with hB
  set C := comb (c + r) c n with hC
  have hAX : A ⊆ Ico 0 X := (comb_subset (by linarith) l).trans (Ico_subset_Ico_right hX)
  have hBY : B ⊆ Ico 0 Y := (comb_subset (by linarith) m).trans (Ico_subset_Ico_right hY)
  have hCZ : C ⊆ Ico 0 Z := (comb_subset (by linarith) n).trans (Ico_subset_Ico_right hZ)
  have hAi : IsBars A := isBars_comb _ _ _
  have hBi : IsBars B := isBars_comb _ _ _
  have hCi : IsBars C := isBars_comb _ _ _
  have hYε : ε ≤ Y := by
    have : 0 ≤ (m : ℝ) * (b + q) := mul_nonneg (Nat.cast_nonneg m) (by linarith)
    linarith
  have hZε : ε ≤ Z := by
    have : 0 ≤ (n : ℝ) * (c + r) := mul_nonneg (Nat.cast_nonneg n) (by linarith)
    linarith
  have e0 : Finset.univ.erase (0 : Fin 3) = {1, 2} := by decide
  have e1 : Finset.univ.erase (1 : Fin 3) = {0, 2} := by decide
  have e2 : Finset.univ.erase (2 : Fin 3) = {0, 1} := by decide
  have h2 := row_ge hs hε hf (I := ![Ico 0 a, Ico 0 b, C]) (isBars_three (.ico _ _) (.ico _ _) hCi)
    2 (M := ![a, b, c]) (fun j _ => by fin_cases j; exacts [ha, hb, hc])
    (fun j hj => by fin_cases j; exacts [subset_rfl, subset_rfl, absurd rfl hj]) hc hr n
  have h1 := row_ge hs hε hf (I := ![Ico 0 a, B, C]) (isBars_three (.ico _ _) hBi hCi)
    1 (M := ![a, b, Z]) (fun j _ => by fin_cases j; exacts [ha, hb, hZε])
    (fun j hj => by fin_cases j; exacts [subset_rfl, absurd rfl hj, hCZ]) hb hq m
  have h0 := row_ge hs hε hf (I := ![A, B, C]) (isBars_three hAi hBi hCi)
    0 (M := ![a, Y, Z]) (fun j _ => by fin_cases j; exacts [ha, hYε, hZε])
    (fun j hj => by fin_cases j; exacts [absurd rfl hj, hBY, hCZ]) ha hp l
  rw [update_two, update_two, tri_eq_box, e2, Finset.prod_pair (by decide)] at h2
  rw [update_one, update_one, e1, Finset.prod_pair (by decide)] at h1
  rw [update_zero, update_zero, e0, Finset.prod_pair (by decide)] at h0
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h0 h1 h2
  have k0 := row_le hs (I := ![A, Ico 0 Y, Ico 0 Z]) (isBars_three hAi (.ico _ _) (.ico _ _))
    0 (a + p) a l
  have k1 := row_le hs (I := ![Ico 0 X, B, Ico 0 Z]) (isBars_three (.ico _ _) hBi (.ico _ _))
    1 (b + q) b m
  have k2 := row_le hs (I := ![Ico 0 X, Ico 0 Y, C]) (isBars_three (.ico _ _) (.ico _ _) hCi)
    2 (c + r) c n
  rw [update_zero, update_zero, tri_eq_box] at k0
  rw [update_one, update_one, tri_eq_box] at k1
  rw [update_two, update_two, tri_eq_box] at k2
  have m0 : tri ![A, Ico 0 Y, Ico 0 Z] ∈ blocks :=
    tri_mem_blocks (isBars_three hAi (.ico _ _) (.ico _ _))
  have m1 : tri ![Ico 0 X, B, Ico 0 Z] ∈ blocks :=
    tri_mem_blocks (isBars_three (.ico _ _) hBi (.ico _ _))
  have m2 : tri ![Ico 0 X, Ico 0 Y, C] ∈ blocks :=
    tri_mem_blocks (isBars_three (.ico _ _) (.ico _ _) hCi)
  have j1 := inter_le hs m0 m1
  have j2 := inter_le hs (inter_mem_blocks m0 m1) m2
  have hmeet : tri ![A, Ico 0 Y, Ico 0 Z] ∩ tri ![Ico 0 X, B, Ico 0 Z] ∩
      tri ![Ico 0 X, Ico 0 Y, C] = tri ![A, B, C] := by
    ext x
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩ j
      fin_cases j
      exacts [h1 0, h2 1, h3 2]
    · intro h
      refine ⟨⟨fun j => ?_, fun j => ?_⟩, fun j => ?_⟩ <;> fin_cases j
      exacts [h 0, hBY (h 1), hCZ (h 2), hAX (h 0), h 1, hCZ (h 2), hAX (h 0), hBY (h 1), h 2]
  rw [hmeet] at j2
  have i1 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ (m : ℝ) + 1 by positivity)
  have i0 := mul_le_mul_of_nonneg_left (show (m + 1) * ((n + 1) * s (box ![a, b, c]) -
    n * (η r * (a * b))) - m * (η q * (a * Z)) ≤ s (tri ![Ico 0 a, B, C]) by linarith)
    (show 0 ≤ (l : ℝ) + 1 by positivity)
  linarith

end

assert_no_sorry lattice_le
assert_pure_kernel lattice_le

end PhysProof.Gravity.BoxEntropyGrid
