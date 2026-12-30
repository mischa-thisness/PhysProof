import PhysProof.Physics.Gravity.CellEntropyBound

/-! Volume and Surface Terms of a Box's Entropy — If facing boxes share nothing and entropy obeys the quantum rules everywhere alike, all assumed, a box's entropy is a polynomial in its sides; without fast growth, only surface terms. -/

open Set Filter Topology PhysProof.Gravity.CellEntropyBound

noncomputable section

namespace PhysProof.Gravity.BoxEntropy

theorem mono_of_strongSubadditive {f : ℝ → ℝ} (h0 : ∀ x, 0 < x → 0 ≤ f x)
    (hs : ∀ x y z, 0 < z → z ≤ x → z ≤ y → f (x + y - z) + f z ≤ f x + f y) {x y : ℝ}
    (hx : 0 < x) (hxy : x ≤ y) : f x ≤ f y := by
  by_contra! hlt
  set d := f x - f y with hd
  have hd0 : 0 < d := by linarith
  set h := y - x with hh
  have hh0 : 0 ≤ h := by linarith
  have key : ∀ n : ℕ, f (y + (n + 1) * h) ≤ f (y + n * h) - d := fun n => by
    induction n with
    | zero =>
      have h1 := hs y y x hx hxy hxy
      have e1 : y + y - x = y + ((0 : ℕ) + 1) * h := by push_cast; rw [hh]; ring
      rw [e1] at h1
      simp only [Nat.cast_zero, zero_mul, add_zero] at h1 ⊢
      linarith
    | succ n ih =>
      have hnh : 0 ≤ (n : ℝ) * h := by positivity
      have h1 := hs (y + (n + 1) * h) (y + (n + 1) * h) (y + n * h) (by linarith)
        (by linarith) (by linarith)
      have e1 : y + (n + 1) * h + (y + (n + 1) * h) - (y + n * h) =
          y + ((n + 1 : ℕ) + 1) * h := by push_cast; ring
      rw [e1] at h1
      push_cast at h1 ih ⊢
      linarith
  have hall : ∀ n : ℕ, f (y + n * h) ≤ f y - n * d := fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
      have := key n
      push_cast at this ⊢
      linarith
  obtain ⟨n, hn⟩ := exists_nat_gt (f y / d)
  have h1 := (div_lt_iff₀ hd0).mp hn
  have h2 := h0 (y + n * h) (by have : 0 ≤ (n : ℝ) * h := by positivity
                                linarith)
  linarith [hall n]

theorem linear_of_additive {h : ℝ → ℝ} (h0 : ∀ x, 0 < x → 0 ≤ h x)
    (hadd : ∀ x y, 0 < x → 0 < y → h (x + y) = h x + h y) {x : ℝ} (hx : 0 < x) :
    h x = h 1 * x := by
  have hmono : ∀ x y, 0 < x → x ≤ y → h x ≤ h y := fun x y hx hxy => by
    rcases hxy.eq_or_lt with rfl | hlt
    · rfl
    · have h1 := hadd x (y - x) hx (by linarith)
      rw [add_sub_cancel] at h1
      linarith [h0 (y - x) (by linarith)]
  have hmul : ∀ x, 0 < x → ∀ n : ℕ, h ((n + 1) * x) = (n + 1) * h x := fun x hx n => by
    induction n with
    | zero => simp
    | succ n ih =>
      have h1 := hadd ((n + 1) * x) x (by positivity) hx
      push_cast at h1 ih ⊢
      rw [show ((n : ℝ) + 1 + 1) * x = (n + 1) * x + x by ring, h1, ih]
      ring
  have h1 := h0 1 one_pos
  have key : ∀ n : ℕ, |(n + 1) * (h x - h 1 * x)| ≤ 2 * h 1 := fun n => by
    set y := ((n : ℝ) + 1) * x with hy
    have hy0 : 0 < y := by positivity
    have e1 : (n + 1) * (h x - h 1 * x) = h y - h 1 * y := by rw [hmul x hx n]; ring
    have hup : h y ≤ (⌊y⌋₊ + 1) * h 1 := by
      have h2 := hmono y (⌊y⌋₊ + 1) hy0 (Nat.lt_floor_add_one y).le
      have h3 := hmul 1 one_pos ⌊y⌋₊
      rw [mul_one] at h3
      linarith
    have hlo : (⌊y⌋₊ - 1 : ℝ) * h 1 ≤ h y := by
      rcases Nat.eq_zero_or_pos ⌊y⌋₊ with h2 | h2
      · rw [h2]
        have := h0 y hy0
        push_cast
        linarith
      · obtain ⟨m, hm⟩ : ∃ m, ⌊y⌋₊ = m + 1 := ⟨⌊y⌋₊ - 1, by omega⟩
        have h3 := hmul 1 one_pos m
        have h4 : ((m : ℝ) + 1) ≤ y := by exact_mod_cast hm ▸ Nat.floor_le hy0.le
        have h5 := hmono (m + 1) y (by positivity) h4
        rw [mul_one] at h3
        rw [hm]
        push_cast
        linarith
    have h2 := Nat.floor_le hy0.le
    have h3 := Nat.lt_floor_add_one y
    rw [e1, abs_le]
    constructor <;> nlinarith
  by_contra hne
  have hpos : 0 < |h x - h 1 * x| := abs_pos.mpr (sub_ne_zero.mpr hne)
  obtain ⟨n, hn⟩ := exists_nat_gt (2 * h 1 / |h x - h 1 * x|)
  have h2 := (div_lt_iff₀ hpos).mp hn
  have h3 := key n
  rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < n + 1)] at h3
  linarith

theorem affine_of_cuts {f : ℝ → ℝ} (h0 : ∀ x, 0 < x → 0 ≤ f x)
    (hs : ∀ x y z, 0 < z → z ≤ x → z ≤ y → f (x + y - z) + f z ≤ f x + f y)
    (hglue : ∀ a b w z, 0 < w → 0 < z → z ≤ a → z ≤ b →
      f (a + w + b) + 2 * f z ≤ f a + f b + f (w + 2 * z))
    (hcut : ∀ a b w, 0 < a → 0 < b → 0 < w → f a + f b ≤ f (a + w + b) + f w) :
    ∃ c m : ℝ, ∀ x, 0 < x → f x = c + m * x := by
  have hmono : ∀ x y, 0 < x → x ≤ y → f x ≤ f y := fun x y hx hxy =>
    mono_of_strongSubadditive h0 hs hx hxy
  set c := sInf (f '' Ioi 0) with hc
  have hbdd : BddBelow (f '' Ioi 0) := ⟨0, by rintro _ ⟨x, hx, rfl⟩; exact h0 x hx⟩
  have hcle : ∀ x, 0 < x → c ≤ f x := fun x hx => csInf_le hbdd ⟨x, hx, rfl⟩
  have hthin : ∀ e, 0 < e → ∃ w, 0 < w ∧ ∀ z, 0 < z → z ≤ w → f z < c + e := fun e he => by
    obtain ⟨_, ⟨w, hw, rfl⟩, hlt⟩ := exists_lt_of_csInf_lt (nonempty_Ioi.image f)
      (show sInf (f '' Ioi 0) < c + e by linarith)
    exact ⟨w, hw, fun z hz hzw => (hmono z w hz hzw).trans_lt hlt⟩
  have hup : ∀ a b, 0 < a → 0 < b → f (a + b) ≤ f a + f b - c := fun a b ha hb => by
    refine le_of_forall_pos_le_add fun e he => ?_
    obtain ⟨w, hw, hwe⟩ := hthin e he
    have hz : 0 < min (w / 3) (min a b) := lt_min (by positivity) (lt_min ha hb)
    set z := min (w / 3) (min a b) with hzdef
    have hz1 : z ≤ w / 3 := min_le_left _ _
    have hz2 : z ≤ a := (min_le_right _ _).trans (min_le_left _ _)
    have hz3 : z ≤ b := (min_le_right _ _).trans (min_le_right _ _)
    have h1 := hglue a b z z hz hz hz2 hz3
    have h2 := hwe (z + 2 * z) (by positivity) (by linarith)
    have h3 := hmono (a + b) (a + z + b) (by positivity) (by linarith)
    linarith [hcle z hz]
  have hlo : ∀ a b, 0 < a → 0 < b → f a + f b - c ≤ f (a + b) := fun a b ha hb => by
    refine le_of_forall_pos_le_add fun e he => ?_
    obtain ⟨w, hw, hwe⟩ := hthin (e / 2) (by positivity)
    have hz : 0 < min w (a / 2) := lt_min hw (by positivity)
    set z := min w (a / 2) with hzdef
    have hz1 : z ≤ a / 2 := min_le_right _ _
    have h1 := hcut (a - z) b z (by linarith) hb hz
    have h2 := hup (a - z) z (by linarith) hz
    rw [sub_add_cancel] at h1 h2
    have h3 := hwe z hz (min_le_left _ _)
    linarith
  refine ⟨c, f 1 - c, fun x hx => ?_⟩
  have h1 : f x - c = (f 1 - c) * x := linear_of_additive (h := fun x => f x - c)
    (fun x hx => sub_nonneg.mpr (hcle x hx))
    (fun x y hx hy => by
      have h2 := hup x y hx hy
      have h3 := hlo x y hx hy
      change f (x + y) - c = f x - c + (f y - c)
      linarith) hx
  linarith

theorem polynomial_of_affine {G : ℝ → ℝ → ℝ → ℝ}
    (hx : ∀ y z, 0 < y → 0 < z → ∃ c m : ℝ, ∀ x, 0 < x → G x y z = c + m * x)
    (hy : ∀ x z, 0 < x → 0 < z → ∃ c m : ℝ, ∀ y, 0 < y → G x y z = c + m * y)
    (hz : ∀ x y, 0 < x → 0 < y → ∃ c m : ℝ, ∀ z, 0 < z → G x y z = c + m * z) :
    ∃ (v : ℝ) (a e : Fin 3 → ℝ) (c : ℝ), ∀ x y z, 0 < x → 0 < y → 0 < z →
      G x y z = v * (x * y * z) + (a 0 * (y * z) + a 1 * (x * z) + a 2 * (x * y)) +
        (e 0 * x + e 1 * y + e 2 * z) + c := by
  have two : (0 : ℝ) < 2 := two_pos
  have h1 : ∀ x y z, 0 < x → 0 < y → 0 < z →
      G x y z = (2 - x) * G 1 y z + (x - 1) * G 2 y z := fun x y z h0 h0' h0'' => by
    obtain ⟨c, m, h⟩ := hx y z h0' h0''
    rw [h x h0, h 1 one_pos, h 2 two]
    ring
  have h2 : ∀ x y z, 0 < x → 0 < y → 0 < z →
      G x y z = (2 - y) * G x 1 z + (y - 1) * G x 2 z := fun x y z h0 h0' h0'' => by
    obtain ⟨c, m, h⟩ := hy x z h0 h0''
    rw [h y h0', h 1 one_pos, h 2 two]
    ring
  have h3 : ∀ x y z, 0 < x → 0 < y → 0 < z →
      G x y z = (2 - z) * G x y 1 + (z - 1) * G x y 2 := fun x y z h0 h0' h0'' => by
    obtain ⟨c, m, h⟩ := hz x y h0 h0'
    rw [h z h0'', h 1 one_pos, h 2 two]
    ring
  refine ⟨-G 1 1 1 + G 1 1 2 + G 1 2 1 - G 1 2 2 + G 2 1 1 - G 2 1 2 - G 2 2 1 + G 2 2 2,
    ![2 * G 1 1 1 - 2 * G 1 1 2 - 2 * G 1 2 1 + 2 * G 1 2 2 - G 2 1 1 + G 2 1 2 + G 2 2 1 - G 2 2 2,
      2 * G 1 1 1 - 2 * G 1 1 2 - G 1 2 1 + G 1 2 2 - 2 * G 2 1 1 + 2 * G 2 1 2 + G 2 2 1 - G 2 2 2,
      2 * G 1 1 1 - G 1 1 2 - 2 * G 1 2 1 + G 1 2 2 - 2 * G 2 1 1 + G 2 1 2 + 2 * G 2 2 1 -
        G 2 2 2],
    ![-4 * G 1 1 1 + 2 * G 1 1 2 + 2 * G 1 2 1 - G 1 2 2 + 4 * G 2 1 1 - 2 * G 2 1 2 -
        2 * G 2 2 1 + G 2 2 2,
      -4 * G 1 1 1 + 2 * G 1 1 2 + 4 * G 1 2 1 - 2 * G 1 2 2 + 2 * G 2 1 1 - G 2 1 2 -
        2 * G 2 2 1 + G 2 2 2,
      -4 * G 1 1 1 + 4 * G 1 1 2 + 2 * G 1 2 1 - 2 * G 1 2 2 + 2 * G 2 1 1 - 2 * G 2 1 2 -
        G 2 2 1 + G 2 2 2],
    8 * G 1 1 1 - 4 * G 1 1 2 - 4 * G 1 2 1 + 2 * G 1 2 2 - 4 * G 2 1 1 + 2 * G 2 1 2 +
        2 * G 2 2 1 - G 2 2 2, fun x y z h0 h0' h0'' => ?_⟩
  rw [h1 x y z h0 h0' h0'', h2 1 y z one_pos h0' h0'', h2 2 y z two h0' h0'',
    h3 1 1 z one_pos one_pos h0'', h3 1 2 z one_pos two h0'', h3 2 1 z two one_pos h0'',
    h3 2 2 z two two h0'']
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

def cuboid (a b : Fin 3 → ℝ) : Set Space := {x | ∀ j, a j ≤ x j ∧ x j < b j}

def box (L : Fin 3 → ℝ) : Set Space := cuboid 0 L

def blocks : Set (Set Space) :=
  {X | ∃ F : Finset ((Fin 3 → ℝ) × (Fin 3 → ℝ)), X = ⋃ p ∈ F, cuboid p.1 p.2}

set_option genInjectivity false in
set_option genSizeOfSpec false in
structure IsBlockEntropy (s : Set Space → ℝ) : Prop where
  nonneg : ∀ X ∈ blocks, 0 ≤ s X
  strongSubadditive : ∀ X ∈ blocks, ∀ Y ∈ blocks, s (X ∪ Y) + s (X ∩ Y) ≤ s X + s Y
  triangle : ∀ X ∈ blocks, ∀ Y ∈ blocks, Disjoint X Y → s X ≤ s (X ∪ Y) + s Y
  shift : ∀ (a : Space), ∀ X ∈ blocks, s ((· + a) '' X) = s X

theorem cuboid_mem_blocks (a b : Fin 3 → ℝ) : cuboid a b ∈ blocks := ⟨{(a, b)}, by simp⟩

theorem union_mem_blocks {X Y : Set Space} (hX : X ∈ blocks) (hY : Y ∈ blocks) :
    X ∪ Y ∈ blocks := by
  classical
  obtain ⟨F, rfl⟩ := hX
  obtain ⟨G, rfl⟩ := hY
  exact ⟨F ∪ G, by rw [Finset.set_biUnion_union]⟩

theorem cuboid_inter (a b a' b' : Fin 3 → ℝ) :
    cuboid a b ∩ cuboid a' b' = cuboid (a ⊔ a') (b ⊓ b') := by
  ext x
  simp only [cuboid, mem_inter_iff, mem_ofPred_eq, Pi.sup_apply, Pi.inf_apply, sup_le_iff,
    lt_inf_iff]
  exact ⟨fun h j => ⟨⟨(h.1 j).1, (h.2 j).1⟩, (h.1 j).2, (h.2 j).2⟩,
    fun h => ⟨fun j => ⟨(h j).1.1, (h j).2.1⟩, fun j => ⟨(h j).1.2, (h j).2.2⟩⟩⟩

theorem inter_mem_blocks {X Y : Set Space} (hX : X ∈ blocks) (hY : Y ∈ blocks) :
    X ∩ Y ∈ blocks := by
  classical
  obtain ⟨F, rfl⟩ := hX
  obtain ⟨G, rfl⟩ := hY
  refine ⟨(F ×ˢ G).image fun q => (q.1.1 ⊔ q.2.1, q.1.2 ⊓ q.2.2), ?_⟩
  ext x
  simp only [mem_inter_iff, mem_iUnion, Finset.mem_image, Finset.mem_product, exists_prop]
  constructor
  · rintro ⟨⟨p, hp, hxp⟩, q, hq, hxq⟩
    exact ⟨_, ⟨(p, q), ⟨hp, hq⟩, rfl⟩, by rw [← cuboid_inter]; exact ⟨hxp, hxq⟩⟩
  · rintro ⟨_, ⟨⟨p, q⟩, ⟨hp, hq⟩, rfl⟩, hx⟩
    rw [← cuboid_inter] at hx
    exact ⟨⟨p, hp, hx.1⟩, q, hq, hx.2⟩

def slab (L : Fin 3 → ℝ) (i : Fin 3) (I : Set ℝ) : Set Space :=
  {x | x i ∈ I ∧ ∀ j ≠ i, 0 ≤ x j ∧ x j < L j}

theorem slab_Ico (L : Fin 3 → ℝ) (i : Fin 3) (u v : ℝ) :
    slab L i (Ico u v) = cuboid (Function.update 0 i u) (Function.update L i v) := by
  ext x
  constructor
  · rintro ⟨h1, h2⟩ j
    by_cases hj : j = i
    · subst hj
      simpa using h1
    · simpa [Function.update_of_ne hj] using h2 j hj
  · intro h
    refine ⟨by simpa using h i, fun j hj => ?_⟩
    simpa [Function.update_of_ne hj] using h j

theorem slab_mem_blocks (L : Fin 3 → ℝ) (i : Fin 3) (u v : ℝ) : slab L i (Ico u v) ∈ blocks :=
  slab_Ico L i u v ▸ cuboid_mem_blocks _ _

theorem slab_union (L : Fin 3 → ℝ) (i : Fin 3) (I J : Set ℝ) :
    slab L i (I ∪ J) = slab L i I ∪ slab L i J := by
  ext x
  simp only [slab, mem_union, mem_ofPred_eq]
  tauto

theorem slab_inter (L : Fin 3 → ℝ) (i : Fin 3) (I J : Set ℝ) :
    slab L i (I ∩ J) = slab L i I ∩ slab L i J := by
  ext x
  simp only [slab, mem_inter_iff, mem_ofPred_eq]
  tauto

def shared (s : Set Space → ℝ) (L : Fin 3 → ℝ) (i : Fin 3) (u v u' v' : ℝ) : ℝ :=
  s (slab L i (Ico u v)) + s (slab L i (Ico u' v')) - s (slab L i (Ico u v ∪ Ico u' v'))

def ShareNothingAcross (s : Set Space → ℝ) : Prop :=
  ∀ (L : Fin 3 → ℝ) (i : Fin 3) (u v u' v' : ℝ), (∀ j ≠ i, 0 < L j) → u < v → v < u' → u' < v' →
    shared s L i u v u' v' = 0

section

variable {s : Set Space → ℝ}

theorem entropy_slab_eq (hs : IsBlockEntropy s) (L : Fin 3 → ℝ) (i : Fin 3) (u v : ℝ) :
    s (slab L i (Ico u v)) = s (slab L i (Ico 0 (v - u))) := by
  rw [← hs.shift (EuclideanSpace.single i u) _ (slab_mem_blocks L i 0 (v - u))]
  congr 1
  ext x
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨x - EuclideanSpace.single i u, ⟨?_, fun j hj => ?_⟩, by simp⟩
    · simp only [PiLp.sub_apply, PiLp.single_apply, ite_true]
      exact ⟨by linarith [h1.1], by linarith [h1.2]⟩
    · simpa [PiLp.single_apply, hj] using h2 j hj
  · rintro ⟨y, ⟨h1, h2⟩, rfl⟩
    refine ⟨?_, fun j hj => ?_⟩
    · simp only [PiLp.add_apply, PiLp.single_apply, ite_true]
      exact ⟨by linarith [h1.1], by linarith [h1.2]⟩
    · simpa [PiLp.single_apply, hj] using h2 j hj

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

theorem shared_nonneg (hs : IsBlockEntropy s) (L : Fin 3 → ℝ) (i : Fin 3) (u v u' v' : ℝ) :
    0 ≤ shared s L i u v u' v' := by
  have hb := slab_mem_blocks L i
  have h1 := hs.strongSubadditive _ (hb u v) _ (hb u' v')
  have h2 := hs.nonneg _ (inter_mem_blocks (hb u v) (hb u' v'))
  rw [← slab_union] at h1
  rw [shared]
  linarith

theorem slab_affine (hs : IsBlockEntropy s) (hn : ShareNothingAcross s) (L : Fin 3 → ℝ)
    (i : Fin 3) (hL : ∀ j ≠ i, 0 < L j) :
    ∃ c m : ℝ, ∀ x, 0 < x → s (slab L i (Ico 0 x)) = c + m * x := by
  have hb := slab_mem_blocks L i
  refine affine_of_cuts (fun x _ => hs.nonneg _ (hb 0 x))
    (fun x y z hz hx hy => slab_strongSubadditive hs L i hx hy hz)
    (fun a b w z hw hz ha hb' => ?_) (fun a b w ha hb' hw => ?_)
  · have h1 := hs.strongSubadditive _ (union_mem_blocks (hb 0 a) (hb (a + w) (a + w + b))) _
      (hb (a - z) (a + w + z))
    have e1 : (Ico 0 a ∪ Ico (a + w) (a + w + b)) ∪ Ico (a - z) (a + w + z) =
        Ico 0 (a + w + b) := by
      ext x
      simp only [mem_union, mem_Ico]
      constructor
      · rintro ((⟨h, h'⟩ | ⟨h, h'⟩) | ⟨h, h'⟩) <;> constructor <;> linarith
      · rintro ⟨h, h'⟩
        rcases lt_or_ge x a with h2 | h2
        · exact Or.inl (Or.inl ⟨h, h2⟩)
        · rcases lt_or_ge x (a + w) with h3 | h3
          · exact Or.inr ⟨by linarith, by linarith⟩
          · exact Or.inl (Or.inr ⟨h3, h'⟩)
    have e2 : (Ico 0 a ∪ Ico (a + w) (a + w + b)) ∩ Ico (a - z) (a + w + z) =
        Ico (a - z) a ∪ Ico (a + w) (a + w + z) := by
      ext x
      simp only [mem_union, mem_inter_iff, mem_Ico]
      constructor
      · rintro ⟨⟨h, h'⟩ | ⟨h, h'⟩, h2, h3⟩
        · exact Or.inl ⟨h2, h'⟩
        · exact Or.inr ⟨h, h3⟩
      · rintro (⟨h, h'⟩ | ⟨h, h'⟩)
        · exact ⟨Or.inl ⟨by linarith, h'⟩, h, by linarith⟩
        · exact ⟨Or.inr ⟨h, by linarith⟩, by linarith, h'⟩
    have h2 := hn L i 0 a (a + w) (a + w + b) hL (by linarith) (by linarith) (by linarith)
    have h3 := hn L i (a - z) a (a + w) (a + w + z) hL (by linarith) (by linarith) (by linarith)
    rw [shared] at h2 h3
    rw [← slab_union, ← slab_union, ← slab_inter, e1, e2, ← sub_eq_zero.mp h2, ← sub_eq_zero.mp h3,
      entropy_slab_eq hs L i (a - z) a, entropy_slab_eq hs L i (a + w) (a + w + z),
      entropy_slab_eq hs L i (a + w) (a + w + b), entropy_slab_eq hs L i (a - z) (a + w + z),
      show a - (a - z) = z by ring, show a + w + z - (a + w) = z by ring,
      show a + w + b - (a + w) = b by ring, show a + w + z - (a - z) = w + 2 * z by ring] at h1
    linarith
  · have h1 := slab_cut hs L i ha hw hb'
    have h2 := hn L i 0 a (a + w) (a + w + b) hL ha (by linarith) (by linarith)
    rw [shared, entropy_slab_eq hs L i (a + w) (a + w + b),
      show a + w + b - (a + w) = b by ring] at h2
    linarith

theorem slab_eq_box (L : Fin 3 → ℝ) (i : Fin 3) (x : ℝ) :
    slab L i (Ico 0 x) = box (Function.update L i x) := by
  rw [slab_Ico, box, show Function.update (0 : Fin 3 → ℝ) i 0 = 0 from Function.update_eq_self i 0]

theorem entropy_box_eq (hs : IsBlockEntropy s) (hn : ShareNothingAcross s) :
    ∃ (v : ℝ) (a e : Fin 3 → ℝ) (c : ℝ), ∀ L : Fin 3 → ℝ, (∀ j, 0 < L j) →
      s (box L) = v * (L 0 * L 1 * L 2) + (a 0 * (L 1 * L 2) + a 1 * (L 0 * L 2) +
        a 2 * (L 0 * L 1)) + (e 0 * L 0 + e 1 * L 1 + e 2 * L 2) + c := by
  obtain ⟨v, a, e, c, h⟩ := polynomial_of_affine (G := fun x y z => s (box ![x, y, z]))
    (fun y z hy hz => by
      obtain ⟨c, m, h⟩ := slab_affine hs hn ![0, y, z] 0
        fun j hj => by fin_cases j <;> simp_all
      refine ⟨c, m, fun x hx => ?_⟩
      rw [← h x hx, slab_eq_box]
      congr 2
      ext j; fin_cases j <;> simp)
    (fun x z hx hz => by
      obtain ⟨c, m, h⟩ := slab_affine hs hn ![x, 0, z] 1
        fun j hj => by fin_cases j <;> simp_all
      refine ⟨c, m, fun y hy => ?_⟩
      rw [← h y hy, slab_eq_box]
      congr 2
      ext j; fin_cases j <;> simp)
    (fun x y hx hy => by
      obtain ⟨c, m, h⟩ := slab_affine hs hn ![x, y, 0] 2
        fun j hj => by fin_cases j <;> simp_all
      refine ⟨c, m, fun z hz => ?_⟩
      rw [← h z hz, slab_eq_box]
      congr 2
      ext j; fin_cases j <;> simp)
  refine ⟨v, a, e, c, fun L hL => ?_⟩
  have h1 := h (L 0) (L 1) (L 2) (hL 0) (hL 1) (hL 2)
  rw [← h1]
  congr 2
  ext j; fin_cases j <;> simp

theorem eq_zero_of_squeeze {p q : ℝ → ℝ} (hp : Continuous p) (hq : Continuous q) (hq0 : q 0 = 0)
    (h : ∀ t, 0 < t → 0 ≤ p t ∧ p t ≤ q t) : p 0 = 0 := by
  have hp1 : Tendsto p (𝓝[>] 0) (𝓝 (p 0)) := hp.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hq1 : Tendsto q (𝓝[>] 0) (𝓝 0) := by
    have := hq.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (a := (0 : ℝ)) (s := Ioi 0))
    rwa [hq0] at this
  refine tendsto_nhds_unique hp1 (squeeze_zero' ?_ ?_ hq1)
  · filter_upwards [self_mem_nhdsWithin] with t ht using (h t ht).1
  · filter_upwards [self_mem_nhdsWithin] with t ht using (h t ht).2

theorem surface_only {v a e c w : ℝ}
    (h : ∀ t, 0 < t → 0 ≤ v * t ^ 3 + a * t ^ 2 + e * t + c ∧
      v * t ^ 3 + a * t ^ 2 + e * t + c ≤ w * t ^ 2) : v = 0 ∧ e = 0 ∧ c = 0 := by
  have hc : c = 0 := by
    simpa using eq_zero_of_squeeze (p := fun t => v * t ^ 3 + a * t ^ 2 + e * t + c)
      (q := fun t => w * t ^ 2) (by fun_prop) (by fun_prop) (by simp) h
  subst hc
  have h1 : ∀ t, 0 < t → 0 ≤ v * t ^ 2 + a * t + e ∧ v * t ^ 2 + a * t + e ≤ w * t :=
    fun t ht => by
      obtain ⟨h1, h2⟩ := h t ht
      constructor
      · refine (mul_nonneg_iff_of_pos_left ht).mp ?_
        linarith [h1]
      · refine le_of_mul_le_mul_left (a := t) ?_ ht
        linarith [h2]
  have he : e = 0 := by
    have h2 := eq_zero_of_squeeze (p := fun t => v * t ^ 2 + a * t + e) (q := fun t => w * t)
      (by fun_prop) (by fun_prop) (mul_zero w) h1
    linarith [h2]
  subst he
  have h3 : ∀ t, 0 < t → 0 ≤ v + a * t ∧ v + a * t ≤ w * t := fun t ht => by
    obtain ⟨h4, h5⟩ := h1 t⁻¹ (inv_pos.mpr ht)
    have h6 : 0 < t ^ 2 := by positivity
    have e1 : t ^ 2 * (v * t⁻¹ ^ 2 + a * t⁻¹ + 0) = v + a * t := by
      field_simp
      ring
    have e2 : t ^ 2 * (w * t⁻¹) = w * t := by field_simp
    constructor
    · rw [← e1]
      exact mul_nonneg h6.le h4
    · rw [← e1, ← e2]
      exact mul_le_mul_of_nonneg_left h5 h6.le
  have h4 := eq_zero_of_squeeze (p := fun t => v + a * t) (q := fun t => w * t)
    (by fun_prop) (by fun_prop) (mul_zero w) h3
  exact ⟨by linarith [h4], rfl, rfl⟩

theorem entropy_box_eq_surface (hs : IsBlockEntropy s) (hn : ShareNothingAcross s) {C : ℝ}
    (hC : ∀ L : Fin 3 → ℝ, (∀ j, 0 < L j) → s (box L) ≤ C * wallArea L) :
    ∃ a : Fin 3 → ℝ, (∀ i, 0 ≤ a i) ∧ ∀ L : Fin 3 → ℝ, (∀ j, 0 < L j) →
      s (box L) = a 0 * (L 1 * L 2) + a 1 * (L 0 * L 2) + a 2 * (L 0 * L 1) := by
  obtain ⟨v, a, e, c, h⟩ := entropy_box_eq hs hn
  have key : ∀ L : Fin 3 → ℝ, (∀ j, 0 < L j) →
      s (box L) = a 0 * (L 1 * L 2) + a 1 * (L 0 * L 2) + a 2 * (L 0 * L 1) := fun L hL => by
    obtain ⟨h1, h2, h3⟩ := surface_only (v := v * (L 0 * L 1 * L 2))
      (a := a 0 * (L 1 * L 2) + a 1 * (L 0 * L 2) + a 2 * (L 0 * L 1))
      (e := e 0 * L 0 + e 1 * L 1 + e 2 * L 2) (c := c) (w := C * wallArea L) fun t ht => by
        have h4 : ∀ j, 0 < t * L j := fun j => mul_pos ht (hL j)
        have h5 := h (fun j => t * L j) h4
        have h6 := hC (fun j => t * L j) h4
        have h7 := hs.nonneg _ (cuboid_mem_blocks 0 fun j => t * L j)
        change 0 ≤ s (box fun j => t * L j) at h7
        rw [h5] at h6 h7
        rw [wallArea] at h6 ⊢
        constructor
        · linarith
        · linarith
    rw [h L hL, h1, h2, h3]
    ring
  refine ⟨a, fun i => ?_, key⟩
  have hnn : ∀ L : Fin 3 → ℝ, (∀ j, 0 < L j) →
      0 ≤ a 0 * (L 1 * L 2) + a 1 * (L 0 * L 2) + a 2 * (L 0 * L 1) := fun L hL => by
    rw [← key L hL]
    exact hs.nonneg _ (cuboid_mem_blocks 0 L)
  have hlim : ∀ p q : ℝ, (∀ t, 0 < t → 0 ≤ p + q * t) → 0 ≤ p := fun p q hpq => by
    have h1 : Tendsto (fun t => p + q * t) (𝓝[>] 0) (𝓝 (p + q * 0)) :=
      ((by fun_prop : Continuous fun t => p + q * t).continuousAt).tendsto.mono_left
        nhdsWithin_le_nhds
    rw [mul_zero, add_zero] at h1
    exact ge_of_tendsto h1 (by filter_upwards [self_mem_nhdsWithin] with t ht using hpq t ht)
  fin_cases i
  · refine hlim _ (a 1 + a 2) fun t ht => ?_
    have h1 := hnn ![t, 1, 1] fun j => by fin_cases j <;> simp [ht]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h1
    simp only [Fin.zero_eta]
    linarith
  · refine hlim _ (a 0 + a 2) fun t ht => ?_
    have h1 := hnn ![1, t, 1] fun j => by fin_cases j <;> simp [ht]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h1
    simp only [Fin.mk_one]
    linarith
  · refine hlim _ (a 0 + a 1) fun t ht => ?_
    have h1 := hnn ![1, 1, t] fun j => by fin_cases j <;> simp [ht]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h1
    simp only [Fin.reduceFinMk]
    linarith

def SameInAllDirections (s : Set Space → ℝ) : Prop :=
  ∀ (L : Fin 3 → ℝ) (σ : Equiv.Perm (Fin 3)), s (box (L ∘ σ)) = s (box L)

theorem entropy_box_eq_wallArea (hs : IsBlockEntropy s) (hn : ShareNothingAcross s)
    (ht : SameInAllDirections s) {C : ℝ}
    (hC : ∀ L : Fin 3 → ℝ, (∀ j, 0 < L j) → s (box L) ≤ C * wallArea L) :
    ∃ k, 0 ≤ k ∧ ∀ L : Fin 3 → ℝ, (∀ j, 0 < L j) → s (box L) = k * wallArea L := by
  obtain ⟨a, ha, h⟩ := entropy_box_eq_surface hs hn hC
  have hpos : ∀ σ : Equiv.Perm (Fin 3), ∀ j, 0 < ((![1, 1, 2] : Fin 3 → ℝ) ∘ σ) j := fun σ j => by
    have : ∀ i, 0 < (![1, 1, 2] : Fin 3 → ℝ) i := fun i => by fin_cases i <;> simp
    exact this _
  have h0 := h _ (hpos 1)
  have h1 := ht ![1, 1, 2] (Equiv.swap 0 2)
  have h2 := ht ![1, 1, 2] (Equiv.swap 1 2)
  rw [h _ (hpos _), ← Function.comp_id ![1, 1, 2], ← Equiv.Perm.coe_one, h0] at h1 h2
  simp only [Function.comp_apply, Equiv.Perm.coe_one, id, Equiv.swap_apply_left,
    Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne, ne_eq, Fin.reduceEq, not_false_eq_true,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h1 h2
  refine ⟨a 0 / 2, by linarith [ha 0], fun L hL => ?_⟩
  rw [h L hL, wallArea, show a 1 = a 0 by linarith, show a 2 = a 0 by linarith]
  ring

end

assert_no_sorry entropy_box_eq
assert_pure_kernel entropy_box_eq
assert_pure_kernel entropy_box_eq_surface
assert_pure_kernel entropy_box_eq_wallArea

end PhysProof.Gravity.BoxEntropy
