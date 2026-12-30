import Mathlib.MeasureTheory.Integral.Prod
import PhysProof.Foundations.Metatheory.StatementCoupling
import PhysProof.Physics.Gravity.ZeroFactorExamples

/-! Surface Factor for Blocks and Slanted Prisms — Quantum rules, all places alike, fading sharing cover blocks; turned blocks and prisms also assume rotation symmetry and volume-zero invariance; flat space, round bodies open. -/

open Set Filter Function Topology Asymptotics MeasureTheory PhysProof.Gravity.CellEntropyBound
  PhysProof.Gravity.CellEntropyLimitedFrames PhysProof.Gravity.CellEntropyExamples
  PhysProof.Gravity.BoxEntropy PhysProof.Gravity.LargeBoxEntropy
  PhysProof.Gravity.OneSurfaceFactor PhysProof.Gravity.BoxEntropyExamples
  PhysProof.Gravity.BoxEntropyGrid PhysProof.Gravity.PositiveSurfaceFactor
  PhysProof.Gravity.SurfaceFactorExample PhysProof.Gravity.ZeroFactorExamples
open scoped ENNReal

noncomputable section

namespace PhysProof.Gravity.NonBoxSurfaceFactor

def blockWallArea (X : Set Space) : ℝ :=
  limUnder (𝓝[>] (0 : ℝ)) fun h => neighbourPairs h X / h

def HasBlockSurfaceFactor (s : Set Space → ℝ) (σ : ℝ) : Prop :=
  ∀ X ∈ blocks, (fun t : ℝ => s (grown t X) - σ * blockWallArea (grown t X)) =o[atTop]
    fun t => t ^ 2

def lBlock : Set Space :=
  cuboid ![0, 0, 0] ![2, 1, 1] ∪ cuboid ![0, 1, 0] ![1, 2, 1]

def triPrism (a b h : ℝ) : Set Space :=
  {x | 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ b * x 0 + a * x 1 < a * b ∧ 0 ≤ x 2 ∧ x 2 < h}

def triPrismWallArea (a b h : ℝ) : ℝ :=
  a * b + (a + b + √(a ^ 2 + b ^ 2)) * h

def rot45Fun (x : Space) : Space :=
  WithLp.toLp 2 ![(x 0 - x 1) / √2, (x 0 + x 1) / √2, x 2]

def rot45InvFun (x : Space) : Space :=
  WithLp.toLp 2 ![(x 0 + x 1) / √2, (-x 0 + x 1) / √2, x 2]

def rot45 : Space ≃ₗᵢ[ℝ] Space where
  toFun := rot45Fun
  invFun := rot45InvFun
  left_inv x := by
    ext j
    have h2 : √(2 : ℝ) ≠ 0 := by positivity
    have hsq : √(2 : ℝ) ^ 2 = 2 := Real.sq_sqrt zero_le_two
    fin_cases j
    · simp only [rot45Fun, rot45InvFun, Fin.zero_eta, Matrix.cons_val_zero, Matrix.cons_val_one]
      field_simp
      rw [hsq]
      ring
    · simp only [rot45Fun, rot45InvFun, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one]
      field_simp
      rw [hsq]
      ring
    · simp [rot45Fun, rot45InvFun]
  right_inv x := by
    ext j
    have h2 : √(2 : ℝ) ≠ 0 := by positivity
    have hsq : √(2 : ℝ) ^ 2 = 2 := Real.sq_sqrt zero_le_two
    fin_cases j
    · simp only [rot45Fun, rot45InvFun, Fin.zero_eta, Matrix.cons_val_zero, Matrix.cons_val_one]
      field_simp
      rw [hsq]
      ring
    · simp only [rot45Fun, rot45InvFun, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one]
      field_simp
      rw [hsq]
      ring
    · simp [rot45Fun, rot45InvFun]
  map_add' x y := by
    ext j
    fin_cases j <;> simp [rot45Fun] <;> ring
  map_smul' c x := by
    ext j
    fin_cases j <;> simp [rot45Fun] <;> ring
  norm_map' x := by
    have hsq : √(2 : ℝ) ^ 2 = 2 := Real.sq_sqrt zero_le_two
    have h2 : √(2 : ℝ) ≠ 0 := by positivity
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three,
      Fin.sum_univ_three]
    change |rot45Fun x 0| ^ 2 + |rot45Fun x 1| ^ 2 + |rot45Fun x 2| ^ 2 =
      |x 0| ^ 2 + |x 1| ^ 2 + |x 2| ^ 2
    simp only [sq_abs, rot45Fun, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    field_simp
    rw [hsq]
    ring

def rotatedUnitCube : Set Space := rot45 '' box 1

set_option genInjectivity false in
set_option genSizeOfSpec false in
structure IsRegionEntropy (s : Set Space → ℝ) : Prop where
  nonneg : ∀ X, MeasurableSet X → Bornology.IsBounded X → 0 ≤ s X
  strongSubadditive : ∀ X Y, MeasurableSet X → Bornology.IsBounded X →
    MeasurableSet Y → Bornology.IsBounded Y → s (X ∪ Y) + s (X ∩ Y) ≤ s X + s Y
  triangle : ∀ X Y, MeasurableSet X → Bornology.IsBounded X →
    MeasurableSet Y → Bornology.IsBounded Y → Disjoint X Y → s X ≤ s (X ∪ Y) + s Y
  shift : ∀ (a : Space) (X : Set Space), MeasurableSet X → Bornology.IsBounded X →
    s ((· + a) '' X) = s X

def RotationInvariant (s : Set Space → ℝ) : Prop :=
  ∀ (R : Space ≃ₗᵢ[ℝ] Space) (X : Set Space), MeasurableSet X → Bornology.IsBounded X →
    s (R '' X) = s X

def NullInsensitive (s : Set Space → ℝ) : Prop :=
  ∀ X Y : Set Space, MeasurableSet X → Bornology.IsBounded X →
    MeasurableSet Y → Bornology.IsBounded Y → volume (symmDiff X Y) = 0 → s X = s Y

def repairedAxisRegion (ε : ℝ) (A : Set (Fin 4 → ℝ)) : ℝ≥0∞ :=
  ⨅ (p : Set Space × Set (Fin 4 → ℝ))
    (_ : MeasurableSet p.1 ∧ Bornology.IsBounded p.1 ∧ SameObservers A (slice 0 p.1 ∪ p.2)),
      ENNReal.ofReal (neighbourPairs ε p.1) + 6 * volume (near ε p.2)

def isoPairs (ε : ℝ) (X : Set Space) : ℝ :=
  ∫ v in Metric.closedBall (0 : Space) ε, cutPairs v X

def repairedIso (ε : ℝ) (A : Set (Fin 4 → ℝ)) : ℝ≥0∞ :=
  ⨅ (p : Set Space × Set (Fin 4 → ℝ))
    (_ : MeasurableSet p.1 ∧ Bornology.IsBounded p.1 ∧ SameObservers A (slice 0 p.1 ∪ p.2)),
      ENNReal.ofReal (isoPairs ε p.1) +
        2 * volume (Metric.closedBall (0 : Space) ε) * volume (near ε p.2)

theorem isBounded_cuboid (a b : Fin 3 → ℝ) : Bornology.IsBounded (cuboid a b) := by
  let M : ℝ := max (max |a 0| |b 0|) (max (max |a 1| |b 1|) (max |a 2| |b 2|))
  have hM : 0 ≤ M := le_trans (abs_nonneg _) (le_trans (le_max_left _ _) (le_max_left _ _))
  refine Metric.isBounded_iff_subset_closedBall 0 |>.mpr ⟨2 * M, fun x hx => ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  have hcoord (j : Fin 3) (hja : |a j| ≤ M) (hjb : |b j| ≤ M) : |x j| ≤ M := by
    rw [abs_le]
    have h1 := hx j
    exact ⟨by linarith [neg_abs_le (a j)], by linarith [le_abs_self (b j)]⟩
  have hc0 : |x 0| ≤ M := hcoord 0
    (le_trans (le_max_left _ _) (le_max_left _ _))
    (le_trans (le_max_right _ _) (le_max_left _ _))
  have hc1 : |x 1| ≤ M := hcoord 1
    (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _)))
    (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _)))
  have hc2 : |x 2| ≤ M := hcoord 2
    (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
    (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
  have hsq : ‖x‖ ^ 2 ≤ (2 * M) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    have h0 : ‖x 0‖ ^ 2 ≤ M ^ 2 := by
      rw [Real.norm_eq_abs]
      exact sq_le_sq' (by linarith [abs_nonneg (x 0)]) hc0
    have h1 : ‖x 1‖ ^ 2 ≤ M ^ 2 := by
      rw [Real.norm_eq_abs]
      exact sq_le_sq' (by linarith [abs_nonneg (x 1)]) hc1
    have h2 : ‖x 2‖ ^ 2 ≤ M ^ 2 := by
      rw [Real.norm_eq_abs]
      exact sq_le_sq' (by linarith [abs_nonneg (x 2)]) hc2
    nlinarith [sq_nonneg M]
  exact (sq_le_sq₀ (norm_nonneg x) (by positivity)).mp hsq

theorem isBounded_of_mem_blocks {X : Set Space} (hX : X ∈ blocks) : Bornology.IsBounded X := by
  classical
  obtain ⟨F, rfl⟩ := hX
  induction F using Finset.induction_on with
  | empty => simp
  | insert p F _ ih =>
    rw [Finset.set_biUnion_insert]
    exact (isBounded_cuboid p.1 p.2).union ih

theorem IsRegionEntropy.toIsBlockEntropy {s : Set Space → ℝ} (hs : IsRegionEntropy s) :
    IsBlockEntropy s where
  nonneg X hX := hs.nonneg X (measurableSet_of_mem_blocks hX) (isBounded_of_mem_blocks hX)
  strongSubadditive X hX Y hY :=
    hs.strongSubadditive X Y (measurableSet_of_mem_blocks hX) (isBounded_of_mem_blocks hX)
      (measurableSet_of_mem_blocks hY) (isBounded_of_mem_blocks hY)
  triangle X hX Y hY hd :=
    hs.triangle X Y (measurableSet_of_mem_blocks hX) (isBounded_of_mem_blocks hX)
      (measurableSet_of_mem_blocks hY) (isBounded_of_mem_blocks hY) hd
  shift a X hX := hs.shift a X (measurableSet_of_mem_blocks hX) (isBounded_of_mem_blocks hX)

theorem RotationInvariant.toSameInAllDirections {s : Set Space → ℝ} (hrot : RotationInvariant s) :
    SameInAllDirections s := fun L σ => by
  let R : Space ≃ₗᵢ[ℝ] Space :=
    { toFun := fun x => WithLp.toLp 2 (x ∘ σ)
      invFun := fun x => WithLp.toLp 2 (x ∘ σ.symm)
      left_inv := fun x => by ext j; simp
      right_inv := fun x => by ext j; simp
      map_add' := fun x y => by ext j; rfl
      map_smul' := fun c x => by ext j; rfl
      norm_map' := fun x => by
        refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
        exact Equiv.sum_comp σ fun j => ‖x j‖ ^ 2 }
  have himg : R '' box L = box (L ∘ σ) := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩ j
      exact hy (σ j)
    · intro hx
      refine ⟨R.symm x, fun j => ?_, R.apply_symm_apply x⟩
      change 0 ≤ x (σ.symm j) ∧ x (σ.symm j) < L j
      simpa using hx (σ.symm j)
  rw [← himg]
  exact hrot R (box L) (measurableSet_cuboid 0 L) (isBounded_cuboid 0 L)

theorem blockWallArea_empty : blockWallArea ∅ = 0 := by
  have h : (fun h : ℝ => neighbourPairs h ∅ / h) = fun _ => 0 := by
    funext h
    simp [neighbourPairs, cutPairs]
  rw [blockWallArea, h, tendsto_const_nhds.limUnder_eq]

theorem blockWallArea_box {L : Fin 3 → ℝ} (hL : ∀ j, 0 < L j) :
    blockWallArea (box L) = wallArea L := by
  set m := min (L 0) (min (L 1) (L 2)) with hm
  have hm0 : 0 < m := lt_min (hL 0) (lt_min (hL 1) (hL 2))
  have h1 : (fun h : ℝ => neighbourPairs h (box L) / h) =ᶠ[𝓝[>] 0] fun _ => wallArea L := by
    filter_upwards [self_mem_nhdsWithin, Ioo_mem_nhdsGT hm0] with h hh hlt
    have hLh : ∀ j, h ≤ L j := fun j => by
      fin_cases j
      · exact hlt.2.le.trans (min_le_left _ _)
      · exact hlt.2.le.trans ((min_le_right _ _).trans (min_le_left _ _))
      · exact hlt.2.le.trans ((min_le_right _ _).trans (min_le_right _ _))
    rw [neighbourPairs_box hh hLh, mul_div_cancel_left₀ _ hh.ne']
  exact (tendsto_const_nhds.congr' h1.symm).limUnder_eq

theorem blockWallArea_shift (a : Space) (X : Set Space) :
    blockWallArea ((· + a) '' X) = blockWallArea X := by
  have h (h' : ℝ) : neighbourPairs h' ((· + a) '' X) = neighbourPairs h' X := by
    refine Finset.sum_congr rfl fun i _ => ?_
    have hc : (· + (EuclideanSpace.single i h' : Space)) '' ((· + a) '' X) =
        (· + a) '' ((· + (EuclideanSpace.single i h' : Space)) '' X) := by
      simp only [image_image, add_right_comm]
    rw [cutPairs, hc, ← image_symmDiff (add_left_injective a), volume_real_shift, cutPairs]
  simp only [blockWallArea, h]

theorem triPrismWallArea_smul {t : ℝ} (ht : 0 ≤ t) (a b h : ℝ) :
    triPrismWallArea (t * a) (t * b) (t * h) = t ^ 2 * triPrismWallArea a b h := by
  have hsq : √((t * a) ^ 2 + (t * b) ^ 2) = t * √(a ^ 2 + b ^ 2) := by
    rw [show (t * a) ^ 2 + (t * b) ^ 2 = t ^ 2 * (a ^ 2 + b ^ 2) by ring,
      Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq ht]
  rw [triPrismWallArea, triPrismWallArea, hsq]
  ring

private def gridCell {N : ℕ} (pt : Fin 3 → Fin (N + 1) → ℝ) (c : Fin 3 → Fin N) : Set Space :=
  cuboid (fun j => pt j (c j).castSucc) (fun j => pt j (c j).succ)

private def gridSet {N : ℕ} (pt : Fin 3 → Fin (N + 1) → ℝ) (occ : (Fin 3 → Fin N) → Bool) :
    Set Space :=
  ⋃ (c : Fin 3 → Fin N) (_ : occ c = true), gridCell pt c

private def gridFaceArea {N : ℕ} (pt : Fin 3 → Fin (N + 1) → ℝ) (i : Fin 3) (c : Fin 3 → Fin N) :
    ℝ :=
  ∏ j ∈ Finset.univ.erase i, (pt j (c j).succ - pt j (c j).castSucc)

private def lowExposed {N : ℕ} (occ : (Fin 3 → Fin N) → Bool) (i : Fin 3) (c : Fin 3 → Fin N) :
    Bool :=
  occ c && if h : 0 < (c i).val then !occ (Function.update c i ⟨(c i).val - 1, by omega⟩) else true

private def highExposed {N : ℕ} (occ : (Fin 3 → Fin N) → Bool) (i : Fin 3) (c : Fin 3 → Fin N) :
    Bool :=
  occ c && if h : (c i).val + 1 < N then !occ (Function.update c i ⟨(c i).val + 1, h⟩) else true

private def sharedFace {N : ℕ} (occ : (Fin 3 → Fin N) → Bool) (i : Fin 3) (c : Fin 3 → Fin N) :
    Bool :=
  occ c && if h : (c i).val + 1 < N then occ (Function.update c i ⟨(c i).val + 1, h⟩) else false

private def gridWallArea {N : ℕ} (pt : Fin 3 → Fin (N + 1) → ℝ) (occ : (Fin 3 → Fin N) → Bool) :
    ℝ :=
  ∑ i : Fin 3,
    ((∑ c : Fin 3 → Fin N, if lowExposed occ i c then gridFaceArea pt i c else 0) +
      (∑ c : Fin 3 → Fin N, if highExposed occ i c then gridFaceArea pt i c else 0))

private theorem gridSet_mem_blocks {N : ℕ} (pt : Fin 3 → Fin (N + 1) → ℝ)
    (occ : (Fin 3 → Fin N) → Bool) : gridSet pt occ ∈ blocks := by
  classical
  refine ⟨(Finset.univ.filter fun c : Fin 3 → Fin N => occ c = true).image
    fun c => (fun j => pt j (c j).castSucc, fun j => pt j (c j).succ), ?_⟩
  ext x
  simp only [gridSet, gridCell, mem_iUnion, exists_prop, Finset.mem_image, Finset.mem_filter,
    Finset.mem_univ, true_and]
  constructor
  · rintro ⟨c, hc, hx⟩
    exact ⟨_, ⟨c, hc, rfl⟩, hx⟩
  · rintro ⟨_, ⟨c, hc, rfl⟩, hx⟩
    exact ⟨c, hc, hx⟩

private theorem gridCell_disjoint {N : ℕ} {pt : Fin 3 → Fin (N + 1) → ℝ}
    (hpt : ∀ j, StrictMono (pt j)) {c c' : Fin 3 → Fin N} (hne : c ≠ c') :
    Disjoint (gridCell pt c) (gridCell pt c') := by
  rw [Set.disjoint_left]
  intro x hx hx'
  have hne' : ∃ j, c j ≠ c' j := by
    by_contra! hall
    exact hne (funext hall)
  obtain ⟨j, hj⟩ := hne'
  rcases lt_or_gt_of_ne hj with hlt | hgt
  · have hle : (c j).succ ≤ (c' j).castSucc := by
      simp only [Fin.le_iff_val_le_val, Fin.val_succ, Fin.val_castSucc]
      exact Nat.succ_le_of_lt hlt
    have h1 := (hpt j).monotone hle
    linarith [(hx j).2, (hx' j).1]
  · have hle : (c' j).succ ≤ (c j).castSucc := by
      simp only [Fin.le_iff_val_le_val, Fin.val_succ, Fin.val_castSucc]
      exact Nat.succ_le_of_lt hgt
    have h1 := (hpt j).monotone hle
    linarith [(hx' j).2, (hx j).1]

private theorem exists_superset_card (S : Finset ℝ) {m : ℕ} (hm : S.card ≤ m) :
    ∃ T : Finset ℝ, S ⊆ T ∧ T.card = m := by
  induction m generalizing S with
  | zero => exact ⟨S, subset_rfl, Nat.eq_zero_of_le_zero hm⟩
  | succ m ih =>
    rcases eq_or_lt_of_le hm with h | h
    · exact ⟨S, subset_rfl, h⟩
    · obtain ⟨T, hST, hTm⟩ := ih S (Nat.lt_succ_iff.mp h)
      by_cases hne : T.Nonempty
      · have hnot : T.max' hne + 1 ∉ T := fun hm' => by linarith [T.le_max' _ hm']
        exact ⟨insert (T.max' hne + 1) T, hST.trans (Finset.subset_insert _ _),
          by rw [Finset.card_insert_of_notMem hnot, hTm]⟩
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne] at hST hTm
        exact ⟨{0}, hST.trans (Finset.empty_subset _), by simp [← hTm]⟩

private theorem exists_grid_of_mem_blocks {X : Set Space} (hX : X ∈ blocks) :
    ∃ (N : ℕ) (pt : Fin 3 → Fin (N + 1) → ℝ) (occ : (Fin 3 → Fin N) → Bool),
      0 < N ∧ (∀ j, StrictMono (pt j)) ∧ X = gridSet pt occ := by
  classical
  obtain ⟨F, rfl⟩ := hX
  let S : Fin 3 → Finset ℝ := fun j =>
    ({0, 1} : Finset ℝ) ∪ F.biUnion fun p => {p.1 j, p.2 j}
  have hS2 (j : Fin 3) : 2 ≤ (S j).card := by
    have hsub : ({0, 1} : Finset ℝ) ⊆ S j := Finset.subset_union_left
    have hc : ({0, 1} : Finset ℝ).card = 2 := Finset.card_pair zero_ne_one
    exact hc ▸ Finset.card_le_card hsub
  let M : ℕ := max (max (S 0).card (S 1).card) (S 2).card
  have hM2 : 2 ≤ M := le_trans (hS2 0) (le_trans (le_max_left _ _) (le_max_left _ _))
  have hleM (j : Fin 3) : (S j).card ≤ M := by
    fin_cases j
    · exact le_trans (le_max_left _ _) (le_max_left _ _)
    · exact le_trans (le_max_right _ _) (le_max_left _ _)
    · exact le_max_right _ _
  have hpad : ∀ j : Fin 3, ∃ T : Finset ℝ, S j ⊆ T ∧ T.card = M := fun j =>
    exists_superset_card (S j) (hleM j)
  choose T hST hTM using hpad
  let N : ℕ := M - 1
  have hN : 0 < N := by omega
  have hcard (j : Fin 3) : (T j).card = N + 1 := by rw [hTM j]; omega
  let pt : Fin 3 → Fin (N + 1) → ℝ := fun j k => (T j).orderEmbOfFin (hcard j) k
  have hpt (j : Fin 3) : StrictMono (pt j) := ((T j).orderEmbOfFin (hcard j)).strictMono
  let occ : (Fin 3 → Fin N) → Bool := fun c =>
    decide (∃ p ∈ F, ∀ j, p.1 j ≤ pt j (c j).castSucc ∧ pt j (c j).succ ≤ p.2 j)
  refine ⟨N, pt, occ, hN, hpt, ?_⟩
  ext x
  simp only [gridSet, gridCell, mem_iUnion, exists_prop]
  constructor
  · rintro ⟨p, hpF, hxp⟩
    have hcoord (j : Fin 3) : ∃ k : Fin N,
        pt j k.castSucc ≤ x j ∧ x j < pt j k.succ ∧
        p.1 j ≤ pt j k.castSucc ∧ pt j k.succ ≤ p.2 j := by
      have hp1 : p.1 j ∈ (T j : Set ℝ) := hST j (Finset.mem_union_right _
        (Finset.mem_biUnion.mpr ⟨p, hpF, by simp⟩))
      have hp2 : p.2 j ∈ (T j : Set ℝ) := hST j (Finset.mem_union_right _
        (Finset.mem_biUnion.mpr ⟨p, hpF, by simp⟩))
      rw [← Finset.range_orderEmbOfFin (T j) (hcard j)] at hp1 hp2
      obtain ⟨r, hr⟩ := hp1
      obtain ⟨s, hs⟩ := hp2
      change pt j r = p.1 j at hr
      change pt j s = p.2 j at hs
      let K : Finset (Fin (N + 1)) := Finset.univ.filter fun k => pt j k ≤ x j
      have hrK : r ∈ K := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr.symm ▸ (hxp j).1⟩
      have hKne : K.Nonempty := ⟨r, hrK⟩
      let km : Fin (N + 1) := K.max' hKne
      have hkm_mem : km ∈ K := K.max'_mem hKne
      have hkm_le : pt j km ≤ x j := (Finset.mem_filter.mp hkm_mem).2
      have hkm_lt_s : km < s := (hpt j).lt_iff_lt.mp (lt_of_le_of_lt hkm_le (hs.symm ▸ (hxp j).2))
      have hkm_lt_N : km.val < N := by omega
      let k : Fin N := ⟨km.val, hkm_lt_N⟩
      have hk_cast : k.castSucc = km := by ext; rfl
      refine ⟨k, hk_cast.symm ▸ hkm_le, ?_, ?_, ?_⟩
      · by_contra! hle
        have hsucc_mem : k.succ ∈ K := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩
        have hle_max : k.succ ≤ km := K.le_max' _ hsucc_mem
        have : km.val + 1 ≤ km.val := hle_max
        omega
      · rw [← hr, hk_cast]
        exact (hpt j).monotone (K.le_max' r hrK)
      · rw [← hs]
        refine (hpt j).monotone ?_
        simp only [Fin.le_iff_val_le_val, Fin.val_succ, k]
        exact Nat.succ_le_of_lt hkm_lt_s
    choose c hc using hcoord
    refine ⟨c, ?_, fun j => ⟨(hc j).1, (hc j).2.1⟩⟩
    exact decide_eq_true ⟨p, hpF, fun j => ⟨(hc j).2.2.1, (hc j).2.2.2⟩⟩
  · rintro ⟨c, hocc, hxc⟩
    obtain ⟨p, hpF, hpc⟩ := of_decide_eq_true hocc
    refine ⟨p, hpF, fun j => ⟨le_trans (hpc j).1 (hxc j).1, lt_of_lt_of_le (hxc j).2 (hpc j).2⟩⟩

private theorem exists_grid_min_step {N : ℕ} (hN : 0 < N) {pt : Fin 3 → Fin (N + 1) → ℝ}
    (hpt : ∀ j, StrictMono (pt j)) :
    ∃ δ > 0, ∀ j (k : Fin N), δ ≤ pt j k.succ - pt j k.castSucc := by
  let S : Finset (Fin 3 × Fin N) := Finset.univ
  have hne : S.Nonempty := ⟨(0, ⟨0, hN⟩), Finset.mem_univ _⟩
  let δ := S.inf' hne fun p => pt p.1 p.2.succ - pt p.1 p.2.castSucc
  refine ⟨δ, (Finset.lt_inf'_iff hne).mpr fun p _ =>
    sub_pos.mpr (hpt p.1 Fin.castSucc_lt_succ), fun j k =>
    Finset.inf'_le (fun p : Fin 3 × Fin N => pt p.1 p.2.succ - pt p.1 p.2.castSucc)
      (Finset.mem_univ (j, k))⟩

private theorem volume_real_biUnion_finset {α : Type*} (S : Finset α)
    (f : α → Set Space) (hd : (S : Set α).PairwiseDisjoint f)
    (hm : ∀ a ∈ S, MeasurableSet (f a)) (hf : ∀ a ∈ S, volume (f a) ≠ ⊤) :
    volume.real (⋃ a ∈ S, f a) = ∑ a ∈ S, volume.real (f a) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hd' : Disjoint (f a) (⋃ b ∈ s, f b) :=
      Set.disjoint_iUnion₂_right.mpr fun b hb =>
        hd (Finset.mem_insert_self a s) (Finset.mem_insert_of_mem hb) (fun h => ha (h ▸ hb))
    have hm' : MeasurableSet (⋃ b ∈ s, f b) :=
      Finset.measurableSet_biUnion s fun b hb => hm b (Finset.mem_insert_of_mem hb)
    have hf1 : volume (f a) ≠ ⊤ := hf a (Finset.mem_insert_self a s)
    have hf2 : volume (⋃ b ∈ s, f b) ≠ ⊤ :=
      (measure_biUnion_lt_top s.finite_toSet fun b hb =>
        (hf b (Finset.mem_insert_of_mem hb)).lt_top).ne
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha, measureReal_union hd' hm' hf1 hf2,
      ih (hd.subset (Finset.coe_subset.mpr (Finset.subset_insert a s)))
        (fun b hb => hm b (Finset.mem_insert_of_mem hb))
        (fun b hb => hf b (Finset.mem_insert_of_mem hb))]

private theorem cutPairs_gridSet {N : ℕ} {pt : Fin 3 → Fin (N + 1) → ℝ}
    (hpt : ∀ j, StrictMono (pt j)) (occ : (Fin 3 → Fin N) → Bool) (i : Fin 3) {h : ℝ}
    (hh : 0 < h) (hstep : ∀ j (k : Fin N), h ≤ pt j k.succ - pt j k.castSucc) :
    cutPairs (EuclideanSpace.single i h) (gridSet pt occ) =
      h * ((∑ c : Fin 3 → Fin N, if lowExposed occ i c then gridFaceArea pt i c else 0) +
        (∑ c : Fin 3 → Fin N, if highExposed occ i c then gridFaceArea pt i c else 0)) := by
  classical
  set X := gridSet pt occ with hXdef
  set a : Space := EuclideanSpace.single i h with hadef
  have hXb : X ∈ blocks := gridSet_mem_blocks pt occ
  have mX : MeasurableSet X := measurableSet_of_mem_blocks hXb
  have fX : volume X ≠ ⊤ := volume_ne_top_of_mem_blocks hXb
  have mX' : MeasurableSet ((· + a) '' X) := measurableSet_of_mem_blocks (shift_mem_blocks a hXb)
  have fX' : volume ((· + a) '' X) ≠ ⊤ := volume_ne_top_of_mem_blocks (shift_mem_blocks a hXb)
  rw [cutPairs, measureReal_symmDiff_eq (μ := volume) mX mX' fX fX']
  let lowStrip (c : Fin 3 → Fin N) : Set Space :=
    cuboid (fun j => pt j (c j).castSucc)
      (Function.update (fun j => pt j (c j).succ) i (pt i (c i).castSucc + h))
  let highStrip (c : Fin 3 → Fin N) : Set Space :=
    cuboid (Function.update (fun j => pt j (c j).castSucc) i (pt i (c i).succ))
      (Function.update (fun j => pt j (c j).succ) i (pt i (c i).succ + h))
  have hlow_sub (c : Fin 3 → Fin N) : lowStrip c ⊆ gridCell pt c := fun x hx j => by
    have hj := hx j
    by_cases hji : j = i
    · subst hji
      simp only [Function.update_self] at hj
      exact ⟨hj.1, lt_of_lt_of_le hj.2 (by linarith [hstep j (c j)])⟩
    · simpa [Function.update_of_ne hji] using hj
  have hlow_eq : X \ ((· + a) '' X) =
      ⋃ c ∈ Finset.univ.filter fun c => lowExposed occ i c = true, lowStrip c := by
    ext x
    simp only [Set.mem_sdiff, mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and, exists_prop]
    constructor
    · rintro ⟨hx, hx'⟩
      obtain ⟨c, hc, hxc⟩ := by
        simpa [hXdef, gridSet] using hx
      have hxi : x i < pt i (c i).castSucc + h := by
        by_contra! hge
        refine hx' ⟨x - a, ?_, by simp⟩
        rw [hXdef, gridSet]
        refine mem_iUnion₂.mpr ⟨c, hc, fun j => ?_⟩
        by_cases hji : j = i
        · subst hji
          have h1 := hxc j
          simp only [hadef, PiLp.sub_apply, PiLp.single_apply, ite_true]
          exact ⟨by linarith, by linarith⟩
        · simpa [hadef, PiLp.sub_apply, PiLp.single_apply, hji] using hxc j
      refine ⟨c, ?_, fun j => ?_⟩
      · simp only [lowExposed, hc, Bool.true_and]
        split_ifs with h0
        · simp only [Bool.not_eq_true']
          by_contra hprev
          have hpt_true : occ (Function.update c i ⟨(c i).val - 1, by omega⟩) = true :=
            Bool.eq_true_of_not_eq_false hprev
          refine hx' ⟨x - a, ?_, by simp⟩
          rw [hXdef, gridSet]
          refine mem_iUnion₂.mpr
            ⟨Function.update c i ⟨(c i).val - 1, by omega⟩, hpt_true, fun j => ?_⟩
          by_cases hji : j = i
          · subst hji
            have h1 := hxc j
            have hst := hstep j ⟨(c j).val - 1, by omega⟩
            have hsucc : (⟨(c j).val - 1, by omega⟩ : Fin N).succ = (c j).castSucc := by
              ext; simp; omega
            rw [hsucc] at hst
            simp only [hadef, Function.update_self, PiLp.sub_apply, PiLp.single_apply, ite_true,
              hsucc]
            exact ⟨by linarith, by linarith⟩
          · simpa [hadef, Function.update_of_ne hji, PiLp.sub_apply, PiLp.single_apply, hji]
              using hxc j
        · rfl
      · by_cases hji : j = i
        · subst hji
          simp only [Function.update_self]
          exact ⟨(hxc j).1, hxi⟩
        · simpa [Function.update_of_ne hji] using hxc j
    · rintro ⟨c, hle, hxs⟩
      have hc : occ c = true := (Bool.and_eq_true _ _).mp hle |>.1
      have hrest := (Bool.and_eq_true _ _).mp hle |>.2
      refine ⟨mem_iUnion₂.mpr ⟨c, hc, hlow_sub c hxs⟩, ?_⟩
      rintro ⟨y, hy, hyx⟩
      obtain ⟨c', hc', hyc'⟩ := by
        simpa [hXdef, gridSet] using hy
      have hxy : ∀ j, y j = x j - a j := fun j => by
        have := congrFun (congrArg WithLp.ofLp hyx) j
        simp only [PiLp.add_apply] at this
        linarith
      have hxi := hxs i
      simp only [Function.update_self] at hxi
      have hyi : pt i (c i).castSucc - h ≤ y i ∧ y i < pt i (c i).castSucc := by
        rw [hxy i]
        simp only [hadef, PiLp.single_apply, ite_true]
        exact ⟨by linarith [hxi.1], by linarith [hxi.2]⟩
      split_ifs at hrest with h0
      · have hprev_f : occ (Function.update c i ⟨(c i).val - 1, by omega⟩) = false := by
          simpa using hrest
        have hce : c' = Function.update c i ⟨(c i).val - 1, by omega⟩ := by
          by_contra hne
          refine (gridCell_disjoint hpt hne).le_bot ⟨hyc', fun j => ?_⟩
          by_cases hji : j = i
          · subst hji
            have hst := hstep j ⟨(c j).val - 1, by omega⟩
            have hsucc : (⟨(c j).val - 1, by omega⟩ : Fin N).succ = (c j).castSucc := by
              ext; simp; omega
            rw [hsucc] at hst
            simp only [Function.update_self, hsucc]
            exact ⟨by linarith [hyi.1], hyi.2⟩
          · have hxj := hxs j
            simp only [Function.update_of_ne hji] at hxj ⊢
            rw [hxy j]
            simpa [hadef, PiLp.single_apply, hji] using hxj
        rw [hce, hprev_f] at hc'
        exact Bool.false_ne_true hc'
      · have h0eq : (c i).castSucc = 0 := by ext; simp; omega
        have h0le : pt i 0 ≤ pt i (c' i).castSucc := (hpt i).monotone (Fin.zero_le _)
        rw [h0eq] at hyi
        linarith [(hyc' i).1, hyi.2]
  have hhigh_eq : ((· + a) '' X) \ X =
      ⋃ c ∈ Finset.univ.filter fun c => highExposed occ i c = true, highStrip c := by
    ext x
    simp only [Set.mem_sdiff, mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and, exists_prop]
    constructor
    · rintro ⟨⟨y, hy, rfl⟩, hx'⟩
      obtain ⟨c, hc, hyc⟩ := by
        simpa [hXdef, gridSet] using hy
      have hyi : pt i (c i).succ ≤ y i + h := by
        by_contra! hlt
        refine hx' (mem_iUnion₂.mpr ⟨c, hc, fun j => ?_⟩)
        by_cases hji : j = i
        · subst hji
          have h1 := hyc j
          simp only [hadef, PiLp.add_apply, PiLp.single_apply, ite_true]
          exact ⟨by linarith, hlt⟩
        · simpa [hadef, PiLp.add_apply, PiLp.single_apply, hji] using hyc j
      refine ⟨c, ?_, fun j => ?_⟩
      · simp only [highExposed, hc, Bool.true_and]
        split_ifs with hlt
        · simp only [Bool.not_eq_true']
          by_contra hnext
          have hnt_true : occ (Function.update c i ⟨(c i).val + 1, hlt⟩) = true :=
            Bool.eq_true_of_not_eq_false hnext
          refine hx' (mem_iUnion₂.mpr
            ⟨Function.update c i ⟨(c i).val + 1, hlt⟩, hnt_true, fun j => ?_⟩)
          by_cases hji : j = i
          · subst hji
            have h1 := hyc j
            have hst := hstep j ⟨(c j).val + 1, hlt⟩
            have hcast : (⟨(c j).val + 1, hlt⟩ : Fin N).castSucc = (c j).succ := by ext; simp
            rw [hcast] at hst
            simp only [hadef, Function.update_self, PiLp.add_apply, PiLp.single_apply, ite_true,
              hcast]
            exact ⟨hyi, by linarith⟩
          · simpa [hadef, Function.update_of_ne hji, PiLp.add_apply, PiLp.single_apply, hji]
              using hyc j
        · rfl
      · by_cases hji : j = i
        · subst hji
          simp only [hadef, Function.update_self, PiLp.add_apply, PiLp.single_apply, ite_true]
          exact ⟨hyi, by linarith [(hyc j).2]⟩
        · simpa [hadef, Function.update_of_ne hji, PiLp.add_apply, PiLp.single_apply, hji]
            using hyc j
    · rintro ⟨c, hhe, hxs⟩
      have hc : occ c = true := (Bool.and_eq_true _ _).mp hhe |>.1
      have hrest := (Bool.and_eq_true _ _).mp hhe |>.2
      refine ⟨⟨x - a, mem_iUnion₂.mpr ⟨c, hc, fun j => ?_⟩, by simp⟩, fun hx => ?_⟩
      · by_cases hji : j = i
        · subst hji
          have h1 := hxs j
          simp only [Function.update_self] at h1
          simp only [hadef, PiLp.sub_apply, PiLp.single_apply, ite_true]
          exact ⟨by linarith [hstep j (c j)], by linarith⟩
        · have h1 := hxs j
          simp only [Function.update_of_ne hji] at h1
          simpa [hadef, PiLp.sub_apply, PiLp.single_apply, hji] using h1
      · obtain ⟨c', hc', hxc'⟩ := by
          simpa [hXdef, gridSet] using hx
        have hxi := hxs i
        simp only [Function.update_self] at hxi
        split_ifs at hrest with hlt
        · have hnext_f : occ (Function.update c i ⟨(c i).val + 1, hlt⟩) = false := by
            simpa using hrest
          have hce : c' = Function.update c i ⟨(c i).val + 1, hlt⟩ := by
            by_contra hne
            refine (gridCell_disjoint hpt hne).le_bot ⟨hxc', fun j => ?_⟩
            by_cases hji : j = i
            · subst hji
              have hst := hstep j ⟨(c j).val + 1, hlt⟩
              have hcast : (⟨(c j).val + 1, hlt⟩ : Fin N).castSucc = (c j).succ := by ext; simp
              rw [hcast] at hst
              simp only [Function.update_self, hcast]
              exact ⟨hxi.1, by linarith [hxi.2]⟩
            · simpa [Function.update_of_ne hji] using hxs j
          rw [hce, hnext_f] at hc'
          exact Bool.false_ne_true hc'
        · have hlast : (c i).succ = Fin.last N := by ext; simp; omega
          have hle : (c' i).succ ≤ Fin.last N := Fin.le_last _
          have hpt_le : pt i (c' i).succ ≤ pt i (c i).succ := by
            rw [hlast]
            exact (hpt i).monotone hle
          linarith [(hxc' i).2, hxi.1]
  have hlow_vol (c : Fin 3 → Fin N) : volume.real (lowStrip c) = h * gridFaceArea pt i c := by
    rw [volume_real_cuboid, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    congr 1
    · simp only [Function.update_self, add_sub_cancel_left, max_eq_left hh.le]
    · refine Finset.prod_congr rfl fun j hj => ?_
      have hji : j ≠ i := Finset.ne_of_mem_erase hj
      simp only [Function.update_of_ne hji]
      exact max_eq_left (sub_nonneg.mpr ((hpt j).monotone Fin.castSucc_lt_succ.le))
  have hhigh_vol (c : Fin 3 → Fin N) : volume.real (highStrip c) = h * gridFaceArea pt i c := by
    rw [volume_real_cuboid, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    congr 1
    · simp only [Function.update_self, add_sub_cancel_left, max_eq_left hh.le]
    · refine Finset.prod_congr rfl fun j hj => ?_
      have hji : j ≠ i := Finset.ne_of_mem_erase hj
      simp only [Function.update_of_ne hji]
      exact max_eq_left (sub_nonneg.mpr ((hpt j).monotone Fin.castSucc_lt_succ.le))
  have hlow_disj : ((Finset.univ.filter fun c => lowExposed occ i c = true : Finset _) :
      Set (Fin 3 → Fin N)).PairwiseDisjoint lowStrip := fun c _ c' _ hne =>
    (gridCell_disjoint hpt hne).mono (hlow_sub c) (hlow_sub c')
  have hhigh_disj : ((Finset.univ.filter fun c => highExposed occ i c = true : Finset _) :
      Set (Fin 3 → Fin N)).PairwiseDisjoint highStrip := fun c _ c' _ hne => by
    change Disjoint (highStrip c) (highStrip c')
    rw [Set.disjoint_left]
    intro x hx hx'
    have hsub (d : Fin 3 → Fin N) (hd : x ∈ highStrip d) : x - a ∈ gridCell pt d := fun j => by
      by_cases hji : j = i
      · subst hji
        have h1 := hd j
        simp only [Function.update_self] at h1
        simp only [hadef, PiLp.sub_apply, PiLp.single_apply, ite_true]
        exact ⟨by linarith [hstep j (d j)], by linarith⟩
      · have h1 := hd j
        simp only [Function.update_of_ne hji] at h1
        simpa [hadef, PiLp.sub_apply, PiLp.single_apply, hji] using h1
    exact (gridCell_disjoint hpt hne).le_bot ⟨hsub c hx, hsub c' hx'⟩
  rw [hlow_eq, hhigh_eq, volume_real_biUnion_finset _ _ hlow_disj
      (fun c _ => measurableSet_cuboid _ _) (fun c _ => volume_cuboid_ne_top _ _),
    volume_real_biUnion_finset _ _ hhigh_disj
      (fun c _ => measurableSet_cuboid _ _) (fun c _ => volume_cuboid_ne_top _ _)]
  simp only [hlow_vol, hhigh_vol, ← Finset.mul_sum, Finset.sum_filter]
  ring

private theorem neighbourPairs_gridSet {N : ℕ} {pt : Fin 3 → Fin (N + 1) → ℝ}
    (hpt : ∀ j, StrictMono (pt j)) (occ : (Fin 3 → Fin N) → Bool) {h : ℝ} (hh : 0 < h)
    (hstep : ∀ j (k : Fin N), h ≤ pt j k.succ - pt j k.castSucc) :
    neighbourPairs h (gridSet pt occ) = h * gridWallArea pt occ := by
  rw [neighbourPairs, gridWallArea, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => cutPairs_gridSet hpt occ i hh hstep

private theorem blockWallArea_gridSet {N : ℕ} (hN : 0 < N) {pt : Fin 3 → Fin (N + 1) → ℝ}
    (hpt : ∀ j, StrictMono (pt j)) (occ : (Fin 3 → Fin N) → Bool) :
    blockWallArea (gridSet pt occ) = gridWallArea pt occ := by
  obtain ⟨δ, hδ, hstep⟩ := exists_grid_min_step hN hpt
  have h1 : (fun h : ℝ => neighbourPairs h (gridSet pt occ) / h) =ᶠ[𝓝[>] 0]
      fun _ => gridWallArea pt occ := by
    filter_upwards [self_mem_nhdsWithin, Ioo_mem_nhdsGT hδ] with h hh hlt
    rw [neighbourPairs_gridSet hpt occ hh fun j k => le_trans hlt.2.le (hstep j k),
      mul_div_cancel_left₀ _ hh.ne']
  exact (tendsto_const_nhds.congr' h1.symm).limUnder_eq

theorem blockWallArea_grown {t : ℝ} (ht : 0 < t) {X : Set Space} (hX : X ∈ blocks) :
    blockWallArea (grown t X) = t ^ 2 * blockWallArea X := by
  obtain ⟨N, pt, occ, hN, hpt, rfl⟩ := exists_grid_of_mem_blocks hX
  let pt' : Fin 3 → Fin (N + 1) → ℝ := fun j k => t * pt j k
  have hpt' (j : Fin 3) : StrictMono (pt' j) := fun k₁ k₂ hlt =>
    mul_lt_mul_of_pos_left (hpt j hlt) ht
  have hgrown : grown t (gridSet pt occ) = gridSet pt' occ := by
    ext x
    simp only [grown, gridSet, gridCell, mem_image, mem_iUnion, exists_prop]
    constructor
    · rintro ⟨y, ⟨c, hc, hyc⟩, rfl⟩
      refine ⟨c, hc, fun j => ?_⟩
      simp only [pt', PiLp.smul_apply, smul_eq_mul]
      exact ⟨mul_le_mul_of_nonneg_left (hyc j).1 ht.le, mul_lt_mul_of_pos_left (hyc j).2 ht⟩
    · rintro ⟨c, hc, hxc⟩
      refine ⟨t⁻¹ • x, ⟨c, hc, fun j => ?_⟩, smul_inv_smul₀ ht.ne' x⟩
      have h1 := hxc j
      simp only [pt'] at h1
      simp only [PiLp.smul_apply, smul_eq_mul]
      exact ⟨(le_inv_mul_iff₀ ht).mpr h1.1, (inv_mul_lt_iff₀ ht).mpr h1.2⟩
  have hface (i : Fin 3) (c : Fin 3 → Fin N) :
      gridFaceArea pt' i c = t ^ 2 * gridFaceArea pt i c := by
    simp only [gridFaceArea, pt', ← mul_sub, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
  rw [hgrown, blockWallArea_gridSet hN hpt' occ, blockWallArea_gridSet hN hpt occ,
    gridWallArea, gridWallArea, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_add, Finset.mul_sum, Finset.mul_sum]
  congr 1 <;> refine Finset.sum_congr rfl fun c _ => ?_ <;> split_ifs <;> simp [hface]

theorem blockWallArea_lBlock : blockWallArea lBlock = 14 := by
  let pt : Fin 3 → Fin 3 → ℝ := ![![0, 1, 2], ![0, 1, 2], ![0, 1 / 2, 1]]
  let occ : (Fin 3 → Fin 2) → Bool := fun c => decide (c 0 = 0 ∨ c 1 = 0)
  have hpt : ∀ j, StrictMono (pt j) := fun j k₁ k₂ hlt => by
    (fin_cases j <;> fin_cases k₁ <;> fin_cases k₂ <;> simp [pt] at hlt ⊢)
    norm_num
  have hl : lBlock = gridSet pt occ := by
    ext x
    simp only [lBlock, gridSet, gridCell, mem_union, mem_iUnion, exists_prop]
    constructor
    · intro hx
      have hx0 : 0 ≤ x 0 ∧ x 0 < 2 := by
        rcases hx with h | h
        · exact h 0
        · have h0 := h 0; simp only [Matrix.cons_val_zero] at h0; exact ⟨h0.1, by linarith⟩
      have hx1 : 0 ≤ x 1 ∧ x 1 < 2 := by
        rcases hx with h | h
        · have h1 := h 1; simp only [Matrix.cons_val_one, Matrix.cons_val_zero] at h1
          exact ⟨h1.1, by linarith⟩
        · have h1 := h 1; simp only [Matrix.cons_val_one, Matrix.cons_val_zero] at h1
          exact ⟨by linarith, h1.2⟩
      have hx2 : 0 ≤ x 2 ∧ x 2 < 1 := by
        rcases hx with h | h <;> simpa using h 2
      let c0 : Fin 2 := if x 0 < 1 then 0 else 1
      let c1 : Fin 2 := if x 1 < 1 then 0 else 1
      let c2 : Fin 2 := if x 2 < 1 / 2 then 0 else 1
      refine ⟨![c0, c1, c2], ?_, fun j => ?_⟩
      · refine decide_eq_true ?_
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
        rcases hx with h | h
        · right
          have h1 := h 1
          simp only [Matrix.cons_val_one, Matrix.cons_val_zero] at h1
          simp [c1, h1.2]
        · left
          have h0 := h 0
          simp only [Matrix.cons_val_zero] at h0
          simp [c0, h0.2]
      · fin_cases j
        · simp only [pt, Fin.zero_eta, Matrix.cons_val_zero, c0]
          split_ifs with hlt <;> simp <;> constructor <;> linarith
        · simp only [pt, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero, c1]
          split_ifs with hlt <;> simp <;> constructor <;> linarith
        · simp only [pt, Fin.reduceFinMk, Matrix.cons_val, c2]
          split_ifs with hlt <;> simp <;> constructor <;> linarith
    · rintro ⟨c, hocc, hxc⟩
      have hfin2 (k : Fin 2) : k = 0 ∨ k = 1 := by
        rcases k with ⟨_ | _, _⟩
        · left; rfl
        · right; ext; simp; omega
      have h01 : c 0 = 0 ∨ c 1 = 0 := of_decide_eq_true hocc
      have hc0 := hxc 0; have hc1 := hxc 1; have hc2 := hxc 2
      have h2b : 0 ≤ x 2 ∧ x 2 < 1 := by
        rcases hfin2 (c 2) with h2e | h2e
        · simp only [pt, h2e, Fin.castSucc_zero, Fin.succ_zero_eq_one, Matrix.cons_val] at hc2
          exact ⟨hc2.1, by linarith [hc2.2]⟩
        · simp only [pt, h2e, Fin.castSucc_one, Fin.succ_one_eq_two, Matrix.cons_val] at hc2
          exact ⟨by linarith [hc2.1], hc2.2⟩
      rcases h01 with hc0z | hc1z
      · have h0b : 0 ≤ x 0 ∧ x 0 < 1 := by simpa [pt, hc0z] using hc0
        rcases hfin2 (c 1) with hc1e | hc1e
        · left
          intro j
          fin_cases j
          · simp only [Fin.zero_eta, Matrix.cons_val_zero]; exact ⟨h0b.1, by linarith⟩
          · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
            simpa [pt, hc1e] using hc1
          · simpa using h2b
        · right
          intro j
          fin_cases j
          · simpa using h0b
          · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
            simpa [pt, hc1e] using hc1
          · simpa using h2b
      · left
        have h1b : 0 ≤ x 1 ∧ x 1 < 1 := by simpa [pt, hc1z] using hc1
        have h0b : 0 ≤ x 0 ∧ x 0 < 2 := by
          rcases hfin2 (c 0) with h0e | h0e
          · simp only [pt, h0e, Fin.castSucc_zero, Fin.succ_zero_eq_one, Matrix.cons_val_zero,
              Matrix.cons_val_one] at hc0
            exact ⟨hc0.1, by linarith [hc0.2]⟩
          · simp only [pt, h0e, Fin.castSucc_one, Fin.succ_one_eq_two, Matrix.cons_val_zero,
              Matrix.cons_val_one, Matrix.cons_val] at hc0
            exact ⟨by linarith [hc0.1], hc0.2⟩
        intro j
        fin_cases j
        · simpa using h0b
        · simpa using h1b
        · simpa using h2b
  rw [hl, blockWallArea_gridSet (by norm_num) hpt occ, gridWallArea]
  let e : Fin 2 × Fin 2 × Fin 2 ≃ (Fin 3 → Fin 2) :=
    { toFun := fun p => ![p.1, p.2.1, p.2.2]
      invFun := fun c => (c 0, c 1, c 2)
      left_inv := fun ⟨a, b, d⟩ => by simp
      right_inv := fun c => by ext j; fin_cases j <;> rfl }
  have hsum (f : (Fin 3 → Fin 2) → ℝ) :
      ∑ c : Fin 3 → Fin 2, f c = ∑ a : Fin 2, ∑ b : Fin 2, ∑ d : Fin 2, f ![a, b, d] := by
    rw [← e.sum_comp, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun a _ => Fintype.sum_prod_type _
  have e0 : Finset.univ.erase (0 : Fin 3) = {1, 2} := by decide
  have e1 : Finset.univ.erase (1 : Fin 3) = {0, 2} := by decide
  have e2 : Finset.univ.erase (2 : Fin 3) = {0, 1} := by decide
  rw [Fin.sum_univ_three]
  simp only [hsum, Fin.sum_univ_two, lowExposed, highExposed, gridFaceArea, e0, e1, e2,
    Finset.prod_pair (show (1 : Fin 3) ≠ 2 by decide),
    Finset.prod_pair (show (0 : Fin 3) ≠ 2 by decide),
    Finset.prod_pair (show (0 : Fin 3) ≠ 1 by decide), occ, pt]
  norm_num

theorem hasSurfaceFactor_of_hasBlockSurfaceFactor {s : Set Space → ℝ} {σ : ℝ}
    (h : HasBlockSurfaceFactor s σ) : HasSurfaceFactor s σ := fun L hL => by
  refine (h (box L) (cuboid_mem_blocks 0 L)).congr' ?_ .rfl
  filter_upwards [eventually_gt_atTop 0] with t ht
  rw [grown_box ht, blockWallArea_box (L := t • L) fun j => mul_pos ht (hL j)]

theorem tendsto_div_sq_of_hasBlockSurfaceFactor {s : Set Space → ℝ} {σ : ℝ}
    (h : HasBlockSurfaceFactor s σ) {X : Set Space} (hX : X ∈ blocks) :
    Tendsto (perSquare s X) atTop (𝓝 (σ * blockWallArea X)) := by
  have h1 := (h X hX).tendsto_div_nhds_zero.add_const (σ * blockWallArea X)
  rw [zero_add] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  rw [perSquare, blockWallArea_grown ht hX]
  field_simp
  ring

private theorem largeScale_empty {s : Set Space → ℝ} {ε C : ℝ} (hs : IsBlockEntropy s)
    (hw : WallBounded s ε C) {ω : Ultrafilter ℝ} (hω : (ω : Filter ℝ) ≤ atTop) :
    largeScale s ω ∅ = 0 := by
  have h0 : Tendsto (fun t : ℝ => s ∅ / t ^ 2) atTop (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ => s ∅ * (t⁻¹ ^ 2)) atTop (𝓝 (s ∅ * (0 ^ 2))) :=
      (tendsto_inv_atTop_zero.pow 2).const_mul (s ∅)
    rw [zero_pow two_ne_zero, mul_zero] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with t ht
    rw [div_eq_mul_inv, inv_pow]
  have hper : perSquare s ∅ = fun t => s ∅ / t ^ 2 := by
    funext t
    rw [perSquare, grown, image_empty]
  exact tendsto_nhds_unique (tendsto_largeScale hs hw hω empty_mem_blocks)
    (hper ▸ h0.mono_left hω)

private theorem wallArea_split_axis (i : Fin 3) (δ : ℝ) (L : Fin 3 → ℝ) :
    wallArea (Function.update L i δ) + wallArea (Function.update L i δ) -
      wallArea (Function.update L i (2 * δ)) = 2 * ∏ j ∈ Finset.univ.erase i, L j := by
  have e0 : Finset.univ.erase (0 : Fin 3) = {1, 2} := by decide
  have e1 : Finset.univ.erase (1 : Fin 3) = {0, 2} := by decide
  have e2 : Finset.univ.erase (2 : Fin 3) = {0, 1} := by decide
  fin_cases i
  · simp only [Fin.zero_eta]; rw [e0, Finset.prod_pair (by decide)]; simp [wallArea]; ring
  · simp only [Fin.mk_one]; rw [e1, Finset.prod_pair (by decide)]; simp [wallArea]; ring
  · simp only [Fin.reduceFinMk]; rw [e2, Finset.prod_pair (by decide)]; simp [wallArea]; ring

private theorem wallArea_update_axis (i : Fin 3) (w : ℝ) (L : Fin 3 → ℝ) :
    wallArea (Function.update L i w) =
      2 * (∏ j ∈ Finset.univ.erase i, L j) + 2 * w * ∑ j ∈ Finset.univ.erase i, L j := by
  have e0 : Finset.univ.erase (0 : Fin 3) = {1, 2} := by decide
  have e1 : Finset.univ.erase (1 : Fin 3) = {0, 2} := by decide
  have e2 : Finset.univ.erase (2 : Fin 3) = {0, 1} := by decide
  fin_cases i
  · simp only [Fin.zero_eta]
    rw [e0, Finset.prod_pair (by decide), Finset.sum_pair (by decide)]; simp [wallArea]; ring
  · simp only [Fin.mk_one]
    rw [e1, Finset.prod_pair (by decide), Finset.sum_pair (by decide)]; simp [wallArea]; ring
  · simp only [Fin.reduceFinMk]
    rw [e2, Finset.prod_pair (by decide), Finset.sum_pair (by decide)]; simp [wallArea]; ring

private theorem wallArea_eq_sum_erase (L : Fin 3 → ℝ) :
    wallArea L = ∑ i : Fin 3, 2 * ∏ j ∈ Finset.univ.erase i, L j := by
  have e0 : Finset.univ.erase (0 : Fin 3) = {1, 2} := by decide
  have e1 : Finset.univ.erase (1 : Fin 3) = {0, 2} := by decide
  have e2 : Finset.univ.erase (2 : Fin 3) = {0, 1} := by decide
  rw [Fin.sum_univ_three, e0, e1, e2, Finset.prod_pair (by decide),
    Finset.prod_pair (by decide), Finset.prod_pair (by decide)]
  simp only [wallArea]
  ring

private theorem iUnion_fin_mem_blocks {k : ℕ} (B : Fin k → Set Space) (hB : ∀ r, B r ∈ blocks) :
    (⋃ r : Fin k, B r) ∈ blocks := by
  induction k with
  | zero => simpa using empty_mem_blocks
  | succ k ih =>
    have heq : (⋃ r : Fin (k + 1), B r) = (⋃ r : Fin k, B r.castSucc) ∪ B (Fin.last k) := by
      ext x
      simp only [mem_iUnion, mem_union]
      constructor
      · rintro ⟨r, hr⟩
        exact Fin.lastCases (fun hr => Or.inr hr) (fun r' hr' => Or.inl ⟨r', hr'⟩) r hr
      · rintro (⟨r, hr⟩ | hr)
        · exact ⟨r.castSucc, hr⟩
        · exact ⟨Fin.last k, hr⟩
    rw [heq]
    exact union_mem_blocks (ih (fun r => B r.castSucc) (fun r => hB r.castSucc)) (hB (Fin.last k))

private theorem entropy_biUnion_finset_le {s' : Set Space → ℝ} (hs : IsBlockEntropy s')
    (hs0 : s' ∅ = 0) {α : Type*} (S : Finset α) (B : α → Set Space)
    (hB : ∀ a ∈ S, B a ∈ blocks) : s' (⋃ a ∈ S, B a) ≤ ∑ a ∈ S, s' (B a) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [hs0]
  | insert a s ha ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
    have hsb : (⋃ b ∈ s, B b) ∈ blocks := by
      have hsB : ∀ b ∈ s, B b ∈ blocks := fun b hb => hB b (Finset.mem_insert_of_mem hb)
      clear ih ha hB
      induction s using Finset.induction_on with
      | empty => simpa using empty_mem_blocks
      | insert b t _ iht =>
        rw [Finset.set_biUnion_insert]
        exact union_mem_blocks (hsB b (Finset.mem_insert_self b t))
          (iht fun c hc => hsB c (Finset.mem_insert_of_mem hc))
    have h1 := union_le hs (hB a (Finset.mem_insert_self a s)) hsb
    have h2 := ih (fun b hb => hB b (Finset.mem_insert_of_mem hb))
    linarith

private theorem entropy_union_of_gap {s' : Set Space → ℝ} (hs : IsBlockEntropy s')
    (hsn : ShareNothingAcross s') {U V : Set Space} (hU : U ∈ blocks) (hV : V ∈ blocks)
    (i : Fin 3) {u v : ℝ} (huv : u < v) (hUle : ∀ x ∈ U, x i < u) (hVge : ∀ y ∈ V, v ≤ y i) :
    s' (U ∪ V) = s' U + s' V := by
  refine le_antisymm (union_le hs hU hV) ?_
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall 0).mp
    (isBounded_of_mem_blocks (union_mem_blocks hU hV))
  set R' : ℝ := max R 0 + 1 with hR'def
  have hR'0 : 0 < R' := by positivity
  have hcoord : ∀ x ∈ U ∪ V, ∀ j : Fin 3, -R' < x j ∧ x j < R' := fun x hx j => by
    have h1 := hR hx
    rw [Metric.mem_closedBall, dist_zero_right] at h1
    have h2 : |x j| ≤ R := le_trans (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x j) h1
    rw [abs_le] at h2
    have hRR' : R < R' := lt_of_le_of_lt (le_max_left R 0) (by linarith)
    exact ⟨by linarith, by linarith⟩
  let a : ℝ := min (-R') (u - 1)
  let b : ℝ := max R' (v + 1)
  let M : Fin 3 → ℝ := fun _ => 2 * R'
  let w : Space := WithLp.toLp 2 (Function.update (fun _ => R') i 0)
  have hUw : (· + w) '' U ⊆ slab M i (Ico a u) := by
    rintro _ ⟨x, hx, rfl⟩
    refine ⟨?_, fun j hj => ?_⟩
    · simp only [w, PiLp.add_apply, Function.update_self, add_zero, mem_Ico]
      exact ⟨le_trans (min_le_left _ _) (hcoord x (Or.inl hx) i).1.le, hUle x hx⟩
    · have h1 := hcoord x (Or.inl hx) j
      simp only [w, M, PiLp.add_apply, Function.update_of_ne hj]
      exact ⟨by linarith, by linarith⟩
  have hVw : (· + w) '' V ⊆ slab M i (Ico v b) := by
    rintro _ ⟨y, hy, rfl⟩
    refine ⟨?_, fun j hj => ?_⟩
    · simp only [w, PiLp.add_apply, Function.update_self, add_zero, mem_Ico]
      exact ⟨hVge y hy, lt_of_lt_of_le (hcoord y (Or.inr hy) i).2 (le_max_left _ _)⟩
    · have h1 := hcoord y (Or.inr hy) j
      simp only [w, M, PiLp.add_apply, Function.update_of_ne hj]
      exact ⟨by linarith, by linarith⟩
  have hd : Disjoint (slab M i (Ico a u)) (slab M i (Ico v b)) := by
    rw [Set.disjoint_left]
    rintro x ⟨h1, -⟩ ⟨h2, -⟩
    linarith [h1.2, h2.1]
  have h1 := BoxEntropyGrid.shared_mono hs (shift_mem_blocks w hU) (slab_mem_blocks M i a u)
    (shift_mem_blocks w hV) hUw (hd.mono_right hVw)
  have h2 := BoxEntropyGrid.shared_mono hs (shift_mem_blocks w hV) (slab_mem_blocks M i v b)
    (slab_mem_blocks M i a u) hVw hd.symm
  rw [union_comm ((· + w) '' V), union_comm (slab M i (Ico v b))] at h2
  have h3 := hsn M i a u v b (fun _ _ => by positivity)
    (lt_of_le_of_lt (min_le_right _ _) (by linarith)) huv
    (lt_of_lt_of_le (by linarith) (le_max_right _ _))
  rw [shared, slab_union] at h3
  rw [← image_union, hs.shift w U hU, hs.shift w V hV, hs.shift w (U ∪ V) (union_mem_blocks hU hV)]
    at h1
  rw [hs.shift w V hV] at h2
  linarith

private theorem entropy_biUnion_of_separated {s' : Set Space → ℝ} (hs : IsBlockEntropy s')
    (hsn : ShareNothingAcross s') (hs0 : s' ∅ = 0) (i : Fin 3) {k : ℕ}
    (lo hi : Fin k → ℝ) (B : Fin k → Set Space) (hB : ∀ r, B r ∈ blocks)
    (hmem : ∀ r, ∀ x ∈ B r, lo r ≤ x i ∧ x i < hi r)
    (hsep : ∀ r₁ r₂ : Fin k, r₁ < r₂ → hi r₁ < lo r₂) :
    s' (⋃ r : Fin k, B r) = ∑ r : Fin k, s' (B r) := by
  induction k with
  | zero => simpa using hs0
  | succ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · have hu : (⋃ r : Fin 1, B r) = B 0 := by
        ext x
        simp only [mem_iUnion, Fin.exists_fin_one]
      rw [hu, Fin.sum_univ_one]
    · have heq : (⋃ r : Fin (k + 1), B r) = (⋃ r : Fin k, B r.castSucc) ∪ B (Fin.last k) := by
        ext x
        simp only [mem_iUnion, mem_union]
        constructor
        · rintro ⟨r, hr⟩
          exact Fin.lastCases (fun hr => Or.inr hr) (fun r' hr' => Or.inl ⟨r', hr'⟩) r hr
        · rintro (⟨r, hr⟩ | hr)
          · exact ⟨r.castSucc, hr⟩
          · exact ⟨Fin.last k, hr⟩
      let u := Finset.univ.sup' ⟨⟨0, hk⟩, Finset.mem_univ _⟩ fun r : Fin k => hi r.castSucc
      have huv : u < lo (Fin.last k) :=
        (Finset.sup'_lt_iff _).mpr fun r _ => hsep r.castSucc (Fin.last k) (Fin.castSucc_lt_last r)
      have hUle : ∀ x ∈ ⋃ r : Fin k, B r.castSucc, x i < u := by
        rintro x hx
        obtain ⟨r, hr⟩ := mem_iUnion.mp hx
        exact lt_of_lt_of_le (hmem r.castSucc x hr).2
          (Finset.le_sup' (fun r : Fin k => hi r.castSucc) (Finset.mem_univ r))
      rw [heq, entropy_union_of_gap hs hsn
          (iUnion_fin_mem_blocks (fun r => B r.castSucc) (fun r => hB r.castSucc))
          (hB (Fin.last k)) i huv hUle (fun y hy => (hmem (Fin.last k) y hy).1),
        ih (fun r => lo r.castSucc) (fun r => hi r.castSucc) (fun r => B r.castSucc)
          (fun r => hB r.castSucc) (fun r => hmem r.castSucc)
          (fun r₁ r₂ hlt => hsep r₁.castSucc r₂.castSucc (Fin.castSucc_lt_castSucc_iff.mpr hlt)),
        Fin.sum_univ_castSucc]

private def bandLo {N : ℕ} (pt : Fin 3 → Fin (N + 1) → ℝ) (δ : ℝ) (j : Fin 3)
    (b : Fin (2 * N + 1)) : ℝ :=
  if h : b.val % 2 = 0 then pt j ⟨b.val / 2, by omega⟩ - δ
  else pt j (⟨b.val / 2, by omega⟩ : Fin N).castSucc + 2 * δ

private def bandHi {N : ℕ} (pt : Fin 3 → Fin (N + 1) → ℝ) (δ : ℝ) (j : Fin 3)
    (b : Fin (2 * N + 1)) : ℝ :=
  if h : b.val % 2 = 0 then pt j ⟨b.val / 2, by omega⟩ + δ
  else pt j (⟨b.val / 2, by omega⟩ : Fin N).succ - 2 * δ

private theorem bandHi_lt_bandLo {N : ℕ} {pt : Fin 3 → Fin (N + 1) → ℝ}
    (hpt : ∀ j, StrictMono (pt j)) {δ : ℝ} (hδ : 0 < δ)
    (hstep : ∀ j (k : Fin N), 10 * δ < pt j k.succ - pt j k.castSucc)
    (j : Fin 3) {b₁ b₂ : Fin (2 * N + 1)} (hlt : b₁ < b₂) :
    bandHi pt δ j b₁ < bandLo pt δ j b₂ := by
  have hv : b₁.val < b₂.val := hlt
  unfold bandHi bandLo
  split_ifs with h1 h2 h2
  · have hlt' : b₁.val / 2 < b₂.val / 2 := by omega
    have hk : b₁.val / 2 < N := by omega
    have hst := hstep j ⟨b₁.val / 2, hk⟩
    have hle : (⟨b₁.val / 2, hk⟩ : Fin N).succ ≤ ⟨b₂.val / 2, by omega⟩ := by
      simp only [Fin.le_iff_val_le_val, Fin.val_succ]; omega
    have hmono := (hpt j).monotone hle
    have hcast : (⟨b₁.val / 2, hk⟩ : Fin N).castSucc = ⟨b₁.val / 2, by omega⟩ := by ext; rfl
    rw [hcast] at hst
    linarith
  · have hle : (⟨b₁.val / 2, by omega⟩ : Fin (N + 1)) ≤
        (⟨b₂.val / 2, by omega⟩ : Fin N).castSucc := by
      simp only [Fin.le_iff_val_le_val, Fin.val_castSucc]; omega
    have hmono := (hpt j).monotone hle
    linarith
  · have hle : (⟨b₁.val / 2, by omega⟩ : Fin N).succ ≤ ⟨b₂.val / 2, by omega⟩ := by
      simp only [Fin.le_iff_val_le_val, Fin.val_succ]; omega
    have hmono := (hpt j).monotone hle
    linarith
  · have hle : (⟨b₁.val / 2, by omega⟩ : Fin N).succ ≤
        (⟨b₂.val / 2, by omega⟩ : Fin N).castSucc := by
      simp only [Fin.le_iff_val_le_val, Fin.val_succ, Fin.val_castSucc]; omega
    have hmono := (hpt j).monotone hle
    linarith

private theorem entropy_bands3 {s' : Set Space → ℝ} (hs : IsBlockEntropy s')
    (hsn : ShareNothingAcross s') (hs0 : s' ∅ = 0) {N : ℕ} {pt : Fin 3 → Fin (N + 1) → ℝ}
    (hpt : ∀ j, StrictMono (pt j)) {δ : ℝ} (hδ : 0 < δ)
    (hstep : ∀ j (k : Fin N), 10 * δ < pt j k.succ - pt j k.castSucc)
    (F : (Fin 3 → Fin (2 * N + 1)) → Set Space) (hFb : ∀ b, F b ∈ blocks)
    (hFmem : ∀ b, ∀ x ∈ F b, ∀ j, bandLo pt δ j (b j) ≤ x j ∧ x j < bandHi pt δ j (b j)) :
    s' (⋃ b, F b) = ∑ b, s' (F b) := by
  let e : Fin (2 * N + 1) × Fin (2 * N + 1) × Fin (2 * N + 1) ≃ (Fin 3 → Fin (2 * N + 1)) :=
    { toFun := fun p => ![p.1, p.2.1, p.2.2]
      invFun := fun b => (b 0, b 1, b 2)
      left_inv := fun ⟨_, _, _⟩ => by simp
      right_inv := fun b => by ext j; fin_cases j <;> rfl }
  have hu : (⋃ b, F b) = ⋃ b₀, ⋃ b₁, ⋃ b₂, F ![b₀, b₁, b₂] := by
    ext x
    simp only [mem_iUnion]
    constructor
    · rintro ⟨b, hb⟩
      refine ⟨b 0, b 1, b 2, ?_⟩
      convert hb using 2
      ext j; fin_cases j <;> rfl
    · rintro ⟨b₀, b₁, b₂, hb⟩
      exact ⟨![b₀, b₁, b₂], hb⟩
  have hsum : ∑ b, s' (F b) = ∑ b₀, ∑ b₁, ∑ b₂, s' (F ![b₀, b₁, b₂]) := by
    rw [← e.sum_comp, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun _ _ => Fintype.sum_prod_type _
  rw [hu, hsum]
  rw [entropy_biUnion_of_separated hs hsn hs0 0 (bandLo pt δ 0) (bandHi pt δ 0)
      (fun b₀ => ⋃ b₁, ⋃ b₂, F ![b₀, b₁, b₂])
      (fun b₀ => iUnion_fin_mem_blocks _ fun b₁ => iUnion_fin_mem_blocks _ fun b₂ => hFb _)
      (fun b₀ x hx => by
        obtain ⟨b₁, hb₁⟩ := mem_iUnion.mp hx
        obtain ⟨b₂, hb₂⟩ := mem_iUnion.mp hb₁
        simpa using hFmem ![b₀, b₁, b₂] x hb₂ 0)
      (fun _ _ hlt => bandHi_lt_bandLo hpt hδ hstep 0 hlt)]
  refine Finset.sum_congr rfl fun b₀ _ => ?_
  rw [entropy_biUnion_of_separated hs hsn hs0 1 (bandLo pt δ 1) (bandHi pt δ 1)
      (fun b₁ => ⋃ b₂, F ![b₀, b₁, b₂])
      (fun b₁ => iUnion_fin_mem_blocks _ fun b₂ => hFb _)
      (fun b₁ x hx => by
        obtain ⟨b₂, hb₂⟩ := mem_iUnion.mp hx
        simpa using hFmem ![b₀, b₁, b₂] x hb₂ 1)
      (fun _ _ hlt => bandHi_lt_bandLo hpt hδ hstep 1 hlt)]
  refine Finset.sum_congr rfl fun b₁ _ => ?_
  exact entropy_biUnion_of_separated hs hsn hs0 2 (bandLo pt δ 2) (bandHi pt δ 2)
    (fun b₂ => F ![b₀, b₁, b₂]) (fun b₂ => hFb _)
    (fun b₂ x hx => by simpa using hFmem ![b₀, b₁, b₂] x hx 2)
    (fun _ _ hlt => bandHi_lt_bandLo hpt hδ hstep 2 hlt)

private def faceAxis {N : ℕ} (b : Fin 3 → Fin (2 * N + 1)) : Option (Fin 3) :=
  if (b 0).val % 2 = 0 ∧ (b 1).val % 2 = 1 ∧ (b 2).val % 2 = 1 then some 0
  else if (b 0).val % 2 = 1 ∧ (b 1).val % 2 = 0 ∧ (b 2).val % 2 = 1 then some 1
  else if (b 0).val % 2 = 1 ∧ (b 1).val % 2 = 1 ∧ (b 2).val % 2 = 0 then some 2
  else none

private def lowBand {N : ℕ} (i : Fin 3) (c : Fin 3 → Fin N) : Fin 3 → Fin (2 * N + 1) :=
  Function.update (fun j => ⟨2 * (c j).val + 1, by omega⟩) i ⟨2 * (c i).val, by omega⟩

private def highBand {N : ℕ} (i : Fin 3) (c : Fin 3 → Fin N) : Fin 3 → Fin (2 * N + 1) :=
  Function.update (fun j => ⟨2 * (c j).val + 1, by omega⟩) i ⟨2 * (c i).val + 2, by omega⟩

private theorem faceAxis_some_iff {N : ℕ} (b : Fin 3 → Fin (2 * N + 1)) (i : Fin 3) :
    faceAxis b = some i ↔ (b i).val % 2 = 0 ∧ ∀ j ≠ i, (b j).val % 2 = 1 := by
  fin_cases i
  · simp only [Fin.zero_eta]; unfold faceAxis
    constructor
    · intro h
      split_ifs at h with h0 h1 h2
      · refine ⟨h0.1, fun j hj => ?_⟩
        fin_cases j
        · exact absurd rfl hj
        · exact h0.2.1
        · exact h0.2.2
      · cases h
      · cases h
    · rintro ⟨h0, ho⟩
      have h1 := ho 1 (by decide)
      have h2 := ho 2 (by decide)
      simp [h0, h1, h2]
  · simp only [Fin.mk_one]; unfold faceAxis
    constructor
    · intro h
      split_ifs at h with h0 h1 h2
      · cases h
      · refine ⟨h1.2.1, fun j hj => ?_⟩
        fin_cases j
        · exact h1.1
        · exact absurd rfl hj
        · exact h1.2.2
      · cases h
    · rintro ⟨h1, ho⟩
      have h0 := ho 0 (by decide)
      have h2 := ho 2 (by decide)
      simp [h0, h1, h2]
  · simp only [Fin.reduceFinMk]; unfold faceAxis
    constructor
    · intro h
      split_ifs at h with h0 h1 h2
      · cases h
      · cases h
      · refine ⟨h2.2.2, fun j hj => ?_⟩
        fin_cases j
        · exact h2.1
        · exact h2.2.1
        · exact absurd rfl hj
    · rintro ⟨h2, ho⟩
      have h0 := ho 0 (by decide)
      have h1 := ho 1 (by decide)
      simp [h0, h1, h2]

private theorem lower_bound_gridSet {s' : Set Space → ℝ} {σ : ℝ}
    (hs : IsBlockEntropy s') (hsn : ShareNothingAcross s') (hs0 : s' ∅ = 0)
    (hbox : ∀ L : Fin 3 → ℝ, (∀ j, 0 < L j) → s' (box L) = σ * wallArea L)
    {N : ℕ} (hN : 0 < N) {pt : Fin 3 → Fin (N + 1) → ℝ} (hpt : ∀ j, StrictMono (pt j))
    (occ : (Fin 3 → Fin N) → Bool) :
    σ * gridWallArea pt occ ≤ s' (gridSet pt occ) := by
  classical
  have hσ0 : 0 ≤ σ := by
    have h1 := hs.nonneg (box 1) (cuboid_mem_blocks 0 1)
    rw [hbox 1 (fun _ => one_pos)] at h1
    simp only [wallArea, Pi.one_apply] at h1
    linarith
  have hcub (a b : Fin 3 → ℝ) (hab : ∀ j, a j < b j) :
      s' (cuboid a b) = σ * wallArea (b - a) := by
    rw [← shifted_box, hs.shift _ (box _) (cuboid_mem_blocks 0 _),
      hbox (b - a) (fun j => sub_pos.mpr (hab j))]
  obtain ⟨δ_min, hδ_min, hstep_min⟩ := exists_grid_min_step hN hpt
  have hbound : ∀ δ : ℝ, 0 < δ → 10 * δ < δ_min →
      σ * ∑ i : Fin 3,
        ((∑ c : Fin 3 → Fin N, if lowExposed occ i c then
            ∏ j ∈ Finset.univ.erase i, (pt j (c j).succ - pt j (c j).castSucc - 4 * δ) else 0) +
          (∑ c : Fin 3 → Fin N, if highExposed occ i c then
            ∏ j ∈ Finset.univ.erase i, (pt j (c j).succ - pt j (c j).castSucc - 4 * δ) else 0)) ≤
      s' (gridSet pt occ) := fun δ hδ hδlt => by
    have hstep : ∀ j (k : Fin N), 10 * δ < pt j k.succ - pt j k.castSucc := fun j k =>
      lt_of_lt_of_le hδlt (hstep_min j k)
    let cellL (b : Fin 3 → Fin (2 * N + 1)) (i : Fin 3) : Fin 3 → Fin N := fun j =>
      if j = i then ⟨min ((b i).val / 2 - 1) (N - 1), by omega⟩
      else ⟨min ((b j).val / 2) (N - 1), by omega⟩
    let cellR (b : Fin 3 → Fin (2 * N + 1)) (i : Fin 3) : Fin 3 → Fin N := fun j =>
      if j = i then ⟨min ((b i).val / 2) (N - 1), by omega⟩
      else ⟨min ((b j).val / 2) (N - 1), by omega⟩
    let hasL (b : Fin 3 → Fin (2 * N + 1)) (i : Fin 3) : Bool :=
      decide (0 < (b i).val / 2) && occ (cellL b i)
    let hasR (b : Fin 3 → Fin (2 * N + 1)) (i : Fin 3) : Bool :=
      decide ((b i).val / 2 < N) && occ (cellR b i)
    let leftBox (b : Fin 3 → Fin (2 * N + 1)) (i : Fin 3) : Set Space :=
      cuboid (fun j => bandLo pt δ j (b j))
        (Function.update (fun j => bandHi pt δ j (b j)) i (pt i ⟨(b i).val / 2, by omega⟩))
    let rightBox (b : Fin 3 → Fin (2 * N + 1)) (i : Fin 3) : Set Space :=
      cuboid (Function.update (fun j => bandLo pt δ j (b j)) i (pt i ⟨(b i).val / 2, by omega⟩))
        (fun j => bandHi pt δ j (b j))
    let fullBox (b : Fin 3 → Fin (2 * N + 1)) : Set Space :=
      cuboid (fun j => bandLo pt δ j (b j)) (fun j => bandHi pt δ j (b j))
    let A (b : Fin 3 → Fin (2 * N + 1)) : Set Space :=
      match faceAxis b with
      | none => ∅
      | some i =>
        if !hasL b i && hasR b i then rightBox b i
        else if hasL b i && !hasR b i then leftBox b i
        else ∅
    let B (b : Fin 3 → Fin (2 * N + 1)) : Set Space :=
      match faceAxis b with
      | none => ∅
      | some i =>
        if !hasL b i && hasR b i then leftBox b i
        else if hasL b i && !hasR b i then rightBox b i
        else ∅
    have hband_lt (b : Fin 3 → Fin (2 * N + 1)) (j : Fin 3) :
        bandLo pt δ j (b j) < bandHi pt δ j (b j) := by
      unfold bandLo bandHi
      split_ifs with h0
      · linarith
      · have := hstep j ⟨(b j).val / 2, by omega⟩
        linarith
    have hleft_sub_full (b : Fin 3 → Fin (2 * N + 1)) (i : Fin 3) (he : (b i).val % 2 = 0) :
        leftBox b i ⊆ fullBox b := fun x hx j => by
      have hj := hx j
      by_cases hji : j = i
      · subst hji
        simp only [Function.update_self] at hj
        exact ⟨hj.1, by unfold bandHi; simp [he]; linarith [hj.2]⟩
      · simpa [Function.update_of_ne hji] using hj
    have hright_sub_full (b : Fin 3 → Fin (2 * N + 1)) (i : Fin 3) (he : (b i).val % 2 = 0) :
        rightBox b i ⊆ fullBox b := fun x hx j => by
      have hj := hx j
      by_cases hji : j = i
      · subst hji
        simp only [Function.update_self] at hj
        exact ⟨by unfold bandLo; simp [he]; linarith [hj.1], hj.2⟩
      · simpa [Function.update_of_ne hji] using hj
    have hlr_union (b : Fin 3 → Fin (2 * N + 1)) (i : Fin 3) (he : (b i).val % 2 = 0) :
        leftBox b i ∪ rightBox b i = fullBox b := by
      refine subset_antisymm (union_subset (hleft_sub_full b i he) (hright_sub_full b i he)) ?_
      intro x hx
      rcases lt_or_ge (x i) (pt i ⟨(b i).val / 2, by omega⟩) with hlt | hge
      · left
        intro j
        by_cases hji : j = i
        · subst hji; simp only [Function.update_self]; exact ⟨(hx j).1, hlt⟩
        · simpa [Function.update_of_ne hji] using hx j
      · right
        intro j
        by_cases hji : j = i
        · subst hji; simp only [Function.update_self]; exact ⟨hge, (hx j).2⟩
        · simpa [Function.update_of_ne hji] using hx j
    have hAb : ∀ b, A b ∈ blocks := fun b => by
      dsimp only [A]
      cases h : faceAxis b with
      | none => exact empty_mem_blocks
      | some i =>
        dsimp only
        split_ifs <;> first | exact cuboid_mem_blocks _ _ | exact empty_mem_blocks
    have hBb : ∀ b, B b ∈ blocks := fun b => by
      dsimp only [B]
      cases h : faceAxis b with
      | none => exact empty_mem_blocks
      | some i =>
        dsimp only
        split_ifs <;> first | exact cuboid_mem_blocks _ _ | exact empty_mem_blocks
    have hAmem : ∀ b, ∀ x ∈ A b, ∀ j, bandLo pt δ j (b j) ≤ x j ∧ x j < bandHi pt δ j (b j) :=
      fun b x hx => by
        dsimp only [A] at hx
        cases h : faceAxis b with
        | none => rw [h] at hx; exact False.elim hx
        | some i =>
          rw [h] at hx
          dsimp only at hx
          have he := ((faceAxis_some_iff b i).mp h).1
          split_ifs at hx
          · exact hright_sub_full b i he hx
          · exact hleft_sub_full b i he hx
          · exact False.elim hx
    have hBmem : ∀ b, ∀ x ∈ B b, ∀ j, bandLo pt δ j (b j) ≤ x j ∧ x j < bandHi pt δ j (b j) :=
      fun b x hx => by
        dsimp only [B] at hx
        cases h : faceAxis b with
        | none => rw [h] at hx; exact False.elim hx
        | some i =>
          rw [h] at hx
          dsimp only at hx
          have he := ((faceAxis_some_iff b i).mp h).1
          split_ifs at hx
          · exact hleft_sub_full b i he hx
          · exact hright_sub_full b i he hx
          · exact False.elim hx
    have hright_in_cell (b : Fin 3 → Fin (2 * N + 1)) (i : Fin 3) (hfa : faceAxis b = some i)
        (hlt : (b i).val / 2 < N) : rightBox b i ⊆ gridCell pt (cellR b i) := fun x hx j => by
      have ⟨he, ho⟩ := (faceAxis_some_iff b i).mp hfa
      have hj := hx j
      by_cases hji : j = i
      · subst hji
        simp only [Function.update_self] at hj
        have hcval : (cellR b j j).val = (b j).val / 2 := by simp [cellR]; omega
        have hcast : (cellR b j j).castSucc = ⟨(b j).val / 2, by omega⟩ := by ext; exact hcval
        have hst := hstep j (cellR b j j)
        have hhi : bandHi pt δ j (b j) = pt j ⟨(b j).val / 2, by omega⟩ + δ := by
          unfold bandHi; simp [he]
        rw [hhi] at hj
        dsimp only
        rw [hcast] at hst ⊢
        exact ⟨hj.1, by linarith [hj.2]⟩
      · have hodd := ho j hji
        have hltj : (b j).val / 2 < N := by omega
        have hcval : (cellR b i j).val = (b j).val / 2 := by simp [cellR, hji]; omega
        have hce : cellR b i j = ⟨(b j).val / 2, hltj⟩ := by ext; exact hcval
        simp only [Function.update_of_ne hji] at hj
        have hlo : bandLo pt δ j (b j) = pt j (cellR b i j).castSucc + 2 * δ := by
          unfold bandLo; simp [hodd, hce]
        have hhi : bandHi pt δ j (b j) = pt j (cellR b i j).succ - 2 * δ := by
          unfold bandHi; simp [hodd, hce]
        rw [hlo, hhi] at hj
        exact ⟨by linarith [hj.1], by linarith [hj.2]⟩
    have hleft_in_cell (b : Fin 3 → Fin (2 * N + 1)) (i : Fin 3) (hfa : faceAxis b = some i)
        (hgt : 0 < (b i).val / 2) : leftBox b i ⊆ gridCell pt (cellL b i) := fun x hx j => by
      have ⟨he, ho⟩ := (faceAxis_some_iff b i).mp hfa
      have hj := hx j
      by_cases hji : j = i
      · subst hji
        simp only [Function.update_self] at hj
        have hcval : (cellL b j j).val = (b j).val / 2 - 1 := by simp [cellL]; omega
        have hsucc : (cellL b j j).succ = ⟨(b j).val / 2, by omega⟩ := by ext; simp [hcval]; omega
        have hst := hstep j (cellL b j j)
        have hlo : bandLo pt δ j (b j) = pt j ⟨(b j).val / 2, by omega⟩ - δ := by
          unfold bandLo; simp [he]
        rw [hlo] at hj
        dsimp only
        rw [hsucc] at hst ⊢
        exact ⟨by linarith [hj.1], hj.2⟩
      · have hodd := ho j hji
        have hltj : (b j).val / 2 < N := by omega
        have hcval : (cellL b i j).val = (b j).val / 2 := by simp [cellL, hji]; omega
        have hce : cellL b i j = ⟨(b j).val / 2, hltj⟩ := by ext; exact hcval
        simp only [Function.update_of_ne hji] at hj
        have hlo : bandLo pt δ j (b j) = pt j (cellL b i j).castSucc + 2 * δ := by
          unfold bandLo; simp [hodd, hce]
        have hhi : bandHi pt δ j (b j) = pt j (cellL b i j).succ - 2 * δ := by
          unfold bandHi; simp [hodd, hce]
        rw [hlo, hhi] at hj
        exact ⟨by linarith [hj.1], by linarith [hj.2]⟩
    have hAsub : (⋃ b, A b) ⊆ gridSet pt occ := by
      rintro x hx
      obtain ⟨b, hxb⟩ := mem_iUnion.mp hx
      dsimp only [A] at hxb
      cases hfa : faceAxis b with
      | none => rw [hfa] at hxb; exact False.elim hxb
      | some i =>
        rw [hfa] at hxb
        dsimp only at hxb
        split_ifs at hxb with h1 h2
        · have hR : (b i).val / 2 < N ∧ occ (cellR b i) = true := by
            simpa [hasR] using (Bool.and_eq_true _ _).mp h1 |>.2
          exact mem_iUnion₂.mpr ⟨cellR b i, hR.2, hright_in_cell b i hfa hR.1 hxb⟩
        · have hL : 0 < (b i).val / 2 ∧ occ (cellL b i) = true := by
            simpa [hasL] using (Bool.and_eq_true _ _).mp h2 |>.1
          exact mem_iUnion₂.mpr ⟨cellL b i, hL.2, hleft_in_cell b i hfa hL.1 hxb⟩
        · exact False.elim hxb
    have hBdisj : Disjoint (gridSet pt occ) (⋃ b, B b) := by
      rw [Set.disjoint_left]
      intro x hxX hxB
      obtain ⟨c, hocc, hxc⟩ := by simpa [gridSet] using hxX
      obtain ⟨b, hxb⟩ := mem_iUnion.mp hxB
      dsimp only [B] at hxb
      cases hfa : faceAxis b with
      | none => rw [hfa] at hxb; exact False.elim hxb
      | some i =>
        rw [hfa] at hxb
        dsimp only at hxb
        have he := ((faceAxis_some_iff b i).mp hfa).1
        split_ifs at hxb with h1 h2
        · have hLfalse : hasL b i = false := by
            simpa using (Bool.and_eq_true _ _).mp h1 |>.1
          by_cases hgt : 0 < (b i).val / 2
          · have hcell := hleft_in_cell b i hfa hgt hxb
            have hce : c = cellL b i := by
              by_contra hne
              exact (gridCell_disjoint hpt hne).le_bot ⟨hxc, hcell⟩
            have hoccf : occ (cellL b i) = false := by
              have h1 : 2 ≤ (b i).val → occ (cellL b i) = false := by simpa [hasL] using hLfalse
              exact h1 (by omega)
            rw [hce, hoccf] at hocc
            exact Bool.false_ne_true hocc
          · have h0 : (⟨(b i).val / 2, by omega⟩ : Fin (N + 1)) = 0 := by ext; simp; omega
            have hxi := (hxb i).2
            simp only [Function.update_self, h0] at hxi
            have hpt0 : pt i 0 ≤ pt i (c i).castSucc := (hpt i).monotone (Fin.zero_le _)
            linarith [(hxc i).1]
        · have hRfalse : hasR b i = false := by
            simpa using (Bool.and_eq_true _ _).mp h2 |>.2
          by_cases hlt : (b i).val / 2 < N
          · have hcell := hright_in_cell b i hfa hlt hxb
            have hce : c = cellR b i := by
              by_contra hne
              exact (gridCell_disjoint hpt hne).le_bot ⟨hxc, hcell⟩
            have hoccf : occ (cellR b i) = false := by simpa [hasR, hlt] using hRfalse
            rw [hce, hoccf] at hocc
            exact Bool.false_ne_true hocc
          · have hlast : (⟨(b i).val / 2, by omega⟩ : Fin (N + 1)) = Fin.last N := by
              ext; simp; omega
            have hxi := (hxb i).1
            simp only [Function.update_self, hlast] at hxi
            have hptN : pt i (c i).succ ≤ pt i (Fin.last N) := (hpt i).monotone (Fin.le_last _)
            linarith [(hxc i).2]
        · exact False.elim hxb
    have hAB_eq : (⋃ b, A b) ∪ (⋃ b, B b) = ⋃ b, (A b ∪ B b) := (iUnion_union_distrib A B).symm
    have hsA := entropy_bands3 hs hsn hs0 hpt hδ hstep A hAb hAmem
    have hsB := entropy_bands3 hs hsn hs0 hpt hδ hstep B hBb hBmem
    have hsAB := entropy_bands3 hs hsn hs0 hpt hδ hstep (fun b => A b ∪ B b)
      (fun b => union_mem_blocks (hAb b) (hBb b))
      (fun b x hx => hx.elim (hAmem b x) (hBmem b x))
    have hA_blk : (⋃ b, A b) ∈ blocks := by
      have hu : (⋃ b, A b) = ⋃ b₀, ⋃ b₁, ⋃ b₂, A ![b₀, b₁, b₂] := by
        ext x; simp only [mem_iUnion]
        exact ⟨fun ⟨b, hb⟩ => ⟨b 0, b 1, b 2, by convert hb using 2; ext j; fin_cases j <;> rfl⟩,
          fun ⟨b₀, b₁, b₂, hb⟩ => ⟨![b₀, b₁, b₂], hb⟩⟩
      rw [hu]
      exact iUnion_fin_mem_blocks _ fun _ => iUnion_fin_mem_blocks _ fun _ =>
        iUnion_fin_mem_blocks _ fun _ => hAb _
    have hB_blk : (⋃ b, B b) ∈ blocks := by
      have hu : (⋃ b, B b) = ⋃ b₀, ⋃ b₁, ⋃ b₂, B ![b₀, b₁, b₂] := by
        ext x; simp only [mem_iUnion]
        exact ⟨fun ⟨b, hb⟩ => ⟨b 0, b 1, b 2, by convert hb using 2; ext j; fin_cases j <;> rfl⟩,
          fun ⟨b₀, b₁, b₂, hb⟩ => ⟨![b₀, b₁, b₂], hb⟩⟩
      rw [hu]
      exact iUnion_fin_mem_blocks _ fun _ => iUnion_fin_mem_blocks _ fun _ =>
        iUnion_fin_mem_blocks _ fun _ => hBb _
    have hmono := BoxEntropyGrid.shared_mono hs hA_blk (gridSet_mem_blocks pt occ)
      hB_blk hAsub hBdisj
    have htri := hs.triangle (⋃ b, B b) hB_blk (gridSet pt occ) (gridSet_mem_blocks pt occ)
      hBdisj.symm
    rw [union_comm (⋃ b, B b)] at htri
    rw [hAB_eq, hsA, hsB, hsAB, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib] at hmono
    let g (b : Fin 3 → Fin (2 * N + 1)) : ℝ := s' (A b) + s' (B b) - s' (A b ∪ B b)
    have hgnonneg (b : Fin 3 → Fin (2 * N + 1)) : 0 ≤ g b := by
      have h1 := union_le hs (hAb b) (hBb b)
      dsimp only [g]
      linarith
    have hg_eval (b : Fin 3 → Fin (2 * N + 1)) (i : Fin 3) (hfa : faceAxis b = some i)
        (hxor : (!hasL b i && hasR b i) = true ∨ (hasL b i && !hasR b i) = true) :
        g b = 2 * σ * ∏ j ∈ Finset.univ.erase i, (bandHi pt δ j (b j) - bandLo pt δ j (b j)) := by
      have he := ((faceAxis_some_iff b i).mp hfa).1
      have hbl : bandLo pt δ i (b i) = pt i ⟨(b i).val / 2, by omega⟩ - δ := by
        unfold bandLo; simp [he]
      have hbh : bandHi pt δ i (b i) = pt i ⟨(b i).val / 2, by omega⟩ + δ := by
        unfold bandHi; simp [he]
      let L : Fin 3 → ℝ := fun j => bandHi pt δ j (b j) - bandLo pt δ j (b j)
      have hLside : ∀ j, 0 < L j := fun j => sub_pos.mpr (hband_lt b j)
      have hsl : s' (leftBox b i) = σ * wallArea (Function.update L i δ) := by
        rw [hcub]
        · congr 2
          ext j
          by_cases hji : j = i
          · subst hji; simp [Function.update_self, hbl]
          · simp [L, Function.update_of_ne hji]
        · intro j
          by_cases hji : j = i
          · subst hji; simp [Function.update_self, hbl, hδ]
          · simp [Function.update_of_ne hji, hband_lt b j]
      have hsr : s' (rightBox b i) = σ * wallArea (Function.update L i δ) := by
        rw [hcub]
        · congr 2
          ext j
          by_cases hji : j = i
          · subst hji; simp [Function.update_self, hbh]
          · simp [L, Function.update_of_ne hji]
        · intro j
          by_cases hji : j = i
          · subst hji; simp [Function.update_self, hbh, hδ]
          · simp [Function.update_of_ne hji, hband_lt b j]
      have hsf : s' (fullBox b) = σ * wallArea (Function.update L i (2 * δ)) := by
        rw [hcub _ _ (hband_lt b)]
        congr 2
        ext j
        by_cases hji : j = i
        · subst hji; simp [hbl, hbh]; ring
        · simp [L, Function.update_of_ne hji]
      dsimp only [g, A, B]
      rw [hfa]
      dsimp only
      rcases hxor with h1 | h2
      · simp only [h1, ↓reduceIte]
        rw [union_comm (rightBox b i), hlr_union b i he, hsl, hsr, hsf]
        have hws := wallArea_split_axis i δ L
        nlinarith
      · have h1f : (!hasL b i && hasR b i) = false := by
          have ⟨hL1, _⟩ := (Bool.and_eq_true _ _).mp h2
          simp [hL1]
        simp only [h1f, Bool.false_eq_true, h2, ↓reduceIte]
        rw [hlr_union b i he, hsl, hsr, hsf]
        have hws := wallArea_split_axis i δ L
        nlinarith
    let FL : Finset (Fin 3 × (Fin 3 → Fin N)) :=
      Finset.univ.filter fun p => lowExposed occ p.1 p.2 = true
    let FH : Finset (Fin 3 × (Fin 3 → Fin N)) :=
      Finset.univ.filter fun p => highExposed occ p.1 p.2 = true
    let SL : Finset (Fin 3 → Fin (2 * N + 1)) := FL.image fun p => lowBand p.1 p.2
    let SH : Finset (Fin 3 → Fin (2 * N + 1)) := FH.image fun p => highBand p.1 p.2
    have hlow_fa (i : Fin 3) (c : Fin 3 → Fin N) : faceAxis (lowBand i c) = some i :=
      (faceAxis_some_iff _ _).mpr ⟨by simp [lowBand], fun j hj => by simp [lowBand, hj]⟩
    have hhigh_fa (i : Fin 3) (c : Fin 3 → Fin N) : faceAxis (highBand i c) = some i :=
      (faceAxis_some_iff _ _).mpr ⟨by simp [highBand], fun j hj => by simp [highBand, hj]⟩
    have hlow_inj :
        Set.InjOn (fun p : Fin 3 × (Fin 3 → Fin N) => lowBand p.1 p.2) (FL : Set _) := by
      rintro ⟨i₁, c₁⟩ _ ⟨i₂, c₂⟩ _ heq
      have heq' : lowBand i₁ c₁ = lowBand i₂ c₂ := heq
      have hi : i₁ = i₂ := by
        have h1 := hlow_fa i₁ c₁
        rw [heq', hlow_fa i₂ c₂] at h1
        exact Option.some.inj h1.symm
      subst hi
      refine congrArg (Prod.mk i₁) (funext fun j => ?_)
      have hj : lowBand i₁ c₁ j = lowBand i₁ c₂ j := congrFun heq' j
      by_cases hji : j = i₁
      · subst hji
        simp only [lowBand, Function.update_self, Fin.mk.injEq] at hj
        exact Fin.ext (by omega)
      · simp only [lowBand, Function.update_of_ne hji, Fin.mk.injEq] at hj
        exact Fin.ext (by omega)
    have hhigh_inj :
        Set.InjOn (fun p : Fin 3 × (Fin 3 → Fin N) => highBand p.1 p.2) (FH : Set _) := by
      rintro ⟨i₁, c₁⟩ _ ⟨i₂, c₂⟩ _ heq
      have heq' : highBand i₁ c₁ = highBand i₂ c₂ := heq
      have hi : i₁ = i₂ := by
        have h1 := hhigh_fa i₁ c₁
        rw [heq', hhigh_fa i₂ c₂] at h1
        exact Option.some.inj h1.symm
      subst hi
      refine congrArg (Prod.mk i₁) (funext fun j => ?_)
      have hj : highBand i₁ c₁ j = highBand i₁ c₂ j := congrFun heq' j
      by_cases hji : j = i₁
      · subst hji
        simp only [highBand, Function.update_self, Fin.mk.injEq] at hj
        exact Fin.ext (by omega)
      · simp only [highBand, Function.update_of_ne hji, Fin.mk.injEq] at hj
        exact Fin.ext (by omega)
    have hSLH_disj : Disjoint SL SH := by
      rw [Finset.disjoint_left]
      intro b hbL hbH
      obtain ⟨⟨i₁, c₁⟩, hL1, rfl⟩ := Finset.mem_image.mp hbL
      obtain ⟨⟨i₂, c₂⟩, hH2, heq⟩ := Finset.mem_image.mp hbH
      have hi : i₂ = i₁ := by
        have h1 := hhigh_fa i₂ c₂
        rw [heq, hlow_fa i₁ c₁] at h1
        exact Option.some.inj h1.symm
      subst hi
      have hi_eq := congrFun heq i₂
      simp only [highBand, lowBand, Function.update_self, Fin.mk.injEq] at hi_eq
      have hc1_pos : 0 < (c₁ i₂).val := by omega
      have hc2_eq : c₂ = Function.update c₁ i₂ ⟨(c₁ i₂).val - 1, by omega⟩ := by
        ext j
        by_cases hji : j = i₂
        · subst hji; simp [Function.update_self]; omega
        · have hj := congrFun heq j
          simp only [highBand, lowBand, Function.update_of_ne hji, Fin.mk.injEq] at hj
          simp [Function.update_of_ne hji]; omega
      have h1 := (Finset.mem_filter.mp hL1).2
      have h2 := (Finset.mem_filter.mp hH2).2
      have hocc2 : occ c₂ = true := ((Bool.and_eq_true _ _).mp h2).1
      have hocc2f : occ c₂ = false := by
        have := ((Bool.and_eq_true _ _).mp h1).2
        simp only [hc1_pos, ↓reduceDIte] at this
        simpa [← hc2_eq] using this
      rw [hocc2f] at hocc2
      exact Bool.false_ne_true hocc2
    have hlow_g (i : Fin 3) (c : Fin 3 → Fin N) (hle : lowExposed occ i c = true) :
        g (lowBand i c) = 2 * σ * ∏ j ∈ Finset.univ.erase i,
          (pt j (c j).succ - pt j (c j).castSucc - 4 * δ) := by
      have hcR : cellR (lowBand i c) i = c := by
        ext j
        by_cases hji : j = i
        · subst hji; simp [cellR, lowBand]; omega
        · simp [cellR, lowBand, hji]; omega
      have hR : hasR (lowBand i c) i = true := by
        have hocc := ((Bool.and_eq_true _ _).mp hle).1
        have hci := (c i).isLt
        dsimp only [hasR]
        rw [hcR, hocc, Bool.and_true, decide_eq_true_eq]
        simp only [lowBand, Function.update_self]
        omega
      have hL : hasL (lowBand i c) i = false := by
        have hrest := ((Bool.and_eq_true _ _).mp hle).2
        by_cases h0 : 0 < (c i).val
        · simp only [h0, ↓reduceDIte] at hrest
          have hcL : cellL (lowBand i c) i = Function.update c i ⟨(c i).val - 1, by omega⟩ := by
            ext j
            by_cases hji : j = i
            · subst hji; simp [cellL, lowBand]; omega
            · simp [cellL, lowBand, hji]; omega
          have hoccL : occ (cellL (lowBand i c) i) = false := by simpa [hcL] using hrest
          simp [hasL, hoccL]
        · have h0' : ¬ 0 < (lowBand i c i).val / 2 := by simp [lowBand]; omega
          dsimp only [hasL]
          rw [decide_eq_false h0', Bool.false_and]
      rw [hg_eval (lowBand i c) i (hlow_fa i c) (Or.inl (by simp [hL, hR]))]
      congr 1
      refine Finset.prod_congr rfl fun j hj => ?_
      have hji : j ≠ i := Finset.ne_of_mem_erase hj
      have hodd : (lowBand i c j).val % 2 = 1 := by simp [lowBand, hji]
      have hdiv : (⟨(lowBand i c j).val / 2, by omega⟩ : Fin N) = c j := by
        ext; simp [lowBand, hji]; omega
      unfold bandHi bandLo
      simp only [hodd, one_ne_zero, ↓reduceDIte, hdiv]
      ring
    have hhigh_g (i : Fin 3) (c : Fin 3 → Fin N) (hhe : highExposed occ i c = true) :
        g (highBand i c) = 2 * σ * ∏ j ∈ Finset.univ.erase i,
          (pt j (c j).succ - pt j (c j).castSucc - 4 * δ) := by
      have hcL : cellL (highBand i c) i = c := by
        ext j
        by_cases hji : j = i
        · subst hji; simp [cellL, highBand]; omega
        · simp [cellL, highBand, hji]; omega
      have hL : hasL (highBand i c) i = true := by
        have hocc := ((Bool.and_eq_true _ _).mp hhe).1
        have hci := (c i).isLt
        dsimp only [hasL]
        rw [hcL, hocc, Bool.and_true, decide_eq_true_eq]
        simp only [highBand, Function.update_self]
        omega
      have hR : hasR (highBand i c) i = false := by
        have hrest := ((Bool.and_eq_true _ _).mp hhe).2
        by_cases hlt : (c i).val + 1 < N
        · simp only [hlt, ↓reduceDIte] at hrest
          have hcR : cellR (highBand i c) i = Function.update c i ⟨(c i).val + 1, hlt⟩ := by
            ext j
            by_cases hji : j = i
            · subst hji; simp [cellR, highBand]; omega
            · simp [cellR, highBand, hji]; omega
          have hoccR : occ (cellR (highBand i c) i) = false := by simpa [hcR] using hrest
          simp [hasR, hoccR]
        · have hge : ¬ (highBand i c i).val / 2 < N := by simp [highBand]; omega
          dsimp only [hasR]
          rw [decide_eq_false hge, Bool.false_and]
      rw [hg_eval (highBand i c) i (hhigh_fa i c) (Or.inr (by simp [hL, hR]))]
      congr 1
      refine Finset.prod_congr rfl fun j hj => ?_
      have hji : j ≠ i := Finset.ne_of_mem_erase hj
      have hodd : (highBand i c j).val % 2 = 1 := by simp [highBand, hji]
      have hdiv : (⟨(highBand i c j).val / 2, by omega⟩ : Fin N) = c j := by
        ext; simp [highBand, hji]; omega
      unfold bandHi bandLo
      simp only [hodd, one_ne_zero, ↓reduceDIte, hdiv]
      ring
    have hsum_le : ∑ b ∈ SL ∪ SH, g b ≤ ∑ b, g b :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun b _ _ => hgnonneg b
    rw [Finset.sum_union hSLH_disj, Finset.sum_image hlow_inj,
      Finset.sum_image hhigh_inj] at hsum_le
    have hSL_eq : ∑ p ∈ FL, g (lowBand p.1 p.2) =
        2 * σ * ∑ i : Fin 3, ∑ c : Fin 3 → Fin N, if lowExposed occ i c then
          ∏ j ∈ Finset.univ.erase i, (pt j (c j).succ - pt j (c j).castSucc - 4 * δ) else 0 := by
      rw [Finset.sum_congr rfl fun p hp => hlow_g p.1 p.2 (Finset.mem_filter.mp hp).2,
        Finset.sum_filter, Fintype.sum_prod_type, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      split_ifs <;> ring
    have hSH_eq : ∑ p ∈ FH, g (highBand p.1 p.2) =
        2 * σ * ∑ i : Fin 3, ∑ c : Fin 3 → Fin N, if highExposed occ i c then
          ∏ j ∈ Finset.univ.erase i, (pt j (c j).succ - pt j (c j).castSucc - 4 * δ) else 0 := by
      rw [Finset.sum_congr rfl fun p hp => hhigh_g p.1 p.2 (Finset.mem_filter.mp hp).2,
        Finset.sum_filter, Fintype.sum_prod_type, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      split_ifs <;> ring
    rw [hSL_eq, hSH_eq, ← mul_add, ← Finset.sum_add_distrib] at hsum_le
    linarith
  have hcont : Continuous (fun δ : ℝ => σ * ∑ i : Fin 3,
      ((∑ c : Fin 3 → Fin N, if lowExposed occ i c then
          ∏ j ∈ Finset.univ.erase i, (pt j (c j).succ - pt j (c j).castSucc - 4 * δ) else 0) +
        (∑ c : Fin 3 → Fin N, if highExposed occ i c then
          ∏ j ∈ Finset.univ.erase i, (pt j (c j).succ - pt j (c j).castSucc - 4 * δ) else 0))) := by
    have hc1 (i : Fin 3) (c : Fin 3 → Fin N) : Continuous fun δ : ℝ =>
        if lowExposed occ i c then
          ∏ j ∈ Finset.univ.erase i, (pt j (c j).succ - pt j (c j).castSucc - 4 * δ) else 0 := by
      by_cases hc : lowExposed occ i c = true <;>
        simp only [hc, Bool.false_eq_true, ↓reduceIte] <;> fun_prop
    have hc2 (i : Fin 3) (c : Fin 3 → Fin N) : Continuous fun δ : ℝ =>
        if highExposed occ i c then
          ∏ j ∈ Finset.univ.erase i, (pt j (c j).succ - pt j (c j).castSucc - 4 * δ) else 0 := by
      by_cases hc : highExposed occ i c = true <;>
        simp only [hc, Bool.false_eq_true, ↓reduceIte] <;> fun_prop
    fun_prop
  have hten : Tendsto (fun δ : ℝ => σ * ∑ i : Fin 3,
      ((∑ c : Fin 3 → Fin N, if lowExposed occ i c then
          ∏ j ∈ Finset.univ.erase i, (pt j (c j).succ - pt j (c j).castSucc - 4 * δ) else 0) +
        (∑ c : Fin 3 → Fin N, if highExposed occ i c then
          ∏ j ∈ Finset.univ.erase i, (pt j (c j).succ - pt j (c j).castSucc - 4 * δ) else 0)))
      (𝓝[>] (0 : ℝ)) (𝓝 (σ * gridWallArea pt occ)) := by
    have h0 := (hcont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    simpa [gridWallArea, gridFaceArea] using h0
  exact le_of_tendsto hten (by
    filter_upwards [self_mem_nhdsWithin, Ioo_mem_nhdsGT (show 0 < δ_min / 10 by positivity)]
      with δ hδ hlt
    exact hbound δ hδ (by linarith [hlt.2]))

private theorem plane_cut_le {s' : Set Space → ℝ} {σ : ℝ}
    (hs : IsBlockEntropy s') (hsn : ShareNothingAcross s') (hs0 : s' ∅ = 0)
    (hbox : ∀ L : Fin 3 → ℝ, (∀ j, 0 < L j) → s' (box L) = σ * wallArea L)
    {N : ℕ} (hN : 0 < N) {pt : Fin 3 → Fin (N + 1) → ℝ} (hpt : ∀ j, StrictMono (pt j))
    (occ : (Fin 3 → Fin N) → Bool) (i : Fin 3) {m : ℕ} (hm1 : 1 ≤ m) (hm2 : m < N) :
    s' (gridSet pt occ) ≤
      s' (gridSet pt fun c => occ c && decide ((c i).val < m)) +
      s' (gridSet pt fun c => occ c && decide (m ≤ (c i).val)) -
      2 * σ * ∑ c : Fin 3 → Fin N,
        if (c i).val + 1 = m ∧ sharedFace occ i c then gridFaceArea pt i c else 0 := by
  classical
  have hσ0 : 0 ≤ σ := by
    have h1 := hs.nonneg (box 1) (cuboid_mem_blocks 0 1)
    rw [hbox 1 (fun _ => one_pos)] at h1
    simp only [wallArea, Pi.one_apply] at h1
    linarith
  have hcub (a b : Fin 3 → ℝ) (hab : ∀ j, a j < b j) :
      s' (cuboid a b) = σ * wallArea (b - a) := by
    rw [← shifted_box, hs.shift _ (box _) (cuboid_mem_blocks 0 _),
      hbox (b - a) (fun j => sub_pos.mpr (hab j))]
  let occL (c : Fin 3 → Fin N) : Bool := occ c && decide ((c i).val < m)
  let occR (c : Fin 3 → Fin N) : Bool := occ c && decide (m ≤ (c i).val)
  set X := gridSet pt occ
  set XL := gridSet pt occL
  set XR := gridSet pt occR
  have hXLb : XL ∈ blocks := gridSet_mem_blocks pt occL
  have hXRb : XR ∈ blocks := gridSet_mem_blocks pt occR
  have hunion : XL ∪ XR = X := by
    ext x
    simp only [XL, XR, X, gridSet, occL, occR, mem_union, mem_iUnion, exists_prop,
      Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro (⟨c, ⟨hc, -⟩, hx⟩ | ⟨c, ⟨hc, -⟩, hx⟩) <;> exact ⟨c, hc, hx⟩
    · rintro ⟨c, hc, hx⟩
      rcases lt_or_ge (c i).val m with hlt | hge
      · exact Or.inl ⟨c, ⟨hc, hlt⟩, hx⟩
      · exact Or.inr ⟨c, ⟨hc, hge⟩, hx⟩
  have hdisjLR : Disjoint XL XR := by
    rw [Set.disjoint_left]
    intro x hxL hxR
    obtain ⟨cL, hL, hx1⟩ := by simpa [XL, gridSet] using hxL
    obtain ⟨cR, hR, hx2⟩ := by simpa [XR, gridSet] using hxR
    have hlt : (cL i).val < m := of_decide_eq_true ((Bool.and_eq_true _ _).mp hL).2
    have hge : m ≤ (cR i).val := of_decide_eq_true ((Bool.and_eq_true _ _).mp hR).2
    have hne : cL ≠ cR := fun h => by rw [h] at hlt; omega
    exact (gridCell_disjoint hpt hne).le_bot ⟨hx1, hx2⟩
  let occS (c : Fin 3 → Fin N) : Bool :=
    decide ((c i).val = 0) && occ (Function.update c i ⟨m - 1, by omega⟩) &&
      occ (Function.update c i ⟨m, hm2⟩)
  let S_area : ℝ := ∑ c : Fin 3 → Fin N,
    if (c i).val + 1 = m ∧ sharedFace occ i c then gridFaceArea pt i c else 0
  let K_perim : ℝ := ∑ c : Fin 3 → Fin N,
    if occS c then ∑ j ∈ Finset.univ.erase i, (pt j (c j).succ - pt j (c j).castSucc) else 0
  have hS_eq : ∑ c : Fin 3 → Fin N, (if occS c then gridFaceArea pt i c else 0) = S_area := by
    let e : (Fin 3 → Fin N) ≃ (Fin 3 → Fin N) :=
      { toFun := fun c => Function.update c i (if (c i).val = 0 then ⟨m - 1, by omega⟩
          else if (c i).val = m - 1 then ⟨0, hN⟩ else c i)
        invFun := fun c => Function.update c i (if (c i).val = 0 then ⟨m - 1, by omega⟩
          else if (c i).val = m - 1 then ⟨0, hN⟩ else c i)
        left_inv := fun c => by
          ext j
          by_cases hji : j = i
          · subst hji
            simp only [Function.update_self]
            by_cases h0 : (c j).val = 0
            · simp only [h0, ↓reduceIte]
              split_ifs with h1
              · exact h1
              · rfl
            · by_cases hm : (c j).val = m - 1
              · have hm0 : ¬ (m - 1 = 0) := by omega
                simp only [hm, hm0, eq_self, Fin.val_mk, ↓reduceIte]
              · simp only [h0, hm, ↓reduceIte]
          · simp [Function.update_of_ne hji]
        right_inv := fun c => by
          ext j
          by_cases hji : j = i
          · subst hji
            simp only [Function.update_self]
            by_cases h0 : (c j).val = 0
            · simp only [h0, ↓reduceIte]
              split_ifs with h1
              · exact h1
              · rfl
            · by_cases hm : (c j).val = m - 1
              · have hm0 : ¬ (m - 1 = 0) := by omega
                simp only [hm, hm0, eq_self, Fin.val_mk, ↓reduceIte]
              · simp only [h0, hm, ↓reduceIte]
          · simp [Function.update_of_ne hji] }
    rw [← e.sum_comp]
    refine Finset.sum_congr rfl fun c _ => ?_
    have hface_e : gridFaceArea pt i (e c) = gridFaceArea pt i c := by
      refine Finset.prod_congr rfl fun j hj => ?_
      have hji : j ≠ i := Finset.ne_of_mem_erase hj
      simp [e, Function.update_of_ne hji]
    rw [hface_e]
    have hiff : occS (e c) = true ↔ (c i).val + 1 = m ∧ sharedFace occ i c = true := by
      have heu (k : Fin N) : Function.update (e c) i k = Function.update c i k := by
        ext j
        by_cases hji : j = i
        · subst hji; simp [e]
        · simp [e, Function.update_of_ne hji]
      have he0 : (e c i).val = 0 ↔ (c i).val + 1 = m := by
        have hval : (e c i).val =
            (if (c i).val = 0 then (⟨m - 1, by omega⟩ : Fin N)
             else if (c i).val = m - 1 then ⟨0, hN⟩ else c i).val := by
          simp [e]
        rw [hval]
        split_ifs with h0 hm
        · change m - 1 = 0 ↔ (c i).val + 1 = m; omega
        · change 0 = 0 ↔ (c i).val + 1 = m; omega
        · omega
      simp only [occS, heu, Bool.and_eq_true, decide_eq_true_eq, he0]
      constructor
      · rintro ⟨⟨hm_eq, h1⟩, h2⟩
        have hc_eq : Function.update c i ⟨m - 1, by omega⟩ = c := by
          ext j
          by_cases hji : j = i
          · subst hji; simp only [Function.update_self]; omega
          · simp [Function.update_of_ne hji]
        have hc_next : (⟨(c i).val + 1, by omega⟩ : Fin N) = ⟨m, hm2⟩ := by ext; simp; omega
        refine ⟨hm_eq, ?_⟩
        rw [sharedFace, Bool.and_eq_true]
        refine ⟨hc_eq ▸ h1, ?_⟩
        simp only [show (c i).val + 1 < N by omega, ↓reduceDIte, hc_next]
        exact h2
      · rintro ⟨hm_eq, hsh⟩
        have hocc1 := ((Bool.and_eq_true _ _).mp hsh).1
        have hrest := ((Bool.and_eq_true _ _).mp hsh).2
        simp only [show (c i).val + 1 < N by omega, ↓reduceDIte] at hrest
        have hc_eq : Function.update c i ⟨m - 1, by omega⟩ = c := by
          ext j
          by_cases hji : j = i
          · subst hji; simp only [Function.update_self]; omega
          · simp [Function.update_of_ne hji]
        have hc_next : (⟨(c i).val + 1, by omega⟩ : Fin N) = ⟨m, hm2⟩ := by ext; simp; omega
        rw [hc_next] at hrest
        exact ⟨⟨hm_eq, hc_eq.symm ▸ hocc1⟩, hrest⟩
    by_cases hcond : (c i).val + 1 = m ∧ sharedFace occ i c = true
    · simp [hcond, hiff.mpr hcond]
    · have hf : occS (e c) = false := Bool.eq_false_iff.mpr fun h => hcond (hiff.mp h)
      simp [hcond, hf]
  obtain ⟨δ_min, hδ_min, hstep_min⟩ := exists_grid_min_step hN hpt
  have hstep_δ : ∀ δ : ℝ, 0 < δ → δ < δ_min →
      s' X ≤ s' XL + s' XR - 2 * σ * S_area + 4 * σ * δ * K_perim := fun δ hδ hδlt => by
    let ptM : Fin 3 → Fin (N + 1) → ℝ := fun j k =>
      if j = i then pt i ⟨m, by omega⟩ - δ + (k.val : ℝ) * δ else pt j k
    let ptP : Fin 3 → Fin (N + 1) → ℝ := fun j k =>
      if j = i then pt i ⟨m, by omega⟩ + (k.val : ℝ) * δ else pt j k
    have hptM (j : Fin 3) : StrictMono (ptM j) := fun k₁ k₂ hlt => by
      by_cases hji : j = i
      · subst hji
        simp only [ptM, ite_true]
        have : (k₁.val : ℝ) < (k₂.val : ℝ) := Nat.cast_lt.mpr hlt
        nlinarith
      · simp only [ptM, hji, ite_false]
        exact hpt j hlt
    have hptP (j : Fin 3) : StrictMono (ptP j) := fun k₁ k₂ hlt => by
      by_cases hji : j = i
      · subst hji
        simp only [ptP, ite_true]
        have : (k₁.val : ℝ) < (k₂.val : ℝ) := Nat.cast_lt.mpr hlt
        nlinarith
      · simp only [ptP, hji, ite_false]
        exact hpt j hlt
    set PM := gridSet ptM occS
    set PP := gridSet ptP occS
    set PB := PM ∪ PP
    have hPMb : PM ∈ blocks := gridSet_mem_blocks ptM occS
    have hPPb : PP ∈ blocks := gridSet_mem_blocks ptP occS
    have hPBb : PB ∈ blocks := union_mem_blocks hPMb hPPb
    have hPM_sub : PM ⊆ XL := by
      rintro x hx
      obtain ⟨c, hocc, hxc⟩ := by simpa [PM, gridSet] using hx
      have hc0 : (c i).val = 0 :=
        of_decide_eq_true ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp hocc).1).1
      have hoccL : occ (Function.update c i ⟨m - 1, by omega⟩) = true :=
        ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp hocc).1).2
      refine mem_iUnion₂.mpr ⟨Function.update c i ⟨m - 1, by omega⟩, ?_, fun j => ?_⟩
      · simp only [occL, hoccL, Bool.true_and, Function.update_self, decide_eq_true_eq]
        omega
      · by_cases hji : j = i
        · subst hji
          have h1 := hxc j
          simp only [ptM, ite_true, Fin.val_castSucc, Fin.val_succ, hc0, Nat.cast_zero, zero_mul,
            add_zero, zero_add, Nat.cast_one, one_mul, sub_add_cancel] at h1
          have hst := hstep_min j ⟨m - 1, by omega⟩
          have hsucc : (⟨m - 1, by omega⟩ : Fin N).succ = ⟨m, by omega⟩ := by ext; simp; omega
          rw [hsucc] at hst
          simp only [Function.update_self, hsucc]
          exact ⟨by linarith, h1.2⟩
        · simpa [ptM, Function.update_of_ne hji, hji] using hxc j
    have hPP_sub : PP ⊆ XR := by
      rintro x hx
      obtain ⟨c, hocc, hxc⟩ := by simpa [PP, gridSet] using hx
      have hc0 : (c i).val = 0 :=
        of_decide_eq_true ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp hocc).1).1
      have hoccR : occ (Function.update c i ⟨m, hm2⟩) = true :=
        ((Bool.and_eq_true _ _).mp hocc).2
      refine mem_iUnion₂.mpr ⟨Function.update c i ⟨m, hm2⟩, ?_, fun j => ?_⟩
      · simp only [occR, hoccR, Bool.true_and, Function.update_self, decide_eq_true_eq]
        exact le_refl m
      · by_cases hji : j = i
        · subst hji
          have h1 := hxc j
          simp only [ptP, ite_true, Fin.val_castSucc, Fin.val_succ, hc0, Nat.cast_zero, zero_mul,
            add_zero, zero_add, Nat.cast_one, one_mul] at h1
          have hst := hstep_min j ⟨m, hm2⟩
          have hcast : (⟨m, hm2⟩ : Fin N).castSucc = ⟨m, by omega⟩ := by ext; rfl
          rw [hcast] at hst
          simp only [Function.update_self, hcast]
          exact ⟨h1.1, by linarith⟩
        · simpa [ptP, Function.update_of_ne hji, hji] using hxc j
    have hssa1 := hs.strongSubadditive (XL ∪ PP) (union_mem_blocks hXLb hPPb)
      (XR ∪ PM) (union_mem_blocks hXRb hPMb)
    have hssa2 := hs.strongSubadditive XL hXLb PB hPBb
    have hssa3 := hs.strongSubadditive XR hXRb PB hPBb
    have heqU1 : (XL ∪ PP) ∪ (XR ∪ PM) = X := by
      rw [← hunion]
      ext x
      have h1 : x ∈ PM → x ∈ XL := fun h => hPM_sub h
      have h2 : x ∈ PP → x ∈ XR := fun h => hPP_sub h
      simp only [mem_union]
      tauto
    have heqI1 : (XL ∪ PP) ∩ (XR ∪ PM) = PB := by
      ext x
      have h1 : x ∈ PM → x ∈ XL := fun h => hPM_sub h
      have h2 : x ∈ PP → x ∈ XR := fun h => hPP_sub h
      have h3 : x ∈ XL → x ∉ XR := fun a b => hdisjLR.le_bot ⟨a, b⟩
      simp only [PB, mem_inter_iff, mem_union]
      tauto
    have heqU2 : XL ∪ PB = XL ∪ PP := by
      ext x
      have h1 : x ∈ PM → x ∈ XL := fun h => hPM_sub h
      simp only [PB, mem_union]
      tauto
    have heqI2 : XL ∩ PB = PM := by
      ext x
      have h1 : x ∈ PM → x ∈ XL := fun h => hPM_sub h
      have h2 : x ∈ PP → x ∈ XR := fun h => hPP_sub h
      have h3 : x ∈ XL → x ∉ XR := fun a b => hdisjLR.le_bot ⟨a, b⟩
      simp only [PB, mem_inter_iff, mem_union]
      tauto
    have heqU3 : XR ∪ PB = XR ∪ PM := by
      ext x
      have h2 : x ∈ PP → x ∈ XR := fun h => hPP_sub h
      simp only [PB, mem_union]
      tauto
    have heqI3 : XR ∩ PB = PP := by
      ext x
      have h1 : x ∈ PM → x ∈ XL := fun h => hPM_sub h
      have h2 : x ∈ PP → x ∈ XR := fun h => hPP_sub h
      have h3 : x ∈ XL → x ∉ XR := fun a b => hdisjLR.le_bot ⟨a, b⟩
      simp only [PB, mem_inter_iff, mem_union]
      tauto
    rw [heqU1, heqI1] at hssa1
    rw [heqU2, heqI2] at hssa2
    rw [heqU3, heqI3] at hssa3
    have hlowM : 2 * σ * S_area ≤ s' PM := by
      have hlb := lower_bound_gridSet hs hsn hs0 hbox hN hptM occS
      have hwa : 2 * S_area ≤ gridWallArea ptM occS := by
        rw [gridWallArea, ← hS_eq]
        have hterm : 2 * ∑ c, (if occS c then gridFaceArea pt i c else 0) =
            (∑ c, if lowExposed occS i c then gridFaceArea ptM i c else 0) +
              (∑ c, if highExposed occS i c then gridFaceArea ptM i c else 0) := by
          have hfa (c : Fin 3 → Fin N) : gridFaceArea ptM i c = gridFaceArea pt i c :=
            Finset.prod_congr rfl fun j hj => by simp [ptM, Finset.ne_of_mem_erase hj]
          have hle (c : Fin 3 → Fin N) : lowExposed occS i c = occS c := by
            cases h : occS c
            · simp [lowExposed, h]
            · have hc0 : (c i).val = 0 :=
                of_decide_eq_true ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp h).1).1
              simp [lowExposed, h, hc0]
          have hhe (c : Fin 3 → Fin N) : highExposed occS i c = occS c := by
            cases h : occS c
            · simp [highExposed, h]
            · have hc0 : (c i).val = 0 :=
                of_decide_eq_true ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp h).1).1
              simp only [highExposed, h, Bool.true_and]
              split_ifs with hlt
              · have h1 : occS (Function.update c i ⟨(c i).val + 1, hlt⟩) = false := by
                  simp [occS, Function.update_self]
                simp [h1]
              · rfl
          simp only [hfa, hle, hhe]
          ring
        rw [hterm]
        refine Finset.single_le_sum (f := fun j =>
          (∑ c, if lowExposed occS j c then gridFaceArea ptM j c else 0) +
            (∑ c, if highExposed occS j c then gridFaceArea ptM j c else 0)) ?_ (Finset.mem_univ i)
        intro j _
        refine add_nonneg ?_ ?_ <;> refine Finset.sum_nonneg fun c _ => ?_ <;> split_ifs
        · exact Finset.prod_nonneg fun k _ =>
            sub_nonneg.mpr ((hptM k).monotone Fin.castSucc_lt_succ.le)
        · exact le_rfl
        · exact Finset.prod_nonneg fun k _ =>
            sub_nonneg.mpr ((hptM k).monotone Fin.castSucc_lt_succ.le)
        · exact le_rfl
      nlinarith
    have hlowP : 2 * σ * S_area ≤ s' PP := by
      have hlb := lower_bound_gridSet hs hsn hs0 hbox hN hptP occS
      have hwa : 2 * S_area ≤ gridWallArea ptP occS := by
        rw [gridWallArea, ← hS_eq]
        have hterm : 2 * ∑ c, (if occS c then gridFaceArea pt i c else 0) =
            (∑ c, if lowExposed occS i c then gridFaceArea ptP i c else 0) +
              (∑ c, if highExposed occS i c then gridFaceArea ptP i c else 0) := by
          have hfa (c : Fin 3 → Fin N) : gridFaceArea ptP i c = gridFaceArea pt i c :=
            Finset.prod_congr rfl fun j hj => by simp [ptP, Finset.ne_of_mem_erase hj]
          have hle (c : Fin 3 → Fin N) : lowExposed occS i c = occS c := by
            cases h : occS c
            · simp [lowExposed, h]
            · have hc0 : (c i).val = 0 :=
                of_decide_eq_true ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp h).1).1
              simp [lowExposed, h, hc0]
          have hhe (c : Fin 3 → Fin N) : highExposed occS i c = occS c := by
            cases h : occS c
            · simp [highExposed, h]
            · have hc0 : (c i).val = 0 :=
                of_decide_eq_true ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp h).1).1
              simp only [highExposed, h, Bool.true_and]
              split_ifs with hlt
              · have h1 : occS (Function.update c i ⟨(c i).val + 1, hlt⟩) = false := by
                  simp [occS, Function.update_self]
                simp [h1]
              · rfl
          simp only [hfa, hle, hhe]
          ring
        rw [hterm]
        refine Finset.single_le_sum (f := fun j =>
          (∑ c, if lowExposed occS j c then gridFaceArea ptP j c else 0) +
            (∑ c, if highExposed occS j c then gridFaceArea ptP j c else 0)) ?_ (Finset.mem_univ i)
        intro j _
        refine add_nonneg ?_ ?_ <;> refine Finset.sum_nonneg fun c _ => ?_ <;> split_ifs
        · exact Finset.prod_nonneg fun k _ =>
            sub_nonneg.mpr ((hptP k).monotone Fin.castSucc_lt_succ.le)
        · exact le_rfl
        · exact Finset.prod_nonneg fun k _ =>
            sub_nonneg.mpr ((hptP k).monotone Fin.castSucc_lt_succ.le)
        · exact le_rfl
      nlinarith
    let bothCell (c : Fin 3 → Fin N) : Set Space :=
      cuboid (Function.update (fun j => pt j (c j).castSucc) i (pt i ⟨m, by omega⟩ - δ))
        (Function.update (fun j => pt j (c j).succ) i (pt i ⟨m, by omega⟩ + δ))
    have hPB_eq : PB = ⋃ c ∈ Finset.univ.filter fun c => occS c = true, bothCell c := by
      ext x
      simp only [PB, PM, PP, gridSet, mem_union, mem_iUnion, Finset.mem_filter, Finset.mem_univ,
        true_and, exists_prop]
      constructor
      · rintro (⟨c, hocc, hx⟩ | ⟨c, hocc, hx⟩)
        · have hc0 : (c i).val = 0 :=
            of_decide_eq_true ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp hocc).1).1
          refine ⟨c, hocc, fun j => ?_⟩
          by_cases hji : j = i
          · subst hji
            have h1 := hx j
            simp only [ptM, ite_true, Fin.val_castSucc, Fin.val_succ, hc0, Nat.cast_zero, zero_mul,
              add_zero, zero_add, Nat.cast_one, one_mul, sub_add_cancel] at h1
            simp only [Function.update_self]
            exact ⟨h1.1, by linarith⟩
          · simpa [ptM, Function.update_of_ne hji, hji] using hx j
        · have hc0 : (c i).val = 0 :=
            of_decide_eq_true ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp hocc).1).1
          refine ⟨c, hocc, fun j => ?_⟩
          by_cases hji : j = i
          · subst hji
            have h1 := hx j
            simp only [ptP, ite_true, Fin.val_castSucc, Fin.val_succ, hc0, Nat.cast_zero, zero_mul,
              add_zero, zero_add, Nat.cast_one, one_mul] at h1
            simp only [Function.update_self]
            exact ⟨by linarith, h1.2⟩
          · simpa [ptP, Function.update_of_ne hji, hji] using hx j
      · rintro ⟨c, hocc, hx⟩
        have hc0 : (c i).val = 0 :=
          of_decide_eq_true ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp hocc).1).1
        rcases lt_or_ge (x i) (pt i ⟨m, by omega⟩) with hlt | hge
        · left
          refine ⟨c, hocc, fun j => ?_⟩
          by_cases hji : j = i
          · subst hji
            have h1 := hx j
            simp only [Function.update_self] at h1
            simp only [ptM, ite_true, Fin.val_castSucc, Fin.val_succ, hc0, Nat.cast_zero, zero_mul,
              add_zero, zero_add, Nat.cast_one, one_mul, sub_add_cancel]
            exact ⟨h1.1, hlt⟩
          · simpa [ptM, Function.update_of_ne hji, hji] using hx j
        · right
          refine ⟨c, hocc, fun j => ?_⟩
          by_cases hji : j = i
          · subst hji
            have h1 := hx j
            simp only [Function.update_self] at h1
            simp only [ptP, ite_true, Fin.val_castSucc, Fin.val_succ, hc0, Nat.cast_zero, zero_mul,
              add_zero, zero_add, Nat.cast_one, one_mul]
            exact ⟨hge, h1.2⟩
          · simpa [ptP, Function.update_of_ne hji, hji] using hx j
    have hPB_le : s' PB ≤ 2 * σ * S_area + 4 * σ * δ * K_perim := by
      rw [hPB_eq]
      refine (entropy_biUnion_finset_le hs hs0 _ bothCell fun _ _ => cuboid_mem_blocks _ _).trans
        (le_of_eq ?_)
      have hbc (c : Fin 3 → Fin N) : s' (bothCell c) =
          2 * σ * gridFaceArea pt i c +
            4 * σ * δ * ∑ j ∈ Finset.univ.erase i, (pt j (c j).succ - pt j (c j).castSucc) := by
        rw [hcub]
        · have hsub : Function.update (fun j => pt j (c j).succ) i (pt i ⟨m, by omega⟩ + δ) -
              Function.update (fun j => pt j (c j).castSucc) i (pt i ⟨m, by omega⟩ - δ) =
              Function.update (fun j => pt j (c j).succ - pt j (c j).castSucc) i (2 * δ) := by
            ext j
            by_cases hji : j = i
            · subst hji; simp; ring
            · simp [Function.update_of_ne hji]
          rw [hsub, wallArea_update_axis, gridFaceArea]
          ring
        · intro j
          by_cases hji : j = i
          · subst hji; simp; linarith
          · simp only [Function.update_of_ne hji]
            exact hpt j Fin.castSucc_lt_succ
      simp only [hbc, Finset.sum_filter, ← hS_eq, K_perim]
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun c _ => ?_
      split_ifs <;> ring
    linarith
  have hten : Tendsto (fun δ : ℝ => s' XL + s' XR - 2 * σ * S_area + 4 * σ * δ * K_perim)
      (𝓝[>] 0) (𝓝 (s' XL + s' XR - 2 * σ * S_area + 4 * σ * 0 * K_perim)) :=
    (Continuous.tendsto (by fun_prop) 0).mono_left nhdsWithin_le_nhds
  rw [mul_zero, zero_mul, add_zero] at hten
  exact ge_of_tendsto hten (by
    filter_upwards [self_mem_nhdsWithin, Ioo_mem_nhdsGT hδ_min] with δ hδ hlt
    exact hstep_δ δ hδ hlt.2)

private theorem axis_slice_le {s' : Set Space → ℝ} {σ : ℝ}
    (hs : IsBlockEntropy s') (hsn : ShareNothingAcross s') (hs0 : s' ∅ = 0)
    (hbox : ∀ L : Fin 3 → ℝ, (∀ j, 0 < L j) → s' (box L) = σ * wallArea L)
    {N : ℕ} (hN : 0 < N) {pt : Fin 3 → Fin (N + 1) → ℝ} (hpt : ∀ j, StrictMono (pt j))
    (i : Fin 3) : ∀ r : ℕ, r ≤ N → ∀ occ : (Fin 3 → Fin N) → Bool,
    (∀ c, occ c = true → (c i).val < r) →
    s' (gridSet pt occ) ≤
      (∑ k : Fin N, if k.val < r then s' (gridSet pt fun c => occ c && decide (c i = k)) else 0) -
      2 * σ * ∑ c : Fin 3 → Fin N,
        if (c i).val + 1 < r ∧ sharedFace occ i c then gridFaceArea pt i c else 0 := by
  intro r
  induction r with
  | zero =>
    intro _ occ hsupp
    have hemp : gridSet pt occ = ∅ := by
      refine eq_empty_of_forall_notMem fun x hx => ?_
      obtain ⟨c, hc, -⟩ := by simpa [gridSet] using hx
      have := hsupp c hc
      omega
    simp [hemp, hs0]
  | succ r ih =>
    intro hr occ hsupp
    rcases Nat.eq_zero_or_pos r with rfl | hrpos
    · have h1 : (∑ k : Fin N, if k.val < 1 then
          s' (gridSet pt fun c => occ c && decide (c i = k)) else 0) = s' (gridSet pt occ) := by
        rw [Finset.sum_eq_single ⟨0, hN⟩]
        · simp only [Nat.zero_lt_one, ↓reduceIte]
          congr 2
          funext c
          cases h : occ c
          · simp
          · have hc0 := hsupp c h
            have hce : c i = ⟨0, hN⟩ := by ext; simp; omega
            simp [hce]
        · intro k _ hne
          have hk : ¬ k.val < 1 := fun hlt => hne (by ext; simp; omega)
          simp [hk]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      have h2 : ∑ c : Fin 3 → Fin N,
          (if (c i).val + 1 < 1 ∧ sharedFace occ i c then gridFaceArea pt i c else 0) = 0 := by
        refine Finset.sum_eq_zero fun c _ => by simp only [show ¬ ((c i).val + 1 < 1 ∧
          sharedFace occ i c = true) by omega, ↓reduceIte]
      rw [h1, h2, mul_zero, sub_zero]
    · have hcut := plane_cut_le hs hsn hs0 hbox hN hpt occ i hrpos (by omega)
      let occL (c : Fin 3 → Fin N) : Bool := occ c && decide ((c i).val < r)
      have hih := ih (by omega) occL fun c hc => of_decide_eq_true ((Bool.and_eq_true _ _).mp hc).2
      have hR_eq : (fun c => occ c && decide (r ≤ (c i).val)) =
          (fun c => occ c && decide (c i = ⟨r, by omega⟩)) := by
        funext c
        cases h : occ c
        · simp
        · have hlt := hsupp c h
          have hiff : r ≤ (c i).val ↔ c i = ⟨r, by omega⟩ :=
            ⟨fun hge => by ext; simp; omega, fun heq => by rw [heq]⟩
          simp [hiff]
      have hL_slice (k : Fin N) (hk : k.val < r) :
          (fun c => occL c && decide (c i = k)) = (fun c => occ c && decide (c i = k)) := by
        funext c
        by_cases hck : c i = k
        · simp [occL, hck, hk]
        · simp [occL, hck]
      have hsum_k :
          (∑ k : Fin N,
            if k.val < r then s' (gridSet pt fun c => occL c && decide (c i = k)) else 0) +
          s' (gridSet pt fun c => occ c && decide (c i = ⟨r, by omega⟩)) =
          ∑ k : Fin N, if k.val < r + 1 then
            s' (gridSet pt fun c => occ c && decide (c i = k)) else 0 := by
        have hsplit (k : Fin N) :
            (if k.val < r + 1 then s' (gridSet pt fun c => occ c && decide (c i = k)) else 0) =
            (if k.val < r then s' (gridSet pt fun c => occL c && decide (c i = k)) else 0) +
            (if k = ⟨r, by omega⟩ then
              s' (gridSet pt fun c => occ c && decide (c i = k)) else 0) := by
          by_cases hkr : k.val < r
          · have hne : k ≠ ⟨r, by omega⟩ := fun h => by
              have : k.val = r := congrArg Fin.val h
              omega
            simp only [show k.val < r + 1 by omega, hkr, hne, ↓reduceIte, add_zero, hL_slice k hkr]
          · by_cases hke : k = ⟨r, by omega⟩
            · rw [hke]; simp
            · have hlt' : ¬ k.val < r + 1 := fun h => hke (by ext; simp; omega)
              simp only [hlt', hkr, hke, ↓reduceIte, add_zero]
        simp only [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      have hsum_sh :
          (∑ c : Fin 3 → Fin N, if (c i).val + 1 < r ∧ sharedFace occL i c then
              gridFaceArea pt i c else 0) +
          (∑ c : Fin 3 → Fin N, if (c i).val + 1 = r ∧ sharedFace occ i c then
              gridFaceArea pt i c else 0) =
          ∑ c : Fin 3 → Fin N, if (c i).val + 1 < r + 1 ∧ sharedFace occ i c then
            gridFaceArea pt i c else 0 := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun c _ => ?_
        have hsh_eq (hlt : (c i).val + 1 < r) : sharedFace occL i c = sharedFace occ i c := by
          simp only [sharedFace, occL, show (c i).val + 1 < N by omega, ↓reduceDIte,
            Function.update_self, show (c i).val < r by omega, hlt, decide_true, Bool.and_true]
        by_cases hlt : (c i).val + 1 < r
        · have hne : ¬ ((c i).val + 1 = r ∧ sharedFace occ i c = true) := fun h => by omega
          simp only [hne, ↓reduceIte, add_zero]
          by_cases hsh : sharedFace occ i c = true
          · simp only [hlt, hsh_eq hlt, hsh, show (c i).val + 1 < r + 1 by omega, and_self,
              ↓reduceIte]
          · simp only [show ¬ ((c i).val + 1 < r ∧ sharedFace occL i c = true) from
              fun h => hsh (hsh_eq hlt ▸ h.2),
              show ¬ ((c i).val + 1 < r + 1 ∧ sharedFace occ i c = true) from fun h => hsh h.2,
              ↓reduceIte]
        · by_cases heq : (c i).val + 1 = r
          · have hlt_f : ¬ ((c i).val + 1 < r ∧ sharedFace occL i c = true) := fun h => hlt h.1
            simp only [hlt_f, ↓reduceIte, zero_add]
            by_cases hsh : sharedFace occ i c = true
            · simp [heq, hsh]
            · simp only [show ¬ ((c i).val + 1 = r ∧ sharedFace occ i c = true) from
                fun h => hsh h.2,
                show ¬ ((c i).val + 1 < r + 1 ∧ sharedFace occ i c = true) from fun h => hsh h.2,
                ↓reduceIte]
          · have hlt1 : ¬ ((c i).val + 1 < r ∧ sharedFace occL i c = true) := fun h => hlt h.1
            have hlt2 : ¬ ((c i).val + 1 = r ∧ sharedFace occ i c = true) := fun h => heq h.1
            have hlt3 : ¬ ((c i).val + 1 < r + 1 ∧ sharedFace occ i c = true) := fun h => by omega
            simp only [hlt1, hlt2, hlt3, ↓reduceIte, add_zero]
      rw [hR_eq] at hcut
      dsimp only [occL] at hih hsum_k hsum_sh
      have hmul := congrArg (2 * σ * ·) hsum_sh
      linarith

private theorem gridWallArea_face_identity {N : ℕ} (hN : 0 < N) (pt : Fin 3 → Fin (N + 1) → ℝ)
    (occ : (Fin 3 → Fin N) → Bool) :
    (∑ c : Fin 3 → Fin N, if occ c then
        wallArea (fun j => pt j (c j).succ - pt j (c j).castSucc) else 0) -
      2 * (∑ i : Fin 3, ∑ c : Fin 3 → Fin N,
        if sharedFace occ i c then gridFaceArea pt i c else 0) =
      gridWallArea pt occ := by
  have h1 : (∑ c : Fin 3 → Fin N, if occ c then
        wallArea (fun j => pt j (c j).succ - pt j (c j).castSucc) else 0) =
      ∑ i : Fin 3, 2 * ∑ c : Fin 3 → Fin N, if occ c then gridFaceArea pt i c else 0 := by
    simp_rw [wallArea_eq_sum_erase]
    change (∑ c : Fin 3 → Fin N, if occ c then ∑ i : Fin 3, 2 * gridFaceArea pt i c else 0) = _
    have hswap : (∑ c : Fin 3 → Fin N, if occ c then
        ∑ i : Fin 3, 2 * gridFaceArea pt i c else 0) =
        ∑ c : Fin 3 → Fin N, ∑ i : Fin 3, if occ c then 2 * gridFaceArea pt i c else 0 := by
      refine Finset.sum_congr rfl fun c _ => ?_
      split_ifs
      · rfl
      · simp
    rw [hswap, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    split_ifs <;> ring
  rw [h1, gridWallArea, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hhigh : ∑ c : Fin 3 → Fin N, (if occ c then gridFaceArea pt i c else 0) =
      (∑ c : Fin 3 → Fin N, if highExposed occ i c then gridFaceArea pt i c else 0) +
      (∑ c : Fin 3 → Fin N, if sharedFace occ i c then gridFaceArea pt i c else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun c _ => ?_
    cases h : occ c
    · simp [highExposed, sharedFace, h]
    · simp only [highExposed, sharedFace, h, Bool.true_and, ↓reduceIte]
      by_cases hlt : (c i).val + 1 < N
      · simp only [hlt, ↓reduceDIte]
        cases occ (Function.update c i ⟨(c i).val + 1, hlt⟩) <;> simp
      · simp [hlt]
  have hlow : ∑ c : Fin 3 → Fin N, (if occ c then gridFaceArea pt i c else 0) =
      (∑ c : Fin 3 → Fin N, if lowExposed occ i c then gridFaceArea pt i c else 0) +
      (∑ c : Fin 3 → Fin N, if sharedFace occ i c then gridFaceArea pt i c else 0) := by
    let hasLowNeighbor (c : Fin 3 → Fin N) : Bool :=
      occ c && if h : 0 < (c i).val then
        occ (Function.update c i ⟨(c i).val - 1, by omega⟩) else false
    have hsplit : ∑ c : Fin 3 → Fin N, (if occ c then gridFaceArea pt i c else 0) =
        (∑ c : Fin 3 → Fin N, if lowExposed occ i c then gridFaceArea pt i c else 0) +
        (∑ c : Fin 3 → Fin N, if hasLowNeighbor c then gridFaceArea pt i c else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun c _ => ?_
      cases h : occ c
      · simp [lowExposed, hasLowNeighbor, h]
      · simp only [lowExposed, hasLowNeighbor, h, Bool.true_and, ↓reduceIte]
        by_cases h0 : 0 < (c i).val
        · simp only [h0, ↓reduceDIte]
          cases occ (Function.update c i ⟨(c i).val - 1, by omega⟩) <;> simp
        · simp [h0]
    rw [hsplit]
    congr 1
    let rot : (Fin 3 → Fin N) ≃ (Fin 3 → Fin N) :=
      { toFun := fun c => Function.update c i ⟨((c i).val + 1) % N, Nat.mod_lt _ hN⟩
        invFun := fun c => Function.update c i ⟨((c i).val + (N - 1)) % N, Nat.mod_lt _ hN⟩
        left_inv := fun c => by
          ext j
          by_cases hji : j = i
          · subst hji
            simp only [Function.update_self]
            rw [Nat.mod_add_mod]
            have : (c j).val + 1 + (N - 1) = (c j).val + N := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (c j).isLt]
          · simp [Function.update_of_ne hji]
        right_inv := fun c => by
          ext j
          by_cases hji : j = i
          · subst hji
            simp only [Function.update_self]
            rw [Nat.mod_add_mod]
            have : (c j).val + (N - 1) + 1 = (c j).val + N := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (c j).isLt]
          · simp [Function.update_of_ne hji] }
    rw [← rot.sum_comp]
    refine Finset.sum_congr rfl fun c _ => ?_
    have hfa : gridFaceArea pt i (rot c) = gridFaceArea pt i c :=
      Finset.prod_congr rfl fun j hj => by
        simp [rot, Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    rw [hfa]
    have hcond : hasLowNeighbor (rot c) = sharedFace occ i c := by
      by_cases hlt : (c i).val + 1 < N
      · have hmod : ((c i).val + 1) % N = (c i).val + 1 := Nat.mod_eq_of_lt hlt
        have hrot_i : (rot c i).val = (c i).val + 1 := by simp [rot, hmod]
        have hprev : Function.update (rot c) i ⟨(c i).val + 1 - 1, by omega⟩ = c := by
          ext j
          by_cases hji : j = i
          · subst hji; simp [Function.update_self]
          · simp [rot, Function.update_of_ne hji]
        have hnext : rot c = Function.update c i ⟨(c i).val + 1, hlt⟩ := by
          ext j
          by_cases hji : j = i
          · subst hji; simp [rot, hmod]
          · simp [rot, Function.update_of_ne hji]
        simp only [hasLowNeighbor, sharedFace, hrot_i, Nat.succ_pos, ↓reduceDIte, hlt]
        rw [hprev, hnext, Bool.and_comm]
      · have heq : (c i).val + 1 = N := by omega
        have hrot_i : (rot c i).val = 0 := by simp [rot, heq]
        simp [hasLowNeighbor, sharedFace, hrot_i, hlt]
    rw [hcond]
  linarith

private theorem upper_bound_gridSet {s' : Set Space → ℝ} {σ : ℝ}
    (hs : IsBlockEntropy s') (hsn : ShareNothingAcross s') (hs0 : s' ∅ = 0)
    (hbox : ∀ L : Fin 3 → ℝ, (∀ j, 0 < L j) → s' (box L) = σ * wallArea L)
    {N : ℕ} (hN : 0 < N) {pt : Fin 3 → Fin (N + 1) → ℝ} (hpt : ∀ j, StrictMono (pt j))
    (occ : (Fin 3 → Fin N) → Bool) :
    s' (gridSet pt occ) ≤ σ * gridWallArea pt occ := by
  have h0 := axis_slice_le hs hsn hs0 hbox hN hpt 0 N le_rfl occ fun c _ => (c 0).isLt
  have h0_simp : s' (gridSet pt occ) ≤
      (∑ k₀ : Fin N, s' (gridSet pt fun c => occ c && decide (c 0 = k₀))) -
      2 * σ * ∑ c : Fin 3 → Fin N, if sharedFace occ 0 c then gridFaceArea pt 0 c else 0 := by
    refine h0.trans_eq ?_
    congr 1
    · exact Finset.sum_congr rfl fun k _ => by simp only [k.isLt, ↓reduceIte]
    · congr 1
      refine Finset.sum_congr rfl fun c _ => ?_
      by_cases hsh : sharedFace occ 0 c = true
      · have hlt : (c 0).val + 1 < N := by
          have := ((Bool.and_eq_true _ _).mp hsh).2
          by_contra hge
          simp only [hge, ↓reduceDIte] at this
          exact Bool.false_ne_true this
        simp only [hlt, hsh, and_self, ↓reduceIte]
      · have hf : sharedFace occ 0 c = false := Bool.eq_false_iff.mpr hsh
        simp [hf]
  have h1 (k₀ : Fin N) : s' (gridSet pt fun c => occ c && decide (c 0 = k₀)) ≤
      (∑ k₁ : Fin N, s' (gridSet pt fun c => occ c && decide (c 0 = k₀) && decide (c 1 = k₁))) -
      2 * σ * ∑ c : Fin 3 → Fin N,
        if c 0 = k₀ ∧ sharedFace occ 1 c then gridFaceArea pt 1 c else 0 := by
    have ha := axis_slice_le hs hsn hs0 hbox hN hpt 1 N le_rfl
      (fun c => occ c && decide (c 0 = k₀)) fun c _ => (c 1).isLt
    refine ha.trans_eq ?_
    congr 1
    · exact Finset.sum_congr rfl fun k _ => by simp only [k.isLt, ↓reduceIte]
    · congr 1
      refine Finset.sum_congr rfl fun c _ => ?_
      have hsh_iff : sharedFace (fun c => occ c && decide (c 0 = k₀)) 1 c = true ↔
          c 0 = k₀ ∧ sharedFace occ 1 c = true := by
        simp only [sharedFace, Bool.and_eq_true, decide_eq_true_eq]
        split_ifs with hlt
        · simp only [Function.update_of_ne (show (0 : Fin 3) ≠ 1 by decide), Bool.and_eq_true,
            decide_eq_true_eq]
          tauto
        · simp
      by_cases hcond : c 0 = k₀ ∧ sharedFace occ 1 c = true
      · have hlt : (c 1).val + 1 < N := by
          have := ((Bool.and_eq_true _ _).mp hcond.2).2
          by_contra hge
          simp only [hge, ↓reduceDIte] at this
          exact Bool.false_ne_true this
        simp only [hlt, hsh_iff.mpr hcond, hcond, and_self, ↓reduceIte]
      · simp only [show ¬ ((c 1).val + 1 < N ∧
            sharedFace (fun c => occ c && decide (c 0 = k₀)) 1 c = true) from
            fun h => hcond (hsh_iff.mp h.2), hcond, ↓reduceIte]
  have h2 (k₀ k₁ : Fin N) :
      s' (gridSet pt fun c => occ c && decide (c 0 = k₀) && decide (c 1 = k₁)) ≤
      (∑ k₂ : Fin N, s' (gridSet pt fun c =>
          occ c && decide (c 0 = k₀) && decide (c 1 = k₁) && decide (c 2 = k₂))) -
      2 * σ * ∑ c : Fin 3 → Fin N,
        if c 0 = k₀ ∧ c 1 = k₁ ∧ sharedFace occ 2 c then gridFaceArea pt 2 c else 0 := by
    have ha := axis_slice_le hs hsn hs0 hbox hN hpt 2 N le_rfl
      (fun c => occ c && decide (c 0 = k₀) && decide (c 1 = k₁)) fun c _ => (c 2).isLt
    refine ha.trans_eq ?_
    congr 1
    · exact Finset.sum_congr rfl fun k _ => by simp only [k.isLt, ↓reduceIte]
    · congr 1
      refine Finset.sum_congr rfl fun c _ => ?_
      have hsh_iff :
          sharedFace (fun c => occ c && decide (c 0 = k₀) && decide (c 1 = k₁)) 2 c = true ↔
          c 0 = k₀ ∧ c 1 = k₁ ∧ sharedFace occ 2 c = true := by
        simp only [sharedFace, Bool.and_eq_true, decide_eq_true_eq]
        split_ifs with hlt
        · simp only [Function.update_of_ne (show (0 : Fin 3) ≠ 2 by decide),
            Function.update_of_ne (show (1 : Fin 3) ≠ 2 by decide), Bool.and_eq_true,
            decide_eq_true_eq]
          tauto
        · simp
      by_cases hcond : c 0 = k₀ ∧ c 1 = k₁ ∧ sharedFace occ 2 c = true
      · have hlt : (c 2).val + 1 < N := by
          have := ((Bool.and_eq_true _ _).mp hcond.2.2).2
          by_contra hge
          simp only [hge, ↓reduceDIte] at this
          exact Bool.false_ne_true this
        simp only [hlt, hsh_iff.mpr hcond, hcond, and_self, ↓reduceIte]
      · simp only [show ¬ ((c 2).val + 1 < N ∧
            sharedFace (fun c => occ c && decide (c 0 = k₀) && decide (c 1 = k₁)) 2 c = true) from
            fun h => hcond (hsh_iff.mp h.2), hcond, ↓reduceIte]
  have hcell (k₀ k₁ k₂ : Fin N) :
      s' (gridSet pt fun c =>
        occ c && decide (c 0 = k₀) && decide (c 1 = k₁) && decide (c 2 = k₂)) =
      if occ ![k₀, k₁, k₂] then
        σ * wallArea (fun j => pt j (![k₀, k₁, k₂] j).succ - pt j (![k₀, k₁, k₂] j).castSucc)
      else 0 := by
    let c₀ : Fin 3 → Fin N := ![k₀, k₁, k₂]
    have hpred (c : Fin 3 → Fin N) :
        (occ c && decide (c 0 = k₀) && decide (c 1 = k₁) && decide (c 2 = k₂)) = true ↔
        occ c₀ = true ∧ c = c₀ := by
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      constructor
      · rintro ⟨⟨⟨hocc, e0⟩, e1⟩, e2⟩
        have hce : c = c₀ := by ext j; fin_cases j <;> simp [c₀, e0, e1, e2]
        exact ⟨hce ▸ hocc, hce⟩
      · rintro ⟨hocc, rfl⟩
        exact ⟨⟨⟨hocc, rfl⟩, rfl⟩, rfl⟩
    by_cases hocc : occ c₀ = true
    · have hset : gridSet pt (fun c => occ c && decide (c 0 = k₀) && decide (c 1 = k₁) &&
          decide (c 2 = k₂)) = gridCell pt c₀ := by
        ext x
        simp only [gridSet, mem_iUnion, exists_prop, hpred]
        exact ⟨fun ⟨_, ⟨_, hce⟩, hx⟩ => hce ▸ hx, fun hx => ⟨c₀, ⟨hocc, rfl⟩, hx⟩⟩
      dsimp only [c₀] at hocc
      simp only [hocc, ↓reduceIte]
      rw [hset, gridCell, ← shifted_box, hs.shift _ (box _) (cuboid_mem_blocks 0 _),
        hbox ((fun j => pt j (c₀ j).succ) - (fun j => pt j (c₀ j).castSucc))
          fun j => sub_pos.mpr (hpt j Fin.castSucc_lt_succ)]
      rfl
    · have hset : gridSet pt (fun c => occ c && decide (c 0 = k₀) && decide (c 1 = k₁) &&
          decide (c 2 = k₂)) = ∅ := by
        ext x
        simp only [gridSet, mem_iUnion, exists_prop, hpred, mem_empty_iff_false, iff_false]
        rintro ⟨_, ⟨h, _⟩, _⟩
        exact hocc h
      dsimp only [c₀] at hocc
      simp only [hocc, Bool.false_eq_true, ↓reduceIte]
      rw [hset, hs0]
  have hsum1 := Finset.sum_le_sum fun k₀ (_ : k₀ ∈ Finset.univ) => h1 k₀
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at hsum1
  have hsum2 : ∑ k₀ : Fin N, ∑ k₁ : Fin N,
      s' (gridSet pt fun c => occ c && decide (c 0 = k₀) && decide (c 1 = k₁)) ≤
      (∑ k₀ : Fin N, ∑ k₁ : Fin N, ∑ k₂ : Fin N,
        if occ ![k₀, k₁, k₂] then
          σ * wallArea (fun j => pt j (![k₀, k₁, k₂] j).succ - pt j (![k₀, k₁, k₂] j).castSucc)
        else 0) -
      2 * σ * ∑ k₀ : Fin N, ∑ k₁ : Fin N, ∑ c : Fin 3 → Fin N,
        if c 0 = k₀ ∧ c 1 = k₁ ∧ sharedFace occ 2 c then gridFaceArea pt 2 c else 0 := by
    have h2' := Finset.sum_le_sum fun k₀ (_ : k₀ ∈ Finset.univ) =>
      Finset.sum_le_sum fun k₁ (_ : k₁ ∈ Finset.univ) => h2 k₀ k₁
    simp_rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hcell] at h2'
    exact h2'
  let e : Fin N × Fin N × Fin N ≃ (Fin 3 → Fin N) :=
    { toFun := fun p => ![p.1, p.2.1, p.2.2]
      invFun := fun c => (c 0, c 1, c 2)
      left_inv := fun ⟨_, _, _⟩ => by simp
      right_inv := fun c => by ext j; fin_cases j <;> rfl }
  have hcells_eq : (∑ k₀ : Fin N, ∑ k₁ : Fin N, ∑ k₂ : Fin N,
        if occ ![k₀, k₁, k₂] then
          σ * wallArea (fun j => pt j (![k₀, k₁, k₂] j).succ - pt j (![k₀, k₁, k₂] j).castSucc)
        else 0) =
      σ * ∑ c : Fin 3 → Fin N, if occ c then
        wallArea (fun j => pt j (c j).succ - pt j (c j).castSucc) else 0 := by
    have hsum : (∑ c : Fin 3 → Fin N, if occ c then
          σ * wallArea (fun j => pt j (c j).succ - pt j (c j).castSucc) else 0) =
        ∑ k₀ : Fin N, ∑ k₁ : Fin N, ∑ k₂ : Fin N,
          if occ ![k₀, k₁, k₂] then
            σ * wallArea (fun j => pt j (![k₀, k₁, k₂] j).succ - pt j (![k₀, k₁, k₂] j).castSucc)
          else 0 := by
      rw [← e.sum_comp, Fintype.sum_prod_type]
      exact Finset.sum_congr rfl fun _ _ => Fintype.sum_prod_type _
    rw [← hsum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    split_ifs <;> ring
  have hsh1_eq : (∑ k₀ : Fin N, ∑ c : Fin 3 → Fin N,
        if c 0 = k₀ ∧ sharedFace occ 1 c then gridFaceArea pt 1 c else 0) =
      ∑ c : Fin 3 → Fin N, if sharedFace occ 1 c then gridFaceArea pt 1 c else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.sum_eq_single (c 0)]
    · simp
    · intro k₀ _ hne
      simp only [show ¬ (c 0 = k₀ ∧ sharedFace occ 1 c = true) from fun h => hne h.1.symm,
        ↓reduceIte]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  have hsh2_eq : (∑ k₀ : Fin N, ∑ k₁ : Fin N, ∑ c : Fin 3 → Fin N,
        if c 0 = k₀ ∧ c 1 = k₁ ∧ sharedFace occ 2 c then gridFaceArea pt 2 c else 0) =
      ∑ c : Fin 3 → Fin N, if sharedFace occ 2 c then gridFaceArea pt 2 c else 0 := by
    rw [Finset.sum_comm]
    have hinner (k₀ : Fin N) : (∑ k₁ : Fin N, ∑ c : Fin 3 → Fin N,
          if c 0 = k₀ ∧ c 1 = k₁ ∧ sharedFace occ 2 c then gridFaceArea pt 2 c else 0) =
        ∑ c : Fin 3 → Fin N, if c 0 = k₀ ∧ sharedFace occ 2 c then gridFaceArea pt 2 c else 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [Finset.sum_eq_single (c 1)]
      · simp
      · intro k₁ _ hne
        simp only [show ¬ (c 0 = k₀ ∧ c 1 = k₁ ∧ sharedFace occ 2 c = true) from
          fun h => hne h.2.1.symm, ↓reduceIte]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    rw [Finset.sum_comm]
    simp_rw [hinner]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.sum_eq_single (c 0)]
    · simp
    · intro k₀ _ hne
      simp only [show ¬ (c 0 = k₀ ∧ sharedFace occ 2 c = true) from fun h => hne h.1.symm,
        ↓reduceIte]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  rw [hsh1_eq] at hsum1
  rw [hcells_eq, hsh2_eq] at hsum2
  have hid := gridWallArea_face_identity hN pt occ
  rw [Fin.sum_univ_three] at hid
  have hmul := congrArg (σ * ·) hid
  linarith

theorem block_has_surface_factor {s : Set Space → ℝ} {ε C σ : ℝ}
    (hs : IsBlockEntropy s) (hw : WallBounded s ε C) (hl : ShareLittleAcross s)
    (hσ : HasSurfaceFactor s σ) : HasBlockSurfaceFactor s σ := fun X hX => by
  refine (isLittleO_iff_tendsto' ?_).mpr (tendsto_iff_ultrafilter _ _ _ |>.mpr fun ω hω => ?_)
  · filter_upwards [eventually_gt_atTop 0] with t ht h0
    exact absurd h0 (pow_pos ht 2).ne'
  obtain ⟨N, pt, occ, hN, hpt, hXeq⟩ := exists_grid_of_mem_blocks hX
  have hls : largeScale s ω X = σ * blockWallArea X := by
    rw [hXeq, blockWallArea_gridSet hN hpt occ]
    exact le_antisymm
      (upper_bound_gridSet (isBlockEntropy_largeScale hs hw hω)
        (shareNothingAcross_largeScale hs hw hl hω) (largeScale_empty hs hw hω)
        (largeScale_of_hasSurfaceFactor hs hw hσ hω) hN hpt occ)
      (lower_bound_gridSet (isBlockEntropy_largeScale hs hw hω)
        (shareNothingAcross_largeScale hs hw hl hω) (largeScale_empty hs hw hω)
        (largeScale_of_hasSurfaceFactor hs hw hσ hω) hN hpt occ)
  have h1 := (tendsto_largeScale hs hw hω hX).sub_const (σ * blockWallArea X)
  rw [hls, sub_self] at h1
  refine h1.congr' ?_
  filter_upwards [hω (eventually_gt_atTop 0)] with t ht
  rw [perSquare, blockWallArea_grown ht hX]
  field_simp

theorem entropy_has_block_factor {S : Set (Fin 4 → ℝ) → ℝ≥0∞} {ε : ℝ} {S₀ : ℝ≥0∞} {η : ℝ → ℝ}
    (hε : 0 < ε) (hS₀ : S₀ ≠ ⊤) (hcell : ∀ Γ, IsCellEntropyUpTo S ε S₀ Γ)
    (hquantum : IsBlockEntropy (atRest S)) (hshare : ShareFadesAcross (atRest S) ε η)
    (hη : Tendsto η atTop (𝓝 0)) (hturn : SameInAllDirections (atRest S)) :
    ∃ σ, 0 ≤ σ ∧ σ ≤ 8 / ε ^ 2 * S₀.toReal ∧ HasBlockSurfaceFactor (atRest S) σ ∧
      (0 < σ ↔ ∃ X ∈ blocks, 0 < atRest S X) := by
  obtain ⟨σ, hσ0, hσle, hsf⟩ := entropy_has_factor hε hS₀ hcell hquantum hshare hη hturn
  exact ⟨σ, hσ0, hσle,
    block_has_surface_factor hquantum (wallBounded_atRest hcell hε hS₀)
      (hshare.shareLittleAcross hquantum hη) hsf,
    factor_pos_iff hquantum hε hshare hη hsf⟩

theorem repairedPairs_hasBlockSurfaceFactor {ε : ℝ} (hε : 0 < ε) :
    ∃ S₀ : ℝ≥0∞, S₀ ≠ ⊤ ∧ (∀ Γ, IsCellEntropyUpTo (repairedPairs ε) ε S₀ Γ) ∧
      IsBlockEntropy (atRest (repairedPairs ε)) ∧
        ShareFadesAcross (atRest (repairedPairs ε)) ε 0 ∧
        SameInAllDirections (atRest (repairedPairs ε)) ∧
        HasBlockSurfaceFactor (atRest (repairedPairs ε)) ε ∧
        Tendsto (perSquare (atRest (repairedPairs ε)) lBlock) atTop (𝓝 (14 * ε)) := by
  have h {X : Set Space} (hX : X ∈ blocks) := atRest_repairedPairs hε hX
  have hbox (L : Fin 3 → ℝ) : atRest (repairedPairs ε) (box L) = neighbourPairs ε (box L) :=
    h (cuboid_mem_blocks 0 L)
  have hE := neighbourPairs_isBlockEntropy ε
  have hq : IsBlockEntropy (atRest (repairedPairs ε)) :=
    ⟨fun X hX => by rw [h hX]; exact hE.nonneg X hX,
     fun X hX Y hY => by
       rw [h hX, h hY, h (union_mem_blocks hX hY), h (inter_mem_blocks hX hY)]
       exact hE.strongSubadditive X hX Y hY,
     fun X hX Y hY hXY => by
       rw [h hX, h hY, h (union_mem_blocks hX hY)]
       exact hE.triangle X hX Y hY hXY,
     fun a X hX => by
       rw [h hX, h (shift_mem_blocks a hX)]
       exact hE.shift a X hX⟩
  have hsh : ShareFadesAcross (atRest (repairedPairs ε)) ε 0 :=
    fun L i u v u' v' hL h1 h2 h3 => by
      have hb := slab_mem_blocks L i
      have h4 := neighbourPairs_shareFadesAcross hε L i u v u' v' hL h1 h2 h3
      rw [shared, slab_union] at h4 ⊢
      rwa [h (hb u v), h (hb u' v'), h (union_mem_blocks (hb u v) (hb u' v'))]
  have htu : SameInAllDirections (atRest (repairedPairs ε)) := fun L σ => by
    rw [hbox, hbox]
    exact neighbourPairs_sameInAllDirections hε L σ
  have hsf : HasSurfaceFactor (atRest (repairedPairs ε)) ε := fun L hL => by
    refine (Asymptotics.isLittleO_zero _ _).congr' ?_ .rfl
    filter_upwards [eventually_le_smul hL ε] with t ht
    rw [hbox]
    exact (sub_eq_zero.mpr (neighbourPairs_box hε ht)).symm
  have hblk : HasBlockSurfaceFactor (atRest (repairedPairs ε)) ε :=
    block_has_surface_factor hq
      (wallBounded_atRest (isCellEntropyUpTo_repairedPairs hε) hε ENNReal.ofReal_ne_top)
      (hsh.shareLittleAcross hq tendsto_const_nhds) hsf
  have hl : Tendsto (perSquare (atRest (repairedPairs ε)) lBlock) atTop (𝓝 (14 * ε)) := by
    have hl_mem : lBlock ∈ blocks :=
      union_mem_blocks (cuboid_mem_blocks _ _) (cuboid_mem_blocks _ _)
    have h1 := tendsto_div_sq_of_hasBlockSurfaceFactor hblk hl_mem
    rw [blockWallArea_lBlock, mul_comm] at h1
    exact h1
  exact ⟨_, ENNReal.ofReal_ne_top, isCellEntropyUpTo_repairedPairs hε, hq, hsh, htu, hblk, hl⟩


private def rot180 : Space ≃ₗᵢ[ℝ] Space where
  toFun x := WithLp.toLp 2 ![-x 0, -x 1, x 2]
  invFun x := WithLp.toLp 2 ![-x 0, -x 1, x 2]
  left_inv x := by ext j; fin_cases j <;> simp
  right_inv x := by ext j; fin_cases j <;> simp
  map_add' x y := by ext j; fin_cases j <;> simp <;> ring
  map_smul' c x := by ext j; fin_cases j <;> simp
  norm_map' x := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three,
      Fin.sum_univ_three]
    change |-x 0| ^ 2 + |-x 1| ^ 2 + |x 2| ^ 2 = |x 0| ^ 2 + |x 1| ^ 2 + |x 2| ^ 2
    simp only [abs_neg]

private def hypIsoFun (a b c : ℝ) (y : Space) : Space :=
  WithLp.toLp 2 ![(b * y 0 + a * y 1) / c, (a * y 0 - b * y 1) / c, y 2]

private def hypIso (a b : ℝ) (hc : 0 < √(a ^ 2 + b ^ 2)) : Space ≃ₗᵢ[ℝ] Space where
  toFun := hypIsoFun a b √(a ^ 2 + b ^ 2)
  invFun := hypIsoFun a b √(a ^ 2 + b ^ 2)
  left_inv y := by
    have hsq : √(a ^ 2 + b ^ 2) ^ 2 = a ^ 2 + b ^ 2 := Real.sq_sqrt (by positivity)
    have hne : √(a ^ 2 + b ^ 2) ≠ 0 := hc.ne'
    ext j
    fin_cases j
    · simp only [hypIsoFun, Fin.zero_eta, Matrix.cons_val_zero, Matrix.cons_val_one]
      field_simp
      rw [hsq]
      ring
    · simp only [hypIsoFun, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one]
      field_simp
      rw [hsq]
      ring
    · simp [hypIsoFun]
  right_inv y := by
    have hsq : √(a ^ 2 + b ^ 2) ^ 2 = a ^ 2 + b ^ 2 := Real.sq_sqrt (by positivity)
    have hne : √(a ^ 2 + b ^ 2) ≠ 0 := hc.ne'
    ext j
    fin_cases j
    · simp only [hypIsoFun, Fin.zero_eta, Matrix.cons_val_zero, Matrix.cons_val_one]
      field_simp
      rw [hsq]
      ring
    · simp only [hypIsoFun, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one]
      field_simp
      rw [hsq]
      ring
    · simp [hypIsoFun]
  map_add' x y := by
    ext j
    fin_cases j <;> simp [hypIsoFun] <;> ring
  map_smul' r x := by
    ext j
    fin_cases j <;> simp [hypIsoFun] <;> ring
  norm_map' y := by
    have hsq : √(a ^ 2 + b ^ 2) ^ 2 = a ^ 2 + b ^ 2 := Real.sq_sqrt (by positivity)
    have hne : √(a ^ 2 + b ^ 2) ≠ 0 := hc.ne'
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three,
      Fin.sum_univ_three]
    change |hypIsoFun a b √(a ^ 2 + b ^ 2) y 0| ^ 2 +
      |hypIsoFun a b √(a ^ 2 + b ^ 2) y 1| ^ 2 + |hypIsoFun a b √(a ^ 2 + b ^ 2) y 2| ^ 2 =
      |y 0| ^ 2 + |y 1| ^ 2 + |y 2| ^ 2
    simp only [sq_abs, hypIsoFun, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    field_simp
    rw [hsq]
    ring

private theorem hypIso_symm (a b : ℝ) (hc : 0 < √(a ^ 2 + b ^ 2)) :
    (hypIso a b hc).symm = hypIso a b hc := rfl

private theorem hypIso_apply_zero (a b : ℝ) (hc : 0 < √(a ^ 2 + b ^ 2)) (y : Space) :
    hypIso a b hc y 0 = (b * y 0 + a * y 1) / √(a ^ 2 + b ^ 2) := rfl

private theorem hypIso_apply_one (a b : ℝ) (hc : 0 < √(a ^ 2 + b ^ 2)) (y : Space) :
    hypIso a b hc y 1 = (a * y 0 - b * y 1) / √(a ^ 2 + b ^ 2) := rfl

private theorem hypIso_apply_two (a b : ℝ) (hc : 0 < √(a ^ 2 + b ^ 2)) (y : Space) :
    hypIso a b hc y 2 = y 2 := rfl

private theorem shared_mono_region_left {s : Set Space → ℝ} (hs : IsRegionEntropy s)
    {A A' B : Set Space} (mA : MeasurableSet A) (bA : Bornology.IsBounded A)
    (mA' : MeasurableSet A') (bA' : Bornology.IsBounded A')
    (mB : MeasurableSet B) (bB : Bornology.IsBounded B) (h : A ⊆ A') (hd : Disjoint A' B) :
    s A + s B - s (A ∪ B) ≤ s A' + s B - s (A' ∪ B) := by
  have h1 := hs.strongSubadditive (A ∪ B) A' (mA.union mB) (bA.union bB) mA' bA'
  rw [union_right_comm, union_eq_self_of_subset_left h, union_inter_distrib_right,
    inter_eq_self_of_subset_left h, inter_comm B, hd.inter_eq, union_empty] at h1
  linarith

private theorem shared_mono_region {s : Set Space → ℝ} (hs : IsRegionEntropy s)
    {A A' B B' : Set Space} (mA : MeasurableSet A) (bA : Bornology.IsBounded A)
    (mA' : MeasurableSet A') (bA' : Bornology.IsBounded A')
    (mB : MeasurableSet B) (bB : Bornology.IsBounded B)
    (mB' : MeasurableSet B') (bB' : Bornology.IsBounded B')
    (hA : A ⊆ A') (hB : B ⊆ B') (hd : Disjoint A' B') :
    s A + s B - s (A ∪ B) ≤ s A' + s B' - s (A' ∪ B') := by
  have h1 := shared_mono_region_left hs mA bA mA' bA' mB bB hA (hd.mono_right hB)
  have h2 := shared_mono_region_left hs mB bB mB' bB' mA' bA' hB hd.symm
  rw [union_comm B A', union_comm B' A'] at h2
  linarith

private theorem rigid_box_entropy {s : Set Space → ℝ} (hs : IsRegionEntropy s)
    (hrot : RotationInvariant s) (R : Space ≃ₗᵢ[ℝ] Space) (p : Space)
    (lo hi : Fin 3 → ℝ) {t : ℝ} (ht : 0 < t) :
    s (grown t ((· + p) '' (R '' cuboid lo hi))) = s (box (t • (hi - lo))) := by
  have h1 : grown t ((· + p) '' (R '' cuboid lo hi)) =
      (· + t • p) '' (R '' ((· + (WithLp.toLp 2 (t • lo) : Space)) '' box (t • (hi - lo)))) := by
    rw [grown_shift]
    congr 1
    have h2 : grown t (R '' cuboid lo hi) = R '' grown t (cuboid lo hi) := by
      ext x
      constructor
      · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
        exact ⟨t • y, ⟨y, hy, rfl⟩, R.map_smul t y⟩
      · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
        exact ⟨R y, ⟨y, hy, rfl⟩, (R.map_smul t y).symm⟩
    rw [h2, grown_cuboid ht, ← shifted_box, smul_sub]
  have mbox : MeasurableSet (box (t • (hi - lo))) := measurableSet_cuboid 0 (t • (hi - lo))
  have bbox : Bornology.IsBounded (box (t • (hi - lo))) := isBounded_cuboid 0 (t • (hi - lo))
  have msh : MeasurableSet ((· + (WithLp.toLp 2 (t • lo) : Space)) '' box (t • (hi - lo))) := by
    rw [image_add_right]
    exact measurable_add_const _ mbox
  have bsh : Bornology.IsBounded
      ((· + (WithLp.toLp 2 (t • lo) : Space)) '' box (t • (hi - lo))) := by
    obtain ⟨M, hM⟩ := (Metric.isBounded_iff_subset_closedBall 0).mp bbox
    refine (Metric.isBounded_iff_subset_closedBall 0).mpr
      ⟨M + ‖(WithLp.toLp 2 (t • lo) : Space)‖, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    have h2 := hM hx
    rw [Metric.mem_closedBall, dist_zero_right] at h2 ⊢
    linarith [norm_add_le x (WithLp.toLp 2 (t • lo) : Space)]
  have mrot : MeasurableSet
      (R '' ((· + (WithLp.toLp 2 (t • lo) : Space)) '' box (t • (hi - lo)))) := by
    rw [R.image_eq_preimage_symm]
    exact R.symm.continuous.measurable msh
  have brot : Bornology.IsBounded
      (R '' ((· + (WithLp.toLp 2 (t • lo) : Space)) '' box (t • (hi - lo)))) := by
    obtain ⟨M, hM⟩ := (Metric.isBounded_iff_subset_closedBall 0).mp bsh
    refine (Metric.isBounded_iff_subset_closedBall 0).mpr ⟨M, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    have h2 := hM hx
    rw [Metric.mem_closedBall, dist_zero_right] at h2 ⊢
    rwa [R.norm_map]
  rw [h1, hs.shift _ _ mrot brot, hrot R _ msh bsh, hs.shift _ _ mbox bbox]

private theorem tendsto_perSquare_rigid_box {s : Set Space → ℝ} {σ : ℝ} (hs : IsRegionEntropy s)
    (hrot : RotationInvariant s) (hσ : HasSurfaceFactor s σ) (R : Space ≃ₗᵢ[ℝ] Space) (p : Space)
    {lo hi : Fin 3 → ℝ} (hlo : ∀ j, lo j < hi j) :
    Tendsto (perSquare s ((· + p) '' (R '' cuboid lo hi))) atTop (𝓝 (σ * wallArea (hi - lo))) := by
  obtain ⟨f, hf, hfeq⟩ := exists_rate hσ (L := hi - lo) fun j => sub_pos.mpr (hlo j)
  refine hf.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  rw [perSquare, rigid_box_entropy hs hrot R p lo hi ht, hfeq t ht]
  field_simp

private theorem volume_coord_eq_zero_aux (i : Fin 3) (r : ℝ) :
    volume {x : Space | x i = r} = 0 := by
  have hcov : {x : Space | x i = r} ⊆
      ⋃ n : ℕ, {x : Space | ∀ j, x j ∈ if j = i then Icc r r else Ico (-(n : ℝ)) n} := by
    intro x hx
    obtain ⟨n, hn⟩ := exists_nat_gt (max (max |x 0| |x 1|) |x 2|)
    refine mem_iUnion.mpr ⟨n, fun j => ?_⟩
    by_cases hj : j = i
    · subst hj
      simpa using hx
    · simp only [hj, ite_false, mem_Ico]
      have hxj : |x j| < n := by
        fin_cases j
        · exact lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_left _ _)) hn
        · exact lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_left _ _)) hn
        · exact lt_of_le_of_lt (le_max_right _ _) hn
      rw [abs_lt] at hxj
      exact ⟨hxj.1.le, hxj.2⟩
  refine measure_mono_null hcov (measure_iUnion_null fun n => ?_)
  have heq : {x : Space | ∀ j, x j ∈ if j = i then Icc r r else Ico (-(n : ℝ)) n} =
      WithLp.ofLp ⁻¹' univ.pi (fun j => if j = i then Icc r r else Ico (-(n : ℝ)) n) := by
    ext x
    simp
  rw [heq, (PiLp.volume_preserving_ofLp (Fin 3)).measure_preimage
    (MeasurableSet.univ_pi fun j => by
      by_cases hj : j = i
      · simp [hj]
      · simp [hj, measurableSet_Ico]).nullMeasurableSet, volume_pi_pi]
  refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
  simp

private theorem volume_slanted_plane_zero {a b r : ℝ} (hc : 0 < √(a ^ 2 + b ^ 2)) :
    volume {x : Space | b * x 0 + a * x 1 = r} = 0 := by
  let R := hypIso a b hc
  have hsub : {x : Space | b * x 0 + a * x 1 = r} =
      R ⁻¹' {y : Space | y 0 = r / √(a ^ 2 + b ^ 2)} := by
    ext x
    simp only [mem_preimage, mem_ofPred_eq, R]
    rw [hypIso_apply_zero]
    constructor
    · intro h
      rw [h]
    · intro h
      exact (div_left_inj₀ hc.ne').mp h
  rw [hsub]
  have hmp : volume (R ⁻¹' {y : Space | y 0 = r / √(a ^ 2 + b ^ 2)}) =
      volume {y : Space | y 0 = r / √(a ^ 2 + b ^ 2)} :=
    R.measurePreserving.measure_preimage_equiv (f := R.toMeasurableEquiv) _
  rw [hmp]
  exact volume_coord_eq_zero_aux 0 _

private theorem triPrism_measurable (a b h : ℝ) : MeasurableSet (triPrism a b h) := by
  have heq : triPrism a b h =
      ((fun x : Space => x 0) ⁻¹' Ici 0) ∩ ((fun x : Space => x 1) ⁻¹' Ici 0) ∩
      ((fun x : Space => b * x 0 + a * x 1) ⁻¹' Iio (a * b)) ∩
      ((fun x : Space => x 2) ⁻¹' Ico 0 h) := by
    ext x
    simp only [triPrism, mem_inter_iff, mem_preimage, mem_Ici, mem_Iio, mem_Ico, mem_ofPred_eq]
    tauto
  rw [heq]
  have hp (j : Fin 3) : Continuous (fun x : Space => x j) :=
    (EuclideanSpace.proj j : Space →L[ℝ] ℝ).continuous
  exact ((((hp 0).measurable measurableSet_Ici).inter ((hp 1).measurable measurableSet_Ici)).inter
    ((((continuous_const.mul (hp 0)).add (continuous_const.mul (hp 1))).measurable
      measurableSet_Iio))).inter ((hp 2).measurable measurableSet_Ico)

private theorem triPrism_sub_box {a b h : ℝ} (ha : 0 < a) (hb : 0 < b) :
    triPrism a b h ⊆ box ![a, b, h] := fun x hx j => by
  rcases hx with ⟨h0, h1, h2, h3, h4⟩
  fin_cases j
  · simp only [Fin.zero_eta, Pi.zero_apply, Matrix.cons_val_zero]
    exact ⟨h0, by nlinarith⟩
  · simp only [Fin.mk_one, Pi.zero_apply, Matrix.cons_val_one, Matrix.cons_val_zero]
    exact ⟨h1, by nlinarith⟩
  · simp only [Fin.reduceFinMk, Pi.zero_apply, Matrix.cons_val]
    exact ⟨h3, h4⟩


private theorem isBounded_shift (a : Space) {X : Set Space} (hX : Bornology.IsBounded X) :
    Bornology.IsBounded ((· + a) '' X) := by
  obtain ⟨R, hR⟩ := Metric.isBounded_iff_subset_closedBall 0 |>.mp hX
  refine Metric.isBounded_iff_subset_closedBall 0 |>.mpr ⟨R + ‖a‖, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  have h1 := hR hx
  rw [Metric.mem_closedBall, dist_zero_right] at h1 ⊢
  linarith [norm_add_le x a]

private theorem isBounded_image_iso (R : Space ≃ₗᵢ[ℝ] Space) {X : Set Space}
    (hX : Bornology.IsBounded X) : Bornology.IsBounded (R '' X) := by
  obtain ⟨M, hM⟩ := Metric.isBounded_iff_subset_closedBall 0 |>.mp hX
  refine Metric.isBounded_iff_subset_closedBall 0 |>.mpr ⟨M, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  have h1 := hM hx
  rw [Metric.mem_closedBall, dist_zero_right] at h1 ⊢
  rwa [R.norm_map]

private theorem isBounded_grown (t : ℝ) {X : Set Space} (hX : Bornology.IsBounded X) :
    Bornology.IsBounded (grown t X) := by
  obtain ⟨M, hM⟩ := Metric.isBounded_iff_subset_closedBall 0 |>.mp hX
  refine Metric.isBounded_iff_subset_closedBall 0 |>.mpr ⟨|t| * M, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  have h1 := hM hx
  rw [Metric.mem_closedBall, dist_zero_right] at h1 ⊢
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left h1 (abs_nonneg t)

private theorem measurableSet_shift (a : Space) {X : Set Space} (hX : MeasurableSet X) :
    MeasurableSet ((· + a) '' X) := by
  rw [image_add_right]
  exact measurable_add_const (-a) hX

private theorem measurableSet_image_iso (R : Space ≃ₗᵢ[ℝ] Space) {X : Set Space}
    (hX : MeasurableSet X) : MeasurableSet (R '' X) := by
  rw [R.image_eq_preimage_symm]
  exact R.symm.continuous.measurable hX

private theorem measurableSet_grown {t : ℝ} (ht : 0 < t) {X : Set Space} (hX : MeasurableSet X) :
    MeasurableSet (grown t X) := by
  have heq : grown t X = (fun x : Space => t⁻¹ • x) ⁻¹' X := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      simpa [inv_smul_smul₀ ht.ne'] using hy
    · intro hx
      exact ⟨t⁻¹ • x, hx, smul_inv_smul₀ ht.ne' x⟩
  rw [heq]
  exact (continuous_const_smul t⁻¹).measurable hX

private theorem volume_ne_top_of_isBounded {X : Set Space} (hX : Bornology.IsBounded X) :
    volume X ≠ ⊤ :=
  hX.measure_lt_top.ne

private theorem grown_image_iso (t : ℝ) (R : Space ≃ₗᵢ[ℝ] Space) (X : Set Space) :
    grown t (R '' X) = R '' grown t X := by
  ext x
  constructor
  · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    exact ⟨t • y, ⟨y, hy, rfl⟩, R.map_smul t y⟩
  · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    exact ⟨R y, ⟨y, hy, rfl⟩, (R.map_smul t y).symm⟩

private theorem measurableSet_triPrism (a b h : ℝ) : MeasurableSet (triPrism a b h) :=
  triPrism_measurable a b h

private theorem triPrism_subset_box {a b h : ℝ} (ha : 0 < a) (hb : 0 < b) :
    triPrism a b h ⊆ box ![a, b, h] :=
  triPrism_sub_box ha hb

private theorem isBounded_triPrism {a b h : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Bornology.IsBounded (triPrism a b h) :=
  (isBounded_cuboid 0 ![a, b, h]).subset (triPrism_subset_box ha hb)

private theorem volume_coord_eq_zero (i : Fin 3) (r : ℝ) : volume {x : Space | x i = r} = 0 :=
  volume_coord_eq_zero_aux i r

private theorem volume_real_iso (R : Space ≃ₗᵢ[ℝ] Space) (X : Set Space) :
    volume.real (R '' X) = volume.real X := by
  rw [Measure.real, Measure.real, R.image_eq_preimage_symm]
  congr 1
  exact R.symm.measurePreserving.measure_preimage_equiv (f := R.symm.toMeasurableEquiv) _

private theorem cutPairs_image_iso (R : Space ≃ₗᵢ[ℝ] Space) (v : Space) (X : Set Space) :
    cutPairs v (R '' X) = cutPairs (R.symm v) X := by
  have h1 : (· + v) '' (R '' X) = R '' ((· + R.symm v) '' X) := by
    ext x
    constructor
    · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
      exact ⟨y + R.symm v, ⟨y, hy, rfl⟩, by rw [R.map_add, R.apply_symm_apply]⟩
    · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
      exact ⟨R y, ⟨y, hy, rfl⟩, by rw [R.map_add, R.apply_symm_apply]⟩
  rw [cutPairs, h1, ← image_symmDiff R.injective, volume_real_iso, cutPairs]

private theorem cutPairs_isRegionEntropy (a : Space) : IsRegionEntropy (cutPairs a) where
  nonneg _ _ _ := measureReal_nonneg
  strongSubadditive X Y mX bX mY bY := by
    have mX' := measurableSet_shift a mX
    have mY' := measurableSet_shift a mY
    have fX := volume_ne_top_of_isBounded (bX.union (isBounded_shift a bX))
    have fY := volume_ne_top_of_isBounded (bY.union (isBounded_shift a bY))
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
  triangle X Y _ bX _ bY hXY := by
    have fX := volume_ne_top_of_isBounded (bX.union (isBounded_shift a bX))
    have fY := volume_ne_top_of_isBounded (bY.union (isBounded_shift a bY))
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
  shift b X _ _ := by
    have h : (· + a) '' ((· + b) '' X) = (· + b) '' ((· + a) '' X) := by
      simp only [image_image, add_right_comm]
    rw [cutPairs, h, ← image_symmDiff (add_left_injective b), volume_real_shift, cutPairs]

private theorem cutPairs_nullInsensitive (a : Space) : NullInsensitive (cutPairs a) :=
  fun X Y _ _ _ _ hXY => by
    have hXY' : volume (symmDiff ((· + a) '' X) ((· + a) '' Y)) = 0 := by
      rw [← image_symmDiff (add_left_injective a), image_add_right, measure_preimage_add_right]
      exact hXY
    have hsub : symmDiff (symmDiff X ((· + a) '' X)) (symmDiff Y ((· + a) '' Y)) ⊆
        symmDiff X Y ∪ symmDiff ((· + a) '' X) ((· + a) '' Y) := by
      intro x hx
      simp only [mem_union, mem_symmDiff] at hx ⊢
      tauto
    have hzero : volume (symmDiff (symmDiff X ((· + a) '' X)) (symmDiff Y ((· + a) '' Y))) = 0 :=
      measure_mono_null hsub (measure_union_null hXY hXY')
    have heq : volume (symmDiff X ((· + a) '' X)) = volume (symmDiff Y ((· + a) '' Y)) :=
      measure_congr (ae_eq_set.mpr ⟨measure_mono_null subset_union_left hzero,
        measure_mono_null subset_union_right hzero⟩)
    simp only [cutPairs, Measure.real, heq]

private theorem cutPairs_union_region {a : Space} {X Y : Set Space}
    (bX : Bornology.IsBounded X) (mY : MeasurableSet Y) (bY : Bornology.IsBounded Y)
    (h : ∀ x ∈ X, ∀ y ∈ Y, ‖a‖ < ‖x - y‖) :
    cutPairs a (X ∪ Y) = cutPairs a X + cutPairs a Y := by
  have mY' := measurableSet_shift a mY
  have fX := volume_ne_top_of_isBounded (bX.union (isBounded_shift a bX))
  have fY := volume_ne_top_of_isBounded (bY.union (isBounded_shift a bY))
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

private theorem cutPairs_le_region {ε : ℝ} {X Y : Set Space} {R : Set (Fin 4 → ℝ)}
    (h : SameObservers (slice 0 X) (slice 0 Y ∪ R))
    (bX : Bornology.IsBounded X) (bY : Bornology.IsBounded Y) {a : Space} (ha : ‖a‖ ≤ ε) :
    ENNReal.ofReal (cutPairs a X) ≤ ENNReal.ofReal (cutPairs a Y) + 2 * volume (near ε R) := by
  have hYX := subset_of_sameObservers h
  have hof (Z : Set Space) (bZ : Bornology.IsBounded Z) :
      ENNReal.ofReal (cutPairs a Z) = volume (symmDiff Z ((· + a) '' Z)) :=
    ofReal_measureReal (measure_ne_top_of_subset symmDiff_subset_union
      (volume_ne_top_of_isBounded (bZ.union (isBounded_shift a bZ))))
  rw [hof X bX, hof Y bY]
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

private theorem cutPairs_eq_two_mul_sdiff {a : Space} {X : Set Space}
    (mX : MeasurableSet X) (bX : Bornology.IsBounded X) :
    cutPairs a X = 2 * volume.real (X \ ((· + a) '' X)) := by
  have mX' := measurableSet_shift a mX
  have fX := volume_ne_top_of_isBounded bX
  have fX' := volume_ne_top_of_isBounded (isBounded_shift a bX)
  have h1 := measureReal_inter_add_sdiff (μ := volume) (s := X) mX' fX
  have h2 := measureReal_inter_add_sdiff (μ := volume) (s := (· + a) '' X) mX fX'
  rw [inter_comm ((· + a) '' X) X, volume_real_shift] at h2
  rw [cutPairs, measureReal_symmDiff_eq mX mX' fX fX']
  linarith

private theorem cutPairs_eq_two_mul_sub_inter {a : Space} {X : Set Space}
    (mX : MeasurableSet X) (bX : Bornology.IsBounded X) :
    cutPairs a X = 2 * (volume.real X - volume.real (X ∩ ((· + a) '' X))) := by
  have mX' := measurableSet_shift a mX
  have fX := volume_ne_top_of_isBounded bX
  have h1 := measureReal_inter_add_sdiff (μ := volume) (s := X) mX' fX
  rw [cutPairs_eq_two_mul_sdiff mX bX]
  linarith

private theorem neighbourPairs_isRegionEntropy (ε : ℝ) : IsRegionEntropy (neighbourPairs ε) where
  nonneg X mX bX := Finset.sum_nonneg fun i _ => (cutPairs_isRegionEntropy _).nonneg X mX bX
  strongSubadditive X Y mX bX mY bY := by
    rw [neighbourPairs, neighbourPairs, neighbourPairs, neighbourPairs, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ =>
      (cutPairs_isRegionEntropy _).strongSubadditive X Y mX bX mY bY
  triangle X Y mX bX mY bY hd := by
    rw [neighbourPairs, neighbourPairs, neighbourPairs, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ => (cutPairs_isRegionEntropy _).triangle X Y mX bX mY bY hd
  shift a X mX bX := Finset.sum_congr rfl fun i _ => (cutPairs_isRegionEntropy _).shift a X mX bX

private theorem neighbourPairs_nullInsensitive (ε : ℝ) : NullInsensitive (neighbourPairs ε) :=
  fun X Y mX bX mY bY hXY => Finset.sum_congr rfl fun _ _ =>
    cutPairs_nullInsensitive _ X Y mX bX mY bY hXY

private theorem repairedAxisRegion_le {ε : ℝ} {A : Set (Fin 4 → ℝ)} {Y : Set Space}
    {R : Set (Fin 4 → ℝ)} (mY : MeasurableSet Y) (bY : Bornology.IsBounded Y)
    (h : SameObservers A (slice 0 Y ∪ R)) :
    repairedAxisRegion ε A ≤ ENNReal.ofReal (neighbourPairs ε Y) + 6 * volume (near ε R) :=
  iInf₂_le (f := fun (p : Set Space × Set (Fin 4 → ℝ)) _ =>
    ENNReal.ofReal (neighbourPairs ε p.1) + 6 * volume (near ε p.2)) (Y, R) ⟨mY, bY, h⟩

private theorem repairedAxisRegion_union_le (ε : ℝ) (A B : Set (Fin 4 → ℝ)) :
    repairedAxisRegion ε (A ∪ B) ≤ repairedAxisRegion ε A + repairedAxisRegion ε B := by
  have hE := neighbourPairs_isRegionEntropy ε
  conv_rhs => simp only [repairedAxisRegion, ENNReal.iInf_add, ENNReal.add_iInf]
  refine le_iInf₂ fun p hp => le_iInf₂ fun q hq => ?_
  have h1 : SameObservers (A ∪ B) (slice 0 (q.1 ∪ p.1) ∪ (q.2 ∪ p.2)) := fun e w hw => by
    rw [slice_zero_union]
    simp only [meets_union, hq.2.2 e w hw, hp.2.2 e w hw]
    tauto
  refine (repairedAxisRegion_le (hq.1.union hp.1) (hq.2.1.union hp.2.1) h1).trans ?_
  have h2 : ENNReal.ofReal (neighbourPairs ε (q.1 ∪ p.1)) ≤
      ENNReal.ofReal (neighbourPairs ε q.1) + ENNReal.ofReal (neighbourPairs ε p.1) := by
    rw [← ENNReal.ofReal_add (hE.nonneg _ hq.1 hq.2.1) (hE.nonneg _ hp.1 hp.2.1)]
    have h3 := hE.strongSubadditive _ _ hq.1 hq.2.1 hp.1 hp.2.1
    have h4 := hE.nonneg _ (hq.1.inter hp.1) (hq.2.1.subset inter_subset_left)
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have h3 : volume (near ε (q.2 ∪ p.2)) ≤ volume (near ε q.2) + volume (near ε p.2) := by
    rw [near_union]
    exact measure_union_le _ _
  calc _ ≤ ENNReal.ofReal (neighbourPairs ε q.1) + ENNReal.ofReal (neighbourPairs ε p.1) +
        6 * (volume (near ε q.2) + volume (near ε p.2)) := by gcongr
    _ = _ := by ring

private theorem repairedAxisRegion_congr {ε : ℝ} {A A' : Set (Fin 4 → ℝ)} (h : SameObservers A A') :
    repairedAxisRegion ε A = repairedAxisRegion ε A' := by
  have h1 : ∀ p : Set Space × Set (Fin 4 → ℝ),
      (MeasurableSet p.1 ∧ Bornology.IsBounded p.1 ∧ SameObservers A (slice 0 p.1 ∪ p.2)) ↔
        (MeasurableSet p.1 ∧ Bornology.IsBounded p.1 ∧ SameObservers A' (slice 0 p.1 ∪ p.2)) :=
    fun p => and_congr_right fun _ => and_congr_right fun _ =>
      ⟨fun hB e w hw => (h e w hw).symm.trans (hB e w hw),
        fun hB e w hw => (h e w hw).trans (hB e w hw)⟩
  simp only [repairedAxisRegion, h1]

private theorem isCellEntropyUpTo_repairedAxisRegion {ε : ℝ} (hε : 0 < ε) (Γ : ℝ) :
    IsCellEntropyUpTo (repairedAxisRegion ε) ε (ENNReal.ofReal (36 * ε ^ 3)) Γ where
  subadditive A B _ := repairedAxisRegion_union_le ε A B
  bending X τ v hv hτ hedge := repairedAxisRegion_congr (sameObservers_bend hv hτ hedge)
  cell_le i η _ a A hA := by
    refine (repairedAxisRegion_le (Y := ∅) (R := (· + a) '' (boostAlong i η '' A))
      MeasurableSet.empty Bornology.isBounded_empty fun e w _ => by simp [slice]).trans ?_
    have h0 : neighbourPairs ε ∅ = 0 := by simp [neighbourPairs, cutPairs]
    rw [h0, ENNReal.ofReal_zero, zero_add]
    refine (mul_le_mul_right (volume_near_cell_le hε i η a hA) 6).trans_eq ?_
    rw [show (6 : ℝ≥0∞) = ENNReal.ofReal 6 by simp, ← ENNReal.ofReal_mul (by norm_num)]
    congr 1
    ring

private theorem atRest_repairedAxisRegion {ε : ℝ} (hε : 0 < ε) {X : Set Space}
    (mX : MeasurableSet X) (bX : Bornology.IsBounded X) :
    atRest (repairedAxisRegion ε) X = neighbourPairs ε X := by
  have h0 := (neighbourPairs_isRegionEntropy ε).nonneg X mX bX
  have h1 : repairedAxisRegion ε (slice 0 X) = ENNReal.ofReal (neighbourPairs ε X) := by
    refine le_antisymm ?_ (le_iInf₂ fun p hp => ?_)
    · refine (repairedAxisRegion_le (R := ∅) mX bX fun e w _ => by simp).trans_eq ?_
      simp [near]
    · have hnn (Z : Set Space) (i : Fin 3) : 0 ≤ cutPairs (EuclideanSpace.single i ε) Z :=
        measureReal_nonneg
      rw [neighbourPairs, neighbourPairs, ENNReal.ofReal_sum_of_nonneg fun i _ => hnn X i,
        ENNReal.ofReal_sum_of_nonneg fun i _ => hnn p.1 i]
      have h2 (i : Fin 3) := cutPairs_le_region (ε := ε) hp.2.2 bX hp.2.1
        (a := EuclideanSpace.single i ε) (by simp [abs_of_pos hε])
      refine (Finset.sum_le_sum fun i _ => h2 i).trans_eq ?_
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, ← mul_assoc]
      norm_num
  rw [atRest, h1, ENNReal.toReal_ofReal h0]

private theorem integrableOn_cutPairs (ε : ℝ) {X : Set Space}
    (mX : MeasurableSet X) (bX : Bornology.IsBounded X) :
    IntegrableOn (fun v => cutPairs v X) (Metric.closedBall (0 : Space) ε) volume := by
  let E : Set (Space × Space) :=
    ((Prod.snd ⁻¹' X) \ ((fun p : Space × Space => p.2 - p.1) ⁻¹' X)) ∪
    (((fun p : Space × Space => p.2 - p.1) ⁻¹' X) \ (Prod.snd ⁻¹' X))
  have mE : MeasurableSet E := by
    have m1 : MeasurableSet (Prod.snd ⁻¹' X : Set (Space × Space)) := continuous_snd.measurable mX
    have m2 : MeasurableSet ((fun p : Space × Space => p.2 - p.1) ⁻¹' X) :=
      (continuous_snd.sub continuous_fst).measurable mX
    exact (m1.diff m2).union (m2.diff m1)
  have hsec (v : Space) : Prod.mk v ⁻¹' E = symmDiff X ((· + v) '' X) := by
    ext x
    simp only [E, mem_preimage, mem_union, Set.mem_sdiff, mem_symmDiff, image_add_right]
    rfl
  have hm : Measurable (fun v : Space => cutPairs v X) := by
    have h1 : (fun v : Space => cutPairs v X) = fun v => (volume (Prod.mk v ⁻¹' E)).toReal := by
      funext v
      rw [cutPairs, Measure.real, hsec v]
    rw [h1]
    exact (measurable_measure_prodMk_left mE).ennreal_toReal
  have hbd : ∀ v, ‖cutPairs v X‖ ≤ 2 * volume.real X := fun v => by
    rw [cutPairs_eq_two_mul_sdiff mX bX, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg zero_le_two measureReal_nonneg)]
    exact mul_le_mul_of_nonneg_left
      (measureReal_mono Set.sdiff_subset (volume_ne_top_of_isBounded bX)) zero_le_two
  have hfin : volume (Metric.closedBall (0 : Space) ε) < ⊤ :=
    Metric.isBounded_closedBall.measure_lt_top
  exact (integrableOn_const hfin.ne).mono' hm.aestronglyMeasurable
    (ae_of_all _ fun v => hbd v)

private theorem isoPairs_isRegionEntropy (ε : ℝ) : IsRegionEntropy (isoPairs ε) where
  nonneg X _ _ := setIntegral_nonneg measurableSet_closedBall fun v _ => measureReal_nonneg
  strongSubadditive X Y mX bX mY bY := by
    have i1 := integrableOn_cutPairs ε (mX.union mY) (bX.union bY)
    have i2 := integrableOn_cutPairs ε (mX.inter mY) (bX.subset inter_subset_left)
    have i3 := integrableOn_cutPairs ε mX bX
    have i4 := integrableOn_cutPairs ε mY bY
    rw [isoPairs, isoPairs, isoPairs, isoPairs, ← integral_add i1 i2, ← integral_add i3 i4]
    exact setIntegral_mono_on (i1.add i2) (i3.add i4) measurableSet_closedBall fun v _ =>
      (cutPairs_isRegionEntropy v).strongSubadditive X Y mX bX mY bY
  triangle X Y mX bX mY bY hd := by
    have i1 := integrableOn_cutPairs ε mX bX
    have i2 := integrableOn_cutPairs ε (mX.union mY) (bX.union bY)
    have i3 := integrableOn_cutPairs ε mY bY
    rw [isoPairs, isoPairs, isoPairs, ← integral_add i2 i3]
    exact setIntegral_mono_on i1 (i2.add i3) measurableSet_closedBall fun v _ =>
      (cutPairs_isRegionEntropy v).triangle X Y mX bX mY bY hd
  shift a X mX bX := by
    refine setIntegral_congr_fun measurableSet_closedBall fun v _ => ?_
    exact (cutPairs_isRegionEntropy v).shift a X mX bX

private theorem isoPairs_rotationInvariant (ε : ℝ) : RotationInvariant (isoPairs ε) :=
  fun R X _ _ => by
    have hball : R.symm ⁻¹' Metric.closedBall (0 : Space) ε = Metric.closedBall (0 : Space) ε := by
      ext v
      simp [Metric.mem_closedBall, dist_zero_right]
    have h1 : isoPairs ε (R '' X) =
        ∫ v in R.symm ⁻¹' Metric.closedBall (0 : Space) ε, cutPairs (R.symm v) X := by
      rw [hball, isoPairs]
      exact setIntegral_congr_fun measurableSet_closedBall fun v _ => cutPairs_image_iso R v X
    rw [h1]
    exact R.symm.measurePreserving.setIntegral_preimage_emb
      R.symm.toHomeomorph.isOpenEmbedding.measurableEmbedding
      (fun v => cutPairs v X) (Metric.closedBall (0 : Space) ε)

private theorem isoPairs_nullInsensitive (ε : ℝ) : NullInsensitive (isoPairs ε) :=
  fun X Y mX bX mY bY hXY => setIntegral_congr_fun measurableSet_closedBall fun v _ =>
    cutPairs_nullInsensitive v X Y mX bX mY bY hXY

private theorem isoPairs_shareFadesAcross (ε : ℝ) :
    ShareFadesAcross (isoPairs ε) ε 0 := fun L i u v u' v' _ _ hgap _ => by
  have hb := slab_mem_blocks L i
  have h1 := integrableOn_cutPairs ε (measurableSet_of_mem_blocks (hb u v))
    (isBounded_of_mem_blocks (hb u v))
  have h2 := integrableOn_cutPairs ε (measurableSet_of_mem_blocks (hb u' v'))
    (isBounded_of_mem_blocks (hb u' v'))
  have h3 : isoPairs ε (slab L i (Ico u v) ∪ slab L i (Ico u' v')) =
      isoPairs ε (slab L i (Ico u v)) + isoPairs ε (slab L i (Ico u' v')) := by
    rw [isoPairs, isoPairs, isoPairs, ← integral_add h1 h2]
    refine setIntegral_congr_fun measurableSet_closedBall fun w hw => ?_
    rw [Metric.mem_closedBall, dist_zero_right] at hw
    exact cutPairs_union_region (isBounded_of_mem_blocks (hb u v))
      (measurableSet_of_mem_blocks (hb u' v')) (isBounded_of_mem_blocks (hb u' v'))
      fun x hx y hy => hw.trans_lt (hgap.trans_lt (gap_lt_norm hx hy))
  rw [shared, slab_union, h3]
  simp

private theorem repairedIso_le {ε : ℝ} {A : Set (Fin 4 → ℝ)} {Y : Set Space}
    {R : Set (Fin 4 → ℝ)} (mY : MeasurableSet Y) (bY : Bornology.IsBounded Y)
    (h : SameObservers A (slice 0 Y ∪ R)) :
    repairedIso ε A ≤ ENNReal.ofReal (isoPairs ε Y) +
      2 * volume (Metric.closedBall (0 : Space) ε) * volume (near ε R) :=
  iInf₂_le (f := fun (p : Set Space × Set (Fin 4 → ℝ)) _ =>
    ENNReal.ofReal (isoPairs ε p.1) +
      2 * volume (Metric.closedBall (0 : Space) ε) * volume (near ε p.2)) (Y, R) ⟨mY, bY, h⟩

private theorem repairedIso_union_le (ε : ℝ) (A B : Set (Fin 4 → ℝ)) :
    repairedIso ε (A ∪ B) ≤ repairedIso ε A + repairedIso ε B := by
  have hE := isoPairs_isRegionEntropy ε
  conv_rhs => simp only [repairedIso, ENNReal.iInf_add, ENNReal.add_iInf]
  refine le_iInf₂ fun p hp => le_iInf₂ fun q hq => ?_
  have h1 : SameObservers (A ∪ B) (slice 0 (q.1 ∪ p.1) ∪ (q.2 ∪ p.2)) := fun e w hw => by
    rw [slice_zero_union]
    simp only [meets_union, hq.2.2 e w hw, hp.2.2 e w hw]
    tauto
  refine (repairedIso_le (hq.1.union hp.1) (hq.2.1.union hp.2.1) h1).trans ?_
  have h2 : ENNReal.ofReal (isoPairs ε (q.1 ∪ p.1)) ≤
      ENNReal.ofReal (isoPairs ε q.1) + ENNReal.ofReal (isoPairs ε p.1) := by
    rw [← ENNReal.ofReal_add (hE.nonneg _ hq.1 hq.2.1) (hE.nonneg _ hp.1 hp.2.1)]
    have h3 := hE.strongSubadditive _ _ hq.1 hq.2.1 hp.1 hp.2.1
    have h4 := hE.nonneg _ (hq.1.inter hp.1) (hq.2.1.subset inter_subset_left)
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have h3 : volume (near ε (q.2 ∪ p.2)) ≤ volume (near ε q.2) + volume (near ε p.2) := by
    rw [near_union]
    exact measure_union_le _ _
  calc _ ≤ ENNReal.ofReal (isoPairs ε q.1) + ENNReal.ofReal (isoPairs ε p.1) +
        2 * volume (Metric.closedBall (0 : Space) ε) *
          (volume (near ε q.2) + volume (near ε p.2)) := by gcongr
    _ = _ := by ring

private theorem repairedIso_congr {ε : ℝ} {A A' : Set (Fin 4 → ℝ)} (h : SameObservers A A') :
    repairedIso ε A = repairedIso ε A' := by
  have h1 : ∀ p : Set Space × Set (Fin 4 → ℝ),
      (MeasurableSet p.1 ∧ Bornology.IsBounded p.1 ∧ SameObservers A (slice 0 p.1 ∪ p.2)) ↔
        (MeasurableSet p.1 ∧ Bornology.IsBounded p.1 ∧ SameObservers A' (slice 0 p.1 ∪ p.2)) :=
    fun p => and_congr_right fun _ => and_congr_right fun _ =>
      ⟨fun hB e w hw => (h e w hw).symm.trans (hB e w hw),
        fun hB e w hw => (h e w hw).trans (hB e w hw)⟩
  simp only [repairedIso, h1]

private theorem isCellEntropyUpTo_repairedIso {ε : ℝ} (hε : 0 < ε) (Γ : ℝ) :
    IsCellEntropyUpTo (repairedIso ε) ε
      (2 * volume (Metric.closedBall (0 : Space) ε) * ENNReal.ofReal (6 * ε ^ 3)) Γ where
  subadditive A B _ := repairedIso_union_le ε A B
  bending X τ v hv hτ hedge := repairedIso_congr (sameObservers_bend hv hτ hedge)
  cell_le i η _ a A hA := by
    refine (repairedIso_le (Y := ∅) (R := (· + a) '' (boostAlong i η '' A))
      MeasurableSet.empty Bornology.isBounded_empty fun e w _ => by simp [slice]).trans ?_
    have h0 : isoPairs ε ∅ = 0 := by simp [isoPairs, cutPairs]
    rw [h0, ENNReal.ofReal_zero, zero_add]
    gcongr
    exact volume_near_cell_le hε i η a hA

private theorem atRest_repairedIso (ε : ℝ) {X : Set Space}
    (mX : MeasurableSet X) (bX : Bornology.IsBounded X) :
    atRest (repairedIso ε) X = isoPairs ε X := by
  have h0 := (isoPairs_isRegionEntropy ε).nonneg X mX bX
  have h1 : repairedIso ε (slice 0 X) = ENNReal.ofReal (isoPairs ε X) := by
    refine le_antisymm ?_ (le_iInf₂ fun p hp => ?_)
    · refine (repairedIso_le (R := ∅) mX bX fun e w _ => by simp).trans_eq ?_
      simp [near]
    · have iX := integrableOn_cutPairs ε mX bX
      have iY := integrableOn_cutPairs ε hp.1 hp.2.1
      rw [isoPairs, isoPairs,
        ofReal_integral_eq_lintegral_ofReal iX (ae_of_all _ fun _ => measureReal_nonneg),
        ofReal_integral_eq_lintegral_ofReal iY (ae_of_all _ fun _ => measureReal_nonneg)]
      have hmono : ∫⁻ v in Metric.closedBall (0 : Space) ε, ENNReal.ofReal (cutPairs v X) ≤
          ∫⁻ v in Metric.closedBall (0 : Space) ε,
            (ENNReal.ofReal (cutPairs v p.1) + 2 * volume (near ε p.2)) := by
        refine setLIntegral_mono' measurableSet_closedBall fun v hv => ?_
        rw [Metric.mem_closedBall, dist_zero_right] at hv
        exact cutPairs_le_region hp.2.2 bX hp.2.1 hv
      refine hmono.trans ?_
      rw [lintegral_add_right _ measurable_const, setLIntegral_const]
      refine le_of_eq ?_
      ring
  rw [atRest, h1, ENNReal.toReal_ofReal h0]

private theorem isoPairs_box_one_pos {ε : ℝ} (hε : 0 < ε) : 0 < isoPairs ε (box 1) := by
  set r := min (ε / 2) (1 / 4) with hr
  have hr0 : 0 < r := lt_min (by linarith) (by norm_num)
  have hrε : r ≤ ε / 2 := min_le_left _ _
  have hr4 : r ≤ 1 / 4 := min_le_right _ _
  let K : Set Space := cuboid (fun _ => r / 2) (fun _ => r)
  have hKsub : K ⊆ Metric.closedBall (0 : Space) ε := fun v hv => by
    rw [Metric.mem_closedBall, dist_zero_right]
    have hsq : ‖v‖ ^ 2 ≤ ε ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      have hc (j : Fin 3) : ‖v j‖ ^ 2 ≤ r ^ 2 := by
        have hj := hv j
        rw [Real.norm_eq_abs, abs_of_nonneg (by linarith)]
        exact sq_le_sq' (by linarith) hj.2.le
      nlinarith [hc 0, hc 1, hc 2, sq_nonneg r, sq_nonneg ε]
    exact (sq_le_sq₀ (norm_nonneg v) hε.le).mp hsq
  have hmb1 : MeasurableSet (box 1) := measurableSet_cuboid 0 1
  have hbb1 : Bornology.IsBounded (box 1) := isBounded_cuboid 0 1
  have hKcut : ∀ v ∈ K, (r / 2) * (1 - r) ^ 2 ≤ cutPairs v (box 1) := fun v hv => by
    rw [cutPairs_eq_two_mul_sdiff hmb1 hbb1]
    let D : Set Space := cuboid ![0, r, r] ![r / 2, 1, 1]
    have hDsub : D ⊆ box 1 \ ((· + v) '' box 1) := fun x hx => by
      refine ⟨fun j => ?_, ?_⟩
      · fin_cases j
        · simp only [Fin.zero_eta, Pi.zero_apply, Pi.one_apply]
          have hx0 := hx 0
          simp only [Matrix.cons_val_zero] at hx0
          exact ⟨hx0.1, by linarith [hx0.2]⟩
        · simp only [Fin.mk_one, Pi.zero_apply, Pi.one_apply]
          have hx1 := hx 1
          simp only [Matrix.cons_val_one, Matrix.cons_val_zero] at hx1
          exact ⟨by linarith [hx1.1], hx1.2⟩
        · simp only [Fin.reduceFinMk, Pi.zero_apply, Pi.one_apply]
          have hx2 := hx 2
          simp only [Matrix.cons_val] at hx2
          exact ⟨by linarith [hx2.1], hx2.2⟩
      · rintro ⟨y, hy, hyx⟩
        have h0 := congrFun (congrArg WithLp.ofLp hyx) 0
        have hy0 := (hy 0).1
        have hv0 := (hv 0).1
        have hx0 := (hx 0).2
        simp only [PiLp.add_apply, Pi.zero_apply] at h0 hy0
        simp only [Matrix.cons_val_zero] at hx0
        linarith
    have hDvol : volume.real D = (r / 2) * (1 - r) ^ 2 := by
      rw [volume_real_cuboid, Fin.prod_univ_three]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, sub_zero,
        max_eq_left (by linarith : 0 ≤ r / 2), max_eq_left (by linarith : 0 ≤ 1 - r)]
      ring
    have hle := measureReal_mono hDsub (volume_ne_top_of_isBounded (hbb1.subset Set.sdiff_subset))
    rw [hDvol] at hle
    have hpos : 0 ≤ (r / 2) * (1 - r) ^ 2 := by positivity
    linarith
  have hKvol : 0 < volume.real K := by
    rw [volume_real_cuboid, Fin.prod_univ_three]
    simp only [show r - r / 2 = r / 2 by ring, max_eq_left (by linarith : 0 ≤ r / 2)]
    positivity
  have hle1 : ∫ v in K, cutPairs v (box 1) ≤ isoPairs ε (box 1) :=
    setIntegral_mono_set (integrableOn_cutPairs ε (measurableSet_cuboid 0 1) (isBounded_cuboid 0 1))
      (ae_of_all _ fun _ => measureReal_nonneg) (Eventually.of_forall hKsub)
  have hle2 : ((r / 2) * (1 - r) ^ 2) * volume.real K ≤ ∫ v in K, cutPairs v (box 1) := by
    have hconst : ∫ _ in K, ((r / 2) * (1 - r) ^ 2 : ℝ) =
        ((r / 2) * (1 - r) ^ 2) * volume.real K := by
      rw [setIntegral_const, smul_eq_mul, mul_comm]
    rw [← hconst]
    exact setIntegral_mono_on
      (integrableOn_const (volume_ne_top_of_isBounded (isBounded_cuboid _ _)))
      ((integrableOn_cutPairs ε (measurableSet_cuboid 0 1) (isBounded_cuboid 0 1)).mono_set hKsub)
      (measurableSet_cuboid _ _) hKcut
  have hpos : 0 < ((r / 2) * (1 - r) ^ 2) * volume.real K := by
    have : 0 < 1 - r := by linarith
    positivity
  linarith


theorem axis_rules_fail_on_slanted_bodies {ε : ℝ} (hε : 0 < ε) :
    ∃ (S : Set (Fin 4 → ℝ) → ℝ≥0∞) (S₀ : ℝ≥0∞), S₀ ≠ ⊤ ∧
      (∀ Γ, IsCellEntropyUpTo S ε S₀ Γ) ∧ IsRegionEntropy (atRest S) ∧
      NullInsensitive (atRest S) ∧ ShareFadesAcross (atRest S) ε 0 ∧
      SameInAllDirections (atRest S) ∧ HasBlockSurfaceFactor (atRest S) ε ∧
      ¬ RotationInvariant (atRest S) ∧
      Tendsto (perSquare (atRest S) rotatedUnitCube) atTop (𝓝 ((2 + 4 * √2) * ε)) ∧
      ε * wallArea 1 < (2 + 4 * √2) * ε ∧
      Tendsto (perSquare (atRest S) (triPrism 1 1 1)) atTop (𝓝 (5 * ε)) ∧
      ε * triPrismWallArea 1 1 1 < 5 * ε := by
  have h1 : ∀ {X : Set Space}, MeasurableSet X → Bornology.IsBounded X →
      atRest (repairedAxisRegion ε) X = neighbourPairs ε X := fun mX bX =>
    atRest_repairedAxisRegion hε mX bX
  have hsqrt2_gt : (1 : ℝ) < √2 := by
    have hsq : (1 : ℝ) ^ 2 < √(2 : ℝ) ^ 2 := by rw [Real.sq_sqrt zero_le_two]; norm_num
    exact (sq_lt_sq₀ zero_le_one (Real.sqrt_nonneg 2)).mp hsq
  have hsqrt2_lt : √(2 : ℝ) < 2 := by
    have hsq : √(2 : ℝ) ^ 2 < (2 : ℝ) ^ 2 := by rw [Real.sq_sqrt zero_le_two]; norm_num
    exact (sq_lt_sq₀ (Real.sqrt_nonneg 2) zero_le_two).mp hsq
  have hrotCube : ∀ t : ℝ, ε ≤ t →
      neighbourPairs ε (grown t rotatedUnitCube) = (2 + 4 * √2) * ε * t ^ 2 - 2 * ε ^ 2 * t := by
    intro t ht
    have ht0 : 0 < t := hε.trans_le ht
    have h2pos : 0 < √(2 : ℝ) := by positivity
    have h2sq : √(2 : ℝ) ^ 2 = 2 := Real.sq_sqrt zero_le_two
    have hdiv : ε / √2 ≤ t := le_trans (div_le_self hε.le hsqrt2_gt.le) ht
    have hgrow : grown t rotatedUnitCube = rot45 '' box (fun _ => t) := by
      rw [rotatedUnitCube, grown_image_iso, grown_box ht0]
      congr 2
      ext j
      simp
    have mbt : MeasurableSet (box (fun _ => t)) := measurableSet_cuboid 0 (fun _ => t)
    have bbt : Bornology.IsBounded (box (fun _ => t)) := isBounded_cuboid 0 (fun _ => t)
    have hvolbt : volume.real (box (fun _ => t)) = t ^ 3 := by
      rw [volume_real_box (fun _ => ht0.le)]
      ring
    have hv0 : rot45.symm (EuclideanSpace.single 0 ε) =
        WithLp.toLp 2 ![ε / √2, -ε / √2, 0] := by
      ext j
      change rot45InvFun (EuclideanSpace.single 0 ε) j = _
      fin_cases j <;> simp [rot45InvFun, neg_div]
    have hv1 : rot45.symm (EuclideanSpace.single 1 ε) =
        WithLp.toLp 2 ![ε / √2, ε / √2, 0] := by
      ext j
      change rot45InvFun (EuclideanSpace.single 1 ε) j = _
      fin_cases j <;> simp [rot45InvFun]
    have hv2 : rot45.symm (EuclideanSpace.single 2 ε) =
        WithLp.toLp 2 ![0, 0, ε] := by
      ext j
      change rot45InvFun (EuclideanSpace.single 2 ε) j = _
      fin_cases j <;> simp [rot45InvFun]
    have hc0 : cutPairs (rot45.symm (EuclideanSpace.single 0 ε)) (box (fun _ => t)) =
        2 * √2 * ε * t ^ 2 - ε ^ 2 * t := by
      rw [hv0, cutPairs_eq_two_mul_sub_inter mbt bbt, hvolbt]
      have hint : box (fun _ => t) ∩ ((· + (WithLp.toLp 2 ![ε / √2, -ε / √2, 0] : Space)) ''
          box (fun _ => t)) = cuboid ![ε / √2, 0, 0] ![t, t - ε / √2, t] := by
        ext x
        rw [mem_inter_iff, image_add_right, mem_preimage]
        constructor
        · rintro ⟨hx, hx'⟩ j
          have h0 := hx 0; have h1' := hx 1; have h2' := hx 2
          have k0 := hx' 0; have k1 := hx' 1; have k2 := hx' 2
          simp only [Pi.zero_apply, PiLp.add_apply, PiLp.neg_apply, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val, neg_div, neg_neg] at h0 h1' h2' k0 k1 k2
          fin_cases j
          · simp only [Fin.zero_eta, Matrix.cons_val_zero]
            exact ⟨by linarith, h0.2⟩
          · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
            exact ⟨h1'.1, by linarith⟩
          · simp only [Fin.reduceFinMk, Matrix.cons_val]
            exact h2'
        · intro hx
          have h0 := hx 0; have h1' := hx 1; have h2' := hx 2
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h0 h1' h2'
          refine ⟨fun j => ?_, fun j => ?_⟩
          · fin_cases j
            · simp only [Fin.zero_eta, Pi.zero_apply]
              exact ⟨by linarith [div_nonneg hε.le h2pos.le], h0.2⟩
            · simp only [Fin.mk_one, Pi.zero_apply]
              exact ⟨h1'.1, by linarith [div_nonneg hε.le h2pos.le]⟩
            · simp only [Fin.reduceFinMk, Pi.zero_apply]
              exact h2'
          · fin_cases j
            · simp only [Fin.zero_eta, Pi.zero_apply, PiLp.add_apply, PiLp.neg_apply,
                Matrix.cons_val_zero]
              exact ⟨by linarith, by linarith [div_nonneg hε.le h2pos.le]⟩
            · simp only [Fin.mk_one, Pi.zero_apply, PiLp.add_apply, PiLp.neg_apply,
                Matrix.cons_val_one, Matrix.cons_val_zero, neg_div, neg_neg]
              exact ⟨by linarith [div_nonneg hε.le h2pos.le], by linarith⟩
            · simp only [Fin.reduceFinMk, Pi.zero_apply, PiLp.add_apply, PiLp.neg_apply,
                Matrix.cons_val]
              exact ⟨by linarith, by linarith⟩
      rw [hint, volume_real_cuboid, Fin.prod_univ_three]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, sub_zero,
        max_eq_left (by linarith : 0 ≤ t - ε / √2), max_eq_left ht0.le]
      field_simp [h2pos.ne']
      ring_nf
      rw [show √(2 : ℝ) ^ 3 = √2 ^ 2 * √2 by ring, h2sq]
      ring
    have hc1 : cutPairs (rot45.symm (EuclideanSpace.single 1 ε)) (box (fun _ => t)) =
        2 * √2 * ε * t ^ 2 - ε ^ 2 * t := by
      rw [hv1, cutPairs_eq_two_mul_sub_inter mbt bbt, hvolbt]
      have hint : box (fun _ => t) ∩ ((· + (WithLp.toLp 2 ![ε / √2, ε / √2, 0] : Space)) ''
          box (fun _ => t)) = cuboid ![ε / √2, ε / √2, 0] ![t, t, t] := by
        ext x
        rw [mem_inter_iff, image_add_right, mem_preimage]
        constructor
        · rintro ⟨hx, hx'⟩ j
          have h0 := hx 0; have h1' := hx 1; have h2' := hx 2
          have k0 := hx' 0; have k1 := hx' 1; have k2 := hx' 2
          simp only [Pi.zero_apply, PiLp.add_apply, PiLp.neg_apply, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val] at h0 h1' h2' k0 k1 k2
          fin_cases j
          · simp only [Fin.zero_eta, Matrix.cons_val_zero]
            exact ⟨by linarith, h0.2⟩
          · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
            exact ⟨by linarith, h1'.2⟩
          · simp only [Fin.reduceFinMk, Matrix.cons_val]
            exact h2'
        · intro hx
          have h0 := hx 0; have h1' := hx 1; have h2' := hx 2
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h0 h1' h2'
          refine ⟨fun j => ?_, fun j => ?_⟩
          · fin_cases j
            · simp only [Fin.zero_eta, Pi.zero_apply]
              exact ⟨by linarith [div_nonneg hε.le h2pos.le], h0.2⟩
            · simp only [Fin.mk_one, Pi.zero_apply]
              exact ⟨by linarith [div_nonneg hε.le h2pos.le], h1'.2⟩
            · simp only [Fin.reduceFinMk, Pi.zero_apply]
              exact h2'
          · fin_cases j
            · simp only [Fin.zero_eta, Pi.zero_apply, PiLp.add_apply, PiLp.neg_apply,
                Matrix.cons_val_zero]
              exact ⟨by linarith, by linarith [div_nonneg hε.le h2pos.le]⟩
            · simp only [Fin.mk_one, Pi.zero_apply, PiLp.add_apply, PiLp.neg_apply,
                Matrix.cons_val_one, Matrix.cons_val_zero]
              exact ⟨by linarith, by linarith [div_nonneg hε.le h2pos.le]⟩
            · simp only [Fin.reduceFinMk, Pi.zero_apply, PiLp.add_apply, PiLp.neg_apply,
                Matrix.cons_val]
              exact ⟨by linarith, by linarith⟩
      rw [hint, volume_real_cuboid, Fin.prod_univ_three]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, sub_zero,
        max_eq_left (by linarith : 0 ≤ t - ε / √2), max_eq_left ht0.le]
      field_simp [h2pos.ne']
      ring_nf
      rw [show √(2 : ℝ) ^ 3 = √2 ^ 2 * √2 by ring, h2sq]
      ring
    have hc2 : cutPairs (rot45.symm (EuclideanSpace.single 2 ε)) (box (fun _ => t)) =
        2 * ε * t ^ 2 := by
      rw [hv2, cutPairs_eq_two_mul_sub_inter mbt bbt, hvolbt]
      have hint : box (fun _ => t) ∩ ((· + (WithLp.toLp 2 ![0, 0, ε] : Space)) ''
          box (fun _ => t)) = cuboid ![0, 0, ε] ![t, t, t] := by
        ext x
        rw [mem_inter_iff, image_add_right, mem_preimage]
        constructor
        · rintro ⟨hx, hx'⟩ j
          have h0 := hx 0; have h1' := hx 1; have h2' := hx 2
          have k0 := hx' 0; have k1 := hx' 1; have k2 := hx' 2
          simp only [Pi.zero_apply, PiLp.add_apply, PiLp.neg_apply, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val] at h0 h1' h2' k0 k1 k2
          fin_cases j
          · simp only [Fin.zero_eta, Matrix.cons_val_zero]
            exact h0
          · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
            exact h1'
          · simp only [Fin.reduceFinMk, Matrix.cons_val]
            exact ⟨by linarith, h2'.2⟩
        · intro hx
          have h0 := hx 0; have h1' := hx 1; have h2' := hx 2
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h0 h1' h2'
          refine ⟨fun j => ?_, fun j => ?_⟩
          · fin_cases j
            · simp only [Fin.zero_eta, Pi.zero_apply]
              exact h0
            · simp only [Fin.mk_one, Pi.zero_apply]
              exact h1'
            · simp only [Fin.reduceFinMk, Pi.zero_apply]
              exact ⟨by linarith, h2'.2⟩
          · fin_cases j
            · simp only [Fin.zero_eta, Pi.zero_apply, PiLp.add_apply, PiLp.neg_apply,
                Matrix.cons_val_zero]
              exact ⟨by linarith, by linarith⟩
            · simp only [Fin.mk_one, Pi.zero_apply, PiLp.add_apply, PiLp.neg_apply,
                Matrix.cons_val_one, Matrix.cons_val_zero]
              exact ⟨by linarith, by linarith⟩
            · simp only [Fin.reduceFinMk, Pi.zero_apply, PiLp.add_apply, PiLp.neg_apply,
                Matrix.cons_val]
              exact ⟨by linarith, by linarith⟩
      rw [hint, volume_real_cuboid, Fin.prod_univ_three]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, sub_zero,
        max_eq_left ht0.le, max_eq_left (by linarith : 0 ≤ t - ε)]
      ring
    rw [hgrow, neighbourPairs, Fin.sum_univ_three, cutPairs_image_iso, cutPairs_image_iso,
      cutPairs_image_iso, hc0, hc1, hc2]
    ring
  have htenCube : Tendsto (perSquare (atRest (repairedAxisRegion ε)) rotatedUnitCube) atTop
      (𝓝 ((2 + 4 * √2) * ε)) := by
    have hlim : Tendsto (fun t : ℝ => (2 + 4 * √2) * ε - 2 * ε ^ 2 * t⁻¹) atTop
        (𝓝 ((2 + 4 * √2) * ε - 2 * ε ^ 2 * 0)) :=
      tendsto_const_nhds.sub (tendsto_inv_atTop_zero.const_mul _)
    rw [mul_zero, sub_zero] at hlim
    refine hlim.congr' ?_
    filter_upwards [eventually_ge_atTop ε] with t ht
    have ht0 : 0 < t := hε.trans_le ht
    have mrc : MeasurableSet (grown t rotatedUnitCube) :=
      measurableSet_grown ht0 (measurableSet_image_iso rot45 (measurableSet_cuboid 0 1))
    have brc : Bornology.IsBounded (grown t rotatedUnitCube) :=
      isBounded_grown t (isBounded_image_iso rot45 (isBounded_cuboid 0 1))
    rw [perSquare, h1 mrc brc, hrotCube t ht]
    field_simp
  have htenTri : Tendsto (perSquare (atRest (repairedAxisRegion ε)) (triPrism 1 1 1)) atTop
      (𝓝 (5 * ε)) := by
    have hlo : Tendsto (fun t : ℝ => 5 * ε - 4 * ε ^ 2 * t⁻¹) atTop (𝓝 (5 * ε - 4 * ε ^ 2 * 0)) :=
      tendsto_const_nhds.sub (tendsto_inv_atTop_zero.const_mul _)
    rw [mul_zero, sub_zero] at hlo
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds ?_ ?_
    all_goals
      filter_upwards [eventually_ge_atTop (2 * ε)] with t ht
      have ht0 : 0 < t := by linarith
      have hgt : grown t (triPrism 1 1 1) = triPrism t t t := by
        ext x
        constructor
        · rintro ⟨y, ⟨k0, k1, k2, k3, k4⟩, rfl⟩
          refine ⟨mul_nonneg ht0.le k0, mul_nonneg ht0.le k1, ?_, mul_nonneg ht0.le k3, ?_⟩
          · simp only [PiLp.smul_apply, smul_eq_mul]
            nlinarith [pow_pos ht0 2]
          · simp only [PiLp.smul_apply, smul_eq_mul]
            nlinarith
        · rintro ⟨k0, k1, k2, k3, k4⟩
          refine ⟨t⁻¹ • x, ⟨?_, ?_, ?_, ?_, ?_⟩, smul_inv_smul₀ ht0.ne' x⟩
          · simp only [PiLp.smul_apply, smul_eq_mul]
            exact mul_nonneg (inv_nonneg.mpr ht0.le) k0
          · simp only [PiLp.smul_apply, smul_eq_mul]
            exact mul_nonneg (inv_nonneg.mpr ht0.le) k1
          · simp only [PiLp.smul_apply, smul_eq_mul, one_mul]
            have hmul := mul_lt_mul_of_pos_left k2 (inv_pos.mpr (pow_pos ht0 2))
            have e1 : (t ^ 2)⁻¹ * (t * x 0 + t * x 1) = t⁻¹ * x 0 + t⁻¹ * x 1 := by field_simp
            have e2 : (t ^ 2)⁻¹ * (t * t) = 1 := by field_simp
            linarith
          · simp only [PiLp.smul_apply, smul_eq_mul]
            exact mul_nonneg (inv_nonneg.mpr ht0.le) k3
          · simp only [PiLp.smul_apply, smul_eq_mul]
            exact (inv_mul_lt_iff₀ ht0).mpr (by simpa using k4)
      have mT := measurableSet_triPrism t t t
      have bT : Bornology.IsBounded (triPrism t t t) := isBounded_triPrism ht0 ht0
      have hc0lo : 2 * ε * (t - ε) * t ≤ cutPairs (EuclideanSpace.single 0 ε) (triPrism t t t) := by
        rw [cutPairs_eq_two_mul_sdiff mT bT]
        have hsub : cuboid ![0, 0, 0] ![ε, t - ε, t] ⊆
            triPrism t t t \ ((· + (EuclideanSpace.single 0 ε : Space)) '' triPrism t t t) := by
          intro x hx
          have hx0 := hx 0; have hx1 := hx 1; have hx2 := hx 2
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hx0 hx1 hx2
          refine ⟨⟨hx0.1, hx1.1, by nlinarith, hx2.1, hx2.2⟩, ?_⟩
          rintro ⟨y, hy, hyx⟩
          have e0 := congrFun (congrArg WithLp.ofLp hyx) 0
          simp only [PiLp.add_apply, PiLp.single_apply, ite_true] at e0
          linarith [hy.1, hx0.2]
        have hvol := measureReal_mono hsub (volume_ne_top_of_isBounded (bT.subset Set.sdiff_subset))
        rw [volume_real_cuboid, Fin.prod_univ_three] at hvol
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, sub_zero,
          max_eq_left hε.le, max_eq_left (by linarith : 0 ≤ t - ε), max_eq_left ht0.le] at hvol
        linarith
      have hc0hi : cutPairs (EuclideanSpace.single 0 ε) (triPrism t t t) ≤ 2 * ε * t ^ 2 := by
        rw [cutPairs_eq_two_mul_sdiff mT bT]
        have hsub : triPrism t t t \ ((· + (EuclideanSpace.single 0 ε : Space)) '' triPrism t t t) ⊆
            cuboid ![0, 0, 0] ![ε, t, t] := by
          rintro x ⟨hx, hx'⟩ j
          have hxB := triPrism_subset_box ht0 ht0 hx
          have h0 := hxB 0; have h1' := hxB 1; have h2' := hxB 2
          simp only [Pi.zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
            at h0 h1' h2'
          have hxe : x 0 < ε := by
            by_contra! hge
            refine hx' ⟨x - EuclideanSpace.single 0 ε, ⟨?_, ?_, ?_, ?_, ?_⟩, by simp⟩
            · simp only [PiLp.sub_apply, PiLp.single_apply, ite_true]
              linarith
            · simp [hx.2.1]
            · simp only [PiLp.sub_apply, PiLp.single_apply, ite_true,
                show (1 : Fin 3) ≠ 0 by decide, ite_false, sub_zero]
              nlinarith [hx.2.2.1]
            · simp [hx.2.2.2.1]
            · simp [hx.2.2.2.2]
          fin_cases j
          · simp only [Fin.zero_eta, Matrix.cons_val_zero]
            exact ⟨h0.1, hxe⟩
          · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
            exact h1'
          · simp only [Fin.reduceFinMk, Matrix.cons_val]
            exact h2'
        have hvol := measureReal_mono hsub (volume_ne_top_of_isBounded (isBounded_cuboid _ _))
        rw [volume_real_cuboid, Fin.prod_univ_three] at hvol
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, sub_zero,
          max_eq_left hε.le, max_eq_left ht0.le] at hvol
        nlinarith
      have hc1lo : 2 * ε * (t - ε) * t ≤ cutPairs (EuclideanSpace.single 1 ε) (triPrism t t t) := by
        rw [cutPairs_eq_two_mul_sdiff mT bT]
        have hsub : cuboid ![0, 0, 0] ![t - ε, ε, t] ⊆
            triPrism t t t \ ((· + (EuclideanSpace.single 1 ε : Space)) '' triPrism t t t) := by
          intro x hx
          have hx0 := hx 0; have hx1 := hx 1; have hx2 := hx 2
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hx0 hx1 hx2
          refine ⟨⟨hx0.1, hx1.1, by nlinarith, hx2.1, hx2.2⟩, ?_⟩
          rintro ⟨y, hy, hyx⟩
          have e1 := congrFun (congrArg WithLp.ofLp hyx) 1
          simp only [PiLp.add_apply, PiLp.single_apply, ite_true] at e1
          linarith [hy.2.1, hx1.2]
        have hvol := measureReal_mono hsub (volume_ne_top_of_isBounded (bT.subset Set.sdiff_subset))
        rw [volume_real_cuboid, Fin.prod_univ_three] at hvol
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, sub_zero,
          max_eq_left hε.le, max_eq_left (by linarith : 0 ≤ t - ε), max_eq_left ht0.le] at hvol
        linarith
      have hc1hi : cutPairs (EuclideanSpace.single 1 ε) (triPrism t t t) ≤ 2 * ε * t ^ 2 := by
        rw [cutPairs_eq_two_mul_sdiff mT bT]
        have hsub : triPrism t t t \ ((· + (EuclideanSpace.single 1 ε : Space)) '' triPrism t t t) ⊆
            cuboid ![0, 0, 0] ![t, ε, t] := by
          rintro x ⟨hx, hx'⟩ j
          have hxB := triPrism_subset_box ht0 ht0 hx
          have h0 := hxB 0; have h1' := hxB 1; have h2' := hxB 2
          simp only [Pi.zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
            at h0 h1' h2'
          have hxe : x 1 < ε := by
            by_contra! hge
            refine hx' ⟨x - EuclideanSpace.single 1 ε, ⟨?_, ?_, ?_, ?_, ?_⟩, by simp⟩
            · simp [hx.1]
            · simp only [PiLp.sub_apply, PiLp.single_apply, ite_true]
              linarith
            · simp only [PiLp.sub_apply, PiLp.single_apply, ite_true,
                show (0 : Fin 3) ≠ 1 by decide, ite_false, sub_zero]
              nlinarith [hx.2.2.1]
            · simp [hx.2.2.2.1]
            · simp [hx.2.2.2.2]
          fin_cases j
          · simp only [Fin.zero_eta, Matrix.cons_val_zero]
            exact h0
          · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
            exact ⟨h1'.1, hxe⟩
          · simp only [Fin.reduceFinMk, Matrix.cons_val]
            exact h2'
        have hvol := measureReal_mono hsub (volume_ne_top_of_isBounded (isBounded_cuboid _ _))
        rw [volume_real_cuboid, Fin.prod_univ_three] at hvol
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, sub_zero,
          max_eq_left hε.le, max_eq_left ht0.le] at hvol
        nlinarith
      have hc2 : cutPairs (EuclideanSpace.single 2 ε) (triPrism t t t) = ε * t ^ 2 := by
        rw [cutPairs_eq_two_mul_sdiff mT bT]
        have hsdiff : triPrism t t t \
            ((· + (EuclideanSpace.single 2 ε : Space)) '' triPrism t t t) =
            triPrism t t ε := by
          ext x
          rw [Set.mem_sdiff]
          constructor
          · rintro ⟨hx, hx'⟩
            refine ⟨hx.1, hx.2.1, hx.2.2.1, hx.2.2.2.1, ?_⟩
            by_contra! hge
            refine hx' ⟨x - EuclideanSpace.single 2 ε, ⟨?_, ?_, ?_, ?_, ?_⟩, by simp⟩
            · simp [hx.1]
            · simp [hx.2.1]
            · simp only [PiLp.sub_apply, PiLp.single_apply,
                show (0 : Fin 3) ≠ 2 by decide, show (1 : Fin 3) ≠ 2 by decide, ite_false, sub_zero]
              exact hx.2.2.1
            · simp only [PiLp.sub_apply, PiLp.single_apply, ite_true]
              linarith
            · simp only [PiLp.sub_apply, PiLp.single_apply, ite_true]
              linarith [hx.2.2.2.2]
          · rintro ⟨k0, k1, k2, k3, k4⟩
            refine ⟨⟨k0, k1, k2, k3, by linarith⟩, ?_⟩
            rintro ⟨y, hy, hyx⟩
            have e2 := congrFun (congrArg WithLp.ofLp hyx) 2
            simp only [PiLp.add_apply, PiLp.single_apply, ite_true] at e2
            linarith [hy.2.2.2.1]
        have hvolTri : 2 * volume.real (triPrism t t ε) = ε * t ^ 2 := by
          let B' : Set Space := box ![t, t, ε]
          let p' : Space := WithLp.toLp 2 ![t, t, 0]
          let T' : Set Space := (· + p') '' (rot180 '' triPrism t t ε)
          have hvolT' : volume.real T' = volume.real (triPrism t t ε) := by
            rw [show T' = (· + p') '' (rot180 '' triPrism t t ε) from rfl,
              volume_real_shift, volume_real_iso]
          have hBvol : volume.real B' = ε * t ^ 2 := by
            rw [show B' = box ![t, t, ε] from rfl, volume_real_box (fun j => by
              fin_cases j <;> simp [ht0.le, hε.le])]
            simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
            ring
          have hsymm : symmDiff (B' \ triPrism t t ε) T' ⊆
              {x : Space | x 0 = 0} ∪ {x : Space | x 0 = t} ∪
              {x : Space | x 1 = 0} ∪ {x : Space | x 1 = t} ∪
              {x : Space | t * x 0 + t * x 1 = t * t} := by
            intro x hx
            rw [mem_symmDiff] at hx
            simp only [mem_union, mem_ofPred_eq]
            rcases hx with ⟨⟨hxb, hxnt⟩, hxnt'⟩ | ⟨⟨_, ⟨y, hy, rfl⟩, rfl⟩, hxnb⟩
            · have hx0 := hxb 0; have hx1 := hxb 1; have hx2 := hxb 2
              simp only [Pi.zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
                at hx0 hx1 hx2
              have hge : t * t ≤ t * x 0 + t * x 1 := by
                by_contra! hlt
                exact hxnt ⟨hx0.1, hx1.1, hlt, hx2.1, hx2.2⟩
              right
              by_contra hne
              have hgt' : t * t < t * x 0 + t * x 1 := lt_of_le_of_ne hge (Ne.symm hne)
              let y : Space := WithLp.toLp 2 ![t - x 0, t - x 1, x 2]
              refine hxnt' ⟨rot180 y, ⟨y, ⟨by simp [y]; linarith, by simp [y]; linarith, ?_,
                by simpa [y] using hx2.1, by simpa [y] using hx2.2⟩, rfl⟩, ?_⟩
              · simp only [y, Matrix.cons_val_zero, Matrix.cons_val_one]
                linarith
              · ext j; fin_cases j <;> simp [rot180, p', y]
            · have e0 : (rot180 y + p') 0 = t - y 0 := by simp [rot180, p']; ring
              have e1 : (rot180 y + p') 1 = t - y 1 := by simp [rot180, p']; ring
              have e2 : (rot180 y + p') 2 = y 2 := by simp [rot180, p']
              by_cases hy0 : y 0 = 0
              · exact Or.inl (Or.inl (Or.inl (Or.inr (by rw [e0, hy0, sub_zero]))))
              · by_cases hy1 : y 1 = 0
                · exact Or.inl (Or.inr (by rw [e1, hy1, sub_zero]))
                · exfalso
                  have hy0p : 0 < y 0 := lt_of_le_of_ne hy.1 (Ne.symm hy0)
                  have hy1p : 0 < y 1 := lt_of_le_of_ne hy.2.1 (Ne.symm hy1)
                  have hyB := triPrism_subset_box ht0 ht0 hy
                  have hb0 := hyB 0; have hb1 := hyB 1
                  simp only [Pi.zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at hb0 hb1
                  refine hxnb ⟨fun j => ?_, fun h => ?_⟩
                  · fin_cases j
                    · simp only [Fin.zero_eta, Pi.zero_apply, Matrix.cons_val_zero, e0]
                      exact ⟨by linarith, by linarith⟩
                    · simp only [Fin.mk_one, Pi.zero_apply, Matrix.cons_val_one,
                        Matrix.cons_val_zero, e1]
                      exact ⟨by linarith, by linarith⟩
                    · simp only [Fin.reduceFinMk, Pi.zero_apply, Matrix.cons_val, e2]
                      exact ⟨hy.2.2.2.1, hy.2.2.2.2⟩
                  · obtain ⟨_, _, hlt, _, _⟩ := h
                    change t * (rot180 y + p') 0 + t * (rot180 y + p') 1 < t * t at hlt
                    rw [e0, e1] at hlt
                    linarith [hy.2.2.1]
          have hcpos : 0 < √(t ^ 2 + t ^ 2) := Real.sqrt_pos.mpr (by positivity)
          have hzero : volume (symmDiff (B' \ triPrism t t ε) T') = 0 :=
            measure_mono_null hsymm (measure_union_null (measure_union_null (measure_union_null
              (measure_union_null (volume_coord_eq_zero 0 0) (volume_coord_eq_zero 0 t))
              (volume_coord_eq_zero 1 0)) (volume_coord_eq_zero 1 t))
              (volume_slanted_plane_zero hcpos))
          have hvoldiff : volume.real (B' \ triPrism t t ε) = volume.real T' := by
            have heq : volume (B' \ triPrism t t ε) = volume T' :=
              measure_congr (ae_eq_set.mpr ⟨measure_mono_null subset_union_left hzero,
                measure_mono_null subset_union_right hzero⟩)
            simp only [Measure.real, heq]
          have hadd := measureReal_inter_add_sdiff (μ := volume) (s := B')
            (measurableSet_triPrism t t ε)
            (volume_ne_top_of_isBounded (isBounded_cuboid 0 ![t, t, ε]))
          rw [inter_eq_right.mpr (triPrism_subset_box ht0 ht0), hvoldiff, hvolT', hBvol] at hadd
          linarith
        rw [hsdiff, hvolTri]
      rw [perSquare, h1 (measurableSet_grown ht0 (measurableSet_triPrism 1 1 1))
        (isBounded_grown t (isBounded_triPrism one_pos one_pos)), hgt,
        neighbourPairs, Fin.sum_univ_three]
    · rw [le_div_iff₀ (pow_pos ht0 2)]
      have e1 : (5 * ε - 4 * ε ^ 2 * t⁻¹) * t ^ 2 = 5 * ε * t ^ 2 - 4 * ε ^ 2 * t := by
        field_simp
      linarith
    · rw [div_le_iff₀ (pow_pos ht0 2)]
      linarith
  have hE := neighbourPairs_isRegionEntropy ε
  have hreg : IsRegionEntropy (atRest (repairedAxisRegion ε)) :=
    ⟨fun X mX bX => by rw [h1 mX bX]; exact hE.nonneg X mX bX,
     fun X Y mX bX mY bY => by
       rw [h1 mX bX, h1 mY bY, h1 (mX.union mY) (bX.union bY),
         h1 (mX.inter mY) (bX.subset inter_subset_left)]
       exact hE.strongSubadditive X Y mX bX mY bY,
     fun X Y mX bX mY bY hd => by
       rw [h1 mX bX, h1 mY bY, h1 (mX.union mY) (bX.union bY)]
       exact hE.triangle X Y mX bX mY bY hd,
     fun a X mX bX => by
       rw [h1 mX bX, h1 (measurableSet_shift a mX) (isBounded_shift a bX)]
       exact hE.shift a X mX bX⟩
  have hnull : NullInsensitive (atRest (repairedAxisRegion ε)) := fun X Y mX bX mY bY hXY => by
    rw [h1 mX bX, h1 mY bY]
    exact neighbourPairs_nullInsensitive ε X Y mX bX mY bY hXY
  have hshare : ShareFadesAcross (atRest (repairedAxisRegion ε)) ε 0 :=
    fun L i u v u' v' hL k1 k2 k3 => by
      have hb := slab_mem_blocks L i
      have h4 := neighbourPairs_shareFadesAcross hε L i u v u' v' hL k1 k2 k3
      rw [shared, slab_union] at h4 ⊢
      rwa [h1 (measurableSet_of_mem_blocks (hb u v)) (isBounded_of_mem_blocks (hb u v)),
        h1 (measurableSet_of_mem_blocks (hb u' v')) (isBounded_of_mem_blocks (hb u' v')),
        h1 (measurableSet_of_mem_blocks (union_mem_blocks (hb u v) (hb u' v')))
          (isBounded_of_mem_blocks (union_mem_blocks (hb u v) (hb u' v')))]
  have hturn : SameInAllDirections (atRest (repairedAxisRegion ε)) := fun L σ => by
    have m1 : MeasurableSet (box (L ∘ σ)) := measurableSet_cuboid 0 (L ∘ σ)
    have b1 : Bornology.IsBounded (box (L ∘ σ)) := isBounded_cuboid 0 (L ∘ σ)
    have m2 : MeasurableSet (box L) := measurableSet_cuboid 0 L
    have b2 : Bornology.IsBounded (box L) := isBounded_cuboid 0 L
    rw [h1 m1 b1, h1 m2 b2]
    exact neighbourPairs_sameInAllDirections hε L σ
  have hsf : HasSurfaceFactor (atRest (repairedAxisRegion ε)) ε := fun L hL => by
    refine (Asymptotics.isLittleO_zero _ _).congr' ?_ .rfl
    filter_upwards [eventually_le_smul hL ε] with t ht
    have m1 : MeasurableSet (box (t • L)) := measurableSet_cuboid 0 (t • L)
    have b1 : Bornology.IsBounded (box (t • L)) := isBounded_cuboid 0 (t • L)
    rw [h1 m1 b1]
    exact (sub_eq_zero.mpr (neighbourPairs_box hε ht)).symm
  have hblk : HasBlockSurfaceFactor (atRest (repairedAxisRegion ε)) ε :=
    block_has_surface_factor hreg.toIsBlockEntropy
      (wallBounded_atRest (isCellEntropyUpTo_repairedAxisRegion hε) hε ENNReal.ofReal_ne_top)
      (hshare.shareLittleAcross hreg.toIsBlockEntropy tendsto_const_nhds) hsf
  have hnotrot : ¬ RotationInvariant (atRest (repairedAxisRegion ε)) := fun hrot => by
    have hten1 : Tendsto (perSquare (atRest (repairedAxisRegion ε)) (box 1)) atTop (𝓝 (6 * ε)) := by
      have h2 := tendsto_div_sq_of_hasBlockSurfaceFactor hblk (X := box 1) (cuboid_mem_blocks 0 1)
      rw [blockWallArea_box (L := 1) (fun _ => one_pos)] at h2
      have h6 : ε * wallArea 1 = 6 * ε := by simp only [wallArea, Pi.one_apply]; ring
      rwa [h6] at h2
    have hcongr : perSquare (atRest (repairedAxisRegion ε)) rotatedUnitCube =ᶠ[atTop]
        perSquare (atRest (repairedAxisRegion ε)) (box 1) := by
      filter_upwards [eventually_gt_atTop 0] with t ht
      have mb1 : MeasurableSet (grown t (box 1)) :=
        measurableSet_grown ht (measurableSet_cuboid 0 1)
      have bb1 : Bornology.IsBounded (grown t (box 1)) := isBounded_grown t (isBounded_cuboid 0 1)
      rw [perSquare, perSquare, rotatedUnitCube, grown_image_iso, hrot rot45 _ mb1 bb1]
    have heq := tendsto_nhds_unique (htenCube.congr' hcongr) hten1
    nlinarith
  refine ⟨repairedAxisRegion ε, ENNReal.ofReal (36 * ε ^ 3), ENNReal.ofReal_ne_top,
    isCellEntropyUpTo_repairedAxisRegion hε, hreg, hnull, hshare, hturn, hblk, hnotrot,
    htenCube, ?_, htenTri, ?_⟩
  · simp only [wallArea, Pi.one_apply]
    nlinarith
  · simp only [triPrismWallArea]
    rw [show (1 : ℝ) ^ 2 + (1 : ℝ) ^ 2 = 2 by norm_num]
    nlinarith

theorem rotated_block_has_surface_factor {s : Set Space → ℝ} {σ : ℝ}
    (hs : IsRegionEntropy s) (hrot : RotationInvariant s) (hblk : HasBlockSurfaceFactor s σ)
    (R : Space ≃ₗᵢ[ℝ] Space) (v : Space) {X : Set Space} (hX : X ∈ blocks) :
    (fun t : ℝ => s (grown t ((· + v) '' (R '' X))) - σ * blockWallArea (grown t X)) =o[atTop]
      fun t => t ^ 2 := by
  refine (hblk X hX).congr' ?_ .rfl
  filter_upwards [eventually_gt_atTop 0] with t ht
  have mX := measurableSet_of_mem_blocks (grown_mem_blocks ht hX)
  have bX := isBounded_of_mem_blocks (grown_mem_blocks ht hX)
  have h1 : grown t ((· + v) '' (R '' X)) = (· + t • v) '' (R '' grown t X) := by
    rw [grown_shift]
    congr 1
    ext x
    constructor
    · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
      exact ⟨t • y, ⟨y, hy, rfl⟩, R.map_smul t y⟩
    · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
      exact ⟨R y, ⟨y, hy, rfl⟩, (R.map_smul t y).symm⟩
  rw [h1, hs.shift _ _ ((R.image_eq_preimage_symm (grown t X)).symm ▸
      R.symm.continuous.measurable mX)
    ((Metric.isBounded_iff_subset_closedBall 0).mpr <| by
      obtain ⟨M, hM⟩ := (Metric.isBounded_iff_subset_closedBall 0).mp bX
      refine ⟨M, ?_⟩
      rintro _ ⟨y, hy, rfl⟩
      have h2 := hM hy
      rw [Metric.mem_closedBall, dist_zero_right] at h2 ⊢
      rwa [R.norm_map]),
    hrot R _ mX bX]


theorem triPrism_has_surface_factor_of_factor {s : Set Space → ℝ} {σ : ℝ}
    (hs : IsRegionEntropy s) (hrot : RotationInvariant s) (hnull : NullInsensitive s)
    (hσ : HasSurfaceFactor s σ) {a b h : ℝ} (ha : 0 < a) (hb : 0 < b) (hh : 0 < h)
    (R : Space ≃ₗᵢ[ℝ] Space) (v : Space) :
    (fun t : ℝ => s (grown t ((· + v) '' (R '' triPrism a b h))) -
      σ * triPrismWallArea (t * a) (t * b) (t * h)) =o[atTop] fun t => t ^ 2 := by
  have hσ0 : 0 ≤ σ := factor_nonneg hs.toIsBlockEntropy hσ
  set c := √(a ^ 2 + b ^ 2) with hcdef
  have hc : 0 < c := Real.sqrt_pos.mpr (by positivity)
  have hcsq : c ^ 2 = a ^ 2 + b ^ 2 := Real.sq_sqrt (by positivity)
  set d := a * b / c with hddef
  have hd : 0 < d := by positivity
  let T₁ : Set Space := triPrism a b h
  let B : Set Space := box ![a, b, h]
  let T₂ : Set Space := B \ T₁
  have mB : MeasurableSet B := measurableSet_cuboid 0 ![a, b, h]
  have bB : Bornology.IsBounded B := isBounded_cuboid 0 ![a, b, h]
  have mT₁ : MeasurableSet T₁ := triPrism_measurable a b h
  have bT₁ : Bornology.IsBounded T₁ := bB.subset (triPrism_sub_box ha hb)
  have mT₂ : MeasurableSet T₂ := mB.diff mT₁
  have bT₂ : Bornology.IsBounded T₂ := bB.subset Set.sdiff_subset
  have hdisjT : Disjoint T₁ T₂ := disjoint_sdiff_self_right
  have hunionT : T₁ ∪ T₂ = B := Set.union_sdiff_cancel (triPrism_sub_box ha hb)
  have hmg (t : ℝ) (ht : 0 < t) {X : Set Space} (mX : MeasurableSet X) :
      MeasurableSet (grown t X) := by
    have heq : grown t X = (fun x : Space => t⁻¹ • x) ⁻¹' X := by
      ext x
      constructor
      · rintro ⟨y, hy, rfl⟩
        simpa [inv_smul_smul₀ ht.ne'] using hy
      · intro hx
        exact ⟨t⁻¹ • x, hx, smul_inv_smul₀ ht.ne' x⟩
    rw [heq]
    exact (continuous_const_smul t⁻¹).measurable mX
  have hbg (t : ℝ) {X : Set Space} (bX : Bornology.IsBounded X) :
      Bornology.IsBounded (grown t X) := by
    obtain ⟨M, hM⟩ := (Metric.isBounded_iff_subset_closedBall 0).mp bX
    refine (Metric.isBounded_iff_subset_closedBall 0).mpr ⟨|t| * M, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    have h1 := hM hx
    rw [Metric.mem_closedBall, dist_zero_right] at h1 ⊢
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left h1 (abs_nonneg t)
  have hT₂eq : ∀ t : ℝ, 0 < t → s (grown t T₂) = s (grown t T₁) := fun t ht => by
    let p : Space := WithLp.toLp 2 ![t * a, t * b, 0]
    let T₁' : Set Space := (· + p) '' (rot180 '' grown t T₁)
    have hgt1 : grown t T₁ = triPrism (t * a) (t * b) (t * h) := by
      ext x
      constructor
      · rintro ⟨y, ⟨h0, h1, h2, h3, h4⟩, rfl⟩
        refine ⟨mul_nonneg ht.le h0, mul_nonneg ht.le h1, ?_, mul_nonneg ht.le h3,
          mul_lt_mul_of_pos_left h4 ht⟩
        have hmul : t ^ 2 * (b * y 0 + a * y 1) < t ^ 2 * (a * b) :=
          mul_lt_mul_of_pos_left h2 (pow_pos ht 2)
        simp only [PiLp.smul_apply, smul_eq_mul]
        linarith
      · intro ⟨h0, h1, h2, h3, h4⟩
        refine ⟨t⁻¹ • x, ⟨?_, ?_, ?_, ?_, ?_⟩, smul_inv_smul₀ ht.ne' x⟩
        · simp only [PiLp.smul_apply, smul_eq_mul]
          exact mul_nonneg (inv_nonneg.mpr ht.le) h0
        · simp only [PiLp.smul_apply, smul_eq_mul]
          exact mul_nonneg (inv_nonneg.mpr ht.le) h1
        · simp only [PiLp.smul_apply, smul_eq_mul]
          have hmul := mul_lt_mul_of_pos_left h2 (inv_pos.mpr (pow_pos ht 2))
          have e1 : (t ^ 2)⁻¹ * (t * b * x 0 + t * a * x 1) =
              b * (t⁻¹ * x 0) + a * (t⁻¹ * x 1) := by
            field_simp
          have e2 : (t ^ 2)⁻¹ * (t * a * (t * b)) = a * b := by field_simp
          linarith
        · simp only [PiLp.smul_apply, smul_eq_mul]
          exact mul_nonneg (inv_nonneg.mpr ht.le) h3
        · simp only [PiLp.smul_apply, smul_eq_mul]
          exact (inv_mul_lt_iff₀ ht).mpr h4
    have hgt2 : grown t T₂ = box ![t * a, t * b, t * h] \ triPrism (t * a) (t * b) (t * h) := by
      have hgb : grown t B = box ![t * a, t * b, t * h] := by
        rw [show B = box ![a, b, h] from rfl, grown_box ht]
        congr 1
        ext j
        fin_cases j <;> simp
      rw [← hgt1, ← hgb, show T₂ = B \ T₁ from rfl]
      exact Set.image_sdiff (fun _ _ h => smul_right_injective Space ht.ne' h) B T₁
    have hT₁'mem (x : Space) : x ∈ T₁' ↔
        x 0 ≤ t * a ∧ x 1 ≤ t * b ∧ t * a * (t * b) < t * b * x 0 + t * a * x 1 ∧
        0 ≤ x 2 ∧ x 2 < t * h := by
      constructor
      · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
        rw [hgt1] at hy
        obtain ⟨h0, h1, h2, h3, h4⟩ := hy
        have e0 : (rot180 y + p) 0 = t * a - y 0 := by
          simp [rot180, p]; ring
        have e1 : (rot180 y + p) 1 = t * b - y 1 := by
          simp [rot180, p]; ring
        have e2 : (rot180 y + p) 2 = y 2 := by simp [rot180, p]
        rw [e0, e1, e2]
        exact ⟨by linarith, by linarith, by linarith, h3, h4⟩
      · rintro ⟨h0, h1, h2, h3, h4⟩
        let y : Space := WithLp.toLp 2 ![t * a - x 0, t * b - x 1, x 2]
        have hy : y ∈ grown t T₁ := by
          rw [hgt1]
          refine ⟨by simp [y]; linarith, by simp [y]; linarith, ?_, by simpa [y] using h3,
            by simpa [y] using h4⟩
          simp only [y, Matrix.cons_val_zero, Matrix.cons_val_one]
          linarith
        refine ⟨rot180 y, ⟨y, hy, rfl⟩, ?_⟩
        ext j
        fin_cases j <;> simp [rot180, p, y]
    have hsymm : symmDiff (grown t T₂) T₁' ⊆
        {x : Space | x 0 = 0} ∪ {x : Space | x 0 = t * a} ∪
        {x : Space | x 1 = 0} ∪ {x : Space | x 1 = t * b} ∪
        {x : Space | b * x 0 + a * x 1 = t * a * b} := by
      intro x hx
      rw [mem_symmDiff, hgt2, hT₁'mem] at hx
      simp only [mem_union, mem_ofPred_eq]
      rcases hx with ⟨⟨hxb, hxnt⟩, hxnt'⟩ | ⟨hx', hxnt2⟩
      · have hx0 := hxb 0
        have hx1 := hxb 1
        have hx2 := hxb 2
        simp only [Pi.zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
          at hx0 hx1 hx2
        have hge : t * a * (t * b) ≤ t * b * x 0 + t * a * x 1 := by
          by_contra! hlt
          exact hxnt ⟨hx0.1, hx1.1, hlt, hx2.1, hx2.2⟩
        have heq : t * b * x 0 + t * a * x 1 = t * a * (t * b) := by
          by_contra hne
          exact hxnt' ⟨hx0.2.le, hx1.2.le, lt_of_le_of_ne hge (Ne.symm hne), hx2.1, hx2.2⟩
        right
        have : t * (b * x 0 + a * x 1) = t * (t * a * b) := by linarith
        exact mul_left_cancel₀ ht.ne' this
      · rcases hx' with ⟨h0, h1, h2, h3, h4⟩
        by_cases hx0 : x 0 = t * a
        · exact Or.inl (Or.inl (Or.inl (Or.inr hx0)))
        · by_cases hx1 : x 1 = t * b
          · exact Or.inl (Or.inr hx1)
          · exfalso
            have hx0lt : x 0 < t * a := lt_of_le_of_ne h0 hx0
            have hx1lt : x 1 < t * b := lt_of_le_of_ne h1 hx1
            have hx0pos : 0 ≤ x 0 := by nlinarith [mul_pos ht ha, mul_pos ht hb]
            have hx1pos : 0 ≤ x 1 := by nlinarith [mul_pos ht ha, mul_pos ht hb]
            refine hxnt2 ⟨fun j => ?_, fun h => ?_⟩
            · fin_cases j
              · simp only [Fin.zero_eta, Pi.zero_apply, Matrix.cons_val_zero]
                exact ⟨hx0pos, hx0lt⟩
              · simp only [Fin.mk_one, Pi.zero_apply, Matrix.cons_val_one, Matrix.cons_val_zero]
                exact ⟨hx1pos, hx1lt⟩
              · simp only [Fin.reduceFinMk, Pi.zero_apply, Matrix.cons_val]
                exact ⟨h3, h4⟩
            · obtain ⟨_, _, hlt, _, _⟩ := h
              linarith
    have hzero : volume (symmDiff (grown t T₂) T₁') = 0 :=
      measure_mono_null hsymm (measure_union_null (measure_union_null (measure_union_null
        (measure_union_null (volume_coord_eq_zero_aux 0 0) (volume_coord_eq_zero_aux 0 (t * a)))
        (volume_coord_eq_zero_aux 1 0)) (volume_coord_eq_zero_aux 1 (t * b)))
        (volume_slanted_plane_zero hc))
    have mrot : MeasurableSet (rot180 '' grown t T₁) := by
      rw [rot180.image_eq_preimage_symm]
      exact rot180.symm.continuous.measurable (hmg t ht mT₁)
    have brot : Bornology.IsBounded (rot180 '' grown t T₁) := by
      obtain ⟨M, hM⟩ := (Metric.isBounded_iff_subset_closedBall 0).mp (hbg t bT₁)
      refine (Metric.isBounded_iff_subset_closedBall 0).mpr ⟨M, ?_⟩
      rintro _ ⟨x, hx, rfl⟩
      have h1 := hM hx
      rw [Metric.mem_closedBall, dist_zero_right] at h1 ⊢
      rwa [rot180.norm_map]
    have mT₁' : MeasurableSet T₁' := by
      rw [show T₁' = (· + p) '' (rot180 '' grown t T₁) from rfl, image_add_right]
      exact measurable_add_const (-p) mrot
    have bT₁' : Bornology.IsBounded T₁' := by
      obtain ⟨M, hM⟩ := (Metric.isBounded_iff_subset_closedBall 0).mp brot
      refine (Metric.isBounded_iff_subset_closedBall 0).mpr ⟨M + ‖p‖, ?_⟩
      rintro _ ⟨x, hx, rfl⟩
      have h1 := hM hx
      rw [Metric.mem_closedBall, dist_zero_right] at h1 ⊢
      linarith [norm_add_le x p]
    rw [hnull (grown t T₂) T₁' (hmg t ht mT₂) (hbg t bT₂) mT₁' bT₁' hzero,
      hs.shift p _ mrot brot, hrot rot180 _ (hmg t ht mT₁) (hbg t bT₁)]
  let R_h := hypIso a b hc
  let p₀ : Space := WithLp.toLp 2 ![0, b, 0]
  have hPhi (x : Space) : R_h.symm (x - p₀) =
      WithLp.toLp 2 ![(b * x 0 + a * x 1 - a * b) / c, (a * x 0 - b * x 1 + b ^ 2) / c, x 2] := by
    ext j
    fin_cases j
    · change hypIso a b hc (x - p₀) 0 = (b * x 0 + a * x 1 - a * b) / c
      rw [hypIso_apply_zero, ← hcdef]
      simp only [PiLp.sub_apply, p₀, Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
    · change hypIso a b hc (x - p₀) 1 = (a * x 0 - b * x 1 + b ^ 2) / c
      rw [hypIso_apply_one, ← hcdef]
      simp only [PiLp.sub_apply, p₀, Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
    · change hypIso a b hc (x - p₀) 2 = x 2
      rw [hypIso_apply_two]
      simp [p₀]
  have hmemPhi (S : Set Space) (x : Space) :
      x ∈ (· + p₀) '' (R_h '' S) ↔ R_h.symm (x - p₀) ∈ S := by
    constructor
    · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
      simpa using hy
    · intro hx
      exact ⟨R_h (R_h.symm (x - p₀)), ⟨_, hx, rfl⟩, by simp⟩
  let Q₁ : Set Space := (· + p₀) '' (R_h '' cuboid ![-d, 0, 0] ![0, c, h])
  let Q₂ : Set Space := (· + p₀) '' (R_h '' cuboid ![0, 0, 0] ![d, c, h])
  have hQ₁sub : T₁ ⊆ Q₁ := fun x hx => by
    have hxb := triPrism_sub_box ha hb hx
    have hx0 := hxb 0
    have hx1 := hxb 1
    simp only [Pi.zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at hx0 hx1
    rcases hx with ⟨h0, h1, h2, h3, h4⟩
    rw [hmemPhi, hPhi]
    intro j
    fin_cases j
    · simp only [Fin.zero_eta, Matrix.cons_val_zero]
      constructor
      · rw [hddef, ← neg_div]
        exact div_le_div_of_nonneg_right (by nlinarith) hc.le
      · exact div_neg_of_neg_of_pos (by linarith) hc
    · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
      constructor
      · exact div_nonneg (by nlinarith) hc.le
      · rw [div_lt_iff₀ hc, ← sq, hcsq]
        nlinarith
    · simp only [Fin.reduceFinMk, Matrix.cons_val]
      exact ⟨h3, h4⟩
  have hQ₂sub : T₂ ⊆ Q₂ := fun x hx => by
    have hxb := hx.1
    have hx0 := hxb 0
    have hx1 := hxb 1
    have hx2 := hxb 2
    simp only [Pi.zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      at hx0 hx1 hx2
    have hge : a * b ≤ b * x 0 + a * x 1 := by
      by_contra! hlt
      exact hx.2 ⟨hx0.1, hx1.1, hlt, hx2.1, hx2.2⟩
    rw [hmemPhi, hPhi]
    intro j
    fin_cases j
    · simp only [Fin.zero_eta, Matrix.cons_val_zero]
      constructor
      · exact div_nonneg (by linarith) hc.le
      · rw [hddef]
        exact div_lt_div_of_pos_right (by nlinarith) hc
    · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
      constructor
      · exact div_nonneg (by nlinarith) hc.le
      · rw [div_lt_iff₀ hc, ← sq, hcsq]
        nlinarith
    · simp only [Fin.reduceFinMk, Matrix.cons_val]
      exact hx2
  have hQdisj : Disjoint Q₁ Q₂ := Set.disjoint_left.mpr fun x h1 h2 => by
    rw [hmemPhi] at h1 h2
    have k1 := (h1 0).2
    have k2 := (h2 0).1
    simp only [Matrix.cons_val_zero] at k1 k2
    linarith
  have hQunion : Q₁ ∪ Q₂ = (· + p₀) '' (R_h '' cuboid ![-d, 0, 0] ![d, c, h]) := by
    ext x
    rw [mem_union, hmemPhi, hmemPhi, hmemPhi]
    constructor
    · rintro (h1 | h2) j
      · fin_cases j
        · exact ⟨(h1 0).1, lt_trans (h1 0).2 hd⟩
        · exact h1 1
        · exact h1 2
      · fin_cases j
        · exact ⟨le_trans (neg_nonpos.mpr hd.le) (h2 0).1, (h2 0).2⟩
        · exact h2 1
        · exact h2 2
    · intro h1
      rcases lt_or_ge (R_h.symm (x - p₀) 0) 0 with hlt | hge
      · left
        intro j
        fin_cases j
        · exact ⟨(h1 0).1, hlt⟩
        · exact h1 1
        · exact h1 2
      · right
        intro j
        fin_cases j
        · exact ⟨hge, (h1 0).2⟩
        · exact h1 1
        · exact h1 2
  have hmb (lo hi : Fin 3 → ℝ) :
      MeasurableSet ((· + p₀) '' (R_h '' cuboid lo hi)) ∧
      Bornology.IsBounded ((· + p₀) '' (R_h '' cuboid lo hi)) := by
    have m1 : MeasurableSet (R_h '' cuboid lo hi) := by
      rw [R_h.image_eq_preimage_symm]
      exact R_h.symm.continuous.measurable (measurableSet_cuboid lo hi)
    have b1 : Bornology.IsBounded (R_h '' cuboid lo hi) := by
      obtain ⟨M, hM⟩ := (Metric.isBounded_iff_subset_closedBall 0).mp (isBounded_cuboid lo hi)
      refine (Metric.isBounded_iff_subset_closedBall 0).mpr ⟨M, ?_⟩
      rintro _ ⟨x, hx, rfl⟩
      have h2 := hM hx
      rw [Metric.mem_closedBall, dist_zero_right] at h2 ⊢
      rwa [R_h.norm_map]
    refine ⟨by rw [image_add_right]; exact measurable_add_const (-p₀) m1, ?_⟩
    obtain ⟨M, hM⟩ := (Metric.isBounded_iff_subset_closedBall 0).mp b1
    refine (Metric.isBounded_iff_subset_closedBall 0).mpr ⟨M + ‖p₀‖, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    have h2 := hM hx
    rw [Metric.mem_closedBall, dist_zero_right] at h2 ⊢
    linarith [norm_add_le x p₀]
  have htenB : Tendsto (perSquare s B) atTop (𝓝 (σ * wallArea ![a, b, h])) := by
    obtain ⟨f, hf, hfeq⟩ := exists_rate hσ (L := ![a, b, h]) fun j => by
      fin_cases j <;> simp [ha, hb, hh]
    refine hf.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with t ht
    rw [perSquare, show B = box ![a, b, h] from rfl, grown_box ht, hfeq t ht]
    field_simp
  have htenQ1 := tendsto_perSquare_rigid_box hs hrot hσ R_h p₀
    (lo := ![-d, 0, 0]) (hi := ![0, c, h]) fun j => by fin_cases j <;> simp [hd, hc, hh]
  have htenQ2 := tendsto_perSquare_rigid_box hs hrot hσ R_h p₀
    (lo := ![0, 0, 0]) (hi := ![d, c, h]) fun j => by fin_cases j <;> simp [hd, hc, hh]
  have htenQu := tendsto_perSquare_rigid_box hs hrot hσ R_h p₀
    (lo := ![-d, 0, 0]) (hi := ![d, c, h]) fun j => by fin_cases j <;> simp [hd, hc, hh]
  have htenUp : Tendsto (fun t => (perSquare s B t + (perSquare s Q₁ t + perSquare s Q₂ t -
      perSquare s (Q₁ ∪ Q₂) t)) / 2) atTop (𝓝 (σ * triPrismWallArea a b h)) := by
    have h1 := ((htenB.add ((htenQ1.add htenQ2).sub (hQunion ▸ htenQu))).div_const 2)
    refine h1.congr' (Eventually.of_forall fun _ => rfl) |>.trans_eq ?_
    congr 1
    simp only [wallArea, triPrismWallArea, Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    rw [← hcdef]
    ring
  have htenT₁ : Tendsto (perSquare s T₁) atTop (𝓝 (σ * triPrismWallArea a b h)) := by
    rw [Metric.tendsto_atTop]
    intro e he
    have hupEv := (Metric.tendsto_atTop.mp htenUp) e he
    obtain ⟨tUp, htUp⟩ := hupEv
    set ρ := min (1 / 4 : ℝ) (e / (2 * ((σ + 1) * c * h))) with hρdef
    have hρ0 : 0 < ρ := lt_min (by norm_num) (by positivity)
    have hρ4 : ρ ≤ 1 / 4 := min_le_left _ _
    have hρe : ρ * (σ * c * h) < e / 2 := by
      have h1 : ρ ≤ e / (2 * ((σ + 1) * c * h)) := min_le_right _ _
      have h2 := mul_le_mul_of_nonneg_right h1 (show 0 ≤ (σ + 1) * c * h by positivity)
      have h3 : e / (2 * ((σ + 1) * c * h)) * ((σ + 1) * c * h) = e / 2 := by
        field_simp
      have h4 : ρ * (σ * c * h) < ρ * ((σ + 1) * c * h) := by nlinarith [mul_pos hc hh]
      linarith
    set δ := min (ρ * a * c / b) (ρ * b * c / a) / 2 with hδdef
    have hδ0 : 0 < δ := by positivity
    have hδa : b * δ ≤ ρ * a * c := by
      have h1 : δ ≤ ρ * a * c / b := le_trans (by linarith) (min_le_left _ _)
      exact (le_div_iff₀ hb).mp h1 |> fun k => by linarith
    have hδb : a * δ ≤ ρ * b * c := by
      have h1 : δ ≤ ρ * b * c / a := le_trans (by linarith) (min_le_right _ _)
      exact (le_div_iff₀ ha).mp h1 |> fun k => by linarith
    let P₁ : Set Space := (· + p₀) '' (R_h '' cuboid ![-δ, ρ * c, 0] ![0, (1 - ρ) * c, h])
    let P₂ : Set Space := (· + p₀) '' (R_h '' cuboid ![0, ρ * c, 0] ![δ, (1 - ρ) * c, h])
    have hP₁sub : P₁ ⊆ T₁ := by
      rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
      have hy0 := hy 0
      have hy1 := hy 1
      have hy2 := hy 2
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hy0 hy1 hy2
      have ex0 : (R_h y + p₀) 0 = (b * y 0 + a * y 1) / c := by
        change hypIso a b hc y 0 + p₀ 0 = (b * y 0 + a * y 1) / c
        rw [hypIso_apply_zero, ← hcdef]
        simp [p₀]
      have ex1 : (R_h y + p₀) 1 = (b * c + a * y 0 - b * y 1) / c := by
        change hypIso a b hc y 1 + p₀ 1 = (b * c + a * y 0 - b * y 1) / c
        rw [hypIso_apply_one, ← hcdef]
        simp only [p₀, Matrix.cons_val_one, Matrix.cons_val_zero]
        field_simp [hc.ne']
        ring
      have ex2 : (R_h y + p₀) 2 = y 2 := by
        change hypIso a b hc y 2 + p₀ 2 = y 2
        rw [hypIso_apply_two]
        simp [p₀]
      refine ⟨?_, ?_, ?_, by rw [ex2]; exact hy2.1, by rw [ex2]; exact hy2.2⟩
      · rw [ex0]
        exact div_nonneg (by nlinarith) hc.le
      · rw [ex1]
        exact div_nonneg (by nlinarith) hc.le
      · rw [ex0, ex1]
        have hsum : b * ((b * y 0 + a * y 1) / c) + a * ((b * c + a * y 0 - b * y 1) / c) =
            a * b + c * y 0 := by
          field_simp [hc.ne']
          linear_combination -y 0 * hcsq
        rw [hsum]
        nlinarith
    have hP₂sub : P₂ ⊆ T₂ := by
      rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
      have hy0 := hy 0
      have hy1 := hy 1
      have hy2 := hy 2
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hy0 hy1 hy2
      have ex0 : (R_h y + p₀) 0 = (b * y 0 + a * y 1) / c := by
        change hypIso a b hc y 0 + p₀ 0 = (b * y 0 + a * y 1) / c
        rw [hypIso_apply_zero, ← hcdef]
        simp [p₀]
      have ex1 : (R_h y + p₀) 1 = (b * c + a * y 0 - b * y 1) / c := by
        change hypIso a b hc y 1 + p₀ 1 = (b * c + a * y 0 - b * y 1) / c
        rw [hypIso_apply_one, ← hcdef]
        simp only [p₀, Matrix.cons_val_one, Matrix.cons_val_zero]
        field_simp [hc.ne']
        ring
      have ex2 : (R_h y + p₀) 2 = y 2 := by
        change hypIso a b hc y 2 + p₀ 2 = y 2
        rw [hypIso_apply_two]
        simp [p₀]
      have hsum : b * ((b * y 0 + a * y 1) / c) + a * ((b * c + a * y 0 - b * y 1) / c) =
          a * b + c * y 0 := by
        field_simp [hc.ne']
        linear_combination -y 0 * hcsq
      refine ⟨fun j => ?_, fun h => ?_⟩
      · fin_cases j
        · simp only [Fin.zero_eta, Pi.zero_apply, Matrix.cons_val_zero, ex0]
          exact ⟨div_nonneg (by nlinarith) hc.le, (div_lt_iff₀ hc).mpr (by nlinarith)⟩
        · simp only [Fin.mk_one, Pi.zero_apply, Matrix.cons_val_one, Matrix.cons_val_zero, ex1]
          exact ⟨div_nonneg (by nlinarith) hc.le, (div_lt_iff₀ hc).mpr (by nlinarith)⟩
        · simp only [Fin.reduceFinMk, Pi.zero_apply, Matrix.cons_val, ex2]
          exact hy2
      · obtain ⟨_, _, hlt, _, _⟩ := h
        change b * (R_h y + p₀) 0 + a * (R_h y + p₀) 1 < a * b at hlt
        rw [ex0, ex1, hsum] at hlt
        nlinarith
    have hPunion : P₁ ∪ P₂ =
        (· + p₀) '' (R_h '' cuboid ![-δ, ρ * c, 0] ![δ, (1 - ρ) * c, h]) := by
      ext x
      rw [mem_union, hmemPhi, hmemPhi, hmemPhi]
      constructor
      · rintro (h1 | h2) j
        · fin_cases j
          · exact ⟨(h1 0).1, lt_trans (h1 0).2 hδ0⟩
          · exact h1 1
          · exact h1 2
        · fin_cases j
          · exact ⟨le_trans (neg_nonpos.mpr hδ0.le) (h2 0).1, (h2 0).2⟩
          · exact h2 1
          · exact h2 2
      · intro h1
        rcases lt_or_ge (R_h.symm (x - p₀) 0) 0 with hlt | hge
        · left
          intro j
          fin_cases j
          · exact ⟨(h1 0).1, hlt⟩
          · exact h1 1
          · exact h1 2
        · right
          intro j
          fin_cases j
          · exact ⟨hge, (h1 0).2⟩
          · exact h1 1
          · exact h1 2
    have htenP1 := tendsto_perSquare_rigid_box hs hrot hσ R_h p₀
      (lo := ![-δ, ρ * c, 0]) (hi := ![0, (1 - ρ) * c, h]) fun j => by
        fin_cases j
        · simp [hδ0]
        · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]; nlinarith
        · simp [hh]
    have htenP2 := tendsto_perSquare_rigid_box hs hrot hσ R_h p₀
      (lo := ![0, ρ * c, 0]) (hi := ![δ, (1 - ρ) * c, h]) fun j => by
        fin_cases j
        · simp [hδ0]
        · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]; nlinarith
        · simp [hh]
    have htenPu := tendsto_perSquare_rigid_box hs hrot hσ R_h p₀
      (lo := ![-δ, ρ * c, 0]) (hi := ![δ, (1 - ρ) * c, h]) fun j => by
        fin_cases j
        · simp; linarith
        · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]; nlinarith
        · simp [hh]
    have htenLo : Tendsto (fun t => (perSquare s B t + (perSquare s P₁ t + perSquare s P₂ t -
        perSquare s (P₁ ∪ P₂) t)) / 2) atTop
        (𝓝 (σ * triPrismWallArea a b h - 2 * ρ * (σ * c * h))) := by
      have h1 := ((htenB.add ((htenP1.add htenP2).sub (hPunion ▸ htenPu))).div_const 2)
      refine h1.congr' (Eventually.of_forall fun _ => rfl) |>.trans_eq ?_
      congr 1
      simp only [wallArea, triPrismWallArea, Pi.sub_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val]
      rw [← hcdef]
      ring
    obtain ⟨tLo, htLo⟩ := (Metric.tendsto_atTop.mp htenLo) (e / 2 - ρ * (σ * c * h)) (by linarith)
    refine ⟨max (max tUp tLo) 1, fun t ht => ?_⟩
    have ht0 : 0 < t := lt_of_lt_of_le one_pos (le_trans (le_max_right _ _) ht)
    have htU : tUp ≤ t := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) ht
    have htL : tLo ≤ t := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) ht
    have h1 := htUp t htU
    have h2 := htLo t htL
    rw [Real.dist_eq, abs_lt] at h1 h2 ⊢
    have hmonoU := shared_mono_region hs (hmg t ht0 mT₁) (hbg t bT₁)
      (hmg t ht0 (hmb ![-d, 0, 0] ![0, c, h]).1) (hbg t (hmb ![-d, 0, 0] ![0, c, h]).2)
      (hmg t ht0 mT₂) (hbg t bT₂)
      (hmg t ht0 (hmb ![0, 0, 0] ![d, c, h]).1) (hbg t (hmb ![0, 0, 0] ![d, c, h]).2)
      (image_mono hQ₁sub) (image_mono hQ₂sub)
      (disjoint_image_of_injective (fun _ _ h => smul_right_injective Space ht0.ne' h) hQdisj)
    have hmonoL := shared_mono_region hs
      (hmg t ht0 (hmb ![-δ, ρ * c, 0] ![0, (1 - ρ) * c, h]).1)
      (hbg t (hmb ![-δ, ρ * c, 0] ![0, (1 - ρ) * c, h]).2)
      (hmg t ht0 mT₁) (hbg t bT₁)
      (hmg t ht0 (hmb ![0, ρ * c, 0] ![δ, (1 - ρ) * c, h]).1)
      (hbg t (hmb ![0, ρ * c, 0] ![δ, (1 - ρ) * c, h]).2)
      (hmg t ht0 mT₂) (hbg t bT₂)
      (image_mono hP₁sub) (image_mono hP₂sub)
      (disjoint_image_of_injective (fun _ _ h => smul_right_injective Space ht0.ne' h) hdisjT)
    rw [← grown_union, ← grown_union, hunionT, hT₂eq t ht0] at hmonoU
    rw [← grown_union, ← grown_union, hunionT, hT₂eq t ht0] at hmonoL
    have htsq : 0 < t ^ 2 := pow_pos ht0 2
    have hleU : perSquare s T₁ t ≤
        (perSquare s B t +
          (perSquare s Q₁ t + perSquare s Q₂ t - perSquare s (Q₁ ∪ Q₂) t)) / 2 := by
      simp only [perSquare]
      rw [← add_div, ← sub_div, ← add_div, div_div, div_le_div_iff₀ htsq (by positivity)]
      nlinarith
    have hleL : (perSquare s B t + (perSquare s P₁ t + perSquare s P₂ t -
        perSquare s (P₁ ∪ P₂) t)) / 2 ≤ perSquare s T₁ t := by
      simp only [perSquare]
      rw [← add_div, ← sub_div, ← add_div, div_div, div_le_div_iff₀ (by positivity) htsq]
      nlinarith
    constructor <;> linarith
  refine (isLittleO_iff_tendsto' ?_).mpr ?_
  · filter_upwards [eventually_gt_atTop 0] with t ht h0
    exact absurd h0 (pow_pos ht 2).ne'
  · have hsub := htenT₁.sub_const (σ * triPrismWallArea a b h)
    rw [sub_self] at hsub
    refine hsub.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with t ht
    have hrotEq : s (grown t ((· + v) '' (R '' T₁))) = s (grown t T₁) := by
      have h1 : grown t ((· + v) '' (R '' T₁)) = (· + t • v) '' (R '' grown t T₁) := by
        rw [grown_shift]
        congr 1
        ext x
        constructor
        · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
          exact ⟨t • y, ⟨y, hy, rfl⟩, R.map_smul t y⟩
        · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
          exact ⟨R y, ⟨y, hy, rfl⟩, (R.map_smul t y).symm⟩
      have m1 : MeasurableSet (R '' grown t T₁) := by
        rw [R.image_eq_preimage_symm]
        exact R.symm.continuous.measurable (hmg t ht mT₁)
      have b1 : Bornology.IsBounded (R '' grown t T₁) := by
        obtain ⟨M, hM⟩ := (Metric.isBounded_iff_subset_closedBall 0).mp (hbg t bT₁)
        refine (Metric.isBounded_iff_subset_closedBall 0).mpr ⟨M, ?_⟩
        rintro _ ⟨x, hx, rfl⟩
        have h2 := hM hx
        rw [Metric.mem_closedBall, dist_zero_right] at h2 ⊢
        rwa [R.norm_map]
      rw [h1, hs.shift _ _ m1 b1, hrot R _ (hmg t ht mT₁) (hbg t bT₁)]
    rw [perSquare, ← hrotEq, triPrismWallArea_smul ht.le a b h]
    field_simp
    ring

theorem entropy_has_triPrism_factor {S : Set (Fin 4 → ℝ) → ℝ≥0∞} {ε : ℝ} {S₀ : ℝ≥0∞} {η : ℝ → ℝ}
    (hε : 0 < ε) (hS₀ : S₀ ≠ ⊤) (hcell : ∀ Γ, IsCellEntropyUpTo S ε S₀ Γ)
    (hreg : IsRegionEntropy (atRest S)) (hrot : RotationInvariant (atRest S))
    (hnull : NullInsensitive (atRest S)) (hshare : ShareFadesAcross (atRest S) ε η)
    (hη : Tendsto η atTop (𝓝 0)) :
    ∃ σ, 0 ≤ σ ∧ σ ≤ 8 / ε ^ 2 * S₀.toReal ∧
      HasBlockSurfaceFactor (atRest S) σ ∧
      (0 < σ ↔ ∃ X ∈ blocks, 0 < atRest S X) ∧
      (∀ (R : Space ≃ₗᵢ[ℝ] Space) (v : Space), ∀ X ∈ blocks,
        (fun t : ℝ => atRest S (grown t ((· + v) '' (R '' X))) -
          σ * blockWallArea (grown t X)) =o[atTop] fun t => t ^ 2) ∧
      ∀ {a b h : ℝ}, 0 < a → 0 < b → 0 < h → ∀ (R : Space ≃ₗᵢ[ℝ] Space) (v : Space),
        (fun t : ℝ => atRest S (grown t ((· + v) '' (R '' triPrism a b h))) -
          σ * triPrismWallArea (t * a) (t * b) (t * h)) =o[atTop] fun t => t ^ 2 := by
  obtain ⟨σ, hσ0, hσle, hblk, hpos⟩ :=
    entropy_has_block_factor hε hS₀ hcell hreg.toIsBlockEntropy hshare hη hrot.toSameInAllDirections
  have hsf := hasSurfaceFactor_of_hasBlockSurfaceFactor hblk
  exact ⟨σ, hσ0, hσle, hblk, hpos,
    fun R v X hX => rotated_block_has_surface_factor hreg hrot hblk R v hX,
    fun ha hb hh R v => triPrism_has_surface_factor_of_factor hreg hrot hnull hsf ha hb hh R v⟩


theorem isotropic_witness_meets_all {ε : ℝ} (hε : 0 < ε) :
    ∃ (S : Set (Fin 4 → ℝ) → ℝ≥0∞) (S₀ : ℝ≥0∞), S₀ ≠ ⊤ ∧
      (∀ Γ, IsCellEntropyUpTo S ε S₀ Γ) ∧ IsRegionEntropy (atRest S) ∧
      RotationInvariant (atRest S) ∧ NullInsensitive (atRest S) ∧
      ShareFadesAcross (atRest S) ε 0 ∧ ∃ X ∈ blocks, 0 < atRest S X := by
  have hS₀ : 2 * volume (Metric.closedBall (0 : Space) ε) * ENNReal.ofReal (6 * ε ^ 3) ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofNat_ne_top
      Metric.isBounded_closedBall.measure_lt_top.ne) ENNReal.ofReal_ne_top
  have hat {X : Set Space} (mX : MeasurableSet X) (bX : Bornology.IsBounded X) :=
    atRest_repairedIso ε mX bX
  have hE := isoPairs_isRegionEntropy ε
  refine ⟨repairedIso ε, _, hS₀, isCellEntropyUpTo_repairedIso hε, ?_, ?_, ?_, ?_,
    box 1, cuboid_mem_blocks 0 1, ?_⟩
  · refine ⟨fun X mX bX => ?_, fun X Y mX bX mY bY => ?_, fun X Y mX bX mY bY hd => ?_,
      fun a X mX bX => ?_⟩
    · rw [hat mX bX]
      exact hE.nonneg X mX bX
    · rw [hat mX bX, hat mY bY, hat (mX.union mY) (bX.union bY),
        hat (mX.inter mY) (bX.subset inter_subset_left)]
      exact hE.strongSubadditive X Y mX bX mY bY
    · rw [hat mX bX, hat mY bY, hat (mX.union mY) (bX.union bY)]
      exact hE.triangle X Y mX bX mY bY hd
    · rw [hat mX bX, hat (measurableSet_shift a mX) (isBounded_shift a bX)]
      exact hE.shift a X mX bX
  · intro R X mX bX
    rw [hat mX bX, hat (measurableSet_image_iso R mX) (isBounded_image_iso R bX)]
    exact isoPairs_rotationInvariant ε R X mX bX
  · intro X Y mX bX mY bY hXY
    rw [hat mX bX, hat mY bY]
    exact isoPairs_nullInsensitive ε X Y mX bX mY bY hXY
  · intro L i u v u' v' hL h1 h2 h3
    have hb := slab_mem_blocks L i
    have h4 := isoPairs_shareFadesAcross ε L i u v u' v' hL h1 h2 h3
    rw [shared, slab_union] at h4 ⊢
    rwa [hat (measurableSet_of_mem_blocks (hb u v)) (isBounded_of_mem_blocks (hb u v)),
      hat (measurableSet_of_mem_blocks (hb u' v')) (isBounded_of_mem_blocks (hb u' v')),
      hat (measurableSet_of_mem_blocks (union_mem_blocks (hb u v) (hb u' v')))
        (isBounded_of_mem_blocks (union_mem_blocks (hb u v) (hb u' v')))]
  · have hmb1 : MeasurableSet (box 1) := measurableSet_cuboid 0 1
    have hbb1 : Bornology.IsBounded (box 1) := isBounded_cuboid 0 1
    rw [hat hmb1 hbb1]
    exact isoPairs_box_one_pos hε

assert_no_sorry isBounded_cuboid
assert_no_sorry isBounded_of_mem_blocks
assert_no_sorry IsRegionEntropy.toIsBlockEntropy
assert_no_sorry RotationInvariant.toSameInAllDirections
assert_no_sorry blockWallArea_empty
assert_no_sorry blockWallArea_box
assert_no_sorry blockWallArea_shift
assert_no_sorry triPrismWallArea_smul
assert_no_sorry blockWallArea_grown
assert_no_sorry blockWallArea_lBlock
assert_no_sorry hasSurfaceFactor_of_hasBlockSurfaceFactor
assert_no_sorry tendsto_div_sq_of_hasBlockSurfaceFactor
assert_no_sorry block_has_surface_factor
assert_no_sorry entropy_has_block_factor
assert_no_sorry repairedPairs_hasBlockSurfaceFactor
assert_no_sorry axis_rules_fail_on_slanted_bodies
assert_no_sorry rotated_block_has_surface_factor
assert_no_sorry triPrism_has_surface_factor_of_factor
assert_no_sorry entropy_has_triPrism_factor
assert_no_sorry isotropic_witness_meets_all

assert_pure_kernel isBounded_cuboid
assert_pure_kernel isBounded_of_mem_blocks
assert_pure_kernel IsRegionEntropy.toIsBlockEntropy
assert_pure_kernel RotationInvariant.toSameInAllDirections
assert_pure_kernel blockWallArea_empty
assert_pure_kernel blockWallArea_box
assert_pure_kernel blockWallArea_shift
assert_pure_kernel triPrismWallArea_smul
assert_pure_kernel blockWallArea_grown
assert_pure_kernel blockWallArea_lBlock
assert_pure_kernel hasSurfaceFactor_of_hasBlockSurfaceFactor
assert_pure_kernel tendsto_div_sq_of_hasBlockSurfaceFactor
assert_pure_kernel block_has_surface_factor
assert_pure_kernel entropy_has_block_factor
assert_pure_kernel repairedPairs_hasBlockSurfaceFactor
assert_pure_kernel axis_rules_fail_on_slanted_bodies
assert_pure_kernel rotated_block_has_surface_factor
assert_pure_kernel triPrism_has_surface_factor_of_factor
assert_pure_kernel entropy_has_triPrism_factor
assert_pure_kernel isotropic_witness_meets_all

assert_statement_coupled blockWallArea_grown [blockWallArea, grown, blocks]
assert_statement_coupled blockWallArea_lBlock [blockWallArea, lBlock]
assert_statement_coupled hasSurfaceFactor_of_hasBlockSurfaceFactor
  [HasBlockSurfaceFactor, HasSurfaceFactor]
assert_statement_coupled tendsto_div_sq_of_hasBlockSurfaceFactor
  [HasBlockSurfaceFactor, perSquare, blockWallArea, blocks]
assert_statement_coupled block_has_surface_factor
  [IsBlockEntropy, WallBounded, ShareLittleAcross, HasSurfaceFactor, HasBlockSurfaceFactor]
assert_statement_coupled entropy_has_block_factor
  [IsCellEntropyUpTo, IsBlockEntropy, ShareFadesAcross, SameInAllDirections, atRest,
    HasBlockSurfaceFactor, blocks]
assert_statement_coupled repairedPairs_hasBlockSurfaceFactor
  [repairedPairs, IsCellEntropyUpTo, IsBlockEntropy, ShareFadesAcross, SameInAllDirections,
    HasBlockSurfaceFactor, perSquare, lBlock]
assert_statement_coupled axis_rules_fail_on_slanted_bodies
  [IsCellEntropyUpTo, IsRegionEntropy, NullInsensitive, ShareFadesAcross, SameInAllDirections,
    HasBlockSurfaceFactor, RotationInvariant, perSquare, rotatedUnitCube, wallArea, triPrism,
    triPrismWallArea]
assert_statement_coupled rotated_block_has_surface_factor
  [IsRegionEntropy, RotationInvariant, HasBlockSurfaceFactor, grown, blockWallArea, blocks]
assert_statement_coupled triPrism_has_surface_factor_of_factor
  [IsRegionEntropy, RotationInvariant, NullInsensitive, HasSurfaceFactor, grown, triPrism,
    triPrismWallArea]
assert_statement_coupled entropy_has_triPrism_factor
  [IsCellEntropyUpTo, IsRegionEntropy, RotationInvariant, NullInsensitive, ShareFadesAcross, atRest,
    HasBlockSurfaceFactor, grown, triPrism, triPrismWallArea, blocks]
assert_statement_coupled isotropic_witness_meets_all
  [IsCellEntropyUpTo, IsRegionEntropy, RotationInvariant, NullInsensitive, ShareFadesAcross, atRest,
    blocks]

end PhysProof.Gravity.NonBoxSurfaceFactor
