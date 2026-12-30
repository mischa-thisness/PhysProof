import Mathlib.MeasureTheory.Integral.Prod
import PhysProof.Foundations.Metatheory.StatementCoupling
import PhysProof.Physics.Gravity.ZeroFactorExamples

/-! Surface Factor for Blocks and Slanted Prisms — Axis rules cover blocks, fail on slanted walls without rotation symmetry, and cover right triangular prisms under rotation and null invariance; flat space, round bodies open. -/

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

def BoundedOnBall (s : Set Space → ℝ) : Prop :=
  ∀ R : ℝ, 0 < R → ∃ M : ℝ, ∀ X : Set Space, MeasurableSet X → X ⊆ Metric.ball 0 R → s X ≤ M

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

theorem blockWallArea_grown {t : ℝ} (ht : 0 < t) {X : Set Space} (hX : X ∈ blocks) :
    blockWallArea (grown t X) = t ^ 2 * blockWallArea X := by
  sorry

theorem blockWallArea_lBlock : blockWallArea lBlock = 14 := by
  sorry

theorem hasSurfaceFactor_of_hasBlockSurfaceFactor {s : Set Space → ℝ} {σ : ℝ}
    (h : HasBlockSurfaceFactor s σ) : HasSurfaceFactor s σ := by
  sorry

theorem tendsto_div_sq_of_hasBlockSurfaceFactor {s : Set Space → ℝ} {σ : ℝ}
    (h : HasBlockSurfaceFactor s σ) {X : Set Space} (hX : X ∈ blocks) :
    Tendsto (fun t : ℝ => s (grown t X) / t ^ 2) atTop (𝓝 (σ * blockWallArea X)) := by
  sorry

theorem block_has_surface_factor {s : Set Space → ℝ} {ε C σ : ℝ}
    (hs : IsBlockEntropy s) (hw : WallBounded s ε C) (hl : ShareLittleAcross s)
    (hσ : HasSurfaceFactor s σ) : HasBlockSurfaceFactor s σ := by
  sorry

theorem entropy_has_block_factor {S : Set (Fin 4 → ℝ) → ℝ≥0∞} {ε : ℝ} {S₀ : ℝ≥0∞} {η : ℝ → ℝ}
    (hε : 0 < ε) (hS₀ : S₀ ≠ ⊤) (hcell : ∀ Γ, IsCellEntropyUpTo S ε S₀ Γ)
    (hquantum : IsBlockEntropy (atRest S)) (hshare : ShareFadesAcross (atRest S) ε η)
    (hη : Tendsto η atTop (𝓝 0)) (hturn : SameInAllDirections (atRest S)) :
    ∃ σ, 0 ≤ σ ∧ σ ≤ 8 / ε ^ 2 * S₀.toReal ∧ HasBlockSurfaceFactor (atRest S) σ ∧
      (0 < σ ↔ ∃ X ∈ blocks, 0 < atRest S X) := by
  sorry

theorem repairedPairs_hasBlockSurfaceFactor {ε : ℝ} (hε : 0 < ε) :
    ∃ S₀ : ℝ≥0∞, S₀ ≠ ⊤ ∧ (∀ Γ, IsCellEntropyUpTo (repairedPairs ε) ε S₀ Γ) ∧
      IsBlockEntropy (atRest (repairedPairs ε)) ∧
        ShareFadesAcross (atRest (repairedPairs ε)) ε 0 ∧
        SameInAllDirections (atRest (repairedPairs ε)) ∧
        HasBlockSurfaceFactor (atRest (repairedPairs ε)) ε ∧
        Tendsto (fun t : ℝ => atRest (repairedPairs ε) (grown t lBlock) / t ^ 2) atTop
          (𝓝 (14 * ε)) := by
  sorry

theorem axis_rules_fail_on_slanted_bodies {ε : ℝ} (hε : 0 < ε) :
    ∃ (S : Set (Fin 4 → ℝ) → ℝ≥0∞) (S₀ : ℝ≥0∞), S₀ ≠ ⊤ ∧
      (∀ Γ, IsCellEntropyUpTo S ε S₀ Γ) ∧ IsRegionEntropy (atRest S) ∧
      NullInsensitive (atRest S) ∧ ShareFadesAcross (atRest S) ε 0 ∧
      SameInAllDirections (atRest S) ∧ HasBlockSurfaceFactor (atRest S) ε ∧
      ¬ RotationInvariant (atRest S) ∧
      Tendsto (fun t : ℝ => atRest S (grown t rotatedUnitCube) / t ^ 2) atTop
        (𝓝 ((2 + 4 * √2) * ε)) ∧
      ε * wallArea 1 < (2 + 4 * √2) * ε ∧
      Tendsto (fun t : ℝ => atRest S (grown t (triPrism 1 1 1)) / t ^ 2) atTop (𝓝 (5 * ε)) ∧
      ε * triPrismWallArea 1 1 1 < 5 * ε := by
  sorry

theorem rotated_block_has_surface_factor {s : Set Space → ℝ} {ε C σ : ℝ}
    (hs : IsRegionEntropy s) (hrot : RotationInvariant s) (hw : WallBounded s ε C)
    (hl : ShareLittleAcross s) (hσ : HasSurfaceFactor s σ) (R : Space ≃ₗᵢ[ℝ] Space)
    (v : Space) {X : Set Space} (hX : X ∈ blocks) :
    (fun t : ℝ => s (grown t ((· + v) '' (R '' X))) - σ * blockWallArea (grown t X)) =o[atTop]
      fun t => t ^ 2 := by
  sorry

theorem triPrism_has_surface_factor_of_factor {s : Set Space → ℝ} {ε σ : ℝ} {η : ℝ → ℝ}
    (hε : 0 < ε) (hs : IsRegionEntropy s) (hrot : RotationInvariant s)
    (hnull : NullInsensitive s) (hbdd : BoundedOnBall s) (hf : ShareFadesAcross s ε η)
    (hη : Tendsto η atTop (𝓝 0)) (hσ : HasSurfaceFactor s σ)
    {a b h : ℝ} (ha : 0 < a) (hb : 0 < b) (hh : 0 < h)
    (R : Space ≃ₗᵢ[ℝ] Space) (v : Space) :
    (fun t : ℝ => s (grown t ((· + v) '' (R '' triPrism a b h))) -
      σ * triPrismWallArea (t * a) (t * b) (t * h)) =o[atTop] fun t => t ^ 2 := by
  sorry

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
  sorry

theorem isotropic_witness_meets_all {ε : ℝ} (hε : 0 < ε) :
    ∃ (S : Set (Fin 4 → ℝ) → ℝ≥0∞) (S₀ : ℝ≥0∞), S₀ ≠ ⊤ ∧
      (∀ Γ, IsCellEntropyUpTo S ε S₀ Γ) ∧ IsRegionEntropy (atRest S) ∧
      RotationInvariant (atRest S) ∧ NullInsensitive (atRest S) ∧
      ShareFadesAcross (atRest S) ε 0 ∧ ∃ X ∈ blocks, 0 < atRest S X := by
  sorry

assert_pure_kernel blockWallArea_empty
assert_pure_kernel blockWallArea_box
assert_pure_kernel blockWallArea_shift
assert_pure_kernel triPrismWallArea_smul
assert_pure_kernel IsRegionEntropy.toIsBlockEntropy
assert_pure_kernel RotationInvariant.toSameInAllDirections

end PhysProof.Gravity.NonBoxSurfaceFactor
