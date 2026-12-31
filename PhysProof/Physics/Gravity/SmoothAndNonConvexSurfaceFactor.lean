import PhysProof.Physics.Gravity.RoundBodySurfaceFactor

/-! Smooth & Non-Convex Surface Factor — Limited cells, quantum rules, shift, O(3), null, fading & convex monotonicity give one factor on convex bodies, separated unions, plane-glued & strict convex shells; flat space, factor unfixed. -/

open Set Filter Function Topology Asymptotics MeasureTheory PhysProof.Gravity.CellEntropyBound
  PhysProof.Gravity.CellEntropyLimitedFrames PhysProof.Gravity.CellEntropyExamples
  PhysProof.Gravity.BoxEntropy PhysProof.Gravity.LargeBoxEntropy
  PhysProof.Gravity.OneSurfaceFactor PhysProof.Gravity.BoxEntropyExamples
  PhysProof.Gravity.BoxEntropyGrid PhysProof.Gravity.PositiveSurfaceFactor
  PhysProof.Gravity.SurfaceFactorExample PhysProof.Gravity.ZeroFactorExamples
  PhysProof.Gravity.NonBoxSurfaceFactor PhysProof.Gravity.RoundBodySurfaceFactor
open scoped ENNReal

noncomputable section

namespace PhysProof.Gravity.SmoothAndNonConvexSurfaceFactor

def convexWallArea (K : Set Space) : ℝ :=
  sInf {A : ℝ | ∃ (m : ℕ) (u : Fin m → Space) (c : Fin m → ℝ),
    (∀ i, ‖u i‖ = 1) ∧ Function.Injective u ∧ Bornology.IsBounded (polySet u c) ∧
    K ⊆ polySet u c ∧ A = polyWallArea u c}

def ellipsoid (a b c : ℝ) : Set Space :=
  {x | (x 0 / a) ^ 2 + (x 1 / b) ^ 2 + (x 2 / c) ^ 2 < 1}

def hemisphere (R : ℝ) : Set Space :=
  Metric.ball (0 : Space) R ∩ {x | 0 ≤ x 2}

def hemisphereWallArea (R : ℝ) : ℝ :=
  3 * Real.pi * R ^ 2

def capsule (R h : ℝ) : Set Space :=
  Metric.ball (0 : Space) R ∪ cyl R h ∪ Metric.ball (EuclideanSpace.single 2 h) R

def capsuleWallArea (R h : ℝ) : ℝ :=
  4 * Real.pi * R ^ 2 + 2 * Real.pi * R * h

def sphericalShell (R₁ R₂ : ℝ) : Set Space :=
  Metric.ball (0 : Space) R₂ \ Metric.ball (0 : Space) R₁

def sphericalShellWallArea (R₁ R₂ : ℝ) : ℝ :=
  ballWallArea R₂ + ballWallArea R₁

def annularCyl (R₁ R₂ h : ℝ) : Set Space :=
  cyl R₂ h \ cyl R₁ h

def annularCylWallArea (R₁ R₂ h : ℝ) : ℝ :=
  2 * Real.pi * (R₂ ^ 2 - R₁ ^ 2) + 2 * Real.pi * (R₂ + R₁) * h

def spool (R₁ h₁ R₂ h₂ : ℝ) : Set Space :=
  cyl R₂ h₂ ∪ ((· + EuclideanSpace.single 2 h₂) '' cyl R₁ h₁) ∪
    ((· + EuclideanSpace.single 2 (h₂ + h₁)) '' cyl R₂ h₂)

def spoolWallArea (R₁ h₁ R₂ h₂ : ℝ) : ℝ :=
  4 * Real.pi * R₂ ^ 2 + 4 * Real.pi * R₂ * h₂ + 2 * Real.pi * R₁ * h₁ - 2 * Real.pi * R₁ ^ 2

def nestedBallInShell (R₀ R₁ R₂ : ℝ) : Set Space :=
  Metric.ball (0 : Space) R₀ ∪ sphericalShell R₁ R₂

def nestedBallInShellWallArea (R₀ R₁ R₂ : ℝ) : ℝ :=
  ballWallArea R₀ + ballWallArea R₁ + ballWallArea R₂

def halfCutPairs (a : Space) (X : Set Space) : ℝ :=
  cutPairs a X + volume.real (symmDiff X ((· + a) '' X) ∩ {x : Space | 0 ≤ x 0 + x 1 + x 2})

def halfIsoPairs (ε : ℝ) (X : Set Space) : ℝ :=
  ∫ v in Metric.closedBall (0 : Space) ε, halfCutPairs v X

def repairedHalfIso (ε : ℝ) (A : Set (Fin 4 → ℝ)) : ℝ≥0∞ :=
  ⨅ (p : Set Space × Set (Fin 4 → ℝ))
    (_ : MeasurableSet p.1 ∧ Bornology.IsBounded p.1 ∧ SameObservers A (slice 0 p.1 ∪ p.2)),
      ENNReal.ofReal (halfIsoPairs ε p.1) +
        4 * volume (Metric.closedBall (0 : Space) ε) * volume (near ε p.2)

def slabBallCenter (k i j : ℕ) : Space :=
  WithLp.toLp 2
    ![(3 : ℝ) / 2 * (2 : ℝ)⁻¹ ^ (k + 1),
      ((i : ℝ) + 1 / 2) * (2 : ℝ)⁻¹ ^ (k + 1),
      ((j : ℝ) + 1 / 2) * (2 : ℝ)⁻¹ ^ (k + 1)]

def slabBallRadius (k : ℕ) : ℝ :=
  (2 : ℝ)⁻¹ ^ (k + 3)

def infiniteAreaBalls : Set Space :=
  ⋃ (k : ℕ) (i : Fin (2 ^ (k + 1))) (j : Fin (2 ^ (k + 1))),
    Metric.ball (slabBallCenter k i.val j.val) (slabBallRadius k)

private theorem norm_sq_eq_sum_coords (x : Space) :
    ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp only [Real.norm_eq_abs, sq_abs]

private theorem inner_eq_sum_coords (x y : Space) :
    inner ℝ x y = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
  simp only [star_trivial]
  ring

private theorem orthoFrame_apply_two {w : Space} (hw : ‖w‖ = 1) :
    orthoFrame w (EuclideanSpace.single 2 1) = w := by
  classical
  unfold orthoFrame
  simp only [hw, ↓reduceDIte]
  split_ifs with hρ
  · ext j
    change (WithLp.toLp 2
      ![(-w 1 / √(w 0 ^ 2 + w 1 ^ 2)) * (EuclideanSpace.single 2 (1 : ℝ) : Space) 0 +
          (-w 0 * w 2 / √(w 0 ^ 2 + w 1 ^ 2)) * (EuclideanSpace.single 2 (1 : ℝ) : Space) 1 +
          w 0 * (EuclideanSpace.single 2 (1 : ℝ) : Space) 2,
        (w 0 / √(w 0 ^ 2 + w 1 ^ 2)) * (EuclideanSpace.single 2 (1 : ℝ) : Space) 0 +
          (-w 1 * w 2 / √(w 0 ^ 2 + w 1 ^ 2)) * (EuclideanSpace.single 2 (1 : ℝ) : Space) 1 +
          w 1 * (EuclideanSpace.single 2 (1 : ℝ) : Space) 2,
        √(w 0 ^ 2 + w 1 ^ 2) * (EuclideanSpace.single 2 (1 : ℝ) : Space) 1 +
          w 2 * (EuclideanSpace.single 2 (1 : ℝ) : Space) 2] : Space) j = w j
    fin_cases j <;> simp
  · have h01 : w 0 ^ 2 + w 1 ^ 2 = 0 := by
      have hle : √(w 0 ^ 2 + w 1 ^ 2) ≤ 0 := not_lt.mp hρ
      exact (Real.sqrt_eq_zero (by positivity)).mp (le_antisymm hle (Real.sqrt_nonneg _))
    have hw0 : w 0 = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (w 1)])
    have hw1 : w 1 = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (w 0)])
    ext j
    change (WithLp.toLp 2 ![(EuclideanSpace.single 2 (1 : ℝ) : Space) 0,
      (EuclideanSpace.single 2 (1 : ℝ) : Space) 1,
      w 2 * (EuclideanSpace.single 2 (1 : ℝ) : Space) 2] : Space) j = w j
    fin_cases j <;> simp [hw0, hw1]

private theorem inner_apply_two_eq {w : Space} {R : Space ≃ₗᵢ[ℝ] Space}
    (hR : R (EuclideanSpace.single 2 1) = w) (x : Space) :
    inner ℝ x w = (R.symm x) 2 := by
  rw [← hR, ← R.symm.inner_map_map, R.symm_apply_apply, inner_eq_sum_coords]
  simp

private theorem isBounded_shift' (a : Space) {X : Set Space} (hX : Bornology.IsBounded X) :
    Bornology.IsBounded ((· + a) '' X) := by
  obtain ⟨M, hM⟩ := (Metric.isBounded_iff_subset_closedBall 0).mp hX
  refine (Metric.isBounded_iff_subset_closedBall 0).mpr ⟨M + ‖a‖, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  have h1 := hM hx
  rw [Metric.mem_closedBall, dist_zero_right] at h1 ⊢
  linarith [norm_add_le x a]

private theorem isBounded_image_iso' (R : Space ≃ₗᵢ[ℝ] Space) {X : Set Space}
    (hX : Bornology.IsBounded X) : Bornology.IsBounded (R '' X) := by
  obtain ⟨M, hM⟩ := (Metric.isBounded_iff_subset_closedBall 0).mp hX
  refine (Metric.isBounded_iff_subset_closedBall 0).mpr ⟨M, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  have h1 := hM hx
  rw [Metric.mem_closedBall, dist_zero_right] at h1 ⊢
  rwa [R.norm_map]

private theorem isBounded_grown' (t : ℝ) {X : Set Space} (hX : Bornology.IsBounded X) :
    Bornology.IsBounded (grown t X) := by
  obtain ⟨M, hM⟩ := (Metric.isBounded_iff_subset_closedBall 0).mp hX
  refine (Metric.isBounded_iff_subset_closedBall 0).mpr ⟨|t| * M, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  have h1 := hM hx
  rw [Metric.mem_closedBall, dist_zero_right] at h1 ⊢
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left h1 (abs_nonneg t)

private theorem measurableSet_shift' (a : Space) {X : Set Space} (hX : MeasurableSet X) :
    MeasurableSet ((· + a) '' X) := by
  rw [image_add_right]
  exact measurable_add_const (-a) hX

private theorem measurableSet_image_iso' (R : Space ≃ₗᵢ[ℝ] Space) {X : Set Space}
    (hX : MeasurableSet X) : MeasurableSet (R '' X) := by
  rw [R.image_eq_preimage_symm]
  exact R.symm.continuous.measurable hX

private theorem measurableSet_grown' {t : ℝ} (ht : 0 < t) {X : Set Space} (hX : MeasurableSet X) :
    MeasurableSet (grown t X) := by
  have heq : grown t X = (fun x : Space => t⁻¹ • x) ⁻¹' X := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩; simpa [inv_smul_smul₀ ht.ne'] using hy
    · intro hx; exact ⟨t⁻¹ • x, hx, smul_inv_smul₀ ht.ne' x⟩
  rw [heq]
  exact (continuous_const_smul t⁻¹).measurable hX

private theorem grown_image_iso' (t : ℝ) (R : Space ≃ₗᵢ[ℝ] Space) (X : Set Space) :
    grown t (R '' X) = R '' grown t X := by
  ext x
  constructor
  · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩; exact ⟨t • y, ⟨y, hy, rfl⟩, R.map_smul t y⟩
  · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩; exact ⟨R y, ⟨y, hy, rfl⟩, (R.map_smul t y).symm⟩

private theorem grown_sdiff {t : ℝ} (ht : 0 < t) (A B : Set Space) :
    grown t (A \ B) = grown t A \ grown t B :=
  image_sdiff (smul_right_injective Space ht.ne') A B

private theorem vol_ne_top {X : Set Space} (hX : Bornology.IsBounded X) : volume X ≠ ⊤ :=
  hX.measure_lt_top.ne

private theorem perSquare_shift {s : Set Space → ℝ} (hs : IsRegionEntropy s)
    {X : Set Space} (mX : MeasurableSet X) (bX : Bornology.IsBounded X)
    (v : Space) {t : ℝ} (ht : 0 < t) :
    perSquare s ((· + v) '' X) t = perSquare s X t := by
  simp only [perSquare]
  congr 1
  rw [grown_shift, hs.shift _ _ (measurableSet_grown' ht mX) (isBounded_grown' t bX)]

private theorem perSquare_shift_rot {s : Set Space → ℝ}
    (hs : IsRegionEntropy s) (hrot : RotationInvariant s)
    {X : Set Space} (mX : MeasurableSet X) (bX : Bornology.IsBounded X)
    (Q : Space ≃ₗᵢ[ℝ] Space) (v : Space) {t : ℝ} (ht : 0 < t) :
    perSquare s ((· + v) '' (Q '' X)) t = perSquare s X t := by
  simp only [perSquare]
  congr 1
  rw [grown_shift, grown_image_iso',
    hs.shift _ _ (measurableSet_image_iso' Q (measurableSet_grown' ht mX))
      (isBounded_image_iso' Q (isBounded_grown' t bX)),
    hrot Q _ (measurableSet_grown' ht mX) (isBounded_grown' t bX)]

private theorem shared_mono_region' {s : Set Space → ℝ} (hs : IsRegionEntropy s)
    {A A' B B' : Set Space} (mA : MeasurableSet A) (bA : Bornology.IsBounded A)
    (mA' : MeasurableSet A') (bA' : Bornology.IsBounded A')
    (mB : MeasurableSet B) (bB : Bornology.IsBounded B)
    (mB' : MeasurableSet B') (bB' : Bornology.IsBounded B')
    (hAA' : A ⊆ A') (hBB' : B ⊆ B') (hdisj : Disjoint A' B') :
    s A + s B - s (A ∪ B) ≤ s A' + s B' - s (A' ∪ B') := by
  have h1 := hs.strongSubadditive (A ∪ B) A' (mA.union mB) (bA.union bB) mA' bA'
  have h2 := hs.strongSubadditive (A' ∪ B) B' (mA'.union mB) (bA'.union bB) mB' bB'
  have hu1 : (A ∪ B) ∪ A' = A' ∪ B := by
    ext x; simp only [mem_union]
    exact ⟨fun h => h.elim (fun h' => h'.elim (fun a => Or.inl (hAA' a)) Or.inr) Or.inl,
      fun h => h.elim Or.inr (fun b => Or.inl (Or.inr b))⟩
  have hi1 : (A ∪ B) ∩ A' = A := by
    ext x; simp only [mem_inter_iff, mem_union]
    exact ⟨fun ⟨h, h'⟩ => h.elim id fun hb => False.elim (hdisj.le_bot ⟨h', hBB' hb⟩),
      fun h => ⟨Or.inl h, hAA' h⟩⟩
  have hu2 : (A' ∪ B) ∪ B' = A' ∪ B' := by
    ext x; simp only [mem_union]
    exact ⟨fun h => h.elim (fun h' => h'.elim Or.inl (fun b => Or.inr (hBB' b))) Or.inr,
      fun h => h.elim (fun a => Or.inl (Or.inl a)) Or.inr⟩
  have hi2 : (A' ∪ B) ∩ B' = B := by
    ext x; simp only [mem_inter_iff, mem_union]
    exact ⟨fun ⟨h, h'⟩ => h.elim (fun ha => False.elim (hdisj.le_bot ⟨ha, h'⟩)) id,
      fun h => ⟨Or.inr h, hBB' h⟩⟩
  rw [hu1, hi1] at h1
  rw [hu2, hi2] at h2
  linarith

private theorem finset_biUnion_mem_blocks {α : Type*} (S : Finset α) (B : α → Set Space)
    (hB : ∀ a ∈ S, B a ∈ blocks) : (⋃ a ∈ S, B a) ∈ blocks := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using empty_mem_blocks
  | insert a s _ ih =>
    rw [Finset.set_biUnion_insert]
    exact union_mem_blocks (hB a (Finset.mem_insert_self a s))
      (ih fun b hb => hB b (Finset.mem_insert_of_mem hb))

private theorem blockWallArea_cuboid {a b : Fin 3 → ℝ} (hab : ∀ j, a j < b j) :
    blockWallArea (cuboid a b) = wallArea (b - a) := by
  rw [← shifted_box, blockWallArea_shift]
  exact blockWallArea_box fun j => sub_pos.mpr (hab j)

open scoped Pointwise in
private theorem cutPairs_grown {t : ℝ} (ht : 0 < t) (a : Space) (X : Set Space) :
    cutPairs a (grown t X) = t ^ 3 * cutPairs (t⁻¹ • a) X := by
  have hsh : (· + a) '' grown t X = grown t ((· + t⁻¹ • a) '' X) := by
    ext x
    constructor
    · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
      exact ⟨y + t⁻¹ • a, ⟨y, hy, rfl⟩, by dsimp only; rw [smul_add, smul_inv_smul₀ ht.ne']⟩
    · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
      exact ⟨t • y, ⟨y, hy, rfl⟩, by dsimp only; rw [smul_add, smul_inv_smul₀ ht.ne']⟩
  have hsd : symmDiff (grown t X) ((· + a) '' grown t X) =
      (t • ·) '' symmDiff X ((· + t⁻¹ • a) '' X) := by
    rw [hsh, grown, grown, ← image_symmDiff (smul_right_injective Space ht.ne')]
  rw [cutPairs, cutPairs, hsd, Measure.real, Measure.real]
  have hvol : volume ((t • ·) '' symmDiff X ((· + t⁻¹ • a) '' X)) =
      ENNReal.ofReal (t ^ 3) * volume (symmDiff X ((· + t⁻¹ • a) '' X)) := by
    have hsm := Measure.addHaar_smul volume t (symmDiff X ((· + t⁻¹ • a) '' X))
    have hfr : Module.finrank ℝ Space = 3 := by simp [Space]
    rw [hfr, abs_of_pos (pow_pos ht 3)] at hsm
    exact hsm
  rw [hvol, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]

private theorem atRest_repairedAxisRegion_one {X : Set Space} (mX : MeasurableSet X)
    (bX : Bornology.IsBounded X) :
    atRest (repairedAxisRegion 1) X = neighbourPairs 1 X := by
  have h0 : 0 ≤ neighbourPairs 1 X := Finset.sum_nonneg fun _ _ => measureReal_nonneg
  have hle : repairedAxisRegion 1 (slice 0 X) = ENNReal.ofReal (neighbourPairs 1 X) := by
    refine le_antisymm ?_ (le_iInf₂ fun p hp => ?_)
    · refine (iInf₂_le (f := fun (p : Set Space × Set (Fin 4 → ℝ)) _ =>
          ENNReal.ofReal (neighbourPairs 1 p.1) + 6 * volume (near 1 p.2))
        (X, ∅) ⟨mX, bX, fun e w _ => by simp⟩).trans_eq ?_
      simp [near]
    · have hYX := subset_of_sameObservers hp.2.2
      have hnn (W : Set Space) (i : Fin 3) : 0 ≤ cutPairs (EuclideanSpace.single i 1) W :=
        measureReal_nonneg
      rw [neighbourPairs, neighbourPairs, ENNReal.ofReal_sum_of_nonneg fun i _ => hnn _ i,
        ENNReal.ofReal_sum_of_nonneg fun i _ => hnn _ i]
      have hcut (i : Fin 3) : ENNReal.ofReal (cutPairs (EuclideanSpace.single i 1) X) ≤
          ENNReal.ofReal (cutPairs (EuclideanSpace.single i 1) p.1) + 2 * volume (near 1 p.2) := by
        have hof (W : Set Space) (bW : Bornology.IsBounded W) :
            ENNReal.ofReal (cutPairs (EuclideanSpace.single i 1) W) =
              volume (symmDiff W ((· + (EuclideanSpace.single i 1 : Space)) '' W)) :=
          ofReal_measureReal (measure_ne_top_of_subset symmDiff_subset_union
            (bW.union (isBounded_shift' _ bW)).measure_lt_top.ne)
        rw [hof _ bX, hof _ hp.2.1]
        have hsub : symmDiff X ((· + (EuclideanSpace.single i 1 : Space)) '' X) ⊆
            symmDiff p.1 ((· + (EuclideanSpace.single i 1 : Space)) '' p.1) ∪
            (near 1 p.2 ∪ (· + (EuclideanSpace.single i 1 : Space)) '' near 1 p.2) := by
          rintro z (⟨hz, hz'⟩ | ⟨⟨w, hw, rfl⟩, hz⟩)
          · have h1' : z - EuclideanSpace.single i 1 ∉ X := fun h1' =>
              hz' ⟨z - EuclideanSpace.single i 1, h1', sub_add_cancel z _⟩
            by_cases hzp : z ∈ p.1
            · refine Or.inl (Or.inl ⟨hzp, ?_⟩)
              rintro ⟨w, hw, rfl⟩; exact h1' (by simpa using hYX hw)
            · exact Or.inr (Or.inl (mem_near hp.2.2 hz hzp h1' (by simp)))
          · by_cases hwp : w ∈ p.1
            · exact Or.inl (Or.inr ⟨⟨w, hwp, rfl⟩, fun h1' => hz (hYX h1')⟩)
            · exact Or.inr (Or.inr ⟨w, mem_near hp.2.2 hw hwp hz (by simp), rfl⟩)
        refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
        gcongr
        refine (measure_union_le _ _).trans_eq ?_
        rw [image_add_right, measure_preimage_add_right, two_mul]
      refine (Finset.sum_le_sum fun i _ => hcut i).trans_eq ?_
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, ← mul_assoc]
      norm_num
  rw [atRest, hle, ENNReal.toReal_ofReal h0]

private theorem blockWallArea_separated_union {U V : Set Space} (hU : U ∈ blocks) (hV : V ∈ blocks)
    {d : ℝ} (hd : 0 < d) (hsep : ∀ x ∈ U, ∀ y ∈ V, d ≤ ‖x - y‖) :
    blockWallArea (U ∪ V) = blockWallArea U + blockWallArea V := by
  have hblk := (axis_rules_fail_on_round_bodies one_pos one_pos one_pos).choose_spec.2.2.2.2.2.2.2.1
  have hadd : (fun h : ℝ => neighbourPairs h (U ∪ V) / h) =ᶠ[𝓝[>] 0]
      fun h => neighbourPairs h U / h + neighbourPairs h V / h := by
    filter_upwards [self_mem_nhdsWithin, Ioo_mem_nhdsGT hd] with h hh hlt
    rw [neighbourPairs_union hU hV fun x hx y hy => by
      rw [abs_of_pos hh]; exact lt_of_lt_of_le hlt.2 (hsep x hx y hy), add_div]
  have hten (Z : Set Space) (hZ : Z ∈ blocks) :
      Tendsto (fun h : ℝ => neighbourPairs h Z / h) (𝓝[>] 0) (𝓝 (blockWallArea Z)) := by
    have hlim := tendsto_div_sq_of_hasBlockSurfaceFactor hblk hZ
    rw [one_mul] at hlim
    have hcomp := hlim.comp tendsto_inv_nhdsGT_zero
    refine hcomp.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with h hh
    have hh0 : 0 < h := hh
    have hh1 : 0 < h⁻¹ := inv_pos.mpr hh0
    simp only [Function.comp_apply, perSquare]
    rw [atRest_repairedAxisRegion_one (measurableSet_grown' hh1 (measurableSet_of_mem_blocks hZ))
      (isBounded_grown' h⁻¹ (isBounded_of_mem_blocks hZ)), neighbourPairs, neighbourPairs]
    have hterm (i : Fin 3) :
        cutPairs (EuclideanSpace.single i 1) (grown h⁻¹ Z) =
          (h⁻¹) ^ 3 * cutPairs (EuclideanSpace.single i h) Z := by
      rw [cutPairs_grown hh1]
      congr 2; ext k; fin_cases i <;> fin_cases k <;> simp [inv_inv]
    simp_rw [hterm, ← Finset.mul_sum]
    field_simp [hh0.ne']
  exact tendsto_nhds_unique (hten (U ∪ V) (union_mem_blocks hU hV))
    (((hten U hU).add (hten V hV)).congr' hadd.symm)

private theorem exists_separated_block_covers {A B : Set Space}
    (bA : Bornology.IsBounded A) (bB : Bornology.IsBounded B)
    {δ : ℝ} (hδ : 0 < δ) (hsep : ∀ x ∈ A, ∀ y ∈ B, δ ≤ ‖x - y‖) :
    ∃ U V : Set Space, U ∈ blocks ∧ V ∈ blocks ∧ A ⊆ U ∧ B ⊆ V ∧
      ∃ d > 0, ∀ x ∈ U, ∀ y ∈ V, d ≤ ‖x - y‖ := by
  classical
  obtain ⟨MA, hMA⟩ := (Metric.isBounded_iff_subset_closedBall 0).mp bA
  obtain ⟨MB, hMB⟩ := (Metric.isBounded_iff_subset_closedBall 0).mp bB
  set M := max (max MA MB) 0 + 1 with hMdef
  have hM : 0 < M := by positivity
  set s := δ / 10 with hsdef
  have hs0 : 0 < s := by positivity
  set N : ℕ := Nat.ceil (M / s) + 1 with hNdef
  let idx : Finset (Fin 3 → ℤ) := Fintype.piFinset fun _ => Finset.Icc (-(N : ℤ)) (N : ℤ)
  let cell3 (k : Fin 3 → ℤ) : Set Space :=
    cuboid (fun j => (k j : ℝ) * s) (fun j => ((k j : ℝ) + 1) * s)
  let SA : Finset (Fin 3 → ℤ) := idx.filter fun k => (A ∩ cell3 k).Nonempty
  let SB : Finset (Fin 3 → ℤ) := idx.filter fun k => (B ∩ cell3 k).Nonempty
  let U : Set Space := ⋃ k ∈ SA, cell3 k
  let V : Set Space := ⋃ k ∈ SB, cell3 k
  have hcover (X : Set Space) (hX : X ⊆ Metric.closedBall 0 (max MA MB)) :
      X ⊆ ⋃ k ∈ idx.filter fun k => (X ∩ cell3 k).Nonempty, cell3 k := by
    intro x hx
    let k : Fin 3 → ℤ := fun j => ⌊x j / s⌋
    have hxk : x ∈ cell3 k := fun j => by
      have h1 := mul_le_mul_of_nonneg_right (Int.floor_le (x j / s)) hs0.le
      have h2 := mul_lt_mul_of_pos_right (Int.lt_floor_add_one (x j / s)) hs0
      rw [div_mul_cancel₀ _ hs0.ne'] at h1 h2
      exact ⟨h1, h2⟩
    have hkidx : k ∈ idx := by
      rw [Fintype.mem_piFinset]
      intro j
      rw [Finset.mem_Icc]
      have hx1 := hX hx
      rw [Metric.mem_closedBall, dist_zero_right] at hx1
      have hxj : |x j| ≤ max MA MB :=
        le_trans (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x j) hx1
      have hMlt : max MA MB < M := by dsimp only [M]; linarith [le_max_left (max MA MB) 0]
      have hNge : M / s ≤ (N : ℝ) := by
        have h1 : M / s ≤ (Nat.ceil (M / s) : ℝ) := Nat.le_ceil _
        push_cast [hNdef]; linarith
      have hdiv : |x j / s| < (N : ℝ) := by
        rw [abs_div, abs_of_pos hs0]
        exact lt_of_lt_of_le (div_lt_div_of_pos_right (lt_of_le_of_lt hxj hMlt) hs0) hNge
      rw [abs_lt] at hdiv
      refine ⟨Int.le_floor.mpr ?_, Int.lt_add_one_iff.mp (Int.floor_lt.mpr ?_)⟩
      · push_cast; linarith
      · push_cast; linarith
    exact mem_iUnion₂.mpr ⟨k, Finset.mem_filter.mpr ⟨hkidx, ⟨x, hx, hxk⟩⟩, hxk⟩
  have hcell_diam (k : Fin 3 → ℤ) {x y : Space} (hx : x ∈ cell3 k) (hy : y ∈ cell3 k) :
      ‖x - y‖ ≤ 2 * s := by
    refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
    rw [norm_sq_eq_sum_coords]
    have hc (j : Fin 3) : (x - y) j ^ 2 ≤ s ^ 2 := by
      have h1 := hx j; have h2 := hy j
      have hab : |(x - y) j| ≤ s := by
        rw [PiLp.sub_apply, abs_le]; constructor <;> linarith
      exact (sq_abs _).symm.trans_le (sq_le_sq₀ (abs_nonneg _) hs0.le |>.mpr hab)
    nlinarith [hc 0, hc 1, hc 2, sq_nonneg s]
  refine ⟨U, V, finset_biUnion_mem_blocks SA _ fun _ _ => cuboid_mem_blocks _ _,
    finset_biUnion_mem_blocks SB _ fun _ _ => cuboid_mem_blocks _ _,
    hcover A fun x hx => by
      have := hMA hx; rw [Metric.mem_closedBall, dist_zero_right] at this ⊢
      exact this.trans (le_max_left _ _),
    hcover B fun x hx => by
      have := hMB hx; rw [Metric.mem_closedBall, dist_zero_right] at this ⊢
      exact this.trans (le_max_right _ _),
    δ / 2, by positivity, fun x hx y hy => ?_⟩
  obtain ⟨kA, hkA, hxkA⟩ := mem_iUnion₂.mp hx
  obtain ⟨kB, hkB, hykB⟩ := mem_iUnion₂.mp hy
  obtain ⟨a, haA, hakA⟩ := (Finset.mem_filter.mp hkA).2
  obtain ⟨b, hbB, hbkB⟩ := (Finset.mem_filter.mp hkB).2
  have h1 := hsep a haA b hbB
  have h2 := hcell_diam kA hxkA hakA
  have h3 := hcell_diam kB hbkB hykB
  have htri : ‖a - b‖ ≤ ‖a - x‖ + ‖x - y‖ + ‖y - b‖ := by
    calc ‖a - b‖ = ‖(a - x) + (x - y) + (y - b)‖ := by congr 1; abel
      _ ≤ ‖(a - x) + (x - y)‖ + ‖y - b‖ := norm_add_le _ _
      _ ≤ ‖a - x‖ + ‖x - y‖ + ‖y - b‖ := by linarith [norm_add_le (a - x) (x - y)]
  rw [norm_sub_rev a x, norm_sub_rev y b] at htri
  dsimp only [s] at h2 h3
  linarith

theorem hemisphereWallArea_smul (t R : ℝ) :
    hemisphereWallArea (t * R) = t ^ 2 * hemisphereWallArea R := by
  rw [hemisphereWallArea, hemisphereWallArea]; ring

theorem capsuleWallArea_smul (t R h : ℝ) :
    capsuleWallArea (t * R) (t * h) = t ^ 2 * capsuleWallArea R h := by
  rw [capsuleWallArea, capsuleWallArea]; ring

theorem sphericalShellWallArea_smul (t R₁ R₂ : ℝ) :
    sphericalShellWallArea (t * R₁) (t * R₂) = t ^ 2 * sphericalShellWallArea R₁ R₂ := by
  rw [sphericalShellWallArea, sphericalShellWallArea, ballWallArea_smul, ballWallArea_smul]; ring

theorem annularCylWallArea_smul (t R₁ R₂ h : ℝ) :
    annularCylWallArea (t * R₁) (t * R₂) (t * h) = t ^ 2 * annularCylWallArea R₁ R₂ h := by
  rw [annularCylWallArea, annularCylWallArea]; ring

theorem spoolWallArea_smul (t R₁ h₁ R₂ h₂ : ℝ) :
    spoolWallArea (t * R₁) (t * h₁) (t * R₂) (t * h₂) = t ^ 2 * spoolWallArea R₁ h₁ R₂ h₂ := by
  rw [spoolWallArea, spoolWallArea]; ring

theorem nestedBallInShellWallArea_smul (t R₀ R₁ R₂ : ℝ) :
    nestedBallInShellWallArea (t * R₀) (t * R₁) (t * R₂) =
      t ^ 2 * nestedBallInShellWallArea R₀ R₁ R₂ := by
  rw [nestedBallInShellWallArea, nestedBallInShellWallArea, ballWallArea_smul, ballWallArea_smul,
    ballWallArea_smul]; ring

theorem sphericalShellWallArea_lt_axisStaircase {R₁ R₂ : ℝ} (hR₁ : 0 < R₁) (hR₂ : 0 < R₂) :
    sphericalShellWallArea R₁ R₂ < 6 * Real.pi * (R₂ ^ 2 + R₁ ^ 2) := by
  have h1 := ballWallArea_lt_axisStaircase hR₁
  have h2 := ballWallArea_lt_axisStaircase hR₂
  rw [sphericalShellWallArea]
  exact (add_lt_add h2 h1).trans_eq (by ring)

theorem annularCylWallArea_lt_axisStaircase {R₁ R₂ h : ℝ} (hR₁ : 0 < R₁) (hR₂ : 0 < R₂)
    (hh : 0 < h) :
    annularCylWallArea R₁ R₂ h < 2 * Real.pi * (R₂ ^ 2 - R₁ ^ 2) + 8 * (R₂ + R₁) * h := by
  rw [annularCylWallArea]
  have hpi : Real.pi < 4 := lt_of_le_of_ne Real.pi_le_four fun heq => by
    have h2 := Real.cos_two_neg
    rw [show (2 : ℝ) = Real.pi / 2 by linarith, Real.cos_pi_div_two] at h2
    exact lt_irrefl 0 h2
  have hsum : 0 < R₂ + R₁ := add_pos hR₂ hR₁
  have hprod : 0 < (R₂ + R₁) * h := mul_pos hsum hh
  nlinarith

theorem not_convex_sphericalShell {R₁ R₂ : ℝ} (hR₁ : 0 < R₁) (hR : R₁ < R₂) :
    ¬ Convex ℝ (sphericalShell R₁ R₂) := by
  intro hconv
  set r := (R₁ + R₂) / 2 with hr
  have hr1 : R₁ < r := by linarith
  have hr2 : r < R₂ := by linarith
  let p₁ : Space := EuclideanSpace.single 0 r
  let p₂ : Space := -(EuclideanSpace.single 0 r)
  have hp₁ : p₁ ∈ sphericalShell R₁ R₂ := by
    refine ⟨?_, ?_⟩
    · rw [Metric.mem_ball, dist_zero_right]; simpa [p₁, abs_of_pos (hR₁.trans hr1)] using hr2
    · rw [Metric.mem_ball, dist_zero_right, not_lt]
      simpa [p₁, abs_of_pos (hR₁.trans hr1)] using hr1.le
  have hp₂ : p₂ ∈ sphericalShell R₁ R₂ := by
    refine ⟨?_, ?_⟩
    · rw [Metric.mem_ball, dist_zero_right, norm_neg]
      simpa [p₁, abs_of_pos (hR₁.trans hr1)] using hr2
    · rw [Metric.mem_ball, dist_zero_right, norm_neg, not_lt]
      simpa [p₁, abs_of_pos (hR₁.trans hr1)] using hr1.le
  have hmid := hconv hp₁ hp₂ (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have h0 : (1 / 2 : ℝ) • p₁ + (1 / 2 : ℝ) • p₂ = 0 := by simp [p₁, p₂]
  rw [h0] at hmid
  exact hmid.2 (Metric.mem_ball_self hR₁)

theorem not_convex_annularCyl {R₁ R₂ h : ℝ} (hR₁ : 0 < R₁) (hR : R₁ < R₂) (hh : 0 < h) :
    ¬ Convex ℝ (annularCyl R₁ R₂ h) := by
  intro hconv
  set r := (R₁ + R₂) / 2 with hr
  have hr1 : R₁ < r := by linarith
  have hr2 : r < R₂ := by linarith
  let p₁ : Space := WithLp.toLp 2 ![r, 0, h / 2]
  let p₂ : Space := WithLp.toLp 2 ![-r, 0, h / 2]
  have hp₁ : p₁ ∈ annularCyl R₁ R₂ h := by
    refine ⟨⟨?_, by simp [p₁]; linarith, by simp [p₁]; linarith⟩, fun h1 => ?_⟩
    · simp only [p₁, Matrix.cons_val_zero, Matrix.cons_val_one]; nlinarith
    · have hc := h1.1; simp only [p₁, Matrix.cons_val_zero, Matrix.cons_val_one] at hc; nlinarith
  have hp₂ : p₂ ∈ annularCyl R₁ R₂ h := by
    refine ⟨⟨?_, by simp [p₂]; linarith, by simp [p₂]; linarith⟩, fun h1 => ?_⟩
    · simp only [p₂, Matrix.cons_val_zero, Matrix.cons_val_one]; nlinarith
    · have hc := h1.1; simp only [p₂, Matrix.cons_val_zero, Matrix.cons_val_one] at hc; nlinarith
  have hmid := hconv hp₁ hp₂ (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have hm : (1 / 2 : ℝ) • p₁ + (1 / 2 : ℝ) • p₂ = WithLp.toLp 2 ![0, 0, h / 2] := by
    ext j; fin_cases j
    · simp [p₁, p₂]
    · simp [p₁, p₂]
    · simp [p₁, p₂]; ring
  rw [hm] at hmid
  refine hmid.2 ⟨?_, by simp; linarith, by simp; linarith⟩
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  simpa using sq_pos_of_pos hR₁

theorem not_convex_spool {R₁ h₁ R₂ h₂ : ℝ} (hR₁ : 0 < R₁) (hR : R₁ < R₂) (hh₁ : 0 < h₁)
    (hh₂ : 0 < h₂) : ¬ Convex ℝ (spool R₁ h₁ R₂ h₂) := by
  intro hconv
  set r := (R₁ + R₂) / 2 with hr
  have hr1 : R₁ < r := by linarith
  have hr2 : r < R₂ := by linarith
  let p₁ : Space := WithLp.toLp 2 ![r, 0, h₂ / 2]
  let p₂ : Space := WithLp.toLp 2 ![r, 0, h₂ + h₁ + h₂ / 2]
  have hp₁ : p₁ ∈ spool R₁ h₁ R₂ h₂ := by
    refine Or.inl (Or.inl ⟨?_, by simp [p₁]; linarith, by simp [p₁]; linarith⟩)
    simp only [p₁, Matrix.cons_val_zero, Matrix.cons_val_one]; nlinarith
  have hp₂ : p₂ ∈ spool R₁ h₁ R₂ h₂ := by
    refine Or.inr ⟨WithLp.toLp 2 ![r, 0, h₂ / 2],
      ⟨by simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; nlinarith,
       by simp; linarith, by simp; linarith⟩, ?_⟩
    ext j; fin_cases j
    · simp [p₂]
    · simp [p₂]
    · simp [p₂]; ring
  have hmid := hconv hp₁ hp₂ (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have hm : (1 / 2 : ℝ) • p₁ + (1 / 2 : ℝ) • p₂ = WithLp.toLp 2 ![r, 0, h₂ + h₁ / 2] := by
    ext j; fin_cases j <;> simp [p₁, p₂] <;> ring
  rw [hm] at hmid
  rcases hmid with (h1 | ⟨y, hy, hyx⟩) | ⟨y, hy, hyx⟩
  · have hz := h1.2.2; simp only [Matrix.cons_val] at hz; linarith
  · have h0 := congrFun (congrArg WithLp.ofLp hyx) 0
    have h1 := congrFun (congrArg WithLp.ofLp hyx) 1
    simp only [PiLp.add_apply, PiLp.single_apply, show (0 : Fin 3) ≠ 2 by decide,
      show (1 : Fin 3) ≠ 2 by decide, ite_false, add_zero, Matrix.cons_val_zero,
      Matrix.cons_val_one] at h0 h1
    have hc := hy.1; rw [h0, h1] at hc; nlinarith
  · have h2 := congrFun (congrArg WithLp.ofLp hyx) 2
    simp only [PiLp.add_apply, PiLp.single_apply, ite_true, Matrix.cons_val] at h2
    linarith [hy.2.1]

theorem ellipsoid_convex_bounded_interior {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    Convex ℝ (ellipsoid a b c) ∧ MeasurableSet (ellipsoid a b c) ∧
      Bornology.IsBounded (ellipsoid a b c) ∧
      Metric.ball (0 : Space) (min a (min b c)) ⊆ ellipsoid a b c := by
  have hconv : Convex ℝ (ellipsoid a b c) := by
    intro x hx y hy u v hu hv huv
    simp only [ellipsoid, mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hx hy ⊢
    have hsq (p q : ℝ) : (u * p + v * q) ^ 2 ≤ u * p ^ 2 + v * q ^ 2 := by
      have h1 : 0 ≤ u * v * (p - q) ^ 2 := by positivity
      have h2 : u * p ^ 2 + v * q ^ 2 - (u * p + v * q) ^ 2 =
          u * v * (p - q) ^ 2 + (1 - u - v) * (u * p ^ 2 + v * q ^ 2) := by ring
      rw [show (1 : ℝ) - u - v = 0 by linarith, zero_mul, add_zero] at h2
      linarith
    have h0 := hsq (x 0 / a) (y 0 / a)
    have h1 := hsq (x 1 / b) (y 1 / b)
    have h2 := hsq (x 2 / c) (y 2 / c)
    rw [show (u * x 0 + v * y 0) / a = u * (x 0 / a) + v * (y 0 / a) by ring,
      show (u * x 1 + v * y 1) / b = u * (x 1 / b) + v * (y 1 / b) by ring,
      show (u * x 2 + v * y 2) / c = u * (x 2 / c) + v * (y 2 / c) by ring]
    rcases hu.eq_or_lt with rfl | hu'
    · have hv1 : v = 1 := by linarith
      subst hv1; simp [hy]
    · rcases hv.eq_or_lt with rfl | hv'
      · have hu1 : u = 1 := by linarith
        subst hu1; simp [hx]
      · nlinarith
  have hm : MeasurableSet (ellipsoid a b c) := by
    have hp (j : Fin 3) : Continuous (fun x : Space => x j) :=
      (EuclideanSpace.proj j : Space →L[ℝ] ℝ).continuous
    have hf : Continuous (fun x : Space => (x 0 / a) ^ 2 + (x 1 / b) ^ 2 + (x 2 / c) ^ 2) :=
      ((((hp 0).div_const a).pow 2).add (((hp 1).div_const b).pow 2)).add
        (((hp 2).div_const c).pow 2)
    exact (isOpen_lt hf continuous_const).measurableSet
  have hbdd : Bornology.IsBounded (ellipsoid a b c) := by
    set M := max a (max b c) with hMdef
    have hM0 : 0 < M := lt_of_lt_of_le ha (le_max_left _ _)
    refine (Metric.isBounded_iff_subset_closedBall 0).mpr ⟨M, fun x hx => ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    refine (sq_le_sq₀ (norm_nonneg x) hM0.le).mp ?_
    rw [norm_sq_eq_sum_coords]
    have haM : a ≤ M := le_max_left _ _
    have hbM : b ≤ M := (le_max_left _ _).trans (le_max_right _ _)
    have hcM : c ≤ M := (le_max_right _ _).trans (le_max_right _ _)
    have h0 : x 0 ^ 2 / M ^ 2 ≤ (x 0 / a) ^ 2 := by
      rw [div_pow]; exact div_le_div_of_nonneg_left (sq_nonneg _) (sq_pos_of_pos ha)
        (sq_le_sq₀ ha.le hM0.le |>.mpr haM)
    have h1 : x 1 ^ 2 / M ^ 2 ≤ (x 1 / b) ^ 2 := by
      rw [div_pow]; exact div_le_div_of_nonneg_left (sq_nonneg _) (sq_pos_of_pos hb)
        (sq_le_sq₀ hb.le hM0.le |>.mpr hbM)
    have h2 : x 2 ^ 2 / M ^ 2 ≤ (x 2 / c) ^ 2 := by
      rw [div_pow]; exact div_le_div_of_nonneg_left (sq_nonneg _) (sq_pos_of_pos hc)
        (sq_le_sq₀ hc.le hM0.le |>.mpr hcM)
    have hsum : (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) / M ^ 2 < 1 := by
      have hx' : (x 0 / a) ^ 2 + (x 1 / b) ^ 2 + (x 2 / c) ^ 2 < 1 := hx
      have : (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) / M ^ 2 =
          x 0 ^ 2 / M ^ 2 + x 1 ^ 2 / M ^ 2 + x 2 ^ 2 / M ^ 2 := by ring
      linarith
    have hM2 : 0 < M ^ 2 := sq_pos_of_pos hM0
    exact ((div_lt_one hM2).mp hsum).le
  have hball : Metric.ball (0 : Space) (min a (min b c)) ⊆ ellipsoid a b c := by
    intro x hx
    rw [Metric.mem_ball, dist_zero_right] at hx
    set m := min a (min b c) with hmdef
    have hm0 : 0 < m := lt_min ha (lt_min hb hc)
    have hma : m ≤ a := min_le_left _ _
    have hmb : m ≤ b := (min_le_right _ _).trans (min_le_left _ _)
    have hmc : m ≤ c := (min_le_right _ _).trans (min_le_right _ _)
    have hsq : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 < m ^ 2 := by
      rw [← norm_sq_eq_sum_coords]
      exact (sq_lt_sq₀ (norm_nonneg x) hm0.le).mpr hx
    have h0 : (x 0 / a) ^ 2 ≤ x 0 ^ 2 / m ^ 2 := by
      rw [div_pow]; exact div_le_div_of_nonneg_left (sq_nonneg _) (sq_pos_of_pos hm0)
        (sq_le_sq₀ hm0.le ha.le |>.mpr hma)
    have h1 : (x 1 / b) ^ 2 ≤ x 1 ^ 2 / m ^ 2 := by
      rw [div_pow]; exact div_le_div_of_nonneg_left (sq_nonneg _) (sq_pos_of_pos hm0)
        (sq_le_sq₀ hm0.le hb.le |>.mpr hmb)
    have h2 : (x 2 / c) ^ 2 ≤ x 2 ^ 2 / m ^ 2 := by
      rw [div_pow]; exact div_le_div_of_nonneg_left (sq_nonneg _) (sq_pos_of_pos hm0)
        (sq_le_sq₀ hm0.le hc.le |>.mpr hmc)
    have hsum : x 0 ^ 2 / m ^ 2 + x 1 ^ 2 / m ^ 2 + x 2 ^ 2 / m ^ 2 < 1 := by
      rw [← add_div, ← add_div]
      exact (div_lt_one (sq_pos_of_pos hm0)).mpr hsq
    simp only [ellipsoid, mem_ofPred_eq]
    linarith
  exact ⟨hconv, hm, hbdd, hball⟩

theorem separated_shared_isLittleO {s : Set Space → ℝ} {σ : ℝ}
    (hs : IsRegionEntropy s) (hblk : HasBlockSurfaceFactor s σ)
    {A B : Set Space} (mA : MeasurableSet A) (bA : Bornology.IsBounded A)
    (mB : MeasurableSet B) (bB : Bornology.IsBounded B)
    {δ : ℝ} (hδ : 0 < δ) (hsep : ∀ x ∈ A, ∀ y ∈ B, δ ≤ ‖x - y‖) :
    (fun t : ℝ => s (grown t A) + s (grown t B) - s (grown t (A ∪ B))) =o[atTop]
      fun t => t ^ 2 := by
  obtain ⟨U, V, hU, hV, hAU, hBV, d, hd0, hUVsep⟩ := exists_separated_block_covers bA bB hδ hsep
  have hUVdisj : Disjoint U V := Set.disjoint_left.mpr fun x hxU hxV => by
    have h1 := hUVsep x hxU x hxV
    rw [sub_self, norm_zero] at h1
    linarith
  have hbw := blockWallArea_separated_union hU hV hd0 hUVsep
  have hten : Tendsto (fun t => perSquare s U t + perSquare s V t - perSquare s (U ∪ V) t)
      atTop (𝓝 0) := by
    have t1 := tendsto_div_sq_of_hasBlockSurfaceFactor hblk hU
    have t2 := tendsto_div_sq_of_hasBlockSurfaceFactor hblk hV
    have t3 := tendsto_div_sq_of_hasBlockSurfaceFactor hblk (union_mem_blocks hU hV)
    refine ((t1.add t2).sub t3).trans_eq ?_
    rw [hbw]; ring
  refine (isLittleO_iff_tendsto' ?_).mpr (squeeze_zero' ?_ ?_ hten)
  · filter_upwards [eventually_gt_atTop 0] with t ht h0
    exact absurd h0 (pow_pos ht 2).ne'
  · filter_upwards [eventually_gt_atTop 0] with t ht
    refine div_nonneg ?_ (sq_nonneg t)
    have h1 := hs.strongSubadditive (grown t A) (grown t B)
      (measurableSet_grown' ht mA) (isBounded_grown' t bA)
      (measurableSet_grown' ht mB) (isBounded_grown' t bB)
    have h2 := hs.nonneg (grown t A ∩ grown t B)
      ((measurableSet_grown' ht mA).inter (measurableSet_grown' ht mB))
      ((isBounded_grown' t bA).subset inter_subset_left)
    rw [grown_union]
    linarith
  · filter_upwards [eventually_gt_atTop 0] with t ht
    simp only [perSquare, ← add_div, ← sub_div]
    refine div_le_div_of_nonneg_right ?_ (sq_nonneg t)
    have hm := shared_mono_region' hs
      (measurableSet_grown' ht mA) (isBounded_grown' t bA)
      (measurableSet_grown' ht (measurableSet_of_mem_blocks hU))
      (isBounded_grown' t (isBounded_of_mem_blocks hU))
      (measurableSet_grown' ht mB) (isBounded_grown' t bB)
      (measurableSet_grown' ht (measurableSet_of_mem_blocks hV))
      (isBounded_grown' t (isBounded_of_mem_blocks hV))
      (image_mono hAU) (image_mono hBV)
      (disjoint_image_of_injective (smul_right_injective Space ht.ne') hUVdisj)
    rwa [← grown_union, ← grown_union] at hm

theorem separated_union_has_surface_factor {s : Set Space → ℝ} {σ L₁ L₂ : ℝ}
    (hs : IsRegionEntropy s) (hblk : HasBlockSurfaceFactor s σ)
    {A B : Set Space} (mA : MeasurableSet A) (bA : Bornology.IsBounded A)
    (mB : MeasurableSet B) (bB : Bornology.IsBounded B)
    {δ : ℝ} (hδ : 0 < δ) (hsep : ∀ x ∈ A, ∀ y ∈ B, δ ≤ ‖x - y‖)
    (hA : Tendsto (perSquare s A) atTop (𝓝 L₁)) (hB : Tendsto (perSquare s B) atTop (𝓝 L₂)) :
    Tendsto (perSquare s (A ∪ B)) atTop (𝓝 (L₁ + L₂)) := by
  have hsh := (separated_shared_isLittleO hs hblk mA bA mB bB hδ hsep).tendsto_div_nhds_zero
  have h1 := (hA.add hB).sub hsh
  rw [sub_zero] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with t _
  simp only [perSquare]
  ring

theorem finset_separated_union_has_surface_factor {ι : Type*}
    {s : Set Space → ℝ} {σ : ℝ} (hs : IsRegionEntropy s) (hblk : HasBlockSurfaceFactor s σ)
    (F : Finset ι) (X : ι → Set Space) (L : ι → ℝ)
    (hm : ∀ i ∈ F, MeasurableSet (X i)) (hb : ∀ i ∈ F, Bornology.IsBounded (X i))
    (hsep : ∀ i ∈ F, ∀ j ∈ F, i ≠ j → ∃ δ > 0, ∀ x ∈ X i, ∀ y ∈ X j, δ ≤ ‖x - y‖)
    (hL : ∀ i ∈ F, Tendsto (perSquare s (X i)) atTop (𝓝 (L i))) :
    Tendsto (perSquare s (⋃ i ∈ F, X i)) atTop (𝓝 (∑ i ∈ F, L i)) := by
  classical
  induction F using Finset.induction_on with
  | empty =>
    simp only [Finset.notMem_empty, iUnion_of_empty, iUnion_empty, Finset.sum_empty]
    simpa [blockWallArea_empty, mul_zero] using
      tendsto_div_sq_of_hasBlockSurfaceFactor hblk empty_mem_blocks
  | insert a S ha ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
    have hS := ih (fun i hi => hm i (Finset.mem_insert_of_mem hi))
      (fun i hi => hb i (Finset.mem_insert_of_mem hi))
      (fun i hi j hj hij => hsep i (Finset.mem_insert_of_mem hi) j
        (Finset.mem_insert_of_mem hj) hij)
      (fun i hi => hL i (Finset.mem_insert_of_mem hi))
    have hδex : ∃ δ > 0, ∀ x ∈ X a, ∀ y ∈ ⋃ i ∈ S, X i, δ ≤ ‖x - y‖ := by
      by_cases hSne : S.Nonempty
      · let f (j : ι) : ℝ :=
          if hj : j ∈ S then
            (hsep a (Finset.mem_insert_self a S) j (Finset.mem_insert_of_mem hj)
              (fun h => ha (h ▸ hj))).choose
          else 1
        refine ⟨S.inf' hSne f, (Finset.lt_inf'_iff hSne).mpr fun j hj => ?_, fun x hx y hy => ?_⟩
        · simp only [f, dite_eq_left hj]
          exact (hsep a (Finset.mem_insert_self a S) j (Finset.mem_insert_of_mem hj)
            (fun h => ha (h ▸ hj))).choose_spec.1
        · obtain ⟨j, hj, hyj⟩ := mem_iUnion₂.mp hy
          have hle : S.inf' hSne f ≤ f j := Finset.inf'_le f hj
          simp only [f, dite_eq_left hj] at hle
          exact hle.trans ((hsep a (Finset.mem_insert_self a S) j (Finset.mem_insert_of_mem hj)
            (fun h => ha (h ▸ hj))).choose_spec.2 x hx y hyj)
      · rw [Finset.not_nonempty_iff_eq_empty.mp hSne]
        exact ⟨1, one_pos, fun _ _ _ hy => by simp at hy⟩
    obtain ⟨δ, hδ0, hδsep⟩ := hδex
    exact separated_union_has_surface_factor hs hblk
      (hm a (Finset.mem_insert_self a S)) (hb a (Finset.mem_insert_self a S))
      (Finset.measurableSet_biUnion S fun i hi => hm i (Finset.mem_insert_of_mem hi))
      ((Bornology.isBounded_biUnion_finset S).mpr fun i hi => hb i (Finset.mem_insert_of_mem hi))
      hδ0 hδsep (hL a (Finset.mem_insert_self a S)) hS

private def spaceToProd2 : Space ≃ᵐ ℝ × (Fin 2 → ℝ) :=
  (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.trans
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 2)

private theorem spaceToProd2_measurePreserving :
    MeasurePreserving spaceToProd2 volume (volume.prod volume) :=
  (volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 2).comp
    (PiLp.volume_preserving_ofLp (Fin 3))

private theorem spaceToProd2_symm_apply (z : ℝ) (y : Fin 2 → ℝ) :
    spaceToProd2.symm (z, y) = WithLp.toLp 2 ![y 0, y 1, z] := by
  ext j; fin_cases j <;> rfl

private def dyadicSq (N : ℕ) (p q : ℤ) : Set (Fin 2 → ℝ) :=
  let s : ℝ := (2 : ℝ)⁻¹ ^ N
  {y | (p : ℝ) * s ≤ y 0 ∧ y 0 < ((p : ℝ) + 1) * s ∧
       (q : ℝ) * s ≤ y 1 ∧ y 1 < ((q : ℝ) + 1) * s}

private def dyadicClosedSq (N : ℕ) (p q : ℤ) : Set (Fin 2 → ℝ) :=
  let s : ℝ := (2 : ℝ)⁻¹ ^ N
  {y | (p : ℝ) * s ≤ y 0 ∧ y 0 ≤ ((p : ℝ) + 1) * s ∧
       (q : ℝ) * s ≤ y 1 ∧ y 1 ≤ ((q : ℝ) + 1) * s}

private theorem measurableSet_dyadicSq (N : ℕ) (p q : ℤ) :
    MeasurableSet (dyadicSq N p q) := by
  have heq : dyadicSq N p q =
      ((fun y : Fin 2 → ℝ => y 0) ⁻¹'
        Ico ((p : ℝ) * (2 : ℝ)⁻¹ ^ N) (((p : ℝ) + 1) * (2 : ℝ)⁻¹ ^ N)) ∩
      ((fun y : Fin 2 → ℝ => y 1) ⁻¹'
        Ico ((q : ℝ) * (2 : ℝ)⁻¹ ^ N) (((q : ℝ) + 1) * (2 : ℝ)⁻¹ ^ N)) := by
    ext y; simp only [dyadicSq, mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_Ico]; tauto
  rw [heq]
  exact ((continuous_apply 0).measurable measurableSet_Ico).inter
    ((continuous_apply 1).measurable measurableSet_Ico)

private theorem isCompact_dyadicClosedSq (N : ℕ) (p q : ℤ) :
    IsCompact (dyadicClosedSq N p q) := by
  have heq : dyadicClosedSq N p q =
      Set.univ.pi ![Icc ((p : ℝ) * (2 : ℝ)⁻¹ ^ N) (((p : ℝ) + 1) * (2 : ℝ)⁻¹ ^ N),
        Icc ((q : ℝ) * (2 : ℝ)⁻¹ ^ N) (((q : ℝ) + 1) * (2 : ℝ)⁻¹ ^ N)] := by
    ext y; simp only [dyadicClosedSq, mem_ofPred_eq, mem_univ_pi, Fin.forall_fin_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, mem_Icc]; tauto
  rw [heq]
  exact isCompact_univ_pi fun k => by fin_cases k <;> exact isCompact_Icc

private theorem dyadic_inner_approx {U : Set (Fin 2 → ℝ)} (hUopen : IsOpen U)
    (hUbdd : Bornology.IsBounded U) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (N : ℕ) (S : Finset (ℤ × ℤ)),
      (∀ pq ∈ S, dyadicClosedSq N pq.1 pq.2 ⊆ U) ∧
      volume.real U - δ ≤ volume.real (⋃ pq ∈ S, dyadicSq N pq.1 pq.2) := by
  classical
  obtain ⟨M, hM⟩ := (Metric.isBounded_iff_subset_closedBall 0).mp hUbdd
  set B : ℕ := Nat.ceil (max M 0) + 1
  have hB : ∀ y ∈ U, ∀ k : Fin 2, -(B : ℝ) < y k ∧ y k < (B : ℝ) := fun y hy k => by
    have h1 := hM hy
    rw [Metric.mem_closedBall, dist_zero_right] at h1
    have h2 : |y k| ≤ M := le_trans (by simpa [Real.norm_eq_abs] using norm_le_pi_norm y k) h1
    have hMB : M < (B : ℝ) := by
      have hc : max M 0 ≤ (Nat.ceil (max M 0) : ℝ) := Nat.le_ceil _
      have : M ≤ max M 0 := le_max_left _ _
      push_cast [B]; linarith
    exact abs_lt.mp (lt_of_le_of_lt h2 hMB)
  let boxIdx (N : ℕ) : Finset (ℤ × ℤ) :=
    Finset.Icc (-(B * 2 ^ N : ℤ)) (B * 2 ^ N) ×ˢ Finset.Icc (-(B * 2 ^ N : ℤ)) (B * 2 ^ N)
  let S_in (N : ℕ) : Finset (ℤ × ℤ) :=
    (boxIdx N).filter fun pq => dyadicClosedSq N pq.1 pq.2 ⊆ U
  let A_in (N : ℕ) : Set (Fin 2 → ℝ) := ⋃ pq ∈ S_in N, dyadicSq N pq.1 pq.2
  have hstep_pos (N : ℕ) : (0 : ℝ) < (2 : ℝ)⁻¹ ^ N := by positivity
  have hmono : Monotone A_in := by
    refine monotone_nat_of_le_succ fun N y hy => ?_
    obtain ⟨pq, hpq, hyq⟩ := mem_iUnion₂.mp hy
    simp only [S_in, boxIdx, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hpq
    set s := (2 : ℝ)⁻¹ ^ N with hsdef
    have hyq' : (pq.1 : ℝ) * s ≤ y 0 ∧ y 0 < ((pq.1 : ℝ) + 1) * s ∧
        (pq.2 : ℝ) * s ≤ y 1 ∧ y 1 < ((pq.2 : ℝ) + 1) * s := hyq
    have hs : (2 : ℝ)⁻¹ ^ (N + 1) = s / 2 := by rw [pow_succ, hsdef]; ring
    let p' : ℤ := if y 0 < ((pq.1 : ℝ) + 1 / 2) * s then 2 * pq.1 else 2 * pq.1 + 1
    let q' : ℤ := if y 1 < ((pq.2 : ℝ) + 1 / 2) * s then 2 * pq.2 else 2 * pq.2 + 1
    have hp'_mem : (p' : ℝ) * (s / 2) ≤ y 0 ∧ y 0 < ((p' : ℝ) + 1) * (s / 2) := by
      dsimp only [p']; split_ifs with h
      · push_cast; exact ⟨by linarith [hyq'.1], by linarith⟩
      · push_cast; exact ⟨by linarith, by linarith [hyq'.2.1]⟩
    have hq'_mem : (q' : ℝ) * (s / 2) ≤ y 1 ∧ y 1 < ((q' : ℝ) + 1) * (s / 2) := by
      dsimp only [q']; split_ifs with h
      · push_cast; exact ⟨by linarith [hyq'.2.2.1], by linarith⟩
      · push_cast; exact ⟨by linarith, by linarith [hyq'.2.2.2]⟩
    have hsub : dyadicClosedSq (N + 1) p' q' ⊆ dyadicClosedSq N pq.1 pq.2 := fun z hz => by
      simp only [dyadicClosedSq, hs] at hz ⊢
      have hp0 : (pq.1 : ℝ) * s ≤ (p' : ℝ) * (s / 2) ∧
          ((p' : ℝ) + 1) * (s / 2) ≤ ((pq.1 : ℝ) + 1) * s := by
        dsimp only [p']; split_ifs <;> (push_cast; constructor <;> linarith [hstep_pos N])
      have hq0 : (pq.2 : ℝ) * s ≤ (q' : ℝ) * (s / 2) ∧
          ((q' : ℝ) + 1) * (s / 2) ≤ ((pq.2 : ℝ) + 1) * s := by
        dsimp only [q']; split_ifs <;> (push_cast; constructor <;> linarith [hstep_pos N])
      exact ⟨hp0.1.trans hz.1, hz.2.1.trans hp0.2, hq0.1.trans hz.2.2.1, hz.2.2.2.trans hq0.2⟩
    have hp'_bd : -(B * 2 ^ (N + 1) : ℤ) ≤ p' ∧ p' ≤ (B * 2 ^ (N + 1) : ℤ) := by
      have hpow : (B : ℤ) * 2 ^ (N + 1) = 2 * ((B : ℤ) * 2 ^ N) := by rw [pow_succ]; ring
      rw [hpow]
      have hlt : pq.1 < (B : ℤ) * 2 ^ N := by
        by_contra! hge
        have h1 : (B : ℝ) ≤ (pq.1 : ℝ) * s := by
          have : ((B : ℤ) * 2 ^ N : ℝ) ≤ (pq.1 : ℝ) := by exact_mod_cast hge
          have hmul := mul_le_mul_of_nonneg_right this (show 0 ≤ s by rw [hsdef]; positivity)
          have h2 : ((B : ℤ) * 2 ^ N : ℝ) * s = (B : ℝ) := by
            simp only [hsdef, Int.cast_natCast, inv_pow, mul_assoc,
              mul_inv_cancel₀ (pow_ne_zero N (two_ne_zero : (2 : ℝ) ≠ 0)), mul_one]
          linarith
        have hyU : y ∈ U := hpq.2 ⟨hyq'.1, hyq'.2.1.le, hyq'.2.2.1, hyq'.2.2.2.le⟩
        linarith [(hB y hyU 0).2, hyq'.1]
      dsimp only [p']; split_ifs <;> omega
    have hq'_bd : -(B * 2 ^ (N + 1) : ℤ) ≤ q' ∧ q' ≤ (B * 2 ^ (N + 1) : ℤ) := by
      have hpow : (B : ℤ) * 2 ^ (N + 1) = 2 * ((B : ℤ) * 2 ^ N) := by rw [pow_succ]; ring
      rw [hpow]
      have hlt : pq.2 < (B : ℤ) * 2 ^ N := by
        by_contra! hge
        have h1 : (B : ℝ) ≤ (pq.2 : ℝ) * s := by
          have : ((B : ℤ) * 2 ^ N : ℝ) ≤ (pq.2 : ℝ) := by exact_mod_cast hge
          have hmul := mul_le_mul_of_nonneg_right this (show 0 ≤ s by rw [hsdef]; positivity)
          have h2 : ((B : ℤ) * 2 ^ N : ℝ) * s = (B : ℝ) := by
            simp only [hsdef, Int.cast_natCast, inv_pow, mul_assoc,
              mul_inv_cancel₀ (pow_ne_zero N (two_ne_zero : (2 : ℝ) ≠ 0)), mul_one]
          linarith
        have hyU : y ∈ U := hpq.2 ⟨hyq'.1, hyq'.2.1.le, hyq'.2.2.1, hyq'.2.2.2.le⟩
        linarith [(hB y hyU 1).2, hyq'.2.2.1]
      dsimp only [q']; split_ifs <;> omega
    exact mem_iUnion₂.mpr ⟨(p', q'), Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr hp'_bd, Finset.mem_Icc.mpr hq'_bd⟩,
       hsub.trans hpq.2⟩,
      by simp only [dyadicSq, hs]; exact ⟨hp'_mem.1, hp'_mem.2, hq'_mem.1, hq'_mem.2⟩⟩
  have hunion : (⋃ N, A_in N) = U := by
    ext y
    constructor
    · intro hy
      obtain ⟨N, hyN⟩ := mem_iUnion.mp hy
      obtain ⟨pq, hpq, hyq⟩ := mem_iUnion₂.mp hyN
      exact (Finset.mem_filter.mp hpq).2 ⟨hyq.1, hyq.2.1.le, hyq.2.2.1, hyq.2.2.2.le⟩
    · intro hy
      obtain ⟨r, hr0, hrsub⟩ := Metric.isOpen_iff.mp hUopen y hy
      have htend : Tendsto (fun N : ℕ => (2 : ℝ)⁻¹ ^ N) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
      obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp htend) (r / 2) (by linarith)
      set s := (2 : ℝ)⁻¹ ^ N with hsdef
      have hs_lt : s < r / 2 := by
        have h1 := hN N le_rfl
        rw [Real.dist_eq, sub_zero, abs_of_pos (hstep_pos N)] at h1
        exact h1
      have h2N : (2 : ℝ) ^ N * s = 1 := by
        simp only [hsdef, inv_pow, mul_inv_cancel₀ (pow_ne_zero N (two_ne_zero : (2 : ℝ) ≠ 0))]
      let p : ℤ := ⌊y 0 * (2 : ℝ) ^ N⌋
      let q : ℤ := ⌊y 1 * (2 : ℝ) ^ N⌋
      have hp_lo : (p : ℝ) * s ≤ y 0 := by
        have h1 := mul_le_mul_of_nonneg_right (Int.floor_le (y 0 * (2 : ℝ) ^ N)) (hstep_pos N).le
        rwa [mul_assoc, h2N, mul_one] at h1
      have hp_hi : y 0 < ((p : ℝ) + 1) * s := by
        have h1 := mul_lt_mul_of_pos_right (Int.lt_floor_add_one (y 0 * (2 : ℝ) ^ N)) (hstep_pos N)
        rwa [mul_assoc, h2N, mul_one] at h1
      have hq_lo : (q : ℝ) * s ≤ y 1 := by
        have h1 := mul_le_mul_of_nonneg_right (Int.floor_le (y 1 * (2 : ℝ) ^ N)) (hstep_pos N).le
        rwa [mul_assoc, h2N, mul_one] at h1
      have hq_hi : y 1 < ((q : ℝ) + 1) * s := by
        have h1 := mul_lt_mul_of_pos_right (Int.lt_floor_add_one (y 1 * (2 : ℝ) ^ N)) (hstep_pos N)
        rwa [mul_assoc, h2N, mul_one] at h1
      have hsub : dyadicClosedSq N p q ⊆ U := fun z hz => by
        have hz' : (p : ℝ) * s ≤ z 0 ∧ z 0 ≤ ((p : ℝ) + 1) * s ∧
            (q : ℝ) * s ≤ z 1 ∧ z 1 ≤ ((q : ℝ) + 1) * s := hz
        refine hrsub ?_
        rw [Metric.mem_ball, dist_pi_lt_iff hr0]
        intro k
        fin_cases k
        · change dist (z 0) (y 0) < r; rw [Real.dist_eq, abs_lt]
          constructor <;> linarith [hz'.1, hz'.2.1]
        · change dist (z 1) (y 1) < r; rw [Real.dist_eq, abs_lt]
          constructor <;> linarith [hz'.2.2.1, hz'.2.2.2]
      have hp_bd : -(B * 2 ^ N : ℤ) ≤ p ∧ p ≤ (B * 2 ^ N : ℤ) := by
        have hB0 := hB y hy 0
        have h1 : (-(B * 2 ^ N : ℤ) : ℝ) ≤ y 0 * (2 : ℝ) ^ N := by
          push_cast; nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) N]
        have h2 : y 0 * (2 : ℝ) ^ N < (((B * 2 ^ N : ℤ) + 1 : ℤ) : ℝ) := by
          push_cast; nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) N]
        exact ⟨Int.le_floor.mpr h1, Int.lt_add_one_iff.mp (Int.floor_lt.mpr h2)⟩
      have hq_bd : -(B * 2 ^ N : ℤ) ≤ q ∧ q ≤ (B * 2 ^ N : ℤ) := by
        have hB1 := hB y hy 1
        have h1 : (-(B * 2 ^ N : ℤ) : ℝ) ≤ y 1 * (2 : ℝ) ^ N := by
          push_cast; nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) N]
        have h2 : y 1 * (2 : ℝ) ^ N < (((B * 2 ^ N : ℤ) + 1 : ℤ) : ℝ) := by
          push_cast; nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) N]
        exact ⟨Int.le_floor.mpr h1, Int.lt_add_one_iff.mp (Int.floor_lt.mpr h2)⟩
      exact mem_iUnion.mpr ⟨N, mem_iUnion₂.mpr ⟨(p, q), Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr hp_bd, Finset.mem_Icc.mpr hq_bd⟩, hsub⟩,
        ⟨hp_lo, hp_hi, hq_lo, hq_hi⟩⟩⟩
  have htend : Tendsto (fun N => volume (A_in N)) atTop (𝓝 (volume U)) := by
    rw [← hunion]
    exact MeasureTheory.tendsto_measure_iUnion_atTop hmono
  have htendR : Tendsto (fun N => volume.real (A_in N)) atTop (𝓝 (volume.real U)) :=
    (ENNReal.continuousAt_toReal hUbdd.measure_lt_top.ne).tendsto.comp htend
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp htendR) δ hδ
  have h1 := hN N le_rfl
  rw [Real.dist_eq, abs_lt] at h1
  exact ⟨N, S_in N, fun pq hpq => (Finset.mem_filter.mp hpq).2, by linarith⟩

private theorem dyadic_outer_approx_seq {K : Set (Fin 2 → ℝ)} (hKclosed : IsClosed K)
    (hKbdd : Bornology.IsBounded K) :
    ∃ S : ℕ → Finset (ℤ × ℤ),
      (∀ N, K ⊆ interior (⋃ pq ∈ S N, dyadicSq N pq.1 pq.2)) ∧
      Antitone (fun N => ⋃ pq ∈ S N, dyadicSq N pq.1 pq.2) ∧
      (⋂ N, ⋃ pq ∈ S N, dyadicSq N pq.1 pq.2) = K ∧
      Bornology.IsBounded (⋃ pq ∈ S 0, dyadicSq 0 pq.1 pq.2) := by
  classical
  obtain ⟨M, hM⟩ := (Metric.isBounded_iff_subset_closedBall 0).mp hKbdd
  set B : ℕ := Nat.ceil (max M 0) + 1
  have hB : ∀ y ∈ K, ∀ k : Fin 2, -(B : ℝ) < y k ∧ y k < (B : ℝ) := fun y hy k => by
    have h1 := hM hy
    rw [Metric.mem_closedBall, dist_zero_right] at h1
    have h2 : |y k| ≤ M := le_trans (by simpa [Real.norm_eq_abs] using norm_le_pi_norm y k) h1
    have hMB : M < (B : ℝ) := by
      have hc : max M 0 ≤ (Nat.ceil (max M 0) : ℝ) := Nat.le_ceil _
      have : M ≤ max M 0 := le_max_left _ _
      push_cast [B]; linarith
    exact abs_lt.mp (lt_of_le_of_lt h2 hMB)
  let boxIdx (N : ℕ) : Finset (ℤ × ℤ) :=
    Finset.Icc (-((B + 2) * 2 ^ N : ℤ)) ((B + 2) * 2 ^ N) ×ˢ
      Finset.Icc (-((B + 2) * 2 ^ N : ℤ)) ((B + 2) * 2 ^ N)
  let S_out (N : ℕ) : Finset (ℤ × ℤ) :=
    (boxIdx N).filter fun pq =>
      let s : ℝ := (2 : ℝ)⁻¹ ^ N
      ∃ y ∈ K, ((pq.1 : ℝ) - 1) * s ≤ y 0 ∧ y 0 ≤ ((pq.1 : ℝ) + 2) * s ∧
               ((pq.2 : ℝ) - 1) * s ≤ y 1 ∧ y 1 ≤ ((pq.2 : ℝ) + 2) * s
  let O_out (N : ℕ) : Set (Fin 2 → ℝ) := ⋃ pq ∈ S_out N, dyadicSq N pq.1 pq.2
  have hstep_pos (N : ℕ) : (0 : ℝ) < (2 : ℝ)⁻¹ ^ N := by positivity
  have hKsub (N : ℕ) : K ⊆ interior (O_out N) := by
    intro y hy
    rw [mem_interior]
    set s := (2 : ℝ)⁻¹ ^ N with hsdef
    refine ⟨Metric.ball y s, fun y' hy' => ?_, Metric.isOpen_ball,
      Metric.mem_ball_self (hstep_pos N)⟩
    rw [Metric.mem_ball, dist_pi_lt_iff (hstep_pos N)] at hy'
    have h2N : (2 : ℝ) ^ N * s = 1 := by
      simp only [hsdef, inv_pow, mul_inv_cancel₀ (pow_ne_zero N (two_ne_zero : (2 : ℝ) ≠ 0))]
    let p : ℤ := ⌊y' 0 * (2 : ℝ) ^ N⌋
    let q : ℤ := ⌊y' 1 * (2 : ℝ) ^ N⌋
    have hp_lo : (p : ℝ) * s ≤ y' 0 := by
      have h1 := mul_le_mul_of_nonneg_right (Int.floor_le (y' 0 * (2 : ℝ) ^ N)) (hstep_pos N).le
      rwa [mul_assoc, h2N, mul_one] at h1
    have hp_hi : y' 0 < ((p : ℝ) + 1) * s := by
      have h1 := mul_lt_mul_of_pos_right (Int.lt_floor_add_one (y' 0 * (2 : ℝ) ^ N)) (hstep_pos N)
      rwa [mul_assoc, h2N, mul_one] at h1
    have hq_lo : (q : ℝ) * s ≤ y' 1 := by
      have h1 := mul_le_mul_of_nonneg_right (Int.floor_le (y' 1 * (2 : ℝ) ^ N)) (hstep_pos N).le
      rwa [mul_assoc, h2N, mul_one] at h1
    have hq_hi : y' 1 < ((q : ℝ) + 1) * s := by
      have h1 := mul_lt_mul_of_pos_right (Int.lt_floor_add_one (y' 1 * (2 : ℝ) ^ N)) (hstep_pos N)
      rwa [mul_assoc, h2N, mul_one] at h1
    have hd0 : |y' 0 - y 0| < s := by rw [← Real.dist_eq]; exact hy' 0
    have hd1 : |y' 1 - y 1| < s := by rw [← Real.dist_eq]; exact hy' 1
    rw [abs_lt] at hd0 hd1
    have hsle1 : s ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hB0 := hB y hy 0
    have hB1 := hB y hy 1
    have hp_bd : -((B + 2) * 2 ^ N : ℤ) ≤ p ∧ p ≤ ((B + 2) * 2 ^ N : ℤ) := by
      have h1 : (-((B + 2) * 2 ^ N : ℤ) : ℝ) ≤ y' 0 * (2 : ℝ) ^ N := by
        push_cast; nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) N]
      have h2 : y' 0 * (2 : ℝ) ^ N < ((((B + 2) * 2 ^ N : ℤ) + 1 : ℤ) : ℝ) := by
        push_cast; nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) N]
      exact ⟨Int.le_floor.mpr h1, Int.lt_add_one_iff.mp (Int.floor_lt.mpr h2)⟩
    have hq_bd : -((B + 2) * 2 ^ N : ℤ) ≤ q ∧ q ≤ ((B + 2) * 2 ^ N : ℤ) := by
      have h1 : (-((B + 2) * 2 ^ N : ℤ) : ℝ) ≤ y' 1 * (2 : ℝ) ^ N := by
        push_cast; nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) N]
      have h2 : y' 1 * (2 : ℝ) ^ N < ((((B + 2) * 2 ^ N : ℤ) + 1 : ℤ) : ℝ) := by
        push_cast; nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) N]
      exact ⟨Int.le_floor.mpr h1, Int.lt_add_one_iff.mp (Int.floor_lt.mpr h2)⟩
    refine mem_iUnion₂.mpr ⟨(p, q), Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr hp_bd, Finset.mem_Icc.mpr hq_bd⟩, ?_⟩,
      ⟨hp_lo, hp_hi, hq_lo, hq_hi⟩⟩
    exact ⟨y, hy, by dsimp only; rw [← hsdef]; linarith, by dsimp only; rw [← hsdef]; linarith,
      by dsimp only; rw [← hsdef]; linarith, by dsimp only; rw [← hsdef]; linarith⟩
  have hanti : Antitone O_out := by
    refine antitone_nat_of_succ_le fun N y' hy' => ?_
    obtain ⟨pq, hpq, hyq⟩ := mem_iUnion₂.mp hy'
    simp only [S_out, boxIdx, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hpq
    obtain ⟨y, hyK, hy0l, hy0u, hy1l, hy1u⟩ := hpq.2
    set s := (2 : ℝ)⁻¹ ^ N with hsdef
    have hs : (2 : ℝ)⁻¹ ^ (N + 1) = s / 2 := by rw [pow_succ, hsdef]; ring
    have hyq' : (pq.1 : ℝ) * (s / 2) ≤ y' 0 ∧ y' 0 < ((pq.1 : ℝ) + 1) * (s / 2) ∧
        (pq.2 : ℝ) * (s / 2) ≤ y' 1 ∧ y' 1 < ((pq.2 : ℝ) + 1) * (s / 2) := by
      simpa only [dyadicSq, hs, mem_ofPred_eq] using hyq
    rw [hs] at hy0l hy0u hy1l hy1u
    let p : ℤ := pq.1 / 2
    let q : ℤ := pq.2 / 2
    have hp2 : 2 * p ≤ pq.1 ∧ pq.1 ≤ 2 * p + 1 := ⟨by omega, by omega⟩
    have hq2 : 2 * q ≤ pq.2 ∧ pq.2 ≤ 2 * q + 1 := ⟨by omega, by omega⟩
    have hp2r : 2 * (p : ℝ) ≤ (pq.1 : ℝ) ∧ (pq.1 : ℝ) ≤ 2 * (p : ℝ) + 1 :=
      ⟨by exact_mod_cast hp2.1, by exact_mod_cast hp2.2⟩
    have hq2r : 2 * (q : ℝ) ≤ (pq.2 : ℝ) ∧ (pq.2 : ℝ) ≤ 2 * (q : ℝ) + 1 :=
      ⟨by exact_mod_cast hq2.1, by exact_mod_cast hq2.2⟩
    have hpow : ((B + 2 : ℕ) : ℤ) * 2 ^ (N + 1) = 2 * (((B + 2 : ℕ) : ℤ) * 2 ^ N) := by
      rw [pow_succ]; ring
    have hp_bd : -((B + 2) * 2 ^ N : ℤ) ≤ p ∧ p ≤ ((B + 2) * 2 ^ N : ℤ) := by
      have h1 := hpq.1.1; push_cast at h1 hpow ⊢; omega
    have hq_bd : -((B + 2) * 2 ^ N : ℤ) ≤ q ∧ q ≤ ((B + 2) * 2 ^ N : ℤ) := by
      have h1 := hpq.1.2; push_cast at h1 hpow ⊢; omega
    have hsp : 0 < s := hstep_pos N
    refine mem_iUnion₂.mpr ⟨(p, q), Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr hp_bd, Finset.mem_Icc.mpr hq_bd⟩, ?_⟩, ?_⟩
    · refine ⟨y, hyK, ?_, ?_, ?_, ?_⟩ <;> (dsimp only; rw [← hsdef]; nlinarith)
    · simp only [dyadicSq, ← hsdef]
      exact ⟨by nlinarith [hyq'.1], by nlinarith [hyq'.2.1],
        by nlinarith [hyq'.2.2.1], by nlinarith [hyq'.2.2.2]⟩
  have hinter : (⋂ N, O_out N) = K := by
    ext y'
    constructor
    · intro hy'
      rw [← hKclosed.closure_eq, Metric.mem_closure_iff]
      intro r hr
      have htend : Tendsto (fun N : ℕ => (2 : ℝ)⁻¹ ^ N) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
      obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp htend) (r / 4) (by linarith)
      have hs_lt : (2 : ℝ)⁻¹ ^ N < r / 4 := by
        have h1 := hN N le_rfl
        rw [Real.dist_eq, sub_zero, abs_of_pos (hstep_pos N)] at h1
        exact h1
      obtain ⟨pq, hpq, hyq⟩ := mem_iUnion₂.mp (mem_iInter.mp hy' N)
      obtain ⟨y, hyK, hy0l, hy0u, hy1l, hy1u⟩ := (Finset.mem_filter.mp hpq).2
      have hyq' : (pq.1 : ℝ) * (2 : ℝ)⁻¹ ^ N ≤ y' 0 ∧ y' 0 < ((pq.1 : ℝ) + 1) * (2 : ℝ)⁻¹ ^ N ∧
          (pq.2 : ℝ) * (2 : ℝ)⁻¹ ^ N ≤ y' 1 ∧ y' 1 < ((pq.2 : ℝ) + 1) * (2 : ℝ)⁻¹ ^ N := hyq
      refine ⟨y, hyK, ?_⟩
      rw [dist_pi_lt_iff hr]
      intro k
      fin_cases k
      · change dist (y' 0) (y 0) < r; rw [Real.dist_eq, abs_lt]
        constructor <;> linarith [hyq'.1, hyq'.2.1]
      · change dist (y' 1) (y 1) < r; rw [Real.dist_eq, abs_lt]
        constructor <;> linarith [hyq'.2.2.1, hyq'.2.2.2]
    · intro hyK
      exact mem_iInter.mpr fun N => interior_subset (hKsub N hyK)
  have hb0 : Bornology.IsBounded (O_out 0) := by
    refine (Metric.isBounded_iff_subset_closedBall 0).mpr ⟨(B : ℝ) + 4, fun y hy => ?_⟩
    obtain ⟨pq, hpq, hyq⟩ := mem_iUnion₂.mp hy
    simp only [S_out, boxIdx, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc,
      pow_zero, mul_one] at hpq
    have hyq' : (pq.1 : ℝ) ≤ y 0 ∧ y 0 < (pq.1 : ℝ) + 1 ∧
        (pq.2 : ℝ) ≤ y 1 ∧ y 1 < (pq.2 : ℝ) + 1 := by
      simpa only [dyadicSq, pow_zero, mul_one, mem_ofPred_eq] using hyq
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (by positivity)]
    intro k
    have hp1 : -((B : ℝ) + 2) ≤ (pq.1 : ℝ) ∧ (pq.1 : ℝ) ≤ (B : ℝ) + 2 :=
      ⟨by exact_mod_cast hpq.1.1.1, by exact_mod_cast hpq.1.1.2⟩
    have hq1 : -((B : ℝ) + 2) ≤ (pq.2 : ℝ) ∧ (pq.2 : ℝ) ≤ (B : ℝ) + 2 :=
      ⟨by exact_mod_cast hpq.1.2.1, by exact_mod_cast hpq.1.2.2⟩
    fin_cases k
    · change ‖y 0‖ ≤ (B : ℝ) + 4; rw [Real.norm_eq_abs, abs_le]
      constructor <;> linarith [hyq'.1, hyq'.2.1]
    · change ‖y 1‖ ≤ (B : ℝ) + 4; rw [Real.norm_eq_abs, abs_le]
      constructor <;> linarith [hyq'.2.2.1, hyq'.2.2.2]
  exact ⟨S_out, hKsub, hanti, hinter, hb0⟩

private theorem cutPairs_single2_split_z {E₁ E₂ : Set Space}
    (m1 : MeasurableSet E₁) (b1 : Bornology.IsBounded E₁)
    (m2 : MeasurableSet E₂) (b2 : Bornology.IsBounded E₂)
    {d h δ : ℝ} (hδ0 : 0 < δ) (hδh : δ < h) {O₁ O₂ : Set (Fin 2 → ℝ)}
    (mO₁ : MeasurableSet O₁) (mO₂ : MeasurableSet O₂)
    (h1 : ∀ x ∈ E₁, x 2 < d) (h2 : ∀ x ∈ E₂, d ≤ x 2)
    (h3 : ∀ (y : Fin 2 → ℝ) (z : ℝ), d - h ≤ z → z < d →
      (WithLp.toLp 2 ![y 0, y 1, z] ∈ E₁ ↔ y ∈ O₁))
    (h4 : ∀ (y : Fin 2 → ℝ) (z : ℝ), d ≤ z → z < d + h →
      (WithLp.toLp 2 ![y 0, y 1, z] ∈ E₂ ↔ y ∈ O₂)) :
    cutPairs (EuclideanSpace.single 2 δ) E₁ + cutPairs (EuclideanSpace.single 2 δ) E₂ -
      cutPairs (EuclideanSpace.single 2 δ) (E₁ ∪ E₂) = 2 * (δ * volume.real (O₁ ∩ O₂)) := by
  let sh (X : Set Space) := (· + (EuclideanSpace.single 2 δ : Space)) '' X
  let C := E₂ ∩ sh E₁
  have mC : MeasurableSet C := m2.inter (measurableSet_shift' _ m1)
  have mS1 : MeasurableSet (symmDiff E₁ (sh E₁)) := m1.symmDiff (measurableSet_shift' _ m1)
  have mS2 : MeasurableSet (symmDiff E₂ (sh E₂)) := m2.symmDiff (measurableSet_shift' _ m2)
  have fS1 : volume (symmDiff E₁ (sh E₁)) ≠ ⊤ :=
    vol_ne_top ((b1.union (isBounded_shift' _ b1)).subset symmDiff_subset_union)
  have fS2 : volume (symmDiff E₂ (sh E₂)) ≠ ⊤ :=
    vol_ne_top ((b2.union (isBounded_shift' _ b2)).subset symmDiff_subset_union)
  have fC : volume C ≠ ⊤ := vol_ne_top (b2.subset inter_subset_left)
  have h12 : Disjoint E₁ E₂ := Set.disjoint_left.mpr fun x a b => by linarith [h1 x a, h2 x b]
  have h12' : Disjoint (sh E₁) (sh E₂) := (disjoint_image_iff (add_left_injective _)).mpr h12
  have h1s2 : Disjoint E₁ (sh E₂) := Set.disjoint_left.mpr fun x a ⟨y, hy, hyx⟩ => by
    have e2 := congrFun (congrArg WithLp.ofLp hyx) 2
    simp only [PiLp.add_apply, PiLp.single_apply, ite_true] at e2
    linarith [h1 x a, h2 y hy]
  have hCsub1 : C ⊆ symmDiff E₁ (sh E₁) := fun x ⟨hx2, hx1'⟩ =>
    Or.inr ⟨hx1', fun hx1 => h12.le_bot ⟨hx1, hx2⟩⟩
  have hCsub2 : C ⊆ symmDiff E₂ (sh E₂) := fun x ⟨hx2, hx1'⟩ =>
    Or.inl ⟨hx2, fun hx2' => h12'.le_bot ⟨hx1', hx2'⟩⟩
  have hdisjD : Disjoint (symmDiff E₁ (sh E₁) \ C) (symmDiff E₂ (sh E₂) \ C) :=
    Set.disjoint_left.mpr fun x ⟨hx1, hxnC⟩ ⟨hx2, _⟩ => by
      have a1 : x ∈ E₁ → x ∉ E₂ := fun ha hb => h12.le_bot ⟨ha, hb⟩
      have a2 : x ∈ sh E₁ → x ∉ sh E₂ := fun ha hb => h12'.le_bot ⟨ha, hb⟩
      have a3 : x ∈ E₁ → x ∉ sh E₂ := fun ha hb => h1s2.le_bot ⟨ha, hb⟩
      simp only [mem_symmDiff, C, mem_inter_iff] at hx1 hx2 hxnC
      tauto
  have hUeq : symmDiff (E₁ ∪ E₂) (sh (E₁ ∪ E₂)) =
      (symmDiff E₁ (sh E₁) \ C) ∪ (symmDiff E₂ (sh E₂) \ C) := by
    ext x
    have a1 : x ∈ E₁ → x ∉ E₂ := fun ha hb => h12.le_bot ⟨ha, hb⟩
    have a2 : x ∈ sh E₁ → x ∉ sh E₂ := fun ha hb => h12'.le_bot ⟨ha, hb⟩
    have a3 : x ∈ E₁ → x ∉ sh E₂ := fun ha hb => h1s2.le_bot ⟨ha, hb⟩
    simp only [sh, image_union, mem_union, mem_symmDiff, Set.mem_sdiff, C, mem_inter_iff]
    tauto
  have hvol1 : volume.real (symmDiff E₁ (sh E₁) \ C) + volume.real C =
      volume.real (symmDiff E₁ (sh E₁)) := by
    rw [← measureReal_union disjoint_sdiff_left mC
        (measure_ne_top_of_subset Set.sdiff_subset fS1) fC,
      Set.sdiff_union_of_subset hCsub1]
  have hvol2 : volume.real (symmDiff E₂ (sh E₂) \ C) + volume.real C =
      volume.real (symmDiff E₂ (sh E₂)) := by
    rw [← measureReal_union disjoint_sdiff_left mC
        (measure_ne_top_of_subset Set.sdiff_subset fS2) fC,
      Set.sdiff_union_of_subset hCsub2]
  have hvolU : volume.real (symmDiff (E₁ ∪ E₂) (sh (E₁ ∪ E₂))) =
      volume.real (symmDiff E₁ (sh E₁) \ C) + volume.real (symmDiff E₂ (sh E₂) \ C) := by
    rw [hUeq, measureReal_union hdisjD (mS2.diff mC)
      (measure_ne_top_of_subset Set.sdiff_subset fS1)
      (measure_ne_top_of_subset Set.sdiff_subset fS2)]
  have hCeq : C = spaceToProd2 ⁻¹' (Ico d (d + δ) ×ˢ (O₁ ∩ O₂)) := by
    ext x
    simp only [C, sh, mem_inter_iff, mem_image, mem_preimage, mem_prod, mem_Ico]
    have hxvec : WithLp.toLp 2 ![![x 0, x 1] 0, ![x 0, x 1] 1, x 2] = x := by
      ext k; fin_cases k <;> rfl
    have hsp : spaceToProd2 x = (x 2, ![x 0, x 1]) := by
      apply spaceToProd2.symm.injective
      rw [spaceToProd2.symm_apply_apply, spaceToProd2_symm_apply, hxvec]
    rw [hsp]
    constructor
    · rintro ⟨hx2, ⟨w, hw1, hwx⟩⟩
      have e0 := congrFun (congrArg WithLp.ofLp hwx) 0
      have e1 := congrFun (congrArg WithLp.ofLp hwx) 1
      have e2 := congrFun (congrArg WithLp.ofLp hwx) 2
      simp only [PiLp.add_apply, PiLp.single_apply, show (0 : Fin 3) ≠ 2 by decide,
        show (1 : Fin 3) ≠ 2 by decide, ite_false, ite_true, add_zero] at e0 e1 e2
      have hx2ge : d ≤ x 2 := h2 x hx2
      have hx2lt : x 2 < d + δ := by linarith only [e2, h1 w hw1]
      refine ⟨⟨hx2ge, hx2lt⟩, ?_, ?_⟩
      · have hwvec : WithLp.toLp 2 ![![x 0, x 1] 0, ![x 0, x 1] 1, w 2] = w := by
          ext k; fin_cases k
          · exact e0.symm
          · exact e1.symm
          · rfl
        have hw1' : WithLp.toLp 2 ![![x 0, x 1] 0, ![x 0, x 1] 1, w 2] ∈ E₁ := by rwa [hwvec]
        exact (h3 ![x 0, x 1] (w 2) (by linarith only [e2, hx2ge, hδh]) (h1 w hw1)).mp hw1'
      · have hx2' : WithLp.toLp 2 ![![x 0, x 1] 0, ![x 0, x 1] 1, x 2] ∈ E₂ := by rwa [hxvec]
        exact (h4 ![x 0, x 1] (x 2) hx2ge
          (lt_trans hx2lt (add_lt_add_of_le_of_lt le_rfl hδh))).mp hx2'
    · rintro ⟨⟨hx2ge, hx2lt⟩, hxO₁, hxO₂⟩
      have hxE2 : x ∈ E₂ := by
        have hmem := (h4 ![x 0, x 1] (x 2) hx2ge
          (lt_trans hx2lt (add_lt_add_of_le_of_lt le_rfl hδh))).mpr hxO₂
        rwa [hxvec] at hmem
      have hadd_x : WithLp.toLp 2 ![![x 0, x 1] 0, ![x 0, x 1] 1, x 2 - δ] +
          (EuclideanSpace.single 2 δ : Space) = x := by
        ext k
        fin_cases k
        · change x 0 + (0 : ℝ) = x 0; ring
        · change x 1 + (0 : ℝ) = x 1; ring
        · change (x 2 - δ) + δ = x 2; ring
      exact ⟨hxE2, WithLp.toLp 2 ![![x 0, x 1] 0, ![x 0, x 1] 1, x 2 - δ],
        (h3 ![x 0, x 1] (x 2 - δ) (by linarith only [hx2ge, hδh]) (by linarith only [hx2lt])).mpr
          hxO₁,
        hadd_x⟩
  have hvolC : volume.real C = δ * volume.real (O₁ ∩ O₂) := by
    rw [Measure.real, hCeq,
      spaceToProd2_measurePreserving.measure_preimage
        (measurableSet_Ico.prod (mO₁.inter mO₂)).nullMeasurableSet,
      Measure.prod_prod, Real.volume_Ico, add_sub_cancel_left, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal hδ0.le, Measure.real]
  rw [cutPairs, cutPairs, cutPairs, hvolU]
  linarith only [hvol1, hvol2, hvolC]

private theorem blockWallArea_split_z {E₁ E₂ : Set Space} (hE₁ : E₁ ∈ blocks) (hE₂ : E₂ ∈ blocks)
    {d h : ℝ} (hh : 0 < h) {O₁ O₂ : Set (Fin 2 → ℝ)}
    (mO₁ : MeasurableSet O₁) (mO₂ : MeasurableSet O₂)
    (h1 : ∀ x ∈ E₁, x 2 < d) (h2 : ∀ x ∈ E₂, d ≤ x 2)
    (h3 : ∀ (y : Fin 2 → ℝ) (z : ℝ), d - h ≤ z → z < d →
      (WithLp.toLp 2 ![y 0, y 1, z] ∈ E₁ ↔ y ∈ O₁))
    (h4 : ∀ (y : Fin 2 → ℝ) (z : ℝ), d ≤ z → z < d + h →
      (WithLp.toLp 2 ![y 0, y 1, z] ∈ E₂ ↔ y ∈ O₂)) :
    blockWallArea E₁ + blockWallArea E₂ - blockWallArea (E₁ ∪ E₂) =
      2 * volume.real (O₁ ∩ O₂) := by
  have hblk1 :=
    (axis_rules_fail_on_round_bodies one_pos one_pos one_pos).choose_spec.2.2.2.2.2.2.2.1
  have m1 := measurableSet_of_mem_blocks hE₁
  have b1 := isBounded_of_mem_blocks hE₁
  have m2 := measurableSet_of_mem_blocks hE₂
  have b2 := isBounded_of_mem_blocks hE₂
  have hlim : Tendsto (fun t => perSquare (atRest (repairedAxisRegion 1)) E₁ t +
      perSquare (atRest (repairedAxisRegion 1)) E₂ t -
      perSquare (atRest (repairedAxisRegion 1)) (E₁ ∪ E₂) t) atTop
      (𝓝 (blockWallArea E₁ + blockWallArea E₂ - blockWallArea (E₁ ∪ E₂))) := by
    have t1 := tendsto_div_sq_of_hasBlockSurfaceFactor hblk1 hE₁
    have t2 := tendsto_div_sq_of_hasBlockSurfaceFactor hblk1 hE₂
    have t3 := tendsto_div_sq_of_hasBlockSurfaceFactor hblk1 (union_mem_blocks hE₁ hE₂)
    simpa [one_mul] using (t1.add t2).sub t3
  have hconst : Tendsto (fun t => perSquare (atRest (repairedAxisRegion 1)) E₁ t +
      perSquare (atRest (repairedAxisRegion 1)) E₂ t -
      perSquare (atRest (repairedAxisRegion 1)) (E₁ ∪ E₂) t) atTop
      (𝓝 (2 * volume.real (O₁ ∩ O₂))) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop (1 / h)] with t ht
    have ht0 : 0 < t := lt_trans (by positivity) ht
    set δ := t⁻¹ with hδdef
    have hδ0 : 0 < δ := inv_pos.mpr ht0
    have hδh : δ < h := by
      rw [hδdef, inv_lt_comm₀ ht0 hh]
      simpa only [one_div] using ht
    have hscale (X : Set Space) (mX : MeasurableSet X) (bX : Bornology.IsBounded X) :
        perSquare (atRest (repairedAxisRegion 1)) X t = neighbourPairs δ X / δ := by
      rw [perSquare, atRest_repairedAxisRegion_one (measurableSet_grown' ht0 mX)
        (isBounded_grown' t bX), neighbourPairs, neighbourPairs]
      have hterm (j : Fin 3) : cutPairs (EuclideanSpace.single j 1) (grown t X) =
          t ^ 3 * cutPairs (EuclideanSpace.single j δ) X := by
        rw [cutPairs_grown ht0]
        congr 2
        ext k; fin_cases j <;> fin_cases k <;> simp [hδdef]
      simp_rw [hterm, ← Finset.mul_sum]
      rw [hδdef]; field_simp
    rw [hscale E₁ m1 b1, hscale E₂ m2 b2, hscale (E₁ ∪ E₂) (m1.union m2) (b1.union b2)]
    have hadd01 (j : Fin 3) (hj : j ≠ 2) :
        cutPairs (EuclideanSpace.single j δ) (E₁ ∪ E₂) =
        cutPairs (EuclideanSpace.single j δ) E₁ + cutPairs (EuclideanSpace.single j δ) E₂ := by
      let sh (X : Set Space) := (· + (EuclideanSpace.single j δ : Space)) '' X
      have hdisj : Disjoint (symmDiff E₁ (sh E₁)) (symmDiff E₂ (sh E₂)) :=
        Set.disjoint_left.mpr fun x hx1 hx2 => by
          have hx1' : x 2 < d := by
            rcases hx1 with ⟨h', _⟩ | ⟨⟨y, hy, rfl⟩, _⟩
            · exact h1 x h'
            · simp only [PiLp.add_apply, PiLp.single_apply, hj.symm, ite_false, add_zero]
              exact h1 y hy
          have hx2' : d ≤ x 2 := by
            rcases hx2 with ⟨h', _⟩ | ⟨⟨y, hy, rfl⟩, _⟩
            · exact h2 x h'
            · simp only [PiLp.add_apply, PiLp.single_apply, hj.symm, ite_false, add_zero]
              exact h2 y hy
          linarith
      have hsd : symmDiff (E₁ ∪ E₂) (sh (E₁ ∪ E₂)) =
          symmDiff E₁ (sh E₁) ∪ symmDiff E₂ (sh E₂) := by
        have hU12 : Disjoint E₁ E₂ :=
          Set.disjoint_left.mpr fun x a b => by linarith [h1 x a, h2 x b]
        have hU12' : Disjoint (sh E₁) (sh E₂) :=
          (disjoint_image_iff (add_left_injective _)).mpr hU12
        have hU1s2 : Disjoint E₁ (sh E₂) := Set.disjoint_left.mpr fun x a ⟨y, hy, hyx⟩ => by
          have e2 := congrFun (congrArg WithLp.ofLp hyx) 2
          simp only [PiLp.add_apply, PiLp.single_apply, hj.symm, ite_false, add_zero] at e2
          linarith [h1 x a, h2 y hy]
        have hU2s1 : Disjoint E₂ (sh E₁) := Set.disjoint_left.mpr fun x a ⟨y, hy, hyx⟩ => by
          have e2 := congrFun (congrArg WithLp.ofLp hyx) 2
          simp only [PiLp.add_apply, PiLp.single_apply, hj.symm, ite_false, add_zero] at e2
          linarith [h2 x a, h1 y hy]
        ext x
        simp only [sh, image_union, mem_union, mem_symmDiff]
        have a1 : x ∈ E₁ → x ∉ E₂ := fun ha hb => hU12.le_bot ⟨ha, hb⟩
        have a2 : x ∈ sh E₁ → x ∉ sh E₂ := fun ha hb => hU12'.le_bot ⟨ha, hb⟩
        have a3 : x ∈ E₁ → x ∉ sh E₂ := fun ha hb => hU1s2.le_bot ⟨ha, hb⟩
        have a4 : x ∈ E₂ → x ∉ sh E₁ := fun ha hb => hU2s1.le_bot ⟨ha, hb⟩
        tauto
      rw [cutPairs, cutPairs, cutPairs, hsd, measureReal_union hdisj
        (m2.symmDiff (measurableSet_shift' _ m2))
        (vol_ne_top ((b1.union (isBounded_shift' _ b1)).subset symmDiff_subset_union))
        (vol_ne_top ((b2.union (isBounded_shift' _ b2)).subset symmDiff_subset_union))]
    have hdiff2 := cutPairs_single2_split_z m1 b1 m2 b2 hδ0 hδh mO₁ mO₂ h1 h2 h3 h4
    rw [neighbourPairs, neighbourPairs, neighbourPairs, Fin.sum_univ_three, Fin.sum_univ_three,
      Fin.sum_univ_three, hadd01 0 (by decide), hadd01 1 (by decide)]
    have hnum :
        (cutPairs (EuclideanSpace.single 0 δ) E₁ + cutPairs (EuclideanSpace.single 1 δ) E₁ +
            cutPairs (EuclideanSpace.single 2 δ) E₁) / δ +
          (cutPairs (EuclideanSpace.single 0 δ) E₂ + cutPairs (EuclideanSpace.single 1 δ) E₂ +
            cutPairs (EuclideanSpace.single 2 δ) E₂) / δ -
          (cutPairs (EuclideanSpace.single 0 δ) E₁ + cutPairs (EuclideanSpace.single 0 δ) E₂ +
            (cutPairs (EuclideanSpace.single 1 δ) E₁ + cutPairs (EuclideanSpace.single 1 δ) E₂) +
            cutPairs (EuclideanSpace.single 2 δ) (E₁ ∪ E₂)) / δ =
        (cutPairs (EuclideanSpace.single 2 δ) E₁ + cutPairs (EuclideanSpace.single 2 δ) E₂ -
          cutPairs (EuclideanSpace.single 2 δ) (E₁ ∪ E₂)) / δ := by ring
    rw [hnum, hdiff2]
    field_simp [hδ0.ne']
  exact tendsto_nhds_unique hlim hconst

private theorem plane_gluing_shared_limsup {s : Set Space → ℝ} {σ : ℝ}
    (hs : IsRegionEntropy s) (hrot : RotationInvariant s) (hblk : HasBlockSurfaceFactor s σ)
    {X₁ X₂ : Set Space} (m₁ : MeasurableSet X₁) (b₁ : Bornology.IsBounded X₁)
    (m₂ : MeasurableSet X₂) (b₂ : Bornology.IsBounded X₂)
    {v : Space} (hv : ‖v‖ = 1) (d : ℝ)
    (hside₁ : ∀ x ∈ X₁, inner ℝ x v < d) (hside₂ : ∀ x ∈ X₂, d ≤ inner ℝ x v)
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ t in atTop,
      perSquare s X₁ t + perSquare s X₂ t - perSquare s (X₁ ∪ X₂) t ≤
      2 * σ * volume.real {y : Fin 2 → ℝ |
        orthoFrame v (WithLp.toLp 2 ![y 0, y 1, d]) ∈ closure X₁ ∩ closure X₂} + δ := by
  classical
  have hσ0 : 0 ≤ σ :=
    factor_nonneg hs.toIsBlockEntropy (hasSurfaceFactor_of_hasBlockSurfaceFactor hblk)
  let R := orthoFrame v
  have hR : R (EuclideanSpace.single 2 1) = v := orthoFrame_apply_two hv
  let lift (y : Fin 2 → ℝ) : Space := R (WithLp.toLp 2 ![y 0, y 1, d])
  have hlift_cont : Continuous lift :=
    R.continuous.comp ((PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi fun k => by
      fin_cases k
      · exact continuous_apply 0
      · exact continuous_apply 1
      · exact continuous_const))
  let K₁ : Set (Fin 2 → ℝ) := lift ⁻¹' closure X₁
  let K₂ : Set (Fin 2 → ℝ) := lift ⁻¹' closure X₂
  let K_cut : Set (Fin 2 → ℝ) := K₁ ∩ K₂
  have hK₁cl : IsClosed K₁ := isClosed_closure.preimage hlift_cont
  have hK₂cl : IsClosed K₂ := isClosed_closure.preimage hlift_cont
  obtain ⟨M₁, hM₁⟩ := (Metric.isBounded_iff_subset_closedBall 0).mp b₁
  obtain ⟨M₂, hM₂⟩ := (Metric.isBounded_iff_subset_closedBall 0).mp b₂
  have hclM₁ : closure X₁ ⊆ Metric.closedBall 0 M₁ :=
    closure_minimal hM₁ Metric.isClosed_closedBall
  have hclM₂ : closure X₂ ⊆ Metric.closedBall 0 M₂ :=
    closure_minimal hM₂ Metric.isClosed_closedBall
  have hKbdd_of {Z : Set Space} {M₀ : ℝ} (hcl : closure Z ⊆ Metric.closedBall 0 M₀) :
      Bornology.IsBounded (lift ⁻¹' closure Z) := by
    refine (Metric.isBounded_iff_subset_closedBall 0).mpr ⟨M₀, fun y hy => ?_⟩
    have h1 := hcl hy
    rw [Metric.mem_closedBall, dist_zero_right, R.norm_map] at h1
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg ((norm_nonneg _).trans h1)]
    intro k
    have hk : ‖(WithLp.toLp 2 ![y 0, y 1, d] : Space) k.castSucc‖ ≤
        ‖(WithLp.toLp 2 ![y 0, y 1, d] : Space)‖ := PiLp.norm_apply_le _ _
    fin_cases k <;> exact hk.trans h1
  have hK₁bdd : Bornology.IsBounded K₁ := hKbdd_of hclM₁
  have hK₂bdd : Bornology.IsBounded K₂ := hKbdd_of hclM₂
  obtain ⟨S₁, hK₁int, hanti₁, hinter₁, hbO₁0⟩ := dyadic_outer_approx_seq hK₁cl hK₁bdd
  obtain ⟨S₂, hK₂int, hanti₂, hinter₂, _⟩ := dyadic_outer_approx_seq hK₂cl hK₂bdd
  let O₁ (N : ℕ) : Set (Fin 2 → ℝ) := ⋃ pq ∈ S₁ N, dyadicSq N pq.1 pq.2
  let O₂ (N : ℕ) : Set (Fin 2 → ℝ) := ⋃ pq ∈ S₂ N, dyadicSq N pq.1 pq.2
  have mO₁ (N : ℕ) : MeasurableSet (O₁ N) :=
    Finset.measurableSet_biUnion _ fun pq _ => measurableSet_dyadicSq N pq.1 pq.2
  have mO₂ (N : ℕ) : MeasurableSet (O₂ N) :=
    Finset.measurableSet_biUnion _ fun pq _ => measurableSet_dyadicSq N pq.1 pq.2
  have hinter12 : (⋂ N, O₁ N ∩ O₂ N) = K_cut := by
    rw [iInter_inter_distrib, hinter₁, hinter₂]
  have htendO : Tendsto (fun N => volume (O₁ N ∩ O₂ N)) atTop (𝓝 (volume K_cut)) := by
    rw [← hinter12]
    exact MeasureTheory.tendsto_measure_iInter_atTop
      (fun N => ((mO₁ N).inter (mO₂ N)).nullMeasurableSet)
      (fun m n hmn => inter_subset_inter (hanti₁ hmn) (hanti₂ hmn))
      ⟨0, (hbO₁0.subset inter_subset_left).measure_lt_top.ne⟩
  have htendOR : Tendsto (fun N => volume.real (O₁ N ∩ O₂ N)) atTop (𝓝 (volume.real K_cut)) :=
    (ENNReal.continuousAt_toReal (hK₁bdd.subset inter_subset_left).measure_lt_top.ne).tendsto.comp
      htendO
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp htendOR) (δ / (4 * (σ + 1))) (by positivity)
  have hOvol : volume.real (O₁ N ∩ O₂ N) ≤ volume.real K_cut + δ / (4 * (σ + 1)) := by
    have h1 := hN N le_rfl
    rw [Real.dist_eq, abs_lt] at h1
    linarith
  let proj2 (x : Space) : Fin 2 → ℝ := fun k => (R.symm x) k.castSucc
  have hproj_cont : Continuous proj2 := continuous_pi fun k =>
    ((EuclideanSpace.proj k.castSucc : Space →L[ℝ] ℝ).continuous).comp R.symm.continuous
  have hstrip {Z : Set Space} (bZ : Bornology.IsBounded Z) {O : Set (Fin 2 → ℝ)}
      (hKint : lift ⁻¹' closure Z ⊆ interior O) :
      ∃ h > 0, ∀ x ∈ closure Z, |inner ℝ x v - d| ≤ h → proj2 x ∈ O := by
    let W : Set Space := closure Z \ (proj2 ⁻¹' interior O)
    have hWcomp : IsCompact W :=
      (Metric.isCompact_of_isClosed_isBounded isClosed_closure bZ.closure).diff
        (isOpen_interior.preimage hproj_cont)
    by_cases hWne : W.Nonempty
    · have hcont : Continuous (fun x : Space => |inner ℝ x v - d|) :=
        ((continuous_id.inner continuous_const).sub continuous_const).abs
      obtain ⟨x₀, hx₀W, hmin⟩ := hWcomp.exists_isMinOn hWne hcont.continuousOn
      have hx₀pos : 0 < |inner ℝ x₀ v - d| := by
        refine abs_pos.mpr (sub_ne_zero.mpr fun heq => hx₀W.2 ?_)
        refine hKint ?_
        have hrx : lift (proj2 x₀) = x₀ := by
          apply R.symm.injective; rw [R.symm_apply_apply]
          ext k; fin_cases k
          · rfl
          · rfl
          · change d = (R.symm x₀) 2; rw [← inner_apply_two_eq hR, heq]
        change lift (proj2 x₀) ∈ closure Z
        rw [hrx]
        exact hx₀W.1
      refine ⟨|inner ℝ x₀ v - d| / 2, by linarith, fun x hx hle => ?_⟩
      by_contra hnot
      have hxW : x ∈ W := ⟨hx, fun hint => hnot (interior_subset hint)⟩
      have hminx : |inner ℝ x₀ v - d| ≤ |inner ℝ x v - d| := hmin hxW
      linarith
    · refine ⟨1, one_pos, fun x hx _ => ?_⟩
      by_contra hnot
      exact hWne ⟨x, hx, fun hint => hnot (interior_subset hint)⟩
  obtain ⟨h₁, hh₁, hproj₁⟩ := hstrip b₁ (hK₁int N)
  obtain ⟨h₂, hh₂, hproj₂⟩ := hstrip b₂ (hK₂int N)
  set h : ℝ := min h₁ h₂ with hhdef
  have hh0 : 0 < h := lt_min hh₁ hh₂
  let s_step : ℝ := (2 : ℝ)⁻¹ ^ N
  let M : ℝ := max (max M₁ M₂) 0 + |d| + h + 2
  let E₁ : Set Space :=
    (⋃ pq ∈ S₁ N, cuboid ![(pq.1 : ℝ) * s_step, (pq.2 : ℝ) * s_step, d - h]
      ![((pq.1 : ℝ) + 1) * s_step, ((pq.2 : ℝ) + 1) * s_step, d]) ∪
    cuboid ![-M, -M, -M] ![M, M, d - h]
  let E₂ : Set Space :=
    (⋃ pq ∈ S₂ N, cuboid ![(pq.1 : ℝ) * s_step, (pq.2 : ℝ) * s_step, d]
      ![((pq.1 : ℝ) + 1) * s_step, ((pq.2 : ℝ) + 1) * s_step, d + h]) ∪
    cuboid ![-M, -M, d + h] ![M, M, M]
  have hE₁ : E₁ ∈ blocks := union_mem_blocks
    (finset_biUnion_mem_blocks (S₁ N) _ fun _ _ => cuboid_mem_blocks _ _) (cuboid_mem_blocks _ _)
  have hE₂ : E₂ ∈ blocks := union_mem_blocks
    (finset_biUnion_mem_blocks (S₂ N) _ fun _ _ => cuboid_mem_blocks _ _) (cuboid_mem_blocks _ _)
  have hbw : blockWallArea E₁ + blockWallArea E₂ - blockWallArea (E₁ ∪ E₂) =
      2 * volume.real (O₁ N ∩ O₂ N) := by
    refine blockWallArea_split_z hE₁ hE₂ hh0 (mO₁ N) (mO₂ N)
      (fun x hx => by
        rcases hx with hx1 | hx2
        · obtain ⟨pq, _, hxc⟩ := mem_iUnion₂.mp hx1; simpa using (hxc 2).2
        · have h2 := (hx2 2).2; simp only [Matrix.cons_val] at h2; linarith)
      (fun x hx => by
        rcases hx with hx1 | hx2
        · obtain ⟨pq, _, hxc⟩ := mem_iUnion₂.mp hx1; simpa using (hxc 2).1
        · have h2 := (hx2 2).1; simp only [Matrix.cons_val] at h2; linarith)
      (fun y z hz1 hz2 => by
        constructor
        · rintro (hx1 | hx2)
          · obtain ⟨pq, hpq, hxc⟩ := mem_iUnion₂.mp hx1
            exact mem_iUnion₂.mpr ⟨pq, hpq, ⟨(hxc 0).1, (hxc 0).2, (hxc 1).1, (hxc 1).2⟩⟩
          · have h2 := (hx2 2).2; simp only [Matrix.cons_val] at h2; linarith
        · intro hyO
          obtain ⟨pq, hpq, hyq⟩ := mem_iUnion₂.mp hyO
          left
          refine mem_iUnion₂.mpr ⟨pq, hpq, fun k => ?_⟩
          fin_cases k
          · exact ⟨hyq.1, hyq.2.1⟩
          · exact ⟨hyq.2.2.1, hyq.2.2.2⟩
          · exact ⟨hz1, hz2⟩)
      (fun y z hz1 hz2 => by
        constructor
        · rintro (hx1 | hx2)
          · obtain ⟨pq, hpq, hxc⟩ := mem_iUnion₂.mp hx1
            exact mem_iUnion₂.mpr ⟨pq, hpq, ⟨(hxc 0).1, (hxc 0).2, (hxc 1).1, (hxc 1).2⟩⟩
          · have h2 := (hx2 2).1; simp only [Matrix.cons_val] at h2; linarith
        · intro hyO
          obtain ⟨pq, hpq, hyq⟩ := mem_iUnion₂.mp hyO
          left
          refine mem_iUnion₂.mpr ⟨pq, hpq, fun k => ?_⟩
          fin_cases k
          · exact ⟨hyq.1, hyq.2.1⟩
          · exact ⟨hyq.2.2.1, hyq.2.2.2⟩
          · exact ⟨hz1, hz2⟩)
  have hcoord1 : ∀ x ∈ X₁, ∀ k : Fin 3, -M ≤ (R.symm x) k ∧ (R.symm x) k < M := fun x hx k => by
    have h1 := hM₁ hx
    rw [Metric.mem_closedBall, dist_zero_right] at h1
    have h2 : |(R.symm x) k| ≤ M₁ :=
      le_trans (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (R.symm x) k)
        (by simpa [R.symm.norm_map] using h1)
    rw [abs_le] at h2
    have hlt : M₁ < M := lt_of_le_of_lt ((le_max_left _ _).trans (le_max_left _ _))
      (by dsimp only [M]; linarith [abs_nonneg d])
    exact ⟨by linarith, by linarith⟩
  have hcoord2 : ∀ x ∈ X₂, ∀ k : Fin 3, -M ≤ (R.symm x) k ∧ (R.symm x) k < M := fun x hx k => by
    have h1 := hM₂ hx
    rw [Metric.mem_closedBall, dist_zero_right] at h1
    have h2 : |(R.symm x) k| ≤ M₂ :=
      le_trans (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (R.symm x) k)
        (by simpa [R.symm.norm_map] using h1)
    rw [abs_le] at h2
    have hlt : M₂ < M := lt_of_le_of_lt ((le_max_right _ _).trans (le_max_left _ _))
      (by dsimp only [M]; linarith [abs_nonneg d])
    exact ⟨by linarith, by linarith⟩
  have hX₁sub : X₁ ⊆ R '' E₁ := fun x hx => by
    have hxlt := hside₁ x hx
    refine ⟨R.symm x, ?_, R.apply_symm_apply x⟩
    have hz : (R.symm x) 2 = inner ℝ x v := (inner_apply_two_eq hR x).symm
    rcases lt_or_ge (inner ℝ x v) (d - h) with hlt | hge
    · right; intro k; fin_cases k
      · exact hcoord1 x hx 0
      · exact hcoord1 x hx 1
      · simp only [Fin.reduceFinMk, Matrix.cons_val]
        exact ⟨(hcoord1 x hx 2).1, by rw [hz]; exact hlt⟩
    · left
      have hle : |inner ℝ x v - d| ≤ h₁ :=
        (abs_le.mpr ⟨by linarith, by linarith⟩).trans (min_le_left h₁ h₂)
      obtain ⟨pq, hpq, hyq⟩ := mem_iUnion₂.mp (hproj₁ x (subset_closure hx) hle)
      refine mem_iUnion₂.mpr ⟨pq, hpq, fun k => ?_⟩
      fin_cases k
      · exact ⟨hyq.1, hyq.2.1⟩
      · exact ⟨hyq.2.2.1, hyq.2.2.2⟩
      · simp only [Fin.reduceFinMk, Matrix.cons_val]
        exact ⟨by linarith only [hz, hge], by linarith only [hz, hxlt]⟩
  have hX₂sub : X₂ ⊆ R '' E₂ := fun x hx => by
    have hxge := hside₂ x hx
    refine ⟨R.symm x, ?_, R.apply_symm_apply x⟩
    have hz : (R.symm x) 2 = inner ℝ x v := (inner_apply_two_eq hR x).symm
    rcases lt_or_ge (inner ℝ x v) (d + h) with hlt | hge
    · left
      have hle : |inner ℝ x v - d| ≤ h₂ :=
        (abs_le.mpr ⟨by linarith, by linarith⟩).trans (min_le_right h₁ h₂)
      obtain ⟨pq, hpq, hyq⟩ := mem_iUnion₂.mp (hproj₂ x (subset_closure hx) hle)
      refine mem_iUnion₂.mpr ⟨pq, hpq, fun k => ?_⟩
      fin_cases k
      · exact ⟨hyq.1, hyq.2.1⟩
      · exact ⟨hyq.2.2.1, hyq.2.2.2⟩
      · simp only [Fin.reduceFinMk, Matrix.cons_val]
        exact ⟨by linarith only [hz, hxge], by linarith only [hz, hlt]⟩
    · right; intro k; fin_cases k
      · exact hcoord2 x hx 0
      · exact hcoord2 x hx 1
      · simp only [Fin.reduceFinMk, Matrix.cons_val]
        exact ⟨by linarith only [hz, hge], (hcoord2 x hx 2).2⟩
  have hdisjQ : Disjoint (R '' E₁) (R '' E₂) :=
    (disjoint_image_iff R.injective).mpr (Set.disjoint_left.mpr fun x hx1 hx2 => by
      have k1 : x 2 < d := by
        rcases hx1 with h' | h'
        · obtain ⟨pq, _, hxc⟩ := mem_iUnion₂.mp h'; simpa using (hxc 2).2
        · have h2 := (h' 2).2; simp only [Matrix.cons_val] at h2; linarith
      have k2 : d ≤ x 2 := by
        rcases hx2 with h' | h'
        · obtain ⟨pq, _, hxc⟩ := mem_iUnion₂.mp h'; simpa using (hxc 2).1
        · have h2 := (h' 2).1; simp only [Matrix.cons_val] at h2; linarith
      linarith)
  have hrotLim (X : Set Space) (hX : X ∈ blocks) :
      Tendsto (perSquare s (R '' X)) atTop (𝓝 (σ * blockWallArea X)) := by
    refine (tendsto_div_sq_of_hasBlockSurfaceFactor hblk hX).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with t ht
    rw [perSquare, perSquare, grown_image_iso',
      hrot R _ (measurableSet_grown' ht (measurableSet_of_mem_blocks hX))
        (isBounded_grown' t (isBounded_of_mem_blocks hX))]
  have hQlim : Tendsto (fun t => perSquare s (R '' E₁) t + perSquare s (R '' E₂) t -
      perSquare s (R '' E₁ ∪ R '' E₂) t) atTop (𝓝 (2 * σ * volume.real (O₁ N ∩ O₂ N))) := by
    rw [← image_union]
    have h1 := ((hrotLim E₁ hE₁).add (hrotLim E₂ hE₂)).sub
      (hrotLim (E₁ ∪ E₂) (union_mem_blocks hE₁ hE₂))
    refine h1.trans_eq ?_
    rw [← mul_add, ← mul_sub, hbw]; ring
  have hev := eventually_atTop.mpr ((Metric.tendsto_atTop.mp hQlim) (δ / 2) (by linarith))
  filter_upwards [hev, eventually_gt_atTop 0] with t ht ht0
  rw [Real.dist_eq, abs_lt] at ht
  have hmono := shared_mono_region' hs
    (measurableSet_grown' ht0 m₁) (isBounded_grown' t b₁)
    (measurableSet_grown' ht0 (measurableSet_image_iso' R (measurableSet_of_mem_blocks hE₁)))
    (isBounded_grown' t (isBounded_image_iso' R (isBounded_of_mem_blocks hE₁)))
    (measurableSet_grown' ht0 m₂) (isBounded_grown' t b₂)
    (measurableSet_grown' ht0 (measurableSet_image_iso' R (measurableSet_of_mem_blocks hE₂)))
    (isBounded_grown' t (isBounded_image_iso' R (isBounded_of_mem_blocks hE₂)))
    (image_mono hX₁sub) (image_mono hX₂sub)
    (disjoint_image_of_injective (smul_right_injective Space ht0.ne') hdisjQ)
  rw [← grown_union, ← grown_union] at hmono
  have hle : perSquare s X₁ t + perSquare s X₂ t - perSquare s (X₁ ∪ X₂) t ≤
      perSquare s (R '' E₁) t + perSquare s (R '' E₂) t - perSquare s (R '' E₁ ∪ R '' E₂) t := by
    simp only [perSquare, ← add_div, ← sub_div]
    exact div_le_div_of_nonneg_right hmono (sq_nonneg t)
  have hObound : 2 * σ * volume.real (O₁ N ∩ O₂ N) ≤ 2 * σ * volume.real K_cut + δ / 2 := by
    have h1 : 2 * σ * (δ / (4 * (σ + 1))) ≤ δ / 2 := by
      have h2 : 2 * σ * (δ / (4 * (σ + 1))) ≤ 2 * (σ + 1) * (δ / (4 * (σ + 1))) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      have h3 : 2 * (σ + 1) * (δ / (4 * (σ + 1))) = δ / 2 := by field_simp; ring
      linarith
    nlinarith
  have hKeq : K_cut = {y : Fin 2 → ℝ |
      orthoFrame v (WithLp.toLp 2 ![y 0, y 1, d]) ∈ closure X₁ ∩ closure X₂} := rfl
  rw [hKeq] at hObound
  linarith

theorem plane_gluing_shared_tendsto {s : Set Space → ℝ} {σ : ℝ}
    (hs : IsRegionEntropy s) (hrot : RotationInvariant s) (hblk : HasBlockSurfaceFactor s σ)
    {X₁ X₂ : Set Space} (m₁ : MeasurableSet X₁) (b₁ : Bornology.IsBounded X₁)
    (m₂ : MeasurableSet X₂) (b₂ : Bornology.IsBounded X₂)
    {v : Space} (hv : ‖v‖ = 1) (d : ℝ)
    (hside₁ : ∀ x ∈ X₁, inner ℝ x v < d) (hside₂ : ∀ x ∈ X₂, d ≤ inner ℝ x v)
    {U : Set (Fin 2 → ℝ)} (hUopen : IsOpen U)
    (hthick : ∀ y ∈ U, ∃ r > 0,
      (∀ y' : Fin 2 → ℝ, dist y' y < r → ∀ z ∈ Ioo (d - r) d,
        orthoFrame v (WithLp.toLp 2 ![y' 0, y' 1, z]) ∈ X₁) ∧
      (∀ y' : Fin 2 → ℝ, dist y' y < r → ∀ z ∈ Ico d (d + r),
        orthoFrame v (WithLp.toLp 2 ![y' 0, y' 1, z]) ∈ X₂))
    (hnull_bd : volume ({y : Fin 2 → ℝ |
      orthoFrame v (WithLp.toLp 2 ![y 0, y 1, d]) ∈ closure X₁ ∩ closure X₂} \ U) = 0) :
    Tendsto (fun t : ℝ => perSquare s X₁ t + perSquare s X₂ t - perSquare s (X₁ ∪ X₂) t)
      atTop (𝓝 (2 * σ * volume.real U)) := by
  classical
  have hσ0 : 0 ≤ σ :=
    factor_nonneg hs.toIsBlockEntropy (hasSurfaceFactor_of_hasBlockSurfaceFactor hblk)
  let R := orthoFrame v
  let K_cut : Set (Fin 2 → ℝ) := {y | R (WithLp.toLp 2 ![y 0, y 1, d]) ∈ closure X₁ ∩ closure X₂}
  have hUsubK : U ⊆ K_cut := by
    intro y hy
    obtain ⟨r, hr0, h1, h2⟩ := hthick y hy
    refine ⟨Metric.mem_closure_iff.mpr fun ρ hρ => ?_,
      subset_closure (h2 y (by simpa using hr0) d ⟨le_rfl, by linarith⟩)⟩
    set ε := min (r / 2) (ρ / 2) with hεdef
    have hε0 : 0 < ε := lt_min (by linarith) (by linarith)
    refine ⟨R (WithLp.toLp 2 ![y 0, y 1, d - ε]),
      h1 y (by simpa using hr0) (d - ε) ⟨by linarith [min_le_left (r / 2) (ρ / 2)], by linarith⟩,
      ?_⟩
    rw [dist_eq_norm, ← R.map_sub, R.norm_map]
    have hsq : ‖(WithLp.toLp 2 ![y 0, y 1, d] : Space) - WithLp.toLp 2 ![y 0, y 1, d - ε]‖ ^ 2 =
        ε ^ 2 := by
      rw [norm_sq_eq_sum_coords]
      simp only [PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      ring
    have hnorm : ‖(WithLp.toLp 2 ![y 0, y 1, d] : Space) - WithLp.toLp 2 ![y 0, y 1, d - ε]‖ = ε :=
      (sq_eq_sq₀ (norm_nonneg _) hε0.le).mp hsq
    rw [hnorm]
    exact lt_of_le_of_lt (min_le_right (r / 2) (ρ / 2)) (by linarith)
  have hvolK : volume.real K_cut = volume.real U := by
    have hvol : volume K_cut = volume U :=
      measure_congr (ae_eq_set.mpr ⟨hnull_bd, by
        rw [Set.sdiff_eq_empty.mpr hUsubK, measure_empty]⟩)
    simp only [Measure.real, hvol]
  have hUbdd : Bornology.IsBounded U := by
    obtain ⟨M₂, hM₂⟩ := (Metric.isBounded_iff_subset_closedBall 0).mp b₂
    have hclM₂ : closure X₂ ⊆ Metric.closedBall 0 M₂ :=
      closure_minimal hM₂ Metric.isClosed_closedBall
    refine (Metric.isBounded_iff_subset_closedBall 0).mpr ⟨M₂, fun y hy => ?_⟩
    have h1 := hclM₂ (hUsubK hy).2
    rw [Metric.mem_closedBall, dist_zero_right, R.norm_map] at h1
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg ((norm_nonneg _).trans h1)]
    intro k
    have hk : ‖(WithLp.toLp 2 ![y 0, y 1, d] : Space) k.castSucc‖ ≤
        ‖(WithLp.toLp 2 ![y 0, y 1, d] : Space)‖ := PiLp.norm_apply_le _ _
    fin_cases k <;> exact hk.trans h1
  rw [Metric.tendsto_atTop]
  intro δ hδ
  obtain ⟨N, S, hSin, hOin_vol⟩ := dyadic_inner_approx hUopen hUbdd
    (show 0 < δ / (4 * (σ + 1)) by positivity)
  let O_in : Set (Fin 2 → ℝ) := ⋃ pq ∈ S, dyadicSq N pq.1 pq.2
  let K_in : Set (Fin 2 → ℝ) := ⋃ pq ∈ S, dyadicClosedSq N pq.1 pq.2
  have hK_in_comp : IsCompact K_in :=
    S.isCompact_biUnion fun pq _ => isCompact_dyadicClosedSq N pq.1 pq.2
  have hK_in_sub : K_in ⊆ U := fun y hy => by
    obtain ⟨pq, hpq, hyq⟩ := mem_iUnion₂.mp hy
    exact hSin pq hpq hyq
  let rFun (y : Fin 2 → ℝ) : ℝ := if h : y ∈ U then (hthick y h).choose else 1
  have hrFun_pos (y : Fin 2 → ℝ) : 0 < rFun y := by
    dsimp only [rFun]; split_ifs with h
    · exact (hthick y h).choose_spec.1
    · exact one_pos
  have hcov : K_in ⊆ ⋃ y ∈ K_in, Metric.ball y (rFun y) := fun y hy =>
    mem_iUnion₂.mpr ⟨y, hy, Metric.mem_ball_self (hrFun_pos y)⟩
  obtain ⟨Fset, hFsub, hFfin, hFcov⟩ := hK_in_comp.elim_finite_subcover_image
    (fun y _ => Metric.isOpen_ball) hcov
  let F : Finset (Fin 2 → ℝ) := hFfin.toFinset
  have hr₀_ex : ∃ r₀ > 0, ∀ y ∈ K_in,
      (∀ z ∈ Ioo (d - r₀) d, R (WithLp.toLp 2 ![y 0, y 1, z]) ∈ X₁) ∧
      (∀ z ∈ Ico d (d + r₀), R (WithLp.toLp 2 ![y 0, y 1, z]) ∈ X₂) := by
    by_cases hFne : F.Nonempty
    · refine ⟨F.inf' hFne rFun,
        (Finset.lt_inf'_iff hFne).mpr fun y _ => hrFun_pos y, fun y hy => ?_⟩
      obtain ⟨y₀, hy₀Fset, hyball⟩ := mem_iUnion₂.mp (hFcov hy)
      have hy₀F : y₀ ∈ F := hFfin.mem_toFinset.mpr hy₀Fset
      have hy₀U : y₀ ∈ U := hK_in_sub (hFsub hy₀Fset)
      have hle : F.inf' hFne rFun ≤ rFun y₀ := Finset.inf'_le rFun hy₀F
      have hreq : rFun y₀ = (hthick y₀ hy₀U).choose := dite_eq_left hy₀U
      rw [Metric.mem_ball, hreq] at hyball
      rw [hreq] at hle
      have hspec := (hthick y₀ hy₀U).choose_spec.2
      exact ⟨fun z hz => hspec.1 y hyball z ⟨by linarith [hz.1], hz.2⟩,
        fun z hz => hspec.2 y hyball z ⟨hz.1, by linarith [hz.2]⟩⟩
    · refine ⟨1, one_pos, fun y hy => ?_⟩
      obtain ⟨y₀, hy₀Fset, _⟩ := mem_iUnion₂.mp (hFcov hy)
      exact False.elim (hFne ⟨y₀, hFfin.mem_toFinset.mpr hy₀Fset⟩)
  obtain ⟨r₀, hr₀pos, hr₀mem⟩ := hr₀_ex
  let h : ℝ := r₀ / 2
  have hh0 : 0 < h := by positivity
  let s_step : ℝ := (2 : ℝ)⁻¹ ^ N
  let A : Set Space := ⋃ pq ∈ S,
    cuboid ![(pq.1 : ℝ) * s_step, (pq.2 : ℝ) * s_step, d - h]
      ![((pq.1 : ℝ) + 1) * s_step, ((pq.2 : ℝ) + 1) * s_step, d]
  let B : Set Space := ⋃ pq ∈ S,
    cuboid ![(pq.1 : ℝ) * s_step, (pq.2 : ℝ) * s_step, d]
      ![((pq.1 : ℝ) + 1) * s_step, ((pq.2 : ℝ) + 1) * s_step, d + h]
  have hAblk : A ∈ blocks := finset_biUnion_mem_blocks S _ fun _ _ => cuboid_mem_blocks _ _
  have hBblk : B ∈ blocks := finset_biUnion_mem_blocks S _ fun _ _ => cuboid_mem_blocks _ _
  have hAsub : R '' A ⊆ X₁ := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨pq, hpq, hxc⟩ := mem_iUnion₂.mp hx
    have hyK : (![x 0, x 1] : Fin 2 → ℝ) ∈ K_in :=
      mem_iUnion₂.mpr ⟨pq, hpq, ⟨(hxc 0).1, (hxc 0).2.le, (hxc 1).1, (hxc 1).2.le⟩⟩
    have hxvec : WithLp.toLp 2
        ![(![x 0, x 1] : Fin 2 → ℝ) 0, (![x 0, x 1] : Fin 2 → ℝ) 1, x 2] = x := by
      ext k; fin_cases k <;> rfl
    rw [← hxvec]
    exact (hr₀mem _ hyK).1 (x 2)
      ⟨by have h2 := (hxc 2).1; simp only [Matrix.cons_val, h] at h2; linarith,
       by simpa using (hxc 2).2⟩
  have hBsub : R '' B ⊆ X₂ := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨pq, hpq, hxc⟩ := mem_iUnion₂.mp hx
    have hyK : (![x 0, x 1] : Fin 2 → ℝ) ∈ K_in :=
      mem_iUnion₂.mpr ⟨pq, hpq, ⟨(hxc 0).1, (hxc 0).2.le, (hxc 1).1, (hxc 1).2.le⟩⟩
    have hxvec : WithLp.toLp 2
        ![(![x 0, x 1] : Fin 2 → ℝ) 0, (![x 0, x 1] : Fin 2 → ℝ) 1, x 2] = x := by
      ext k; fin_cases k <;> rfl
    rw [← hxvec]
    exact (hr₀mem _ hyK).2 (x 2)
      ⟨by simpa using (hxc 2).1,
       by have h2 := (hxc 2).2; simp only [Matrix.cons_val, h] at h2; linarith⟩
  have hbw : blockWallArea A + blockWallArea B - blockWallArea (A ∪ B) = 2 * volume.real O_in := by
    have h1 := blockWallArea_split_z hAblk hBblk hh0
      (Finset.measurableSet_biUnion S fun pq _ => measurableSet_dyadicSq N pq.1 pq.2)
      (Finset.measurableSet_biUnion S fun pq _ => measurableSet_dyadicSq N pq.1 pq.2)
      (fun x hx => by obtain ⟨pq, _, hxc⟩ := mem_iUnion₂.mp hx; simpa using (hxc 2).2)
      (fun x hx => by obtain ⟨pq, _, hxc⟩ := mem_iUnion₂.mp hx; simpa using (hxc 2).1)
      (fun y z hz1 hz2 => by
        constructor
        · intro hx
          obtain ⟨pq, hpq, hxc⟩ := mem_iUnion₂.mp hx
          exact mem_iUnion₂.mpr ⟨pq, hpq, ⟨(hxc 0).1, (hxc 0).2, (hxc 1).1, (hxc 1).2⟩⟩
        · intro hy
          obtain ⟨pq, hpq, hyq⟩ := mem_iUnion₂.mp hy
          refine mem_iUnion₂.mpr ⟨pq, hpq, fun k => ?_⟩
          fin_cases k
          · exact ⟨hyq.1, hyq.2.1⟩
          · exact ⟨hyq.2.2.1, hyq.2.2.2⟩
          · exact ⟨hz1, hz2⟩)
      (fun y z hz1 hz2 => by
        constructor
        · intro hx
          obtain ⟨pq, hpq, hxc⟩ := mem_iUnion₂.mp hx
          exact mem_iUnion₂.mpr ⟨pq, hpq, ⟨(hxc 0).1, (hxc 0).2, (hxc 1).1, (hxc 1).2⟩⟩
        · intro hy
          obtain ⟨pq, hpq, hyq⟩ := mem_iUnion₂.mp hy
          refine mem_iUnion₂.mpr ⟨pq, hpq, fun k => ?_⟩
          fin_cases k
          · exact ⟨hyq.1, hyq.2.1⟩
          · exact ⟨hyq.2.2.1, hyq.2.2.2⟩
          · exact ⟨hz1, hz2⟩)
    simpa [inter_self] using h1
  have hrotLim (X : Set Space) (hX : X ∈ blocks) :
      Tendsto (perSquare s (R '' X)) atTop (𝓝 (σ * blockWallArea X)) := by
    refine (tendsto_div_sq_of_hasBlockSurfaceFactor hblk hX).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with t ht
    rw [perSquare, perSquare, grown_image_iso',
      hrot R _ (measurableSet_grown' ht (measurableSet_of_mem_blocks hX))
        (isBounded_grown' t (isBounded_of_mem_blocks hX))]
  have hABlim : Tendsto (fun t => perSquare s (R '' A) t + perSquare s (R '' B) t -
      perSquare s (R '' A ∪ R '' B) t) atTop (𝓝 (2 * σ * volume.real O_in)) := by
    rw [← image_union]
    have h1 := ((hrotLim A hAblk).add (hrotLim B hBblk)).sub
      (hrotLim (A ∪ B) (union_mem_blocks hAblk hBblk))
    refine h1.trans_eq ?_
    rw [← mul_add, ← mul_sub, hbw]; ring
  have hdisjX : Disjoint X₁ X₂ :=
    Set.disjoint_left.mpr fun x hx1 hx2 => by linarith [hside₁ x hx1, hside₂ x hx2]
  have hlo_ev := eventually_atTop.mpr ((Metric.tendsto_atTop.mp hABlim) (δ / 2) (by linarith))
  have hup_half := plane_gluing_shared_limsup hs hrot hblk m₁ b₁ m₂ b₂ hv d hside₁ hside₂
    (by linarith : 0 < δ / 2)
  rw [hvolK] at hup_half
  have hall : ∀ᶠ t in atTop,
      dist (perSquare s X₁ t + perSquare s X₂ t - perSquare s (X₁ ∪ X₂) t)
        (2 * σ * volume.real U) < δ := by
    filter_upwards [hup_half, hlo_ev, eventually_gt_atTop 0] with t htu htl ht0
    rw [Real.dist_eq, abs_lt] at htl ⊢
    have hmono := shared_mono_region' hs
      (measurableSet_grown' ht0 (measurableSet_image_iso' R (measurableSet_of_mem_blocks hAblk)))
      (isBounded_grown' t (isBounded_image_iso' R (isBounded_of_mem_blocks hAblk)))
      (measurableSet_grown' ht0 m₁) (isBounded_grown' t b₁)
      (measurableSet_grown' ht0 (measurableSet_image_iso' R (measurableSet_of_mem_blocks hBblk)))
      (isBounded_grown' t (isBounded_image_iso' R (isBounded_of_mem_blocks hBblk)))
      (measurableSet_grown' ht0 m₂) (isBounded_grown' t b₂)
      (image_mono hAsub) (image_mono hBsub)
      (disjoint_image_of_injective (smul_right_injective Space ht0.ne') hdisjX)
    rw [← grown_union, ← grown_union] at hmono
    have hle : perSquare s (R '' A) t + perSquare s (R '' B) t - perSquare s (R '' A ∪ R '' B) t ≤
        perSquare s X₁ t + perSquare s X₂ t - perSquare s (X₁ ∪ X₂) t := by
      simp only [perSquare, ← add_div, ← sub_div]
      exact div_le_div_of_nonneg_right hmono (sq_nonneg t)
    have hOlo : 2 * σ * volume.real U - δ / 2 ≤ 2 * σ * volume.real O_in := by
      have h1 : 2 * σ * (δ / (4 * (σ + 1))) ≤ δ / 2 := by
        have h2 : 2 * σ * (δ / (4 * (σ + 1))) ≤ 2 * (σ + 1) * (δ / (4 * (σ + 1))) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        have h3 : 2 * (σ + 1) * (δ / (4 * (σ + 1))) = δ / 2 := by field_simp; ring
        linarith
      nlinarith
    exact ⟨by linarith, by linarith⟩
  exact eventually_atTop.mp hall

theorem plane_gluing_has_surface_factor {s : Set Space → ℝ} {σ L₁ L₂ : ℝ}
    (hs : IsRegionEntropy s) (hrot : RotationInvariant s) (hblk : HasBlockSurfaceFactor s σ)
    {X₁ X₂ : Set Space} (m₁ : MeasurableSet X₁) (b₁ : Bornology.IsBounded X₁)
    (m₂ : MeasurableSet X₂) (b₂ : Bornology.IsBounded X₂)
    {v : Space} (hv : ‖v‖ = 1) (d : ℝ)
    (hside₁ : ∀ x ∈ X₁, inner ℝ x v < d) (hside₂ : ∀ x ∈ X₂, d ≤ inner ℝ x v)
    {U : Set (Fin 2 → ℝ)} (hUopen : IsOpen U)
    (hthick : ∀ y ∈ U, ∃ r > 0,
      (∀ y' : Fin 2 → ℝ, dist y' y < r → ∀ z ∈ Ioo (d - r) d,
        orthoFrame v (WithLp.toLp 2 ![y' 0, y' 1, z]) ∈ X₁) ∧
      (∀ y' : Fin 2 → ℝ, dist y' y < r → ∀ z ∈ Ico d (d + r),
        orthoFrame v (WithLp.toLp 2 ![y' 0, y' 1, z]) ∈ X₂))
    (hnull_bd : volume ({y : Fin 2 → ℝ |
      orthoFrame v (WithLp.toLp 2 ![y 0, y 1, d]) ∈ closure X₁ ∩ closure X₂} \ U) = 0)
    (h₁ : Tendsto (perSquare s X₁) atTop (𝓝 L₁))
    (h₂ : Tendsto (perSquare s X₂) atTop (𝓝 L₂)) :
    Tendsto (perSquare s (X₁ ∪ X₂)) atTop (𝓝 (L₁ + L₂ - 2 * σ * volume.real U)) := by
  have hsh := plane_gluing_shared_tendsto hs hrot hblk m₁ b₁ m₂ b₂ hv d hside₁ hside₂
    hUopen hthick hnull_bd
  refine ((h₁.add h₂).sub hsh).congr fun t => by ring

private theorem cuboid_pair_shared_tendsto {s : Set Space → ℝ} {σ : ℝ}
    (hblk : HasBlockSurfaceFactor s σ) (i : Fin 3) (a b : Fin 3 → ℝ) (c : ℝ)
    (hab : ∀ j ≠ i, a j < b j) (hac : a i < c) (hcb : c < b i) :
    Tendsto (fun t =>
      perSquare s (cuboid a (Function.update b i c)) t +
      perSquare s (cuboid (Function.update a i c) b) t -
      perSquare s (cuboid a b) t) atTop
      (𝓝 (2 * σ * ∏ j ∈ Finset.univ.erase i, (b j - a j))) := by
  have h1 := tendsto_div_sq_of_hasBlockSurfaceFactor hblk
    (cuboid_mem_blocks a (Function.update b i c))
  have h2 := tendsto_div_sq_of_hasBlockSurfaceFactor hblk
    (cuboid_mem_blocks (Function.update a i c) b)
  have h3 := tendsto_div_sq_of_hasBlockSurfaceFactor hblk (cuboid_mem_blocks a b)
  have hb1 : ∀ j, a j < Function.update b i c j := fun j => by
    by_cases hj : j = i
    · subst hj; simpa using hac
    · simpa [hj] using hab j hj
  have hb2 : ∀ j, Function.update a i c j < b j := fun j => by
    by_cases hj : j = i
    · subst hj; simpa using hcb
    · simpa [hj] using hab j hj
  have hb3 : ∀ j, a j < b j := fun j => by
    by_cases hj : j = i
    · subst hj; exact hac.trans hcb
    · exact hab j hj
  rw [blockWallArea_cuboid hb1] at h1
  rw [blockWallArea_cuboid hb2] at h2
  rw [blockWallArea_cuboid hb3] at h3
  refine ((h1.add h2).sub h3).trans_eq ?_
  fin_cases i
  · dsimp only
    rw [show Finset.univ.erase (⟨0, by decide⟩ : Fin 3) = {1, 2} by decide,
      Finset.prod_pair (by decide : (1 : Fin 3) ≠ 2)]
    simp only [wallArea, Pi.sub_apply, Fin.zero_eta, Function.update_self,
      Function.update_of_ne (by decide : (1 : Fin 3) ≠ 0),
      Function.update_of_ne (by decide : (2 : Fin 3) ≠ 0)]
    ring
  · dsimp only
    rw [show Finset.univ.erase (⟨1, by decide⟩ : Fin 3) = {0, 2} by decide,
      Finset.prod_pair (by decide : (0 : Fin 3) ≠ 2)]
    simp only [wallArea, Pi.sub_apply, Fin.mk_one, Function.update_self,
      Function.update_of_ne (by decide : (0 : Fin 3) ≠ 1),
      Function.update_of_ne (by decide : (2 : Fin 3) ≠ 1)]
    ring
  · dsimp only
    rw [show Finset.univ.erase (⟨2, by decide⟩ : Fin 3) = {0, 1} by decide,
      Finset.prod_pair (by decide : (0 : Fin 3) ≠ 1)]
    simp only [wallArea, Pi.sub_apply, Fin.reduceFinMk, Function.update_self,
      Function.update_of_ne (by decide : (0 : Fin 3) ≠ 2),
      Function.update_of_ne (by decide : (1 : Fin 3) ≠ 2)]
    ring

theorem box_diff_has_surface_factor {s : Set Space → ℝ} {σ L : ℝ}
    (hs : IsRegionEntropy s) (hblk : HasBlockSurfaceFactor s σ)
    {a b : Fin 3 → ℝ} (hab : ∀ j, a j < b j)
    {K : Set Space} (mK : MeasurableSet K) {δ : ℝ} (hδ : 0 < δ)
    (hclear : ∀ x ∈ K, ∀ j : Fin 3, a j + δ ≤ x j ∧ x j ≤ b j - δ)
    (hK : Tendsto (perSquare s K) atTop (𝓝 L)) :
    Tendsto (perSquare s (cuboid a b \ K)) atTop (𝓝 (σ * wallArea (b - a) + L)) := by
  have hσ0 : 0 ≤ σ :=
    factor_nonneg hs.toIsBlockEntropy (hasSurfaceFactor_of_hasBlockSurfaceFactor hblk)
  have hKsub : K ⊆ cuboid a b := fun x hx j =>
    ⟨by linarith [(hclear x hx j).1], by linarith [(hclear x hx j).2]⟩
  have bK : Bornology.IsBounded K := (isBounded_cuboid a b).subset hKsub
  have mC : MeasurableSet (cuboid a b) := measurableSet_cuboid a b
  have bC : Bornology.IsBounded (cuboid a b) := isBounded_cuboid a b
  let S : Fin 3 → ℝ := b - a
  have hS : ∀ j, 0 < S j := fun j => sub_pos.mpr (hab j)
  let shiftVec : Space := WithLp.toLp 2 a
  let K₀ : Set Space := (· + (-shiftVec)) '' K
  have mK₀ : MeasurableSet K₀ := measurableSet_shift' (-shiftVec) mK
  have bK₀ : Bornology.IsBounded K₀ := isBounded_shift' (-shiftVec) bK
  have hclear₀ : ∀ x ∈ K₀, ∀ j : Fin 3, δ ≤ x j ∧ x j ≤ S j - δ := by
    rintro _ ⟨y, hy, rfl⟩ j
    have h1 := hclear y hy j
    simp only [PiLp.add_apply, PiLp.neg_apply, shiftVec, S, Pi.sub_apply]
    exact ⟨by linarith, by linarith⟩
  have hK₀sub : K₀ ⊆ box S := fun x hx j => by
    simp only [Pi.zero_apply]
    exact ⟨by linarith [(hclear₀ x hx j).1], by linarith [(hclear₀ x hx j).2]⟩
  have hdiff_shift : cuboid a b \ K = (· + shiftVec) '' (box S \ K₀) := by
    ext x
    simp only [Set.mem_sdiff, mem_image, K₀]
    constructor
    · rintro ⟨hxC, hxK⟩
      refine ⟨x - shiftVec, ⟨fun j => ?_, ?_⟩, sub_add_cancel x shiftVec⟩
      · have h1 := hxC j
        simp only [PiLp.sub_apply, shiftVec, S, Pi.sub_apply, Pi.zero_apply]
        exact ⟨by linarith, by linarith⟩
      · rintro ⟨y, hyK, hyx⟩
        have hy_eq : y = x := by
          have := congrArg (· + shiftVec) hyx
          simpa [sub_eq_add_neg, add_assoc] using this
        exact hxK (hy_eq ▸ hyK)
    · rintro ⟨y, ⟨hyB, hyK₀⟩, rfl⟩
      refine ⟨fun j => ?_, fun hxK => hyK₀ ⟨y + shiftVec, hxK, by simp⟩⟩
      have h1 := hyB j
      simp only [PiLp.add_apply, shiftVec, S, Pi.sub_apply, Pi.zero_apply] at h1 ⊢
      exact ⟨by linarith, by linarith⟩
  have hK₀ten : Tendsto (perSquare s K₀) atTop (𝓝 L) := by
    refine hK.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with t ht
    exact (perSquare_shift hs mK bK (-shiftVec) ht).symm
  suffices hgoal : Tendsto (perSquare s (box S \ K₀)) atTop (𝓝 (σ * wallArea S + L)) by
    refine hgoal.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with t ht
    rw [hdiff_shift]
    exact (perSquare_shift hs ((measurableSet_cuboid 0 S).diff mK₀)
      ((isBounded_cuboid 0 S).subset Set.sdiff_subset) shiftVec ht).symm
  have hδS : ∀ j, 2 * δ ≤ S j ∨ K₀ = ∅ := fun j => by
    by_cases hne : K₀.Nonempty
    · left; obtain ⟨x, hx⟩ := hne; linarith [(hclear₀ x hx j).1, (hclear₀ x hx j).2]
    · right; exact Set.not_nonempty_iff_eq_empty.mp hne
  by_cases hK₀empty : K₀ = ∅
  · rw [hK₀empty, Set.sdiff_empty]
    have hL0 : L = 0 := tendsto_nhds_unique hK₀ten (by
      rw [hK₀empty]
      simpa [blockWallArea_empty, mul_zero] using
        tendsto_div_sq_of_hasBlockSurfaceFactor hblk empty_mem_blocks)
    rw [hL0, add_zero, ← blockWallArea_box hS]
    exact tendsto_div_sq_of_hasBlockSurfaceFactor hblk (cuboid_mem_blocks 0 S)
  have h2δ : ∀ j, 2 * δ ≤ S j := fun j => (hδS j).resolve_right hK₀empty
  have hδ2 : 0 < δ / 2 := by positivity
  rw [Metric.tendsto_atTop]
  intro e he
  have hup_ev : ∀ᶠ t in atTop, perSquare s (box S \ K₀) t < σ * wallArea S + L + e := by
    have hbox_ten : Tendsto (perSquare s (box S)) atTop (𝓝 (σ * wallArea S)) := by
      rw [← blockWallArea_box hS]
      exact tendsto_div_sq_of_hasBlockSurfaceFactor hblk (cuboid_mem_blocks 0 S)
    have hsum_ten := hbox_ten.add hK₀ten
    have hev := (Metric.tendsto_atTop.mp hsum_ten) e he
    obtain ⟨t₀, ht₀⟩ := hev
    filter_upwards [eventually_ge_atTop t₀, eventually_gt_atTop 0] with t ht ht0
    have h1 := ht₀ t ht
    rw [Real.dist_eq, abs_lt] at h1
    have htri := hs.triangle (grown t (box S \ K₀)) (grown t K₀)
      (measurableSet_grown' ht0 ((measurableSet_cuboid 0 S).diff mK₀))
      (isBounded_grown' t ((isBounded_cuboid 0 S).subset Set.sdiff_subset))
      (measurableSet_grown' ht0 mK₀) (isBounded_grown' t bK₀)
      (disjoint_image_of_injective (smul_right_injective Space ht0.ne') disjoint_sdiff_self_left)
    rw [← grown_union, Set.sdiff_union_of_subset hK₀sub] at htri
    have hdiv : perSquare s (box S \ K₀) t ≤ perSquare s (box S) t + perSquare s K₀ t := by
      simp only [perSquare, ← add_div]
      exact div_le_div_of_nonneg_right htri (sq_nonneg t)
    linarith
  have hwall_nn : 0 ≤ wallArea S := by
    rw [wallArea]; have := hS 0; have := hS 1; have := hS 2; positivity
  obtain ⟨m, hm⟩ := exists_nat_gt (4 * (σ * wallArea S + 1) / e)
  set M : ℕ := m + 1 with hMdef
  have hMpos : (0 : ℝ) < (M : ℝ) := by positivity
  have hMerr : 2 * (σ * wallArea S) / (M : ℝ) < e / 2 := by
    have hm1 : 4 * (σ * wallArea S + 1) / e < (M : ℝ) := lt_trans hm (by push_cast [hMdef]; linarith)
    have hm2 := (div_lt_iff₀ he).mp hm1
    rw [div_lt_iff₀ hMpos]
    nlinarith [mul_nonneg hσ0 hwall_nn]
  let W₀ : Set Space := box S \ K₀
  have mW₀ : MeasurableSet W₀ := (measurableSet_cuboid 0 S).diff mK₀
  have bW₀ : Bornology.IsBounded W₀ := (isBounded_cuboid 0 S).subset Set.sdiff_subset
  let gridVec (p : Fin 3 → Fin M) : Space := WithLp.toLp 2 fun j => (p j : ℝ) * S j
  let cellBox (p : Fin 3 → Fin M) : Set Space :=
    cuboid (fun j => (p j : ℝ) * S j) (fun j => ((p j : ℝ) + 1) * S j)
  let Kp (p : Fin 3 → Fin M) : Set Space := (· + gridVec p) '' K₀
  let Wp (p : Fin 3 → Fin M) : Set Space := (· + gridVec p) '' W₀
  have hWp_eq (p : Fin 3 → Fin M) : Wp p = cellBox p \ Kp p := by
    ext x
    simp only [Wp, Kp, W₀, cellBox, mem_image, Set.mem_sdiff]
    constructor
    · rintro ⟨y, ⟨hyB, hyK⟩, rfl⟩
      refine ⟨fun j => ?_, ?_⟩
      · have hj := hyB j
        simp only [gridVec, PiLp.add_apply, Pi.zero_apply] at hj ⊢
        exact ⟨by linarith, by linarith⟩
      · rintro ⟨z, hzK, hzy⟩
        exact hyK ((add_right_cancel hzy) ▸ hzK)
    · rintro ⟨hxC, hxK⟩
      refine ⟨x - gridVec p, ⟨fun j => ?_, fun h => hxK ⟨x - gridVec p, h, sub_add_cancel _ _⟩⟩,
        sub_add_cancel _ _⟩
      have hj := hxC j
      simp only [gridVec, PiLp.sub_apply, Pi.zero_apply] at hj ⊢
      exact ⟨by linarith, by linarith⟩
  let Qm : Set Space := box (fun j => (M : ℝ) * S j)
  let Zm : Set Space := ⋃ p : Fin 3 → Fin M, Kp p
  let Wm : Set Space := ⋃ p : Fin 3 → Fin M, Wp p
  have hQm_union : Qm = ⋃ p : Fin 3 → Fin M, cellBox p := by
    ext x
    simp only [Qm, box, cellBox, mem_iUnion]
    constructor
    · intro hx
      have hcoord (j : Fin 3) : ∃ k : Fin M,
          (k : ℝ) * S j ≤ x j ∧ x j < ((k : ℝ) + 1) * S j := by
        have hj := hx j
        have hfl : ⌊x j / S j⌋₊ < M :=
          (Nat.floor_lt (div_nonneg hj.1 (hS j).le)).mpr ((div_lt_iff₀ (hS j)).mpr hj.2)
        refine ⟨⟨⌊x j / S j⌋₊, hfl⟩, ?_, ?_⟩
        · exact (le_div_iff₀ (hS j)).mp (Nat.floor_le (div_nonneg hj.1 (hS j).le))
        · exact (div_lt_iff₀ (hS j)).mp (Nat.lt_floor_add_one _)
      choose p hp using hcoord
      exact ⟨p, hp⟩
    · rintro ⟨p, hp⟩ j
      have hj := hp j
      have hp1 : ((p j : ℕ) + 1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast (p j).isLt
      exact ⟨le_trans (mul_nonneg (Nat.cast_nonneg _) (hS j).le) hj.1,
        lt_of_lt_of_le hj.2 (mul_le_mul_of_nonneg_right hp1 (hS j).le)⟩
  have hKp_sub (p : Fin 3 → Fin M) : Kp p ⊆ cellBox p := by
    rintro _ ⟨y, hy, rfl⟩ j
    have hj := hK₀sub hy j
    simp only [gridVec, PiLp.add_apply, Pi.zero_apply] at hj ⊢
    exact ⟨by linarith, by linarith⟩
  have hcell_disj : ∀ p q : Fin 3 → Fin M, p ≠ q → Disjoint (cellBox p) (cellBox q) := by
    intro p q hpq
    rw [Set.disjoint_left]
    intro x hxp hxq
    have hex : ∃ j, p j ≠ q j := by by_contra! h; exact hpq (funext h)
    obtain ⟨j, hj⟩ := hex
    rcases lt_or_gt_of_ne hj with hlt | hgt
    · have h1 : ((p j : ℕ) + 1 : ℝ) ≤ (q j : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
      have h2 := mul_le_mul_of_nonneg_right h1 (hS j).le
      linarith [(hxp j).2, (hxq j).1]
    · have h1 : ((q j : ℕ) + 1 : ℝ) ≤ (p j : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
      have h2 := mul_le_mul_of_nonneg_right h1 (hS j).le
      linarith [(hxq j).2, (hxp j).1]
  have hZm_disj_Wm : Disjoint Zm Wm := by
    rw [Set.disjoint_left]
    intro x hxZ hxW
    obtain ⟨p, hxp⟩ := mem_iUnion.mp hxZ
    obtain ⟨q, hxq⟩ := mem_iUnion.mp hxW
    rw [hWp_eq] at hxq
    by_cases hpq : p = q
    · subst hpq; exact hxq.2 hxp
    · exact (hcell_disj p q hpq).le_bot ⟨hKp_sub p hxp, hxq.1⟩
  have hZW_union : Zm ∪ Wm = Qm := by
    rw [hQm_union]
    ext x
    simp only [Zm, Wm, mem_union, mem_iUnion, hWp_eq]
    constructor
    · rintro (⟨p, hxp⟩ | ⟨p, hxp, _⟩)
      · exact ⟨p, hKp_sub p hxp⟩
      · exact ⟨p, hxp⟩
    · rintro ⟨p, hxp⟩
      by_cases h : x ∈ Kp p
      · exact Or.inl ⟨p, h⟩
      · exact Or.inr ⟨p, hxp, h⟩
  have hZm_ten : Tendsto (perSquare s Zm) atTop (𝓝 ((M : ℝ) ^ 3 * L)) := by
    have hZeq : Zm = ⋃ p ∈ (Finset.univ : Finset (Fin 3 → Fin M)), Kp p := by simp [Zm]
    rw [hZeq]
    have h1 := finset_separated_union_has_surface_factor hs hblk Finset.univ Kp (fun _ => L)
      (fun p _ => measurableSet_shift' _ mK₀) (fun p _ => isBounded_shift' _ bK₀)
      (fun p _ q _ hpq => ⟨2 * δ, by positivity, fun x hx y hy => by
        obtain ⟨x₀, hx₀, rfl⟩ := hx
        obtain ⟨y₀, hy₀, rfl⟩ := hy
        have hex : ∃ j, p j ≠ q j := by by_contra! h; exact hpq (funext h)
        obtain ⟨j, hj⟩ := hex
        have hcoord : |((x₀ + gridVec p) - (y₀ + gridVec q)) j| ≤
            ‖(x₀ + gridVec p) - (y₀ + gridVec q)‖ := by
          simpa [Real.norm_eq_abs] using PiLp.norm_apply_le ((x₀ + gridVec p) - (y₀ + gridVec q)) j
        have hx0 := hclear₀ x₀ hx₀ j
        have hy0 := hclear₀ y₀ hy₀ j
        rcases lt_or_gt_of_ne hj with hlt | hgt
        · have hle : ((p j : ℕ) + 1 : ℝ) ≤ (q j : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
          have hmul := mul_le_mul_of_nonneg_right hle (hS j).le
          have hsub : 2 * δ ≤ (y₀ + gridVec q) j - (x₀ + gridVec p) j := by
            simp only [gridVec, PiLp.add_apply]; linarith
          have habs : 2 * δ ≤ |((x₀ + gridVec p) - (y₀ + gridVec q)) j| := by
            rw [PiLp.sub_apply, abs_sub_comm]; exact hsub.trans (le_abs_self _)
          exact habs.trans hcoord
        · have hle : ((q j : ℕ) + 1 : ℝ) ≤ (p j : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
          have hmul := mul_le_mul_of_nonneg_right hle (hS j).le
          have hsub : 2 * δ ≤ (x₀ + gridVec p) j - (y₀ + gridVec q) j := by
            simp only [gridVec, PiLp.add_apply]; linarith
          have habs : 2 * δ ≤ |((x₀ + gridVec p) - (y₀ + gridVec q)) j| := by
            rw [PiLp.sub_apply]; exact hsub.trans (le_abs_self _)
          exact habs.trans hcoord⟩)
      (fun p _ => by
        refine hK₀ten.congr' ?_
        filter_upwards [eventually_gt_atTop 0] with t ht
        exact (perSquare_shift hs mK₀ bK₀ (gridVec p) ht).symm)
    refine h1.trans_eq ?_
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_pow]
  have hQm_ten : Tendsto (perSquare s Qm) atTop (𝓝 ((M : ℝ) ^ 2 * (σ * wallArea S))) := by
    have h1 : Tendsto (perSquare s Qm) atTop (𝓝 (σ * blockWallArea Qm)) :=
      tendsto_div_sq_of_hasBlockSurfaceFactor hblk (cuboid_mem_blocks 0 fun j => (M : ℝ) * S j)
    rw [blockWallArea_box fun j => mul_pos hMpos (hS j)] at h1
    refine h1.trans_eq ?_
    simp only [wallArea]; ring
  let col (p₀ p₁ : Fin M) (k : ℕ) : Set Space :=
    ⋃ (p₂ : Fin M) (_ : p₂.val < k), Wp ![p₀, p₁, p₂]
  let sliceSet (p₀ : Fin M) (k : ℕ) : Set Space :=
    ⋃ (p₁ : Fin M) (_ : p₁.val < k), col p₀ p₁ M
  let blockSet (k : ℕ) : Set Space :=
    ⋃ (p₀ : Fin M) (_ : p₀.val < k), sliceSet p₀ M
  have hcol_mb (p₀ p₁ : Fin M) (k : ℕ) : MeasurableSet (col p₀ p₁ k) ∧ Bornology.IsBounded (col p₀ p₁ k) :=
    ⟨MeasurableSet.iUnion fun _ => MeasurableSet.iUnion fun _ => measurableSet_shift' _ mW₀,
     Bornology.isBounded_iUnion.mpr fun p₂ => by
       by_cases h : p₂.val < k
       · simp only [h, iUnion_true]; exact isBounded_shift' (gridVec ![p₀, p₁, p₂]) bW₀
       · simp [h]⟩
  have hslice_mb (p₀ : Fin M) (k : ℕ) : MeasurableSet (sliceSet p₀ k) ∧ Bornology.IsBounded (sliceSet p₀ k) :=
    ⟨MeasurableSet.iUnion fun p₁ => MeasurableSet.iUnion fun _ => (hcol_mb p₀ p₁ M).1,
     Bornology.isBounded_iUnion.mpr fun p₁ => by
       by_cases h : p₁.val < k
       · simp only [h, iUnion_true]; exact (hcol_mb p₀ p₁ M).2
       · simp [h]⟩
  have hblock_mb (k : ℕ) : MeasurableSet (blockSet k) ∧ Bornology.IsBounded (blockSet k) :=
    ⟨MeasurableSet.iUnion fun p₀ => MeasurableSet.iUnion fun _ => (hslice_mb p₀ M).1,
     Bornology.isBounded_iUnion.mpr fun p₀ => by
       by_cases h : p₀.val < k
       · simp only [h, iUnion_true]; exact (hslice_mb p₀ M).2
       · simp [h]⟩
  have hgluing_step : ∀ {X Y A B : Set Space} {i : Fin 3} {lo hi : Fin 3 → ℝ} {c : ℝ},
      MeasurableSet X → Bornology.IsBounded X → MeasurableSet Y → Bornology.IsBounded Y →
      Disjoint X Y → (∀ j ≠ i, lo j < hi j) → lo i < c → c < hi i →
      A = cuboid lo (Function.update hi i c) → B = cuboid (Function.update lo i c) hi →
      A ⊆ X → B ⊆ Y → ∀ η > 0, ∀ᶠ t in atTop,
        perSquare s (X ∪ Y) t ≤ perSquare s X t + perSquare s Y t -
          2 * σ * (∏ j ∈ Finset.univ.erase i, (hi j - lo j)) + η := by
    intro X Y A B i lo hi c mX bX mY bY hXY hlo h1 h2 hAeq hBeq hAX hBY η hη
    have hAB : A ∪ B = cuboid lo hi := by
      rw [hAeq, hBeq]
      ext x; simp only [mem_union, cuboid, mem_ofPred_eq]
      constructor
      · rintro (h | h) j
        · by_cases hj : j = i
          · subst hj; have := h j; simp only [Function.update_self] at this; exact ⟨this.1, this.2.trans h2⟩
          · simpa [hj] using h j
        · by_cases hj : j = i
          · subst hj; have := h j; simp only [Function.update_self] at this; exact ⟨h1.le.trans this.1, this.2⟩
          · simpa [hj] using h j
      · intro hx
        rcases lt_or_ge (x i) c with hlt | hge
        · left; intro j; by_cases hj : j = i
          · subst hj; simpa using ⟨(hx j).1, hlt⟩
          · simpa [hj] using hx j
        · right; intro j; by_cases hj : j = i
          · subst hj; simpa using ⟨hge, (hx j).2⟩
          · simpa [hj] using hx j
    have hten := cuboid_pair_shared_tendsto hblk i lo hi c hlo h1 h2
    rw [← hAeq, ← hBeq, ← hAB] at hten
    obtain ⟨t₀, ht₀⟩ := (Metric.tendsto_atTop.mp hten) η hη
    filter_upwards [eventually_ge_atTop t₀, eventually_gt_atTop 0] with t ht ht0
    have hd := ht₀ t ht
    rw [Real.dist_eq, abs_lt] at hd
    have hmono := shared_mono_region' hs
      (measurableSet_grown' ht0 (hAeq ▸ measurableSet_cuboid _ _))
      (isBounded_grown' t (hAeq ▸ isBounded_cuboid _ _))
      (measurableSet_grown' ht0 mX) (isBounded_grown' t bX)
      (measurableSet_grown' ht0 (hBeq ▸ measurableSet_cuboid _ _))
      (isBounded_grown' t (hBeq ▸ isBounded_cuboid _ _))
      (measurableSet_grown' ht0 mY) (isBounded_grown' t bY)
      (image_mono hAX) (image_mono hBY)
      (disjoint_image_of_injective (smul_right_injective Space ht0.ne') hXY)
    rw [← grown_union, ← grown_union] at hmono
    have hdiv : perSquare s A t + perSquare s B t - perSquare s (A ∪ B) t ≤
        perSquare s X t + perSquare s Y t - perSquare s (X ∪ Y) t := by
      simp only [perSquare, ← add_div, ← sub_div]
      exact div_le_div_of_nonneg_right hmono (sq_nonneg t)
    linarith
  have hcol_bound (p₀ p₁ : Fin M) (k : ℕ) (hk : k ≤ M) (hkp : 1 ≤ k) :
      ∀ η > 0, ∀ᶠ t in atTop,
        perSquare s (col p₀ p₁ k) t ≤ (k : ℝ) * perSquare s W₀ t -
          ((k : ℝ) - 1) * (2 * σ * (S 0 * S 1)) + η := by
    induction k with
    | zero => omega
    | succ n ih =>
      intro η hη
      by_cases hn0 : n = 0
      · subst hn0
        filter_upwards [eventually_gt_atTop 0] with t ht0
        have heq : col p₀ p₁ 1 = Wp ![p₀, p₁, ⟨0, hk⟩] := by
          ext x; simp only [col, mem_iUnion]
          constructor
          · rintro ⟨p₂, hp₂, hx⟩
            have : p₂ = ⟨0, hk⟩ := Fin.ext (Nat.lt_one_iff.mp hp₂)
            rwa [← this]
          · intro hx; exact ⟨⟨0, hk⟩, Nat.zero_lt_one, hx⟩
        rw [heq]; dsimp only [Wp]
        rw [perSquare_shift hs mW₀ bW₀ _ ht0]
        push_cast; linarith
      · have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn0
        have hih := ih (Nat.le_of_succ_le hk) hn1 (η / 2) (by linarith)
        let pn : Fin M := ⟨n, hk⟩
        let pm : Fin M := ⟨n - 1, by omega⟩
        have hunion : col p₀ p₁ (n + 1) = col p₀ p₁ n ∪ Wp ![p₀, p₁, pn] := by
          ext x; simp only [col, mem_union, mem_iUnion]
          constructor
          · rintro ⟨p₂, hp₂, hx⟩
            rcases Nat.lt_succ_iff_lt_or_eq.mp hp₂ with hlt | heq
            · exact Or.inl ⟨p₂, hlt, hx⟩
            · exact Or.inr ((Fin.ext heq : p₂ = pn) ▸ hx)
          · rintro (⟨p₂, hp₂, hx⟩ | hx)
            · exact ⟨p₂, Nat.lt_succ_of_lt hp₂, hx⟩
            · exact ⟨pn, Nat.lt_succ_self n, hx⟩
        have hdisj : Disjoint (col p₀ p₁ n) (Wp ![p₀, p₁, pn]) := by
          rw [Set.disjoint_left]
          intro x hx1 hx2
          obtain ⟨p₂, hp₂, hxp⟩ := mem_iUnion₂.mp hx1
          rw [hWp_eq] at hxp hx2
          have hne : (![p₀, p₁, p₂] : Fin 3 → Fin M) ≠ ![p₀, p₁, pn] := fun h => by
            have := congrFun h 2; simp only [Matrix.cons_val] at this
            have := congrArg Fin.val this; dsimp only [pn] at this; omega
          exact (hcell_disj _ _ hne).le_bot ⟨hxp.1, hx2.1⟩
        let lo : Fin 3 → ℝ := ![(p₀ : ℝ) * S 0, (p₁ : ℝ) * S 1, (n : ℝ) * S 2 - δ / 2]
        let hi : Fin 3 → ℝ := ![((p₀ : ℝ) + 1) * S 0, ((p₁ : ℝ) + 1) * S 1, (n : ℝ) * S 2 + δ / 2]
        let c : ℝ := (n : ℝ) * S 2
        have hAsub : cuboid lo (Function.update hi 2 c) ⊆ col p₀ p₁ n := fun x hx => by
          refine mem_iUnion₂.mpr ⟨pm, by dsimp only [pm]; omega, ?_⟩
          rw [hWp_eq]
          have hpm : ((pm.val : ℕ) : ℝ) = (n : ℝ) - 1 := by
            simp only [pm, Nat.cast_sub hn1, Nat.cast_one]
          refine ⟨fun j => ?_, fun hxK => ?_⟩
          · fin_cases j
            · simpa [lo, hi, cellBox] using hx 0
            · simpa [lo, hi, cellBox] using hx 1
            · have h2 := hx 2
              simp only [lo, hi, c, Function.update_self, Matrix.cons_val] at h2
              change ((pm.val : ℕ) : ℝ) * S 2 ≤ x 2 ∧ x 2 < (((pm.val : ℕ) : ℝ) + 1) * S 2
              rw [hpm]
              exact ⟨by nlinarith [h2δ 2], by linarith⟩
          · obtain ⟨y, hy, hyx⟩ := hxK
            have e2 := congrFun (congrArg WithLp.ofLp hyx) 2
            simp only [gridVec, PiLp.add_apply] at e2
            have e2' : y 2 + ((pm.val : ℕ) : ℝ) * S 2 = x 2 := e2
            rw [hpm] at e2'
            have h2 := (hx 2).1
            simp only [lo, Matrix.cons_val] at h2
            have hy2 := (hclear₀ y hy 2).2
            linarith
        have hBsub : cuboid (Function.update lo 2 c) hi ⊆ Wp ![p₀, p₁, pn] := fun x hx => by
          rw [hWp_eq]
          refine ⟨fun j => ?_, fun hxK => ?_⟩
          · fin_cases j
            · simpa [lo, hi, cellBox] using hx 0
            · simpa [lo, hi, cellBox] using hx 1
            · have h2 := hx 2
              simp only [lo, hi, c, Function.update_self, Matrix.cons_val] at h2
              change (n : ℝ) * S 2 ≤ x 2 ∧ x 2 < ((n : ℝ) + 1) * S 2
              exact ⟨h2.1, by nlinarith [h2δ 2]⟩
          · obtain ⟨y, hy, hyx⟩ := hxK
            have e2 := congrFun (congrArg WithLp.ofLp hyx) 2
            simp only [gridVec, PiLp.add_apply] at e2
            have e2' : y 2 + (n : ℝ) * S 2 = x 2 := e2
            have h2 := (hx 2).2
            simp only [hi, Matrix.cons_val] at h2
            have hy2 := (hclear₀ y hy 2).1
            linarith
        have hstep := hgluing_step (hcol_mb p₀ p₁ n).1 (hcol_mb p₀ p₁ n).2
          (measurableSet_shift' _ mW₀) (isBounded_shift' _ bW₀) hdisj
          (i := 2) (lo := lo) (hi := hi) (c := c)
          (fun j hj => by fin_cases j <;> simp [lo, hi, hS 0, hS 1] at hj ⊢)
          (by simp [lo, c]; linarith) (by simp [hi, c]; linarith) rfl rfl hAsub hBsub (η / 2)
          (by linarith)
        have hprod : ∏ j ∈ Finset.univ.erase (2 : Fin 3), (hi j - lo j) = S 0 * S 1 := by
          have e2 : Finset.univ.erase (2 : Fin 3) = {0, 1} := by decide
          rw [e2, Finset.prod_pair (by decide : (0 : Fin 3) ≠ 1)]
          simp only [lo, hi, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
        rw [hprod] at hstep
        filter_upwards [hih, hstep, eventually_gt_atTop 0] with t ht1 ht2 ht0
        have hsh : perSquare s (Wp ![p₀, p₁, pn]) t = perSquare s W₀ t :=
          perSquare_shift hs mW₀ bW₀ (gridVec ![p₀, p₁, pn]) ht0
        rw [hunion]
        dsimp only [Wp] at hsh ⊢
        rw [hsh] at ht2
        push_cast
        linarith
  have hslice_bound (p₀ : Fin M) (k : ℕ) (hk : k ≤ M) (hkp : 1 ≤ k) :
      ∀ η > 0, ∀ᶠ t in atTop,
        perSquare s (sliceSet p₀ k) t ≤ (k : ℝ) * (M : ℝ) * perSquare s W₀ t -
          (k : ℝ) * ((M : ℝ) - 1) * (2 * σ * (S 0 * S 1)) -
          ((k : ℝ) - 1) * (2 * σ * (S 0 * ((M : ℝ) * S 2))) + η := by
    induction k with
    | zero => omega
    | succ n ih =>
      intro η hη
      by_cases hn0 : n = 0
      · subst hn0
        have heq : sliceSet p₀ 1 = col p₀ ⟨0, hk⟩ M := by
          ext x; simp only [sliceSet, mem_iUnion]
          constructor
          · rintro ⟨p₁, hp₁, hx⟩
            have : p₁ = ⟨0, hk⟩ := Fin.ext (Nat.lt_one_iff.mp hp₁)
            rwa [← this]
          · intro hx; exact ⟨⟨0, hk⟩, Nat.zero_lt_one, hx⟩
        rw [heq]
        have h1 := hcol_bound p₀ ⟨0, hk⟩ M le_rfl (by omega) η hη
        filter_upwards [h1] with t ht
        push_cast; linarith
      · have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn0
        have hih := ih (Nat.le_of_succ_le hk) hn1 (η / 3) (by linarith)
        let pn : Fin M := ⟨n, hk⟩
        let pm : Fin M := ⟨n - 1, by omega⟩
        have hcol := hcol_bound p₀ pn M le_rfl (by omega) (η / 3) (by linarith)
        have hunion : sliceSet p₀ (n + 1) = sliceSet p₀ n ∪ col p₀ pn M := by
          ext x; simp only [sliceSet, mem_union, mem_iUnion]
          constructor
          · rintro ⟨p₁, hp₁, hx⟩
            rcases Nat.lt_succ_iff_lt_or_eq.mp hp₁ with hlt | heq
            · exact Or.inl ⟨p₁, hlt, hx⟩
            · exact Or.inr ((Fin.ext heq : p₁ = pn) ▸ hx)
          · rintro (⟨p₁, hp₁, hx⟩ | hx)
            · exact ⟨p₁, Nat.lt_succ_of_lt hp₁, hx⟩
            · exact ⟨pn, Nat.lt_succ_self n, hx⟩
        have hdisj : Disjoint (sliceSet p₀ n) (col p₀ pn M) := by
          rw [Set.disjoint_left]
          intro x hx1 hx2
          obtain ⟨p₁, hp₁, hx1'⟩ := mem_iUnion₂.mp hx1
          obtain ⟨p₂, _, hxp⟩ := mem_iUnion₂.mp hx1'
          obtain ⟨p₂', _, hxq⟩ := mem_iUnion₂.mp hx2
          rw [hWp_eq] at hxp hxq
          have hne : (![p₀, p₁, p₂] : Fin 3 → Fin M) ≠ ![p₀, pn, p₂'] := fun h => by
            have := congrFun h 1; simp only [Matrix.cons_val_one, Matrix.cons_val_zero] at this
            have := congrArg Fin.val this; dsimp only [pn] at this; omega
          exact (hcell_disj _ _ hne).le_bot ⟨hxp.1, hxq.1⟩
        let lo : Fin 3 → ℝ := ![(p₀ : ℝ) * S 0, (n : ℝ) * S 1 - δ / 2, 0]
        let hi : Fin 3 → ℝ := ![((p₀ : ℝ) + 1) * S 0, (n : ℝ) * S 1 + δ / 2, (M : ℝ) * S 2]
        let c : ℝ := (n : ℝ) * S 1
        have hAsub : cuboid lo (Function.update hi 1 c) ⊆ sliceSet p₀ n := fun x hx => by
          have hz := hx 2
          simp only [lo, hi, Function.update_of_ne (by decide : (2 : Fin 3) ≠ 1),
            Matrix.cons_val] at hz
          have hfl : ⌊x 2 / S 2⌋₊ < M :=
            (Nat.floor_lt (div_nonneg hz.1 (hS 2).le)).mpr ((div_lt_iff₀ (hS 2)).mpr hz.2)
          let p₂ : Fin M := ⟨⌊x 2 / S 2⌋₊, hfl⟩
          refine mem_iUnion₂.mpr ⟨pm, by dsimp only [pm]; omega,
            mem_iUnion₂.mpr ⟨p₂, p₂.isLt, ?_⟩⟩
          rw [hWp_eq]
          have hpm : ((pm.val : ℕ) : ℝ) = (n : ℝ) - 1 := by
            simp only [pm, Nat.cast_sub hn1, Nat.cast_one]
          refine ⟨fun j => ?_, fun hxK => ?_⟩
          · fin_cases j
            · simpa [lo, hi, cellBox] using hx 0
            · have h1 := hx 1
              simp only [lo, hi, c, Function.update_self, Matrix.cons_val_one,
                Matrix.cons_val_zero] at h1
              change ((pm.val : ℕ) : ℝ) * S 1 ≤ x 1 ∧ x 1 < (((pm.val : ℕ) : ℝ) + 1) * S 1
              rw [hpm]
              exact ⟨by nlinarith [h2δ 1], by linarith⟩
            · change ((p₂.val : ℕ) : ℝ) * S 2 ≤ x 2 ∧ x 2 < (((p₂.val : ℕ) : ℝ) + 1) * S 2
              exact ⟨(le_div_iff₀ (hS 2)).mp (Nat.floor_le (div_nonneg hz.1 (hS 2).le)),
                (div_lt_iff₀ (hS 2)).mp (Nat.lt_floor_add_one _)⟩
          · obtain ⟨y, hy, hyx⟩ := hxK
            have e1 := congrFun (congrArg WithLp.ofLp hyx) 1
            simp only [gridVec, PiLp.add_apply] at e1
            have e1' : y 1 + ((pm.val : ℕ) : ℝ) * S 1 = x 1 := e1
            rw [hpm] at e1'
            have h1 := (hx 1).1
            simp only [lo, Matrix.cons_val_one, Matrix.cons_val_zero] at h1
            have hy1 := (hclear₀ y hy 1).2
            linarith
        have hBsub : cuboid (Function.update lo 1 c) hi ⊆ col p₀ pn M := fun x hx => by
          have hz := hx 2
          simp only [lo, hi, Function.update_of_ne (by decide : (2 : Fin 3) ≠ 1),
            Matrix.cons_val] at hz
          have hfl : ⌊x 2 / S 2⌋₊ < M :=
            (Nat.floor_lt (div_nonneg hz.1 (hS 2).le)).mpr ((div_lt_iff₀ (hS 2)).mpr hz.2)
          let p₂ : Fin M := ⟨⌊x 2 / S 2⌋₊, hfl⟩
          refine mem_iUnion₂.mpr ⟨p₂, p₂.isLt, ?_⟩
          rw [hWp_eq]
          refine ⟨fun j => ?_, fun hxK => ?_⟩
          · fin_cases j
            · simpa [lo, hi, cellBox] using hx 0
            · have h1 := hx 1
              simp only [lo, hi, c, Function.update_self, Matrix.cons_val_one,
                Matrix.cons_val_zero] at h1
              change (n : ℝ) * S 1 ≤ x 1 ∧ x 1 < ((n : ℝ) + 1) * S 1
              exact ⟨h1.1, by nlinarith [h2δ 1]⟩
            · change ((p₂.val : ℕ) : ℝ) * S 2 ≤ x 2 ∧ x 2 < (((p₂.val : ℕ) : ℝ) + 1) * S 2
              exact ⟨(le_div_iff₀ (hS 2)).mp (Nat.floor_le (div_nonneg hz.1 (hS 2).le)),
                (div_lt_iff₀ (hS 2)).mp (Nat.lt_floor_add_one _)⟩
          · obtain ⟨y, hy, hyx⟩ := hxK
            have e1 := congrFun (congrArg WithLp.ofLp hyx) 1
            simp only [gridVec, PiLp.add_apply] at e1
            have e1' : y 1 + (n : ℝ) * S 1 = x 1 := e1
            have h1 := (hx 1).2
            simp only [hi, Matrix.cons_val_one, Matrix.cons_val_zero] at h1
            have hy1 := (hclear₀ y hy 1).1
            linarith
        have hstep := hgluing_step (hslice_mb p₀ n).1 (hslice_mb p₀ n).2
          (hcol_mb p₀ pn M).1 (hcol_mb p₀ pn M).2 hdisj
          (i := 1) (lo := lo) (hi := hi) (c := c)
          (fun j hj => by fin_cases j <;> simp [lo, hi, hS 0, mul_pos hMpos (hS 2)] at hj ⊢)
          (by simp [lo, c]; linarith) (by simp [hi, c]; linarith) rfl rfl hAsub hBsub (η / 3)
          (by linarith)
        have hprod : ∏ j ∈ Finset.univ.erase (1 : Fin 3), (hi j - lo j) = S 0 * ((M : ℝ) * S 2) := by
          have e1 : Finset.univ.erase (1 : Fin 3) = {0, 2} := by decide
          rw [e1, Finset.prod_pair (by decide : (0 : Fin 3) ≠ 2)]
          simp only [lo, hi, Matrix.cons_val_zero, Matrix.cons_val]; ring
        rw [hprod] at hstep
        filter_upwards [hih, hcol, hstep] with t ht1 ht2 ht3
        rw [hunion]
        push_cast
        linarith
  have hblock_bound (k : ℕ) (hk : k ≤ M) (hkp : 1 ≤ k) :
      ∀ η > 0, ∀ᶠ t in atTop,
        perSquare s (blockSet k) t ≤ (k : ℝ) * (M : ℝ) ^ 2 * perSquare s W₀ t -
          (k : ℝ) * (M : ℝ) * ((M : ℝ) - 1) * (2 * σ * (S 0 * S 1)) -
          (k : ℝ) * ((M : ℝ) - 1) * (2 * σ * (S 0 * ((M : ℝ) * S 2))) -
          ((k : ℝ) - 1) * (2 * σ * (((M : ℝ) * S 1) * ((M : ℝ) * S 2))) + η := by
    induction k with
    | zero => omega
    | succ n ih =>
      intro η hη
      by_cases hn0 : n = 0
      · subst hn0
        have heq : blockSet 1 = sliceSet ⟨0, hk⟩ M := by
          ext x; simp only [blockSet, mem_iUnion]
          constructor
          · rintro ⟨p₀, hp₀, hx⟩
            have : p₀ = ⟨0, hk⟩ := Fin.ext (Nat.lt_one_iff.mp hp₀)
            rwa [← this]
          · intro hx; exact ⟨⟨0, hk⟩, Nat.zero_lt_one, hx⟩
        rw [heq]
        have h1 := hslice_bound ⟨0, hk⟩ M le_rfl (by omega) η hη
        filter_upwards [h1] with t ht
        push_cast; rw [sq]; linarith
      · have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn0
        have hih := ih (Nat.le_of_succ_le hk) hn1 (η / 3) (by linarith)
        let pn : Fin M := ⟨n, hk⟩
        let pm : Fin M := ⟨n - 1, by omega⟩
        have hsl := hslice_bound pn M le_rfl (by omega) (η / 3) (by linarith)
        have hunion : blockSet (n + 1) = blockSet n ∪ sliceSet pn M := by
          ext x; simp only [blockSet, mem_union, mem_iUnion]
          constructor
          · rintro ⟨p₀, hp₀, hx⟩
            rcases Nat.lt_succ_iff_lt_or_eq.mp hp₀ with hlt | heq
            · exact Or.inl ⟨p₀, hlt, hx⟩
            · exact Or.inr ((Fin.ext heq : p₀ = pn) ▸ hx)
          · rintro (⟨p₀, hp₀, hx⟩ | hx)
            · exact ⟨p₀, Nat.lt_succ_of_lt hp₀, hx⟩
            · exact ⟨pn, Nat.lt_succ_self n, hx⟩
        have hdisj : Disjoint (blockSet n) (sliceSet pn M) := by
          rw [Set.disjoint_left]
          intro x hx1 hx2
          obtain ⟨p₀, hp₀, hx1'⟩ := mem_iUnion₂.mp hx1
          obtain ⟨p₁, _, hx1''⟩ := mem_iUnion₂.mp hx1'
          obtain ⟨p₂, _, hxp⟩ := mem_iUnion₂.mp hx1''
          obtain ⟨p₁', _, hx2'⟩ := mem_iUnion₂.mp hx2
          obtain ⟨p₂', _, hxq⟩ := mem_iUnion₂.mp hx2'
          rw [hWp_eq] at hxp hxq
          have hne : (![p₀, p₁, p₂] : Fin 3 → Fin M) ≠ ![pn, p₁', p₂'] := fun h => by
            have := congrFun h 0; simp only [Matrix.cons_val_zero] at this
            have := congrArg Fin.val this; dsimp only [pn] at this; omega
          exact (hcell_disj _ _ hne).le_bot ⟨hxp.1, hxq.1⟩
        let lo : Fin 3 → ℝ := ![(n : ℝ) * S 0 - δ / 2, 0, 0]
        let hi : Fin 3 → ℝ := ![(n : ℝ) * S 0 + δ / 2, (M : ℝ) * S 1, (M : ℝ) * S 2]
        let c : ℝ := (n : ℝ) * S 0
        have hAsub : cuboid lo (Function.update hi 0 c) ⊆ blockSet n := fun x hx => by
          have hy := hx 1
          have hz := hx 2
          simp only [lo, hi, Function.update_of_ne (by decide : (1 : Fin 3) ≠ 0),
            Function.update_of_ne (by decide : (2 : Fin 3) ≠ 0),
            Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.cons_val] at hy hz
          have hfl1 : ⌊x 1 / S 1⌋₊ < M :=
            (Nat.floor_lt (div_nonneg hy.1 (hS 1).le)).mpr ((div_lt_iff₀ (hS 1)).mpr hy.2)
          have hfl2 : ⌊x 2 / S 2⌋₊ < M :=
            (Nat.floor_lt (div_nonneg hz.1 (hS 2).le)).mpr ((div_lt_iff₀ (hS 2)).mpr hz.2)
          let p₁ : Fin M := ⟨⌊x 1 / S 1⌋₊, hfl1⟩
          let p₂ : Fin M := ⟨⌊x 2 / S 2⌋₊, hfl2⟩
          refine mem_iUnion₂.mpr ⟨pm, by dsimp only [pm]; omega,
            mem_iUnion₂.mpr ⟨p₁, p₁.isLt, mem_iUnion₂.mpr ⟨p₂, p₂.isLt, ?_⟩⟩⟩
          rw [hWp_eq]
          have hpm : ((pm.val : ℕ) : ℝ) = (n : ℝ) - 1 := by
            simp only [pm, Nat.cast_sub hn1, Nat.cast_one]
          refine ⟨fun j => ?_, fun hxK => ?_⟩
          · fin_cases j
            · have h0 := hx 0
              simp only [lo, hi, c, Function.update_self, Matrix.cons_val_zero] at h0
              change ((pm.val : ℕ) : ℝ) * S 0 ≤ x 0 ∧ x 0 < (((pm.val : ℕ) : ℝ) + 1) * S 0
              rw [hpm]
              exact ⟨by nlinarith [h2δ 0], by linarith⟩
            · change ((p₁.val : ℕ) : ℝ) * S 1 ≤ x 1 ∧ x 1 < (((p₁.val : ℕ) : ℝ) + 1) * S 1
              exact ⟨(le_div_iff₀ (hS 1)).mp (Nat.floor_le (div_nonneg hy.1 (hS 1).le)),
                (div_lt_iff₀ (hS 1)).mp (Nat.lt_floor_add_one _)⟩
            · change ((p₂.val : ℕ) : ℝ) * S 2 ≤ x 2 ∧ x 2 < (((p₂.val : ℕ) : ℝ) + 1) * S 2
              exact ⟨(le_div_iff₀ (hS 2)).mp (Nat.floor_le (div_nonneg hz.1 (hS 2).le)),
                (div_lt_iff₀ (hS 2)).mp (Nat.lt_floor_add_one _)⟩
          · obtain ⟨y, hyK, hyx⟩ := hxK
            have e0 := congrFun (congrArg WithLp.ofLp hyx) 0
            simp only [gridVec, PiLp.add_apply] at e0
            have e0' : y 0 + ((pm.val : ℕ) : ℝ) * S 0 = x 0 := e0
            rw [hpm] at e0'
            have h0 := (hx 0).1
            simp only [lo, Matrix.cons_val_zero] at h0
            have hy0 := (hclear₀ y hyK 0).2
            linarith
        have hBsub : cuboid (Function.update lo 0 c) hi ⊆ sliceSet pn M := fun x hx => by
          have hy := hx 1
          have hz := hx 2
          simp only [lo, hi, Function.update_of_ne (by decide : (1 : Fin 3) ≠ 0),
            Function.update_of_ne (by decide : (2 : Fin 3) ≠ 0),
            Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.cons_val] at hy hz
          have hfl1 : ⌊x 1 / S 1⌋₊ < M :=
            (Nat.floor_lt (div_nonneg hy.1 (hS 1).le)).mpr ((div_lt_iff₀ (hS 1)).mpr hy.2)
          have hfl2 : ⌊x 2 / S 2⌋₊ < M :=
            (Nat.floor_lt (div_nonneg hz.1 (hS 2).le)).mpr ((div_lt_iff₀ (hS 2)).mpr hz.2)
          let p₁ : Fin M := ⟨⌊x 1 / S 1⌋₊, hfl1⟩
          let p₂ : Fin M := ⟨⌊x 2 / S 2⌋₊, hfl2⟩
          refine mem_iUnion₂.mpr ⟨p₁, p₁.isLt, mem_iUnion₂.mpr ⟨p₂, p₂.isLt, ?_⟩⟩
          rw [hWp_eq]
          refine ⟨fun j => ?_, fun hxK => ?_⟩
          · fin_cases j
            · have h0 := hx 0
              simp only [lo, hi, c, Function.update_self, Matrix.cons_val_zero] at h0
              change (n : ℝ) * S 0 ≤ x 0 ∧ x 0 < ((n : ℝ) + 1) * S 0
              exact ⟨h0.1, by nlinarith [h2δ 0]⟩
            · change ((p₁.val : ℕ) : ℝ) * S 1 ≤ x 1 ∧ x 1 < (((p₁.val : ℕ) : ℝ) + 1) * S 1
              exact ⟨(le_div_iff₀ (hS 1)).mp (Nat.floor_le (div_nonneg hy.1 (hS 1).le)),
                (div_lt_iff₀ (hS 1)).mp (Nat.lt_floor_add_one _)⟩
            · change ((p₂.val : ℕ) : ℝ) * S 2 ≤ x 2 ∧ x 2 < (((p₂.val : ℕ) : ℝ) + 1) * S 2
              exact ⟨(le_div_iff₀ (hS 2)).mp (Nat.floor_le (div_nonneg hz.1 (hS 2).le)),
                (div_lt_iff₀ (hS 2)).mp (Nat.lt_floor_add_one _)⟩
          · obtain ⟨y, hyK, hyx⟩ := hxK
            have e0 := congrFun (congrArg WithLp.ofLp hyx) 0
            simp only [gridVec, PiLp.add_apply] at e0
            have e0' : y 0 + (n : ℝ) * S 0 = x 0 := e0
            have h0 := (hx 0).2
            simp only [hi, Matrix.cons_val_zero] at h0
            have hy0 := (hclear₀ y hyK 0).1
            linarith
        have hstep := hgluing_step (hblock_mb n).1 (hblock_mb n).2
          (hslice_mb pn M).1 (hslice_mb pn M).2 hdisj
          (i := 0) (lo := lo) (hi := hi) (c := c)
          (fun j hj => by
            fin_cases j <;> simp [lo, hi, mul_pos hMpos (hS 1), mul_pos hMpos (hS 2)] at hj ⊢)
          (by simp [lo, c]; linarith) (by simp [hi, c]; linarith) rfl rfl hAsub hBsub (η / 3)
          (by linarith)
        have hprod : ∏ j ∈ Finset.univ.erase (0 : Fin 3), (hi j - lo j) =
            ((M : ℝ) * S 1) * ((M : ℝ) * S 2) := by
          have e0 : Finset.univ.erase (0 : Fin 3) = {1, 2} := by decide
          rw [e0, Finset.prod_pair (by decide : (1 : Fin 3) ≠ 2)]
          simp only [lo, hi, Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.cons_val]; ring
        rw [hprod] at hstep
        filter_upwards [hih, hsl, hstep] with t ht1 ht2 ht3
        rw [hunion]
        push_cast
        linarith
  have hWm_eq : Wm = blockSet M := by
    ext x
    simp only [Wm, blockSet, sliceSet, col, mem_iUnion]
    constructor
    · rintro ⟨p, hxp⟩
      refine ⟨p 0, (p 0).isLt, p 1, (p 1).isLt, p 2, (p 2).isLt, ?_⟩
      have heq : (![p 0, p 1, p 2] : Fin 3 → Fin M) = p := by ext j; fin_cases j <;> rfl
      rwa [heq]
    · rintro ⟨p₀, _, p₁, _, p₂, _, hx⟩
      exact ⟨![p₀, p₁, p₂], hx⟩
  have hM3pos : 0 < (M : ℝ) ^ 3 := pow_pos hMpos 3
  have hblk_ev := hblock_bound M le_rfl (by omega) ((M : ℝ) ^ 3 * (e / 6)) (by positivity)
  have hZm_ev := eventually_atTop.mpr ((Metric.tendsto_atTop.mp hZm_ten) ((M : ℝ) ^ 3 * (e / 6))
    (by positivity))
  have hQm_ev := eventually_atTop.mpr ((Metric.tendsto_atTop.mp hQm_ten) ((M : ℝ) ^ 3 * (e / 6))
    (by positivity))
  have hall : ∀ᶠ t in atTop, dist (perSquare s W₀ t) (σ * wallArea S + L) < e := by
    filter_upwards [hup_ev, hblk_ev, hZm_ev, hQm_ev, eventually_gt_atTop 0] with t hup hbl hZ hQ ht0
    rw [Real.dist_eq, abs_lt] at hZ hQ ⊢
    rw [← hWm_eq] at hbl
    have htri := hs.triangle (grown t Zm) (grown t Wm)
      (measurableSet_grown' ht0 (MeasurableSet.iUnion fun _ => measurableSet_shift' _ mK₀))
      (isBounded_grown' t (Bornology.isBounded_iUnion.mpr fun _ => isBounded_shift' _ bK₀))
      (measurableSet_grown' ht0 (MeasurableSet.iUnion fun _ => measurableSet_shift' _ mW₀))
      (isBounded_grown' t (Bornology.isBounded_iUnion.mpr fun _ => isBounded_shift' _ bW₀))
      (disjoint_image_of_injective (smul_right_injective Space ht0.ne') hZm_disj_Wm)
    rw [← grown_union, hZW_union] at htri
    have htri_sq : perSquare s Zm t ≤ perSquare s Qm t + perSquare s Wm t := by
      simp only [perSquare, ← add_div]
      exact div_le_div_of_nonneg_right htri (sq_nonneg t)
    have hsum_faces :
        (M : ℝ) * (M : ℝ) * ((M : ℝ) - 1) * (2 * σ * (S 0 * S 1)) +
        (M : ℝ) * ((M : ℝ) - 1) * (2 * σ * (S 0 * ((M : ℝ) * S 2))) +
        ((M : ℝ) - 1) * (2 * σ * (((M : ℝ) * S 1) * ((M : ℝ) * S 2))) =
        (M : ℝ) ^ 2 * ((M : ℝ) - 1) * (σ * wallArea S) := by
      rw [wallArea]; ring
    have hM3_lo : (M : ℝ) ^ 3 * (σ * wallArea S + L - e) < (M : ℝ) ^ 3 * perSquare s W₀ t := by
      have h1 : 2 * (σ * wallArea S) * (M : ℝ) ^ 2 < (M : ℝ) ^ 3 * (e / 2) := by
        have h2 := mul_lt_mul_of_pos_right hMerr hM3pos
        have h3 : 2 * (σ * wallArea S) / (M : ℝ) * (M : ℝ) ^ 3 = 2 * (σ * wallArea S) * (M : ℝ) ^ 2 := by
          field_simp [hMpos.ne']
        linarith
      nlinarith
    have hlo : σ * wallArea S + L - e < perSquare s W₀ t := lt_of_mul_lt_mul_left hM3_lo hM3pos.le
    exact ⟨by linarith, by linarith⟩
  exact eventually_atTop.mp hall

private theorem orthoFrame_single_two (x : Space) :
    orthoFrame (EuclideanSpace.single 2 1) x = x := by
  classical
  have hw : ‖(EuclideanSpace.single 2 (1 : ℝ) : Space)‖ = 1 := by simp
  have hρ : ¬ 0 < √(((EuclideanSpace.single 2 (1 : ℝ) : Space) 0) ^ 2 +
      ((EuclideanSpace.single 2 (1 : ℝ) : Space) 1) ^ 2) := by simp
  unfold orthoFrame
  simp only [hw, ↓reduceDIte, hρ, ↓reduceDIte]
  ext j
  change (WithLp.toLp 2 ![x 0, x 1,
    (EuclideanSpace.single 2 (1 : ℝ) : Space) 2 * x 2] : Space) j = x j
  fin_cases j <;> simp

private theorem volume_plane_zero' {w : Space} (hw : ‖w‖ = 1) (d : ℝ) :
    volume {x : Space | inner ℝ x w = d} = 0 := by
  let R := orthoFrame w
  have hpre : {x : Space | inner ℝ x w = d} = R.symm ⁻¹' {y : Space | y 2 = d} := by
    ext x
    simp only [mem_ofPred_eq, mem_preimage, inner_apply_two_eq (orthoFrame_apply_two hw), R]
  have mPl : MeasurableSet {y : Space | y 2 = d} :=
    ((EuclideanSpace.proj (2 : Fin 3) : Space →L[ℝ] ℝ).continuous.measurable
      (measurableSet_singleton d))
  rw [hpre, R.symm.measurePreserving.measure_preimage mPl.nullMeasurableSet]
  have hpre2 : {y : Space | y 2 = d} = spaceToProd2 ⁻¹' (({d} : Set ℝ) ×ˢ Set.univ) := by
    ext y
    simp only [mem_ofPred_eq, mem_preimage, mem_prod, mem_singleton_iff, mem_univ, and_true]
    rfl
  rw [hpre2, spaceToProd2_measurePreserving.measure_preimage
      ((measurableSet_singleton d).prod MeasurableSet.univ).nullMeasurableSet,
    Measure.prod_prod, Real.volume_singleton, zero_mul]

private theorem volume_disk2D' {r : ℝ} (hr : 0 ≤ r) :
    volume {y : Fin 2 → ℝ | y 0 ^ 2 + y 1 ^ 2 < r ^ 2} = ENNReal.ofReal (Real.pi * r ^ 2) := by
  have hpre : {y : Fin 2 → ℝ | y 0 ^ 2 + y 1 ^ 2 < r ^ 2} =
      (WithLp.toLp 2 : (Fin 2 → ℝ) → EuclideanSpace ℝ (Fin 2)) ⁻¹'
        Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r := by
    ext y
    simp only [mem_preimage, Metric.mem_ball, dist_zero_right, mem_ofPred_eq]
    rw [← sq_lt_sq₀ (norm_nonneg _) hr, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [Real.norm_eq_abs, sq_abs]
  rw [hpre, (PiLp.volume_preserving_toLp (Fin 2)).measure_preimage
      Metric.isOpen_ball.measurableSet.nullMeasurableSet,
    EuclideanSpace.volume_ball]
  have hG : Real.Gamma ((2 : ℝ) / 2 + 1) = 1 := by
    rw [div_self two_ne_zero, Real.Gamma_add_one one_ne_zero, Real.Gamma_one, mul_one]
  simp only [Fintype.card_fin, Nat.cast_ofNat, hG, div_one, Real.sq_sqrt Real.pi_pos.le,
    ← ENNReal.ofReal_pow hr, ← ENNReal.ofReal_mul (sq_nonneg r)]
  congr 1; ring

private theorem volume_circle2D_zero' {r : ℝ} (hr : 0 ≤ r) :
    volume {y : Fin 2 → ℝ | y 0 ^ 2 + y 1 ^ 2 = r ^ 2} = 0 := by
  have hpre : {y : Fin 2 → ℝ | y 0 ^ 2 + y 1 ^ 2 = r ^ 2} =
      (WithLp.toLp 2 : (Fin 2 → ℝ) → EuclideanSpace ℝ (Fin 2)) ⁻¹'
        Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) r := by
    ext y
    simp only [mem_preimage, Metric.mem_sphere, dist_zero_right, mem_ofPred_eq]
    rw [← sq_eq_sq₀ (norm_nonneg _) hr, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [Real.norm_eq_abs, sq_abs]
  rw [hpre, (PiLp.volume_preserving_toLp (Fin 2)).measure_preimage
      Metric.isClosed_sphere.measurableSet.nullMeasurableSet]
  exact Measure.addHaar_sphere volume 0 r

private theorem repairedIso_one_bundle :
    ∃ σ₀ : ℝ, 0 < σ₀ ∧
      IsRegionEntropy (atRest (repairedIso 1)) ∧
      RotationInvariant (atRest (repairedIso 1)) ∧
      NullInsensitive (atRest (repairedIso 1)) ∧
      ShareFadesAcross (atRest (repairedIso 1)) 1 0 ∧
      HasBlockSurfaceFactor (atRest (repairedIso 1)) σ₀ ∧
      ConvexMonotone (atRest (repairedIso 1)) := by
  obtain ⟨S₀, hS₀, hcell, hreg, hrot, hnull, hshare, hmono, X, hXblk, hXpos⟩ :=
    isotropic_witness_meets_all_convex one_pos
  obtain ⟨σ₀, -, hblk, hpos, -, -⟩ :=
    entropy_has_roundBody_factor one_pos hS₀ hcell hreg hrot hnull hshare tendsto_const_nhds hmono
  exact ⟨σ₀, hpos.mpr ⟨X, hXblk, hXpos⟩, hreg, hrot, hnull, hshare, hblk, hmono⟩

private theorem polySet_convex {m : ℕ} (u : Fin m → Space) (c : Fin m → ℝ) :
    Convex ℝ (polySet u c) := by
  intro x hx y hy a b ha hb hab i
  simp only [polySet, mem_ofPred_eq, inner_add_left, inner_smul_left, conj_trivial] at hx hy ⊢
  have h1 : a * c i + b * c i = c i := by rw [← add_mul, hab, one_mul]
  rcases ha.eq_or_lt with rfl | ha'
  · have hb1 : b = 1 := by linarith
    subst hb1; simpa using hy i
  · rcases hb.eq_or_lt with rfl | hb'
    · have ha1 : a = 1 := by linarith
      subst ha1; simpa using hx i
    · have ha2 : a * inner ℝ x (u i) < a * c i := mul_lt_mul_of_pos_left (hx i) ha'
      have hb2 : b * inner ℝ y (u i) < b * c i := mul_lt_mul_of_pos_left (hy i) hb'
      linarith

private theorem polySet_measurable {m : ℕ} (u : Fin m → Space) (c : Fin m → ℝ) :
    MeasurableSet (polySet u c) := by
  have heq : polySet u c = ⋂ i : Fin m, {x : Space | inner ℝ x (u i) < c i} := by
    ext x; simp [polySet]
  rw [heq]
  exact MeasurableSet.iInter fun i =>
    (Continuous.inner (𝕜 := ℝ) continuous_id continuous_const).measurable measurableSet_Iio

private theorem polyWallArea_nonneg {m : ℕ} (u : Fin m → Space) (c : Fin m → ℝ) :
    0 ≤ polyWallArea u c :=
  Finset.sum_nonneg fun _ _ => measureReal_nonneg

private theorem polyWallArea_mono {m₁ m₂ : ℕ} {u₁ : Fin m₁ → Space} {c₁ : Fin m₁ → ℝ}
    {u₂ : Fin m₂ → Space} {c₂ : Fin m₂ → ℝ}
    (hu₁ : ∀ i, ‖u₁ i‖ = 1) (hinj₁ : Function.Injective u₁) (hb₁ : Bornology.IsBounded (polySet u₁ c₁))
    (hu₂ : ∀ i, ‖u₂ i‖ = 1) (hinj₂ : Function.Injective u₂) (hb₂ : Bornology.IsBounded (polySet u₂ c₂))
    (hsub : polySet u₁ c₁ ⊆ polySet u₂ c₂) :
    polyWallArea u₁ c₁ ≤ polyWallArea u₂ c₂ := by
  obtain ⟨σ₀, hσ₀, hs₀, hrot₀, hnull₀, hshare₀, hblk₀, hmono₀⟩ := repairedIso_one_bundle
  have t1 := polytope_has_surface_factor_of_factor hs₀ hrot₀ hnull₀ one_pos hshare₀
    tendsto_const_nhds hblk₀ hu₁ hinj₁ hb₁
  have t2 := polytope_has_surface_factor_of_factor hs₀ hrot₀ hnull₀ one_pos hshare₀
    tendsto_const_nhds hblk₀ hu₂ hinj₂ hb₂
  have hle : ∀ᶠ t in atTop, perSquare (atRest (repairedIso 1)) (polySet u₁ c₁) t ≤
      perSquare (atRest (repairedIso 1)) (polySet u₂ c₂) t := by
    filter_upwards [eventually_gt_atTop 0] with t ht
    simp only [perSquare]
    refine div_le_div_of_nonneg_right ?_ (sq_nonneg t)
    exact hmono₀ (grown t (polySet u₁ c₁)) (grown t (polySet u₂ c₂))
      ((polySet_convex u₁ c₁).smul t) ((polySet_convex u₂ c₂).smul t)
      (measurableSet_grown' ht (polySet_measurable u₁ c₁)) (isBounded_grown' t hb₁)
      (measurableSet_grown' ht (polySet_measurable u₂ c₂)) (isBounded_grown' t hb₂)
      (image_mono hsub)
  exact le_of_mul_le_mul_left (le_of_tendsto_of_tendsto t1 t2 hle) hσ₀

private theorem grown_polySet {t : ℝ} (ht : 0 < t) {m : ℕ} (u : Fin m → Space) (c : Fin m → ℝ) :
    grown t (polySet u c) = polySet u (fun i => t * c i) := by
  ext x
  simp only [grown, polySet, mem_image, mem_ofPred_eq]
  constructor
  · rintro ⟨y, hy, rfl⟩ i
    rw [inner_smul_left, conj_trivial]
    exact mul_lt_mul_of_pos_left (hy i) ht
  · intro hx
    refine ⟨t⁻¹ • x, fun i => ?_, smul_inv_smul₀ ht.ne' x⟩
    rw [inner_smul_left, conj_trivial]
    have h1 := mul_lt_mul_of_pos_left (hx i) (inv_pos.mpr ht)
    rwa [← mul_assoc, inv_mul_cancel₀ ht.ne', one_mul] at h1

private theorem polyWallArea_smul {μ : ℝ} (hμ : 0 < μ) {m : ℕ} {u : Fin m → Space} {c : Fin m → ℝ}
    (hu : ∀ i, ‖u i‖ = 1) (hinj : Function.Injective u) (hb : Bornology.IsBounded (polySet u c)) :
    polyWallArea u (fun i => μ * c i) = μ ^ 2 * polyWallArea u c := by
  obtain ⟨σ₀, hσ₀, hs₀, hrot₀, hnull₀, hshare₀, hblk₀, -⟩ := repairedIso_one_bundle
  have hb' : Bornology.IsBounded (polySet u (fun i => μ * c i)) := by
    rw [← grown_polySet hμ]; exact isBounded_grown' μ hb
  have t1 := polytope_has_surface_factor_of_factor hs₀ hrot₀ hnull₀ one_pos hshare₀
    tendsto_const_nhds hblk₀ hu hinj hb'
  have t2 : Tendsto (perSquare (atRest (repairedIso 1)) (polySet u (fun i => μ * c i))) atTop
      (𝓝 (μ ^ 2 * (σ₀ * polyWallArea u c))) := by
    have t0 := (polytope_has_surface_factor_of_factor hs₀ hrot₀ hnull₀ one_pos hshare₀
      tendsto_const_nhds hblk₀ hu hinj hb).comp (tendsto_id.const_mul_atTop hμ)
    refine (t0.const_mul (μ ^ 2)).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with t ht
    simp only [Function.comp_apply, id_eq, perSquare, ← grown_polySet hμ]
    have hgg : grown t (grown μ (polySet u c)) = grown (μ * t) (polySet u c) := by
      ext x; simp only [grown, mem_image]
      constructor
      · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩; exact ⟨y, hy, by rw [smul_smul, mul_comm]⟩
      · rintro ⟨y, hy, rfl⟩; exact ⟨μ • y, ⟨y, hy, rfl⟩, by rw [smul_smul, mul_comm]⟩
    rw [hgg]
    field_simp [hμ.ne', ht.ne']
  have heq := tendsto_nhds_unique t1 t2
  exact mul_left_cancel₀ hσ₀.ne' (by linarith)

private theorem shift_polySet (v : Space) {m : ℕ} (u : Fin m → Space) (c : Fin m → ℝ) :
    (· + v) '' polySet u c = polySet u (fun i => c i + inner ℝ v (u i)) := by
  ext x
  simp only [mem_image, polySet, mem_ofPred_eq]
  constructor
  · rintro ⟨y, hy, rfl⟩ i
    rw [inner_add_left]; linarith [hy i]
  · intro hx
    refine ⟨x - v, fun i => ?_, sub_add_cancel x v⟩
    rw [inner_sub_left]; linarith [hx i]

private theorem polyWallArea_shift (v : Space) {m : ℕ} {u : Fin m → Space} {c : Fin m → ℝ}
    (hu : ∀ i, ‖u i‖ = 1) (hinj : Function.Injective u) (hb : Bornology.IsBounded (polySet u c)) :
    polyWallArea u (fun i => c i + inner ℝ v (u i)) = polyWallArea u c := by
  obtain ⟨σ₀, hσ₀, hs₀, hrot₀, hnull₀, hshare₀, hblk₀, -⟩ := repairedIso_one_bundle
  have hb' : Bornology.IsBounded (polySet u (fun i => c i + inner ℝ v (u i))) := by
    rw [← shift_polySet v]; exact isBounded_shift' v hb
  have t1 := polytope_has_surface_factor_of_factor hs₀ hrot₀ hnull₀ one_pos hshare₀
    tendsto_const_nhds hblk₀ hu hinj hb'
  have t2 : Tendsto (perSquare (atRest (repairedIso 1)) (polySet u (fun i => c i + inner ℝ v (u i))))
      atTop (𝓝 (σ₀ * polyWallArea u c)) := by
    have t0 := polytope_has_surface_factor_of_factor hs₀ hrot₀ hnull₀ one_pos hshare₀
      tendsto_const_nhds hblk₀ hu hinj hb
    refine t0.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with t ht
    rw [← shift_polySet v, perSquare_shift hs₀ (polySet_measurable u c) hb v ht]
  exact mul_left_cancel₀ hσ₀.ne' (tendsto_nhds_unique t1 t2)

private theorem exists_containing_polytope {K : Set Space} (hK : Bornology.IsBounded K) :
    ∃ (m : ℕ) (u : Fin m → Space) (c : Fin m → ℝ),
      (∀ i, ‖u i‖ = 1) ∧ Function.Injective u ∧ Bornology.IsBounded (polySet u c) ∧
      K ⊆ polySet u c := by
  obtain ⟨M, hM⟩ := (Metric.isBounded_iff_subset_closedBall 0).mp hK
  let u : Fin 6 → Space := ![EuclideanSpace.single 0 1, -EuclideanSpace.single 0 1,
    EuclideanSpace.single 1 1, -EuclideanSpace.single 1 1,
    EuclideanSpace.single 2 1, -EuclideanSpace.single 2 1]
  let c : Fin 6 → ℝ := fun _ => max M 0 + 1
  have hu : ∀ i, ‖u i‖ = 1 := fun i => by fin_cases i <;> simp [u]
  have hinj : Function.Injective u := fun i j hij => by
    fin_cases i <;> fin_cases j <;> try rfl
    all_goals
      exfalso
      have h0 := congrFun (congrArg WithLp.ofLp hij) 0
      have h1 := congrFun (congrArg WithLp.ofLp hij) 1
      have h2 := congrFun (congrArg WithLp.ofLp hij) 2
      simp [u, show (1 : ℝ) ≠ -1 by norm_num, show (-1 : ℝ) ≠ 1 by norm_num] at h0 h1 h2
  have hbdd : Bornology.IsBounded (polySet u c) := by
    refine (Metric.isBounded_iff_subset_closedBall 0).mpr ⟨2 * (max M 0 + 1), fun x hx => ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    refine (sq_le_sq₀ (norm_nonneg x) (by positivity)).mp ?_
    rw [norm_sq_eq_sum_coords]
    have h0a := hx 0; have h0b := hx 1
    have h1a := hx 2; have h1b := hx 3
    have h2a := hx 4; have h2b := hx 5
    simp only [u, c, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      inner_neg_right, inner_eq_sum_coords, PiLp.single_apply] at h0a h0b h1a h1b h2a h2b
    simp at h0a h0b h1a h1b h2a h2b
    nlinarith [sq_nonneg (max M 0 + 1)]
  have hsub : K ⊆ polySet u c := fun x hx i => by
    have h1 := hM hx
    rw [Metric.mem_closedBall, dist_zero_right] at h1
    have hc (k : Fin 3) : |x k| ≤ M :=
      le_trans (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x k) h1
    have hMle : M ≤ max M 0 := le_max_left _ _
    fin_cases i <;>
      simp [u, c, inner_neg_right, inner_eq_sum_coords] <;>
      linarith [abs_le.mp (hc 0), abs_le.mp (hc 1), abs_le.mp (hc 2)]
  exact ⟨6, u, c, hu, hinj, hbdd, hsub⟩

private theorem convexWallArea_shift (K : Set Space) (v : Space) :
    convexWallArea ((· + v) '' K) = convexWallArea K := by
  simp only [convexWallArea]
  congr 1
  ext A
  constructor
  · rintro ⟨m, u, c, hu, hinj, hbdd, hsub, rfl⟩
    refine ⟨m, u, fun i => c i + inner ℝ (-v) (u i), hu, hinj, ?_, ?_, ?_⟩
    · rw [← shift_polySet (-v)]; exact isBounded_shift' (-v) hbdd
    · intro x hx
      rw [← shift_polySet (-v)]
      exact ⟨x + v, hsub ⟨x, hx, rfl⟩, by simp⟩
    · exact (polyWallArea_shift (-v) hu hinj hbdd).symm
  · rintro ⟨m, u, c, hu, hinj, hbdd, hsub, rfl⟩
    refine ⟨m, u, fun i => c i + inner ℝ v (u i), hu, hinj, ?_, ?_, ?_⟩
    · rw [← shift_polySet v]; exact isBounded_shift' v hbdd
    · rw [← shift_polySet v]; exact image_mono hsub
    · exact (polyWallArea_shift v hu hinj hbdd).symm

theorem convexWallArea_mono {K₁ K₂ : Set Space} (hsub : K₁ ⊆ K₂) (hb₂ : Bornology.IsBounded K₂) :
    convexWallArea K₁ ≤ convexWallArea K₂ := by
  refine csInf_le_csInf ⟨0, fun A hA => ?_⟩ ?_ fun A hA => ?_
  · obtain ⟨m, u, c, -, -, -, -, rfl⟩ := hA; exact polyWallArea_nonneg u c
  · obtain ⟨m, u, c, hu, hinj, hb, hK₂⟩ := exists_containing_polytope hb₂
    exact ⟨polyWallArea u c, m, u, c, hu, hinj, hb, hK₂, rfl⟩
  · obtain ⟨m, u, c, hu, hinj, hb, hK₂, rfl⟩ := hA
    exact ⟨m, u, c, hu, hinj, hb, hsub.trans hK₂, rfl⟩

theorem convexWallArea_polySet {m : ℕ} {u : Fin m → Space} {c : Fin m → ℝ}
    (hu : ∀ i, ‖u i‖ = 1) (hinj : Function.Injective u) (hbdd : Bornology.IsBounded (polySet u c)) :
    convexWallArea (polySet u c) = polyWallArea u c := by
  refine le_antisymm ?_ ?_
  · exact csInf_le ⟨0, fun A ⟨_, u', c', _, _, _, _, hA⟩ => hA ▸ polyWallArea_nonneg u' c'⟩
      ⟨m, u, c, hu, hinj, hbdd, Subset.rfl, rfl⟩
  · refine le_csInf ⟨polyWallArea u c, m, u, c, hu, hinj, hbdd, Subset.rfl, rfl⟩ ?_
    rintro A ⟨m', u', c', hu', hinj', hb', hsub, rfl⟩
    exact polyWallArea_mono hu hinj hbdd hu' hinj' hb' hsub

private theorem exists_separating_halfSpace_of_compact_convex {K : Set Space}
    (hcomp : IsCompact K) (hconv : Convex ℝ K) (hne : K.Nonempty) {y : Space} (hy : y ∉ K) :
    ∃ (w : Space) (c : ℝ), ‖w‖ = 1 ∧ (∀ x ∈ K, inner ℝ x w < c) ∧ c < inner ℝ y w := by
  have hcont : Continuous (fun x : Space => ‖x - y‖ ^ 2) :=
    (continuous_id.sub continuous_const).norm.pow 2
  obtain ⟨p, hpK, hmin⟩ := hcomp.exists_isMinOn hne hcont.continuousOn
  have hne_py : y - p ≠ 0 := sub_ne_zero.mpr fun h => hy (h ▸ hpK)
  set d := ‖y - p‖ with hddef
  have hd0 : 0 < d := norm_pos_iff.mpr hne_py
  let w : Space := d⁻¹ • (y - p)
  have hw : ‖w‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hd0), inv_mul_cancel₀ hd0.ne']
  have hdot : ∀ x ∈ K, inner ℝ (x - p) (y - p) ≤ 0 := by
    intro x hx
    by_contra! hpos
    set t := min 1 (inner ℝ (x - p) (y - p) / (‖x - p‖ ^ 2 + 1)) with htdef
    have ht0 : 0 < t := lt_min one_pos (div_pos hpos (by positivity))
    have ht1 : t ≤ 1 := min_le_left _ _
    have hpt : (1 - t) • p + t • x ∈ K := hconv hpK hx (by linarith) ht0.le (by ring)
    have hle : ‖p - y‖ ^ 2 ≤ ‖((1 - t) • p + t • x) - y‖ ^ 2 := hmin hpt
    have hrew : ((1 - t) • p + t • x) - y = (p - y) + t • (x - p) := by
      simp only [sub_smul, one_smul, smul_sub]; abel
    rw [hrew, norm_add_sq_real, norm_smul, Real.norm_eq_abs, abs_of_pos ht0,
      inner_smul_right] at hle
    have hsym : inner ℝ (p - y) (x - p) = -inner ℝ (x - p) (y - p) := by
      rw [real_inner_comm, show p - y = -(y - p) by abel, inner_neg_right]
    rw [hsym] at hle
    have htbound : t * (‖x - p‖ ^ 2 + 1) ≤ inner ℝ (x - p) (y - p) := by
      have h1 := mul_le_mul_of_nonneg_right
        (min_le_right 1 (inner ℝ (x - p) (y - p) / (‖x - p‖ ^ 2 + 1))) (show 0 ≤ ‖x - p‖ ^ 2 + 1 by positivity)
      rwa [div_mul_cancel₀ _ (by positivity)] at h1
    nlinarith [mul_pos ht0 ht0]
  refine ⟨w, inner ℝ p w + d / 2, hw, fun x hx => ?_, ?_⟩
  · have h1 : inner ℝ (x - p) w ≤ 0 := by
      simp only [w, inner_smul_right]
      exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hd0.le) (hdot x hx)
    rw [inner_sub_left] at h1
    linarith
  · have h1 : inner ℝ (y - p) w = d := by
      simp only [w, inner_smul_right, real_inner_self_eq_norm_sq, ← hddef]
      field_simp [hd0.ne']
    rw [inner_sub_left] at h1
    linarith

private theorem closure_subset_interior_grown {K : Set Space} (hconv : Convex ℝ K)
    {r μ : ℝ} (hr : 0 < r) (hball : Metric.ball (0 : Space) r ⊆ K) (hμ : 1 < μ) :
    closure K ⊆ interior (grown μ K) := by
  intro x hx
  rw [mem_interior]
  refine ⟨Metric.ball x ((μ - 1) * r / 2), fun z hz => ?_, Metric.isOpen_ball,
    Metric.mem_ball_self (by nlinarith)⟩
  obtain ⟨x', hx'K, hxx'⟩ := Metric.mem_closure_iff.mp hx ((μ - 1) * r / 2) (by nlinarith)
  have hzx' : ‖z - x'‖ < (μ - 1) * r := by
    rw [Metric.mem_ball, dist_eq_norm] at hz
    rw [dist_eq_norm] at hxx'
    have htri : ‖z - x'‖ ≤ ‖z - x‖ + ‖x - x'‖ := by
      calc ‖z - x'‖ = ‖(z - x) + (x - x')‖ := by congr 1; abel
        _ ≤ ‖z - x‖ + ‖x - x'‖ := norm_add_le _ _
    linarith
  have hμ0 : 0 < μ := by linarith
  have hμ1 : 0 < μ - 1 := by linarith
  let v : Space := (μ - 1)⁻¹ • (z - x')
  have hvK : v ∈ K := by
    refine hball ?_
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hμ1)]
    have h1 := mul_lt_mul_of_pos_left hzx' (inv_pos.mpr hμ1)
    rwa [← mul_assoc, inv_mul_cancel₀ hμ1.ne', one_mul] at h1
  let y : Space := μ⁻¹ • x' + (1 - μ⁻¹) • v
  have hyK : y ∈ K := hconv hx'K hvK (inv_nonneg.mpr hμ0.le)
    (by have : μ⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hμ.le; linarith) (by ring)
  refine ⟨y, hyK, ?_⟩
  have h1 : μ * ((1 - μ⁻¹) * (μ - 1)⁻¹) = 1 := by field_simp [hμ0.ne', hμ1.ne']
  calc μ • y = (μ * μ⁻¹) • x' + (μ * ((1 - μ⁻¹) * (μ - 1)⁻¹)) • (z - x') := by
        simp only [y, v, smul_add, smul_smul]
    _ = z := by rw [mul_inv_cancel₀ hμ0.ne', h1, one_smul, one_smul, add_sub_cancel]

private theorem dedup_halfSpaces (pairs : Finset (Space × ℝ))
    (hunit : ∀ p ∈ pairs, ‖p.1‖ = 1) :
    ∃ (m : ℕ) (u : Fin m → Space) (c : Fin m → ℝ),
      (∀ i, ‖u i‖ = 1) ∧ Function.Injective u ∧
      (∀ i, (u i, c i) ∈ pairs) ∧
      (∀ p ∈ pairs, ∃ i, u i = p.1 ∧ c i ≤ p.2) := by
  classical
  induction pairs using Finset.induction_on with
  | empty =>
    exact ⟨0, Fin.elim0, Fin.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0,
      fun _ hp => absurd hp (Finset.notMem_empty _)⟩
  | insert p s _ ih =>
    obtain ⟨m, u, c, hu, hinj, hmem, hle⟩ :=
      ih fun q hq => hunit q (Finset.mem_insert_of_mem hq)
    by_cases hex : ∃ i : Fin m, u i = p.1
    · obtain ⟨i₀, hi₀⟩ := hex
      let c' : Fin m → ℝ := Function.update c i₀ (min (c i₀) p.2)
      refine ⟨m, u, c', hu, hinj, fun j => ?_, fun q hq => ?_⟩
      · by_cases hj : j = i₀
        · subst hj
          simp only [c', Function.update_self]
          rcases min_cases (c j) p.2 with ⟨hmin, _⟩ | ⟨hmin, _⟩
          · rw [hmin]; exact Finset.mem_insert_of_mem (hmem j)
          · rw [hmin, hi₀]; exact Finset.mem_insert_self p s
        · simp only [c', Function.update_of_ne hj]
          exact Finset.mem_insert_of_mem (hmem j)
      · rcases Finset.mem_insert.mp hq with rfl | hqs
        · exact ⟨i₀, hi₀, by simp only [c', Function.update_self]; exact min_le_right _ _⟩
        · obtain ⟨j, hj, hcj⟩ := hle q hqs
          refine ⟨j, hj, ?_⟩
          by_cases hji : j = i₀
          · subst hji; simp only [c', Function.update_self]; exact (min_le_left _ _).trans hcj
          · simpa [c', Function.update_of_ne hji] using hcj
    · push Not at hex
      refine ⟨m + 1, Fin.snoc u p.1, Fin.snoc c p.2, ?_, ?_, ?_, ?_⟩
      · intro i
        refine Fin.lastCases ?_ (fun j => ?_) i
        · simpa using hunit p (Finset.mem_insert_self p s)
        · simpa using hu j
      · intro i j
        refine Fin.lastCases ?_ (fun i' => ?_) i
        · refine Fin.lastCases (fun _ => rfl) (fun j' h => ?_) j
          simp only [Fin.snoc_last, Fin.snoc_castSucc] at h
          exact False.elim (hex j' h.symm)
        · refine Fin.lastCases (fun h => ?_) (fun j' h => ?_) j
          · simp only [Fin.snoc_castSucc, Fin.snoc_last] at h
            exact False.elim (hex i' h)
          · simp only [Fin.snoc_castSucc] at h
            exact congrArg Fin.castSucc (hinj h)
      · intro i
        refine Fin.lastCases ?_ (fun j => ?_) i
        · simp
        · simpa using Finset.mem_insert_of_mem (hmem j)
      · intro q hq
        rcases Finset.mem_insert.mp hq with rfl | hqs
        · exact ⟨Fin.last m, by simp, by simp⟩
        · obtain ⟨j, hj, hcj⟩ := hle q hqs
          exact ⟨j.castSucc, by simpa using hj, by simpa using hcj⟩

private theorem exists_polytope_sandwich {K : Set Space} (hconv : Convex ℝ K)
    (bK : Bornology.IsBounded K) {r μ : ℝ} (hr : 0 < r)
    (hball : Metric.ball (0 : Space) r ⊆ K) (hμ : 1 < μ) :
    ∃ (m : ℕ) (u : Fin m → Space) (c : Fin m → ℝ),
      (∀ i, ‖u i‖ = 1) ∧ Function.Injective u ∧ Bornology.IsBounded (polySet u c) ∧
      K ⊆ polySet u c ∧ polySet u c ⊆ grown μ K := by
  classical
  obtain ⟨M₀, hM₀⟩ := (Metric.isBounded_iff_subset_closedBall 0).mp bK
  set M := max M₀ 0 + 1 with hMdef
  have hM0 : 0 < M := by positivity
  have hclM : closure K ⊆ Metric.closedBall 0 M₀ :=
    closure_minimal hM₀ Metric.isClosed_closedBall
  let uCube : Fin 6 → Space := ![EuclideanSpace.single 0 1, -EuclideanSpace.single 0 1,
    EuclideanSpace.single 1 1, -EuclideanSpace.single 1 1,
    EuclideanSpace.single 2 1, -EuclideanSpace.single 2 1]
  have huCube : ∀ i, ‖uCube i‖ = 1 := fun i => by fin_cases i <;> simp [uCube]
  have hclCube : ∀ x ∈ closure K, ∀ i : Fin 6, inner ℝ x (uCube i) < M := fun x hx i => by
    have h1 := hclM hx
    rw [Metric.mem_closedBall, dist_zero_right] at h1
    have hc (k : Fin 3) : |x k| ≤ M₀ :=
      le_trans (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x k) h1
    have hMle : M₀ ≤ max M₀ 0 := le_max_left _ _
    fin_cases i <;>
      simp [uCube, inner_neg_right, inner_eq_sum_coords] <;>
      linarith [abs_le.mp (hc 0), abs_le.mp (hc 1), abs_le.mp (hc 2)]
  let F : Set Space := Metric.closedBall (0 : Space) (2 * M) \ interior (grown μ K)
  have hFcomp : IsCompact F := (isCompact_closedBall 0 (2 * M)).diff isOpen_interior
  have hKclComp : IsCompact (closure K) :=
    Metric.isCompact_of_isClosed_isBounded isClosed_closure bK.closure
  have hKne : (closure K).Nonempty := ⟨0, subset_closure (hball (Metric.mem_ball_self hr))⟩
  have hsep_ex (y : Space) (hy : y ∈ F) :
      ∃ p : Space × ℝ, ‖p.1‖ = 1 ∧ (∀ x ∈ closure K, inner ℝ x p.1 < p.2) ∧
        p.2 < inner ℝ y p.1 := by
    have hynot : y ∉ closure K :=
      fun hyK => hy.2 (closure_subset_interior_grown hconv hr hball hμ hyK)
    obtain ⟨w, c, hw, hKlt, hylt⟩ :=
      exists_separating_halfSpace_of_compact_convex hKclComp hconv.closure hKne hynot
    exact ⟨(w, c), hw, hKlt, hylt⟩
  let pFun (y : Space) : Space × ℝ :=
    if hy : y ∈ F then (hsep_ex y hy).choose else (EuclideanSpace.single 0 1, M)
  have hopen (y : Space) : IsOpen {z : Space | (pFun y).2 < inner ℝ z (pFun y).1} :=
    isOpen_lt continuous_const (Continuous.inner (𝕜 := ℝ) continuous_id continuous_const)
  have hFcov : F ⊆ ⋃ y ∈ F, {z : Space | (pFun y).2 < inner ℝ z (pFun y).1} := fun y hy => by
    refine mem_iUnion₂.mpr ⟨y, hy, ?_⟩
    simp only [mem_ofPred_eq, pFun, dite_eq_left hy]
    exact (hsep_ex y hy).choose_spec.2.2
  obtain ⟨Gset, hGsub, hGfin, hGcov⟩ :=
    hFcomp.elim_finite_subcover_image (fun y _ => hopen y) hFcov
  let G : Finset Space := hGfin.toFinset
  let pairs : Finset (Space × ℝ) :=
    (Finset.univ.image fun i : Fin 6 => (uCube i, M)) ∪ G.image pFun
  have hpairs_spec : ∀ p ∈ pairs, ‖p.1‖ = 1 ∧ ∀ x ∈ closure K, inner ℝ x p.1 < p.2 := by
    intro p hp
    rcases Finset.mem_union.mp hp with hp1 | hp2
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hp1
      exact ⟨huCube i, fun x hx => hclCube x hx i⟩
    · obtain ⟨y, hyG, rfl⟩ := Finset.mem_image.mp hp2
      have hyF : y ∈ F := hGsub (hGfin.mem_toFinset.mp hyG)
      simp only [pFun, dite_eq_left hyF]
      exact ⟨(hsep_ex y hyF).choose_spec.1, (hsep_ex y hyF).choose_spec.2.1⟩
  obtain ⟨m, u, c, hu, hinj, hmem, hle⟩ :=
    dedup_halfSpaces pairs fun p hp => (hpairs_spec p hp).1
  have hP_le_pairs : ∀ x ∈ polySet u c, ∀ p ∈ pairs, inner ℝ x p.1 < p.2 := fun x hx p hp => by
    obtain ⟨i, hi, hci⟩ := hle p hp
    exact lt_of_lt_of_le (hi ▸ hx i) hci
  have hP_ball : polySet u c ⊆ Metric.closedBall (0 : Space) (2 * M) := fun x hx => by
    rw [Metric.mem_closedBall, dist_zero_right]
    refine (sq_le_sq₀ (norm_nonneg x) (by positivity)).mp ?_
    rw [norm_sq_eq_sum_coords]
    have hcube (i : Fin 6) : inner ℝ x (uCube i) < M :=
      hP_le_pairs x hx (uCube i, M)
        (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩))
    have h0a : x 0 < M := by
      have h := hcube 0; rw [inner_eq_sum_coords] at h; simpa [uCube] using h
    have h0b : -x 0 < M := by
      have h : inner ℝ x (-EuclideanSpace.single 0 1) < M := hcube 1
      rw [inner_neg_right, inner_eq_sum_coords] at h; simpa using h
    have h1a : x 1 < M := by
      have h := hcube 2; rw [inner_eq_sum_coords] at h; simpa [uCube] using h
    have h1b : -x 1 < M := by
      have h : inner ℝ x (-EuclideanSpace.single 1 1) < M := hcube 3
      rw [inner_neg_right, inner_eq_sum_coords] at h; simpa using h
    have h2a : x 2 < M := by
      have h := hcube 4; rw [inner_eq_sum_coords] at h; simpa [uCube] using h
    have h2b : -x 2 < M := by
      have h : inner ℝ x (-EuclideanSpace.single 2 1) < M := hcube 5
      rw [inner_neg_right, inner_eq_sum_coords] at h; simpa using h
    nlinarith [sq_nonneg M]
  have hKsub : K ⊆ polySet u c := fun x hx i =>
    (hpairs_spec _ (hmem i)).2 x (subset_closure hx)
  have hPsub : polySet u c ⊆ grown μ K := fun x hx => by
    by_contra hxnot
    have hxF : x ∈ F := ⟨hP_ball hx, fun hint => hxnot (interior_subset hint)⟩
    obtain ⟨y, hyGset, hxy⟩ := mem_iUnion₂.mp (hGcov hxF)
    have hlt := hP_le_pairs x hx (pFun y)
      (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨y, hGfin.mem_toFinset.mpr hyGset, rfl⟩))
    rw [mem_ofPred_eq] at hxy
    linarith
  exact ⟨m, u, c, hu, hinj, Metric.isBounded_closedBall.subset hP_ball, hKsub, hPsub⟩

theorem convexBody_has_surface_factor_of_factor {s : Set Space → ℝ} {ε σ : ℝ} {η : ℝ → ℝ}
    (hs : IsRegionEntropy s) (hrot : RotationInvariant s) (hnull : NullInsensitive s)
    (hε : 0 < ε) (hshare : ShareFadesAcross s ε η) (hη : Tendsto η atTop (𝓝 0))
    (hblk : HasBlockSurfaceFactor s σ) (hmono : ConvexMonotone s)
    {K : Set Space} (hconv : Convex ℝ K) (mK : MeasurableSet K) (bK : Bornology.IsBounded K)
    {x₀ : Space} {r : ℝ} (hr : 0 < r) (hball : Metric.ball x₀ r ⊆ K) :
    Tendsto (perSquare s K) atTop (𝓝 (σ * convexWallArea K)) := by
  have hσ0 : 0 ≤ σ :=
    factor_nonneg hs.toIsBlockEntropy (hasSurfaceFactor_of_hasBlockSurfaceFactor hblk)
  let K₀ : Set Space := (· + (-x₀)) '' K
  have hconv₀ : Convex ℝ K₀ := by
    intro a ha b hb u v hu hv huv
    obtain ⟨x, hx, rfl⟩ := ha
    obtain ⟨y, hy, rfl⟩ := hb
    refine ⟨u • x + v • y, hconv hx hy hu hv huv, ?_⟩
    have h1 : u • (-x₀) + v • (-x₀) = -x₀ := by rw [← add_smul, huv, one_smul]
    simp only [smul_add]
    rw [show u • x + u • (-x₀) + (v • y + v • (-x₀)) =
        u • x + v • y + (u • (-x₀) + v • (-x₀)) by abel, h1]
  have mK₀ : MeasurableSet K₀ := measurableSet_shift' (-x₀) mK
  have bK₀ : Bornology.IsBounded K₀ := isBounded_shift' (-x₀) bK
  have hball₀ : Metric.ball (0 : Space) r ⊆ K₀ := fun z hz => by
    refine ⟨z + x₀, hball ?_, by simp⟩
    rw [Metric.mem_ball, dist_zero_right] at hz
    rwa [Metric.mem_ball, dist_eq_norm, add_sub_cancel_right]
  have harea_eq : convexWallArea K₀ = convexWallArea K := convexWallArea_shift K (-x₀)
  suffices hgoal : Tendsto (perSquare s K₀) atTop (𝓝 (σ * convexWallArea K₀)) by
    rw [harea_eq] at hgoal
    refine hgoal.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with t ht
    exact perSquare_shift hs mK bK (-x₀) ht
  have hA_nn : 0 ≤ convexWallArea K₀ := by
    refine Real.sInf_nonneg fun A hA => ?_
    obtain ⟨_, u, c, -, -, -, -, rfl⟩ := hA
    exact polyWallArea_nonneg u c
  rw [Metric.tendsto_atTop]
  intro δ hδ
  set α : ℝ := min 1 (δ / (12 * (σ + 1) * (convexWallArea K₀ + 1))) with hαdef
  have hα0 : 0 < α := lt_min one_pos (by positivity)
  have hα1 : α ≤ 1 := min_le_left _ _
  set μ : ℝ := 1 + α with hμdef
  have hμ1 : 1 < μ := by linarith
  have hμ0 : 0 < μ := by linarith
  have hμle2 : μ ≤ 2 := by linarith
  obtain ⟨m, u, c, hu, hinj, hbP, hKsub, hPsub⟩ :=
    exists_polytope_sandwich hconv₀ bK₀ hr hball₀ hμ1
  let Q : Set Space := polySet u c
  let P : Set Space := grown μ⁻¹ Q
  have hPeq : P = polySet u (fun i => μ⁻¹ * c i) := grown_polySet (inv_pos.mpr hμ0) u c
  have hPsubK : P ⊆ K₀ := by
    rintro _ ⟨x, hxQ, rfl⟩
    obtain ⟨y, hyK, hyx⟩ := hPsub hxQ
    have : μ⁻¹ • x = y := by rw [← hyx, inv_smul_smul₀ hμ0.ne']
    dsimp only
    rwa [this]
  have hbP' : Bornology.IsBounded P := isBounded_grown' μ⁻¹ hbP
  have hQ_area : convexWallArea K₀ ≤ polyWallArea u c := by
    rw [← convexWallArea_polySet hu hinj hbP]
    exact convexWallArea_mono hKsub hbP
  have hP_area : μ⁻¹ ^ 2 * polyWallArea u c ≤ convexWallArea K₀ := by
    rw [← polyWallArea_smul (inv_pos.mpr hμ0) hu hinj hbP,
      ← convexWallArea_polySet hu hinj (hPeq ▸ hbP'), ← hPeq]
    exact convexWallArea_mono hPsubK bK₀
  have hP_poly_le : polyWallArea u c ≤ μ ^ 2 * convexWallArea K₀ := by
    have h1 := mul_le_mul_of_nonneg_left hP_area (sq_nonneg μ)
    have h2 : μ ^ 2 * (μ⁻¹ ^ 2 * polyWallArea u c) = polyWallArea u c := by field_simp [hμ0.ne']
    linarith
  have hgap : σ * (polyWallArea u c - μ⁻¹ ^ 2 * polyWallArea u c) < δ / 2 := by
    have hdiff : polyWallArea u c - μ⁻¹ ^ 2 * polyWallArea u c ≤
        (μ ^ 2 - 1) * convexWallArea K₀ := by
      have h1 : μ ^ 2 - 1 = μ ^ 2 * (1 - μ⁻¹ ^ 2) := by field_simp [hμ0.ne']
      have h2 : (1 - μ⁻¹ ^ 2) * polyWallArea u c ≤ (1 - μ⁻¹ ^ 2) * (μ ^ 2 * convexWallArea K₀) :=
        mul_le_mul_of_nonneg_left hP_poly_le (by
          have : μ⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hμ1.le
          nlinarith [inv_pos.mpr hμ0])
      nlinarith
    have hμsq : μ ^ 2 - 1 ≤ 3 * α := by rw [hμdef]; nlinarith
    have hα_bd : α * (12 * (σ + 1) * (convexWallArea K₀ + 1)) ≤ δ := by
      have h1 := mul_le_mul_of_nonneg_right
        (min_le_right 1 (δ / (12 * (σ + 1) * (convexWallArea K₀ + 1))))
        (show 0 ≤ 12 * (σ + 1) * (convexWallArea K₀ + 1) by positivity)
      rwa [div_mul_cancel₀ _ (by positivity)] at h1
    nlinarith [mul_nonneg hσ0 hA_nn]
  have tQ := polytope_has_surface_factor_of_factor hs hrot hnull hε hshare hη hblk hu hinj hbP
  have tP : Tendsto (perSquare s P) atTop (𝓝 (σ * (μ⁻¹ ^ 2 * polyWallArea u c))) := by
    rw [hPeq, ← polyWallArea_smul (inv_pos.mpr hμ0) hu hinj hbP]
    exact polytope_has_surface_factor_of_factor hs hrot hnull hε hshare hη hblk hu hinj
      (hPeq ▸ hbP')
  have hevQ := eventually_atTop.mpr ((Metric.tendsto_atTop.mp tQ) (δ / 2) (by linarith))
  have hevP := eventually_atTop.mpr ((Metric.tendsto_atTop.mp tP) (δ / 2) (by linarith))
  have hall : ∀ᶠ t in atTop, dist (perSquare s K₀ t) (σ * convexWallArea K₀) < δ := by
    filter_upwards [hevQ, hevP, eventually_gt_atTop 0] with t htQ htP ht0
    rw [Real.dist_eq, abs_lt] at htQ htP ⊢
    have hle1 : perSquare s P t ≤ perSquare s K₀ t := by
      simp only [perSquare]
      refine div_le_div_of_nonneg_right ?_ (sq_nonneg t)
      exact hmono (grown t P) (grown t K₀)
        ((hPeq ▸ polySet_convex u _).smul t) (hconv₀.smul t)
        (measurableSet_grown' ht0 (hPeq ▸ polySet_measurable u _)) (isBounded_grown' t hbP')
        (measurableSet_grown' ht0 mK₀) (isBounded_grown' t bK₀) (image_mono hPsubK)
    have hle2 : perSquare s K₀ t ≤ perSquare s Q t := by
      simp only [perSquare]
      refine div_le_div_of_nonneg_right ?_ (sq_nonneg t)
      exact hmono (grown t K₀) (grown t Q)
        (hconv₀.smul t) ((polySet_convex u c).smul t)
        (measurableSet_grown' ht0 mK₀) (isBounded_grown' t bK₀)
        (measurableSet_grown' ht0 (polySet_measurable u c)) (isBounded_grown' t hbP)
        (image_mono hKsub)
    have hσP : σ * (μ⁻¹ ^ 2 * polyWallArea u c) ≤ σ * convexWallArea K₀ :=
      mul_le_mul_of_nonneg_left hP_area hσ0
    have hσQ : σ * convexWallArea K₀ ≤ σ * polyWallArea u c :=
      mul_le_mul_of_nonneg_left hQ_area hσ0
    exact ⟨by linarith, by linarith⟩
  exact eventually_atTop.mp hall

theorem convexWallArea_ball {R : ℝ} (hR : 0 < R) (v : Space) :
    convexWallArea (Metric.ball v R) = ballWallArea R := by
  obtain ⟨σ₀, hσ₀, hs₀, hrot₀, hnull₀, hshare₀, hblk₀, hmono₀⟩ := repairedIso_one_bundle
  have t1 := convexBody_has_surface_factor_of_factor hs₀ hrot₀ hnull₀ one_pos hshare₀
    tendsto_const_nhds hblk₀ hmono₀ (convex_ball v R) Metric.isOpen_ball.measurableSet
    Metric.isBounded_ball hR Subset.rfl
  have t2 := ball_has_surface_factor_of_factor hs₀ hrot₀ hnull₀ one_pos hshare₀
    tendsto_const_nhds hblk₀ hmono₀ hR v
  exact mul_left_cancel₀ hσ₀.ne' (tendsto_nhds_unique t1 t2)

private theorem cyl_props {R h : ℝ} (hR : 0 < R) (hh : 0 < h) :
    Convex ℝ (cyl R h) ∧ MeasurableSet (cyl R h) ∧ Bornology.IsBounded (cyl R h) ∧
      Metric.ball (WithLp.toLp 2 ![0, 0, h / 2]) (min (R / 2) (h / 2)) ⊆ cyl R h := by
  have hconv : Convex ℝ (cyl R h) := by
    intro x hx y hy a b ha hb hab
    have hh1 : a * h + b * h = h := by rw [← add_mul, hab, one_mul]
    have hR1 : a * R ^ 2 + b * R ^ 2 = R ^ 2 := by rw [← add_mul, hab, one_mul]
    refine ⟨?_, by simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; nlinarith [hx.2.1, hy.2.1],
      ?_⟩
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      have hsq (p q : ℝ) : (a * p + b * q) ^ 2 ≤ a * p ^ 2 + b * q ^ 2 := by
        have h1 : 0 ≤ a * b * (p - q) ^ 2 := by positivity
        have h2 : a * p ^ 2 + b * q ^ 2 - (a * p + b * q) ^ 2 =
            a * b * (p - q) ^ 2 + (1 - a - b) * (a * p ^ 2 + b * q ^ 2) := by ring
        rw [show (1 : ℝ) - a - b = 0 by linarith, zero_mul, add_zero] at h2
        linarith
      rcases ha.eq_or_lt with rfl | ha'
      · have hb1 : b = 1 := by linarith
        subst hb1; simpa using hy.1
      · rcases hb.eq_or_lt with rfl | hb'
        · have ha1 : a = 1 := by linarith
          subst ha1; simpa using hx.1
        · have h1 := mul_lt_mul_of_pos_left hx.1 ha'
          have h2 := mul_lt_mul_of_pos_left hy.1 hb'
          linarith [hsq (x 0) (y 0), hsq (x 1) (y 1)]
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      rcases ha.eq_or_lt with rfl | ha'
      · have hb1 : b = 1 := by linarith
        subst hb1; simpa using hy.2.2
      · rcases hb.eq_or_lt with rfl | hb'
        · have ha1 : a = 1 := by linarith
          subst ha1; simpa using hx.2.2
        · have h1 := mul_lt_mul_of_pos_left hx.2.2 ha'
          have h2 := mul_lt_mul_of_pos_left hy.2.2 hb'
          linarith
  have hm : MeasurableSet (cyl R h) := by
    have heq : cyl R h = ((fun x : Space => x 0 ^ 2 + x 1 ^ 2) ⁻¹' Iio (R ^ 2)) ∩
        ((fun x : Space => x 2) ⁻¹' Ico 0 h) := by ext x; simp [cyl]
    rw [heq]
    have hp (j : Fin 3) : Continuous (fun x : Space => x j) :=
      (EuclideanSpace.proj j : Space →L[ℝ] ℝ).continuous
    exact ((((hp 0).pow 2).add ((hp 1).pow 2)).measurable measurableSet_Iio).inter
      ((hp 2).measurable measurableSet_Ico)
  have hbdd : Bornology.IsBounded (cyl R h) := by
    refine (Metric.isBounded_iff_subset_closedBall 0).mpr ⟨R + h, fun x hx => ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    refine (sq_le_sq₀ (norm_nonneg x) (by positivity)).mp ?_
    rw [norm_sq_eq_sum_coords]
    have hx2 : x 2 ^ 2 ≤ h ^ 2 := by nlinarith [hx.2.1, hx.2.2]
    nlinarith [hx.1, mul_pos hR hh]
  have hball : Metric.ball (WithLp.toLp 2 ![0, 0, h / 2]) (min (R / 2) (h / 2)) ⊆ cyl R h := by
    intro x hx
    rw [Metric.mem_ball, dist_eq_norm] at hx
    set r := min (R / 2) (h / 2)
    have hr0 : 0 < r := lt_min (by positivity) (by positivity)
    have hsq : x 0 ^ 2 + x 1 ^ 2 + (x 2 - h / 2) ^ 2 < r ^ 2 := by
      have h1 := (sq_lt_sq₀ (norm_nonneg _) hr0.le).mpr hx
      rw [norm_sq_eq_sum_coords] at h1
      simpa [PiLp.sub_apply] using h1
    have hrR : r ≤ R / 2 := min_le_left _ _
    have hrh : r ≤ h / 2 := min_le_right _ _
    have hz : |x 2 - h / 2| < h / 2 := by
      have h1 : (x 2 - h / 2) ^ 2 < (h / 2) ^ 2 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
      exact (sq_lt_sq₀ (abs_nonneg _) (by positivity)).mp (by simpa [sq_abs] using h1)
    rw [abs_lt] at hz
    exact ⟨by nlinarith [sq_nonneg (x 2 - h / 2)], by linarith, by linarith⟩
  exact ⟨hconv, hm, hbdd, hball⟩

theorem convexWallArea_cyl {R h : ℝ} (hR : 0 < R) (hh : 0 < h) :
    convexWallArea (cyl R h) = cylWallArea R h := by
  obtain ⟨σ₀, hσ₀, hs₀, hrot₀, hnull₀, hshare₀, hblk₀, hmono₀⟩ := repairedIso_one_bundle
  obtain ⟨hconv, hm, hbdd, hball⟩ := cyl_props hR hh
  have t1 := convexBody_has_surface_factor_of_factor hs₀ hrot₀ hnull₀ one_pos hshare₀
    tendsto_const_nhds hblk₀ hmono₀ hconv hm hbdd (lt_min (by positivity) (by positivity)) hball
  have t2 := cyl_has_surface_factor_of_factor hs₀ hrot₀ hnull₀ one_pos hshare₀
    tendsto_const_nhds hblk₀ hmono₀ hR hh (LinearIsometryEquiv.refl ℝ Space) 0
  have heq : ((· + (0 : Space)) '' ((LinearIsometryEquiv.refl ℝ Space) '' cyl R h)) = cyl R h := by
    ext x; simp
  rw [heq] at t2
  exact mul_left_cancel₀ hσ₀.ne' (tendsto_nhds_unique t1 t2)

private def reflZ : Space ≃ₗᵢ[ℝ] Space where
  toFun x := WithLp.toLp 2 ![x 0, x 1, -x 2]
  invFun x := WithLp.toLp 2 ![x 0, x 1, -x 2]
  left_inv x := by ext j; fin_cases j <;> simp
  right_inv x := by ext j; fin_cases j <;> simp
  map_add' x y := by
    ext j; fin_cases j
    · simp
    · simp
    · simp; ring
  map_smul' r x := by ext j; fin_cases j <;> simp
  norm_map' x := by
    change ‖(WithLp.toLp 2 ![x 0, x 1, -x 2] : Space)‖ = ‖x‖
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [norm_sq_eq_sum_coords, norm_sq_eq_sum_coords]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring

private theorem hemisphere_props {R : ℝ} (hR : 0 < R) :
    Convex ℝ (hemisphere R) ∧ MeasurableSet (hemisphere R) ∧ Bornology.IsBounded (hemisphere R) ∧
      Metric.ball (WithLp.toLp 2 ![0, 0, R / 2]) (R / 2) ⊆ hemisphere R := by
  have hconv : Convex ℝ (hemisphere R) := (convex_ball 0 R).inter fun x hx y hy a b ha hb _ => by
    simp only [mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hx hy ⊢
    nlinarith
  have hm : MeasurableSet (hemisphere R) := Metric.isOpen_ball.measurableSet.inter
    ((EuclideanSpace.proj (2 : Fin 3) : Space →L[ℝ] ℝ).continuous.measurable measurableSet_Ici)
  have hbdd : Bornology.IsBounded (hemisphere R) := Metric.isBounded_ball.subset inter_subset_left
  have hball : Metric.ball (WithLp.toLp 2 ![0, 0, R / 2]) (R / 2) ⊆ hemisphere R := by
    intro x hx
    rw [Metric.mem_ball, dist_eq_norm] at hx
    have hsq : x 0 ^ 2 + x 1 ^ 2 + (x 2 - R / 2) ^ 2 < (R / 2) ^ 2 := by
      have h1 := (sq_lt_sq₀ (norm_nonneg _) (by positivity)).mpr hx
      rw [norm_sq_eq_sum_coords] at h1
      simpa [PiLp.sub_apply] using h1
    have hz0 : 0 ≤ x 2 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
    have hzR : x 2 < R := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
    refine ⟨?_, hz0⟩
    rw [Metric.mem_ball, dist_zero_right]
    refine (sq_lt_sq₀ (norm_nonneg x) hR.le).mp ?_
    rw [norm_sq_eq_sum_coords]
    nlinarith
  exact ⟨hconv, hm, hbdd, hball⟩

private theorem perSquare_lowerHemisphere {s : Set Space → ℝ}
    (hrot : RotationInvariant s) (hnull : NullInsensitive s) {R : ℝ} (hR : 0 < R) :
    ∀ᶠ t in atTop,
      perSquare s (Metric.ball (0 : Space) R ∩ {x : Space | x 2 < 0}) t =
        perSquare s (hemisphere R) t := by
  let Hlo : Set Space := Metric.ball (0 : Space) R ∩ {x : Space | x 2 < 0}
  have mHlo : MeasurableSet Hlo := Metric.isOpen_ball.measurableSet.inter
    ((EuclideanSpace.proj (2 : Fin 3) : Space →L[ℝ] ℝ).continuous.measurable measurableSet_Iio)
  have bHlo : Bornology.IsBounded Hlo := Metric.isBounded_ball.subset inter_subset_left
  obtain ⟨-, mHhi, bHhi, -⟩ := hemisphere_props hR
  filter_upwards [eventually_gt_atTop 0] with t ht
  simp only [perSquare]
  congr 1
  rw [← hrot reflZ _ (measurableSet_grown' ht mHlo) (isBounded_grown' t bHlo), ← grown_image_iso']
  refine hnull _ _ (measurableSet_grown' ht (measurableSet_image_iso' reflZ mHlo))
    (isBounded_grown' t (isBounded_image_iso' reflZ bHlo))
    (measurableSet_grown' ht mHhi) (isBounded_grown' t bHhi) ?_
  refine measure_mono_null ?_ (volume_plane_zero' (w := EuclideanSpace.single 2 1) (by simp) 0)
  intro x hx
  have hsd : symmDiff (grown t (reflZ '' Hlo)) (grown t (hemisphere R)) =
      grown t (symmDiff (reflZ '' Hlo) (hemisphere R)) :=
    (image_symmDiff (smul_right_injective Space ht.ne') _ _).symm
  rw [hsd] at hx
  obtain ⟨y, hy, rfl⟩ := hx
  have hy2 : y 2 = 0 := by
    have hmem_refl : y ∈ reflZ '' Hlo ↔ y ∈ Metric.ball (0 : Space) R ∧ 0 < y 2 := by
      rw [reflZ.image_eq_preimage_symm, mem_preimage]
      simp only [Hlo, mem_inter_iff, Metric.mem_ball, dist_zero_right, reflZ.symm.norm_map,
        mem_ofPred_eq]
      change _ ∧ -y 2 < 0 ↔ _ ∧ 0 < y 2
      constructor <;> rintro ⟨a, b⟩ <;> exact ⟨a, by linarith⟩
    simp only [mem_symmDiff, hmem_refl, hemisphere, mem_inter_iff, mem_ofPred_eq] at hy
    rcases hy with ⟨⟨ha, hb⟩, hc⟩ | ⟨⟨ha, hb⟩, hc⟩
    · exact False.elim (hc ⟨ha, hb.le⟩)
    · by_contra hne
      exact hc ⟨ha, lt_of_le_of_ne hb (Ne.symm hne)⟩
  rw [mem_ofPred_eq, inner_eq_sum_coords]
  simp [PiLp.smul_apply, hy2]

theorem convexWallArea_hemisphere {R : ℝ} (hR : 0 < R) :
    convexWallArea (hemisphere R) = hemisphereWallArea R := by
  obtain ⟨σ₀, hσ₀, hs₀, hrot₀, hnull₀, hshare₀, hblk₀, hmono₀⟩ := repairedIso_one_bundle
  obtain ⟨hconv, mHhi, bHhi, hball⟩ := hemisphere_props hR
  let Hlo : Set Space := Metric.ball (0 : Space) R ∩ {x : Space | x 2 < 0}
  have mHlo : MeasurableSet Hlo := Metric.isOpen_ball.measurableSet.inter
    ((EuclideanSpace.proj (2 : Fin 3) : Space →L[ℝ] ℝ).continuous.measurable measurableSet_Iio)
  have bHlo : Bornology.IsBounded Hlo := Metric.isBounded_ball.subset inter_subset_left
  have tHhi := convexBody_has_surface_factor_of_factor hs₀ hrot₀ hnull₀ one_pos hshare₀
    tendsto_const_nhds hblk₀ hmono₀ hconv mHhi bHhi (by positivity) hball
  have tHlo : Tendsto (perSquare (atRest (repairedIso 1)) Hlo) atTop
      (𝓝 (σ₀ * convexWallArea (hemisphere R))) :=
    tHhi.congr' ((perSquare_lowerHemisphere hrot₀ hnull₀ hR).mono fun _ h => h.symm)
  let U : Set (Fin 2 → ℝ) := {y | y 0 ^ 2 + y 1 ^ 2 < R ^ 2}
  have hUopen : IsOpen U :=
    isOpen_lt (((continuous_apply 0).pow 2).add ((continuous_apply 1).pow 2)) continuous_const
  have hUvol : volume.real U = Real.pi * R ^ 2 := by
    rw [Measure.real, volume_disk2D' hR.le, ENNReal.toReal_ofReal (by positivity)]
  have hglue := plane_gluing_has_surface_factor hs₀ hrot₀ hblk₀ mHlo bHlo mHhi bHhi
    (v := EuclideanSpace.single 2 1) (by simp) 0
    (fun x hx => by rw [inner_eq_sum_coords]; simpa using hx.2)
    (fun x hx => by rw [inner_eq_sum_coords]; simpa using hx.2)
    hUopen
    (fun y hy => by
      have hy' : y 0 ^ 2 + y 1 ^ 2 < R ^ 2 := hy
      set ρ := √(y 0 ^ 2 + y 1 ^ 2)
      have hρlt : ρ < R := (Real.sqrt_lt' hR).mpr hy'
      refine ⟨(R - ρ) / 4, by linarith, fun y' hy'd z hz => ?_, fun y' hy'd z hz => ?_⟩
      · rw [orthoFrame_single_two]
        refine ⟨?_, hz.2⟩
        rw [Metric.mem_ball, dist_zero_right]
        refine (sq_lt_sq₀ (norm_nonneg _) hR.le).mp ?_
        rw [norm_sq_eq_sum_coords]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        rw [dist_pi_lt_iff (by linarith)] at hy'd
        have h0 : |y' 0 - y 0| < (R - ρ) / 4 := by simpa [Real.dist_eq] using hy'd 0
        have h1 : |y' 1 - y 1| < (R - ρ) / 4 := by simpa [Real.dist_eq] using hy'd 1
        have h2 : |z| < (R - ρ) / 4 := abs_lt.mpr ⟨by linarith [hz.1], by linarith [hz.2]⟩
        have hy0 : |y 0| ≤ ρ := by
          rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg (y 1)])
        have hy1 : |y 1| ≤ ρ := by
          rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg (y 0)])
        have hy'0 : |y' 0| < |y 0| + (R - ρ) / 4 := by linarith [abs_sub_abs_le_abs_sub (y' 0) (y 0)]
        have hy'1 : |y' 1| < |y 1| + (R - ρ) / 4 := by linarith [abs_sub_abs_le_abs_sub (y' 1) (y 1)]
        have hsq0 : y' 0 ^ 2 < y 0 ^ 2 + 2 * ρ * ((R - ρ) / 4) + ((R - ρ) / 4) ^ 2 := by
          rw [← sq_abs (y' 0), ← sq_abs (y 0)]
          nlinarith [abs_nonneg (y' 0), abs_nonneg (y 0), Real.sqrt_nonneg (y 0 ^ 2 + y 1 ^ 2)]
        have hsq1 : y' 1 ^ 2 < y 1 ^ 2 + 2 * ρ * ((R - ρ) / 4) + ((R - ρ) / 4) ^ 2 := by
          rw [← sq_abs (y' 1), ← sq_abs (y 1)]
          nlinarith [abs_nonneg (y' 1), abs_nonneg (y 1), Real.sqrt_nonneg (y 0 ^ 2 + y 1 ^ 2)]
        have hsq2 : z ^ 2 < ((R - ρ) / 4) ^ 2 := by
          rw [← sq_abs z]; nlinarith [abs_nonneg z]
        have hρsq : ρ ^ 2 = y 0 ^ 2 + y 1 ^ 2 := Real.sq_sqrt (by positivity)
        nlinarith [Real.sqrt_nonneg (y 0 ^ 2 + y 1 ^ 2)]
      · rw [orthoFrame_single_two]
        refine ⟨?_, hz.1⟩
        rw [Metric.mem_ball, dist_zero_right]
        refine (sq_lt_sq₀ (norm_nonneg _) hR.le).mp ?_
        rw [norm_sq_eq_sum_coords]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        rw [dist_pi_lt_iff (by linarith)] at hy'd
        have h0 : |y' 0 - y 0| < (R - ρ) / 4 := by simpa [Real.dist_eq] using hy'd 0
        have h1 : |y' 1 - y 1| < (R - ρ) / 4 := by simpa [Real.dist_eq] using hy'd 1
        have h2 : |z| < (R - ρ) / 4 := abs_lt.mpr ⟨by linarith [hz.1], by linarith [hz.2]⟩
        have hy0 : |y 0| ≤ ρ := by
          rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg (y 1)])
        have hy1 : |y 1| ≤ ρ := by
          rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg (y 0)])
        have hy'0 : |y' 0| < |y 0| + (R - ρ) / 4 := by linarith [abs_sub_abs_le_abs_sub (y' 0) (y 0)]
        have hy'1 : |y' 1| < |y 1| + (R - ρ) / 4 := by linarith [abs_sub_abs_le_abs_sub (y' 1) (y 1)]
        have hsq0 : y' 0 ^ 2 < y 0 ^ 2 + 2 * ρ * ((R - ρ) / 4) + ((R - ρ) / 4) ^ 2 := by
          rw [← sq_abs (y' 0), ← sq_abs (y 0)]
          nlinarith [abs_nonneg (y' 0), abs_nonneg (y 0), Real.sqrt_nonneg (y 0 ^ 2 + y 1 ^ 2)]
        have hsq1 : y' 1 ^ 2 < y 1 ^ 2 + 2 * ρ * ((R - ρ) / 4) + ((R - ρ) / 4) ^ 2 := by
          rw [← sq_abs (y' 1), ← sq_abs (y 1)]
          nlinarith [abs_nonneg (y' 1), abs_nonneg (y 1), Real.sqrt_nonneg (y 0 ^ 2 + y 1 ^ 2)]
        have hsq2 : z ^ 2 < ((R - ρ) / 4) ^ 2 := by
          rw [← sq_abs z]; nlinarith [abs_nonneg z]
        have hρsq : ρ ^ 2 = y 0 ^ 2 + y 1 ^ 2 := Real.sq_sqrt (by positivity)
        nlinarith [Real.sqrt_nonneg (y 0 ^ 2 + y 1 ^ 2)])
    (by
      refine measure_mono_null ?_ (volume_circle2D_zero' hR.le)
      intro y ⟨hycl, hyU⟩
      have hcl : closure (hemisphere R) ⊆ Metric.closedBall (0 : Space) R :=
        closure_minimal (inter_subset_left.trans Metric.ball_subset_closedBall)
          Metric.isClosed_closedBall
      have h1 := hcl hycl.2
      rw [orthoFrame_single_two, Metric.mem_closedBall, dist_zero_right] at h1
      have hle : y 0 ^ 2 + y 1 ^ 2 ≤ R ^ 2 := by
        have h2 := (sq_le_sq₀ (norm_nonneg _) hR.le).mpr h1
        rw [norm_sq_eq_sum_coords] at h2
        simpa using h2
      have hge : R ^ 2 ≤ y 0 ^ 2 + y 1 ^ 2 := not_lt.mp hyU
      exact le_antisymm hle hge)
    tHlo tHhi
  have hunion : Hlo ∪ hemisphere R = Metric.ball (0 : Space) R := by
    ext x; simp only [Hlo, hemisphere, mem_union, mem_inter_iff, mem_ofPred_eq]
    exact ⟨fun h => h.elim And.left And.left, fun hx =>
      (lt_or_ge (x 2) 0).elim (fun h => Or.inl ⟨hx, h⟩) (fun h => Or.inr ⟨hx, h⟩)⟩
  rw [hunion, hUvol] at hglue
  have tball := ball_has_surface_factor_of_factor hs₀ hrot₀ hnull₀ one_pos hshare₀
    tendsto_const_nhds hblk₀ hmono₀ hR (0 : Space)
  have heq := tendsto_nhds_unique tball hglue
  rw [ballWallArea] at heq
  rw [hemisphereWallArea]
  have h1 : σ₀ * (2 * convexWallArea (hemisphere R) - 6 * Real.pi * R ^ 2) = 0 := by linarith
  have h2 := (mul_eq_zero.mp h1).resolve_left hσ₀.ne'
  linarith

theorem convexWallArea_ellipsoid_bounds {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    ballWallArea (min a (min b c)) ≤ convexWallArea (ellipsoid a b c) ∧
      convexWallArea (ellipsoid a b c) ≤ ballWallArea (max a (max b c)) := by
  have hmin0 : 0 < min a (min b c) := lt_min ha (lt_min hb hc)
  have hmax0 : 0 < max a (max b c) := lt_of_lt_of_le ha (le_max_left _ _)
  obtain ⟨-, -, hbdd, hball⟩ := ellipsoid_convex_bounded_interior ha hb hc
  have hsub_out : ellipsoid a b c ⊆ Metric.ball (0 : Space) (max a (max b c)) := by
    intro x hx
    rw [Metric.mem_ball, dist_zero_right]
    refine (sq_lt_sq₀ (norm_nonneg x) hmax0.le).mp ?_
    rw [norm_sq_eq_sum_coords]
    set M := max a (max b c)
    have haM : a ≤ M := le_max_left _ _
    have hbM : b ≤ M := (le_max_left _ _).trans (le_max_right _ _)
    have hcM : c ≤ M := (le_max_right _ _).trans (le_max_right _ _)
    have h0 : x 0 ^ 2 / M ^ 2 ≤ (x 0 / a) ^ 2 := by
      rw [div_pow]; exact div_le_div_of_nonneg_left (sq_nonneg _) (sq_pos_of_pos ha)
        ((sq_le_sq₀ ha.le hmax0.le).mpr haM)
    have h1 : x 1 ^ 2 / M ^ 2 ≤ (x 1 / b) ^ 2 := by
      rw [div_pow]; exact div_le_div_of_nonneg_left (sq_nonneg _) (sq_pos_of_pos hb)
        ((sq_le_sq₀ hb.le hmax0.le).mpr hbM)
    have h2 : x 2 ^ 2 / M ^ 2 ≤ (x 2 / c) ^ 2 := by
      rw [div_pow]; exact div_le_div_of_nonneg_left (sq_nonneg _) (sq_pos_of_pos hc)
        ((sq_le_sq₀ hc.le hmax0.le).mpr hcM)
    have hx' : (x 0 / a) ^ 2 + (x 1 / b) ^ 2 + (x 2 / c) ^ 2 < 1 := hx
    have hsum : (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) / M ^ 2 < 1 := by
      have : (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) / M ^ 2 =
          x 0 ^ 2 / M ^ 2 + x 1 ^ 2 / M ^ 2 + x 2 ^ 2 / M ^ 2 := by ring
      linarith
    exact (div_lt_one (sq_pos_of_pos hmax0)).mp hsum
  exact ⟨by rw [← convexWallArea_ball hmin0 0]; exact convexWallArea_mono hball hbdd,
    by rw [← convexWallArea_ball hmax0 0]; exact convexWallArea_mono hsub_out Metric.isBounded_ball⟩

theorem ellipsoid_has_surface_factor_of_factor {s : Set Space → ℝ} {ε σ : ℝ} {η : ℝ → ℝ}
    (hs : IsRegionEntropy s) (hrot : RotationInvariant s) (hnull : NullInsensitive s)
    (hε : 0 < ε) (hshare : ShareFadesAcross s ε η) (hη : Tendsto η atTop (𝓝 0))
    (hblk : HasBlockSurfaceFactor s σ) (hmono : ConvexMonotone s)
    {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (Q : Space ≃ₗᵢ[ℝ] Space) (v : Space) :
    Tendsto (perSquare s ((· + v) '' (Q '' ellipsoid a b c))) atTop
      (𝓝 (σ * convexWallArea (ellipsoid a b c))) := by
  obtain ⟨hconv, hm, hbdd, hball⟩ := ellipsoid_convex_bounded_interior ha hb hc
  have t0 := convexBody_has_surface_factor_of_factor hs hrot hnull hε hshare hη hblk hmono
    hconv hm hbdd (lt_min ha (lt_min hb hc)) hball
  refine t0.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  exact (perSquare_shift_rot hs hrot hm hbdd Q v ht).symm

theorem capsule_has_surface_factor_of_factor {s : Set Space → ℝ} {ε σ : ℝ} {η : ℝ → ℝ}
    (hs : IsRegionEntropy s) (hrot : RotationInvariant s) (hnull : NullInsensitive s)
    (hε : 0 < ε) (hshare : ShareFadesAcross s ε η) (hη : Tendsto η atTop (𝓝 0))
    (hblk : HasBlockSurfaceFactor s σ) (hmono : ConvexMonotone s)
    {R h : ℝ} (hR : 0 < R) (hh : 0 < h) (Q : Space ≃ₗᵢ[ℝ] Space) (v : Space) :
    Tendsto (perSquare s ((· + v) '' (Q '' capsule R h))) atTop
      (𝓝 (σ * capsuleWallArea R h)) := by
  let Hlo : Set Space := Metric.ball (0 : Space) R ∩ {x : Space | x 2 < 0}
  let H_top : Set Space := (· + EuclideanSpace.single 2 h) '' hemisphere R
  obtain ⟨hconvH, mHhi, bHhi, hballH⟩ := hemisphere_props hR
  obtain ⟨-, mC, bC, -⟩ := cyl_props hR hh
  have mHlo : MeasurableSet Hlo := Metric.isOpen_ball.measurableSet.inter
    ((EuclideanSpace.proj (2 : Fin 3) : Space →L[ℝ] ℝ).continuous.measurable measurableSet_Iio)
  have bHlo : Bornology.IsBounded Hlo := Metric.isBounded_ball.subset inter_subset_left
  have mHtop : MeasurableSet H_top := measurableSet_shift' _ mHhi
  have bHtop : Bornology.IsBounded H_top := isBounded_shift' _ bHhi
  have hpart : capsule R h = (Hlo ∪ cyl R h) ∪ H_top := by
    ext x
    have hmem_top : x ∈ H_top ↔ x ∈ Metric.ball (EuclideanSpace.single 2 h) R ∧ h ≤ x 2 := by
      constructor
      · rintro ⟨y, ⟨hy1, hy2⟩, rfl⟩
        rw [Metric.mem_ball, dist_zero_right] at hy1
        have hy2' : 0 ≤ y 2 := hy2
        refine ⟨?_, ?_⟩
        · rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_right]; exact hy1
        · simp only [PiLp.add_apply, PiLp.single_apply, ite_true]; linarith
      · rintro ⟨hx1, hx2⟩
        rw [Metric.mem_ball, dist_eq_norm] at hx1
        refine ⟨x - EuclideanSpace.single 2 h, ⟨?_, ?_⟩, sub_add_cancel _ _⟩
        · rw [Metric.mem_ball, dist_zero_right]; exact hx1
        · change 0 ≤ (x - (EuclideanSpace.single 2 h : Space)) 2
          simp only [PiLp.sub_apply, PiLp.single_apply, ite_true]; linarith
    simp only [capsule, mem_union, Hlo, mem_inter_iff, hmem_top, mem_ofPred_eq]
    constructor
    · rintro ((hb0 | hc) | hbh)
      · rcases lt_or_ge (x 2) 0 with hz0 | hz0
        · exact Or.inl (Or.inl ⟨hb0, hz0⟩)
        · rcases lt_or_ge (x 2) h with hzh | hzh
          · rw [Metric.mem_ball, dist_zero_right] at hb0
            have hsq : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 < R ^ 2 := by
              rw [← norm_sq_eq_sum_coords]; exact (sq_lt_sq₀ (norm_nonneg _) hR.le).mpr hb0
            exact Or.inl (Or.inr ⟨by nlinarith [sq_nonneg (x 2)], hz0, hzh⟩)
          · right
            refine ⟨?_, hzh⟩
            rw [Metric.mem_ball, dist_zero_right] at hb0
            rw [Metric.mem_ball, dist_eq_norm]
            refine (sq_lt_sq₀ (norm_nonneg _) hR.le).mp ?_
            have hsq : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 < R ^ 2 := by
              rw [← norm_sq_eq_sum_coords]; exact (sq_lt_sq₀ (norm_nonneg _) hR.le).mpr hb0
            rw [norm_sq_eq_sum_coords]
            simp only [PiLp.sub_apply, PiLp.single_apply, show (0 : Fin 3) ≠ 2 by decide,
              show (1 : Fin 3) ≠ 2 by decide, ite_false, ite_true, sub_zero]
            nlinarith
      · exact Or.inl (Or.inr hc)
      · rcases lt_or_ge (x 2) 0 with hz0 | hz0
        · left; left
          refine ⟨?_, hz0⟩
          rw [Metric.mem_ball, dist_eq_norm] at hbh
          rw [Metric.mem_ball, dist_zero_right]
          refine (sq_lt_sq₀ (norm_nonneg _) hR.le).mp ?_
          have hsq : x 0 ^ 2 + x 1 ^ 2 + (x 2 - h) ^ 2 < R ^ 2 := by
            have h1 := (sq_lt_sq₀ (norm_nonneg _) hR.le).mpr hbh
            rw [norm_sq_eq_sum_coords] at h1
            simpa [PiLp.sub_apply, PiLp.single_apply] using h1
          rw [norm_sq_eq_sum_coords]
          nlinarith
        · rcases lt_or_ge (x 2) h with hzh | hzh
          · rw [Metric.mem_ball, dist_eq_norm] at hbh
            have hsq : x 0 ^ 2 + x 1 ^ 2 + (x 2 - h) ^ 2 < R ^ 2 := by
              have h1 := (sq_lt_sq₀ (norm_nonneg _) hR.le).mpr hbh
              rw [norm_sq_eq_sum_coords] at h1
              simpa [PiLp.sub_apply, PiLp.single_apply] using h1
            exact Or.inl (Or.inr ⟨by nlinarith [sq_nonneg (x 2 - h)], hz0, hzh⟩)
          · exact Or.inr ⟨hbh, hzh⟩
    · rintro ((⟨hb0, _⟩ | hc) | ⟨hbh, _⟩)
      · exact Or.inl (Or.inl hb0)
      · exact Or.inl (Or.inr hc)
      · exact Or.inr hbh
  have mCap : MeasurableSet (capsule R h) := hpart ▸ (mHlo.union mC).union mHtop
  have bCap : Bornology.IsBounded (capsule R h) := hpart ▸ (bHlo.union bC).union bHtop
  suffices hcap0 : Tendsto (perSquare s (capsule R h)) atTop (𝓝 (σ * capsuleWallArea R h)) by
    refine hcap0.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with t ht
    exact (perSquare_shift_rot hs hrot mCap bCap Q v ht).symm
  rw [hpart]
  have tHhi : Tendsto (perSquare s (hemisphere R)) atTop (𝓝 (σ * hemisphereWallArea R)) := by
    rw [← convexWallArea_hemisphere hR]
    exact convexBody_has_surface_factor_of_factor hs hrot hnull hε hshare hη hblk hmono
      hconvH mHhi bHhi (by positivity) hballH
  have tHlo : Tendsto (perSquare s Hlo) atTop (𝓝 (σ * hemisphereWallArea R)) :=
    tHhi.congr' ((perSquare_lowerHemisphere hrot hnull hR).mono fun _ h => h.symm)
  have tHtop : Tendsto (perSquare s H_top) atTop (𝓝 (σ * hemisphereWallArea R)) := by
    refine tHhi.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with t ht
    exact (perSquare_shift hs mHhi bHhi _ ht).symm
  have tC : Tendsto (perSquare s (cyl R h)) atTop (𝓝 (σ * cylWallArea R h)) := by
    have h1 := cyl_has_surface_factor_of_factor hs hrot hnull hε hshare hη hblk hmono hR hh
      (LinearIsometryEquiv.refl ℝ Space) 0
    have heq : ((· + (0 : Space)) '' ((LinearIsometryEquiv.refl ℝ Space) '' cyl R h)) = cyl R h := by
      ext x; simp
    rwa [heq] at h1
  let U : Set (Fin 2 → ℝ) := {y | y 0 ^ 2 + y 1 ^ 2 < R ^ 2}
  have hUopen : IsOpen U :=
    isOpen_lt (((continuous_apply 0).pow 2).add ((continuous_apply 1).pow 2)) continuous_const
  have hUvol : volume.real U = Real.pi * R ^ 2 := by
    rw [Measure.real, volume_disk2D' hR.le, ENNReal.toReal_ofReal (by positivity)]
  have hdisk_thick (y : Fin 2 → ℝ) (hy : y ∈ U) :
      ∃ r > 0, r ≤ h ∧ ∀ y' : Fin 2 → ℝ, dist y' y < r → ∀ z : ℝ, |z| < r →
        y' 0 ^ 2 + y' 1 ^ 2 + z ^ 2 < R ^ 2 := by
    have hy' : y 0 ^ 2 + y 1 ^ 2 < R ^ 2 := hy
    set ρ := √(y 0 ^ 2 + y 1 ^ 2)
    have hρlt : ρ < R := (Real.sqrt_lt' hR).mpr hy'
    set r := min ((R - ρ) / 4) h
    have hr0 : 0 < r := lt_min (by linarith) hh
    refine ⟨r, hr0, min_le_right _ _, fun y' hy'd z hz => ?_⟩
    have hrle : r ≤ (R - ρ) / 4 := min_le_left _ _
    rw [dist_pi_lt_iff hr0] at hy'd
    have h0 : |y' 0 - y 0| < (R - ρ) / 4 := lt_of_lt_of_le (by simpa [Real.dist_eq] using hy'd 0) hrle
    have h1 : |y' 1 - y 1| < (R - ρ) / 4 := lt_of_lt_of_le (by simpa [Real.dist_eq] using hy'd 1) hrle
    have h2 : |z| < (R - ρ) / 4 := lt_of_lt_of_le hz hrle
    have hy0 : |y 0| ≤ ρ := by
      rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg (y 1)])
    have hy1 : |y 1| ≤ ρ := by
      rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg (y 0)])
    have hy'0 : |y' 0| < |y 0| + (R - ρ) / 4 := by linarith [abs_sub_abs_le_abs_sub (y' 0) (y 0)]
    have hy'1 : |y' 1| < |y 1| + (R - ρ) / 4 := by linarith [abs_sub_abs_le_abs_sub (y' 1) (y 1)]
    have hsq0 : y' 0 ^ 2 < y 0 ^ 2 + 2 * ρ * ((R - ρ) / 4) + ((R - ρ) / 4) ^ 2 := by
      rw [← sq_abs (y' 0), ← sq_abs (y 0)]
      nlinarith [abs_nonneg (y' 0), abs_nonneg (y 0), Real.sqrt_nonneg (y 0 ^ 2 + y 1 ^ 2)]
    have hsq1 : y' 1 ^ 2 < y 1 ^ 2 + 2 * ρ * ((R - ρ) / 4) + ((R - ρ) / 4) ^ 2 := by
      rw [← sq_abs (y' 1), ← sq_abs (y 1)]
      nlinarith [abs_nonneg (y' 1), abs_nonneg (y 1), Real.sqrt_nonneg (y 0 ^ 2 + y 1 ^ 2)]
    have hsq2 : z ^ 2 < ((R - ρ) / 4) ^ 2 := by
      rw [← sq_abs z]; nlinarith [abs_nonneg z]
    have hρsq : ρ ^ 2 = y 0 ^ 2 + y 1 ^ 2 := Real.sq_sqrt (by positivity)
    nlinarith [Real.sqrt_nonneg (y 0 ^ 2 + y 1 ^ 2)]
  have hglue1 := plane_gluing_has_surface_factor hs hrot hblk mHlo bHlo mC bC
    (v := EuclideanSpace.single 2 1) (by simp) 0
    (fun x hx => by rw [inner_eq_sum_coords]; simpa using hx.2)
    (fun x hx => by rw [inner_eq_sum_coords]; simpa using hx.2.1)
    hUopen
    (fun y hy => by
      obtain ⟨r, hr0, hrh, hbd⟩ := hdisk_thick y hy
      refine ⟨r, hr0, fun y' hy'd z hz => ?_, fun y' hy'd z hz => ?_⟩
      · rw [orthoFrame_single_two]
        refine ⟨?_, hz.2⟩
        rw [Metric.mem_ball, dist_zero_right]
        refine (sq_lt_sq₀ (norm_nonneg _) hR.le).mp ?_
        rw [norm_sq_eq_sum_coords]
        simpa using hbd y' hy'd z (abs_lt.mpr ⟨by linarith [hz.1], by linarith [hz.2]⟩)
      · rw [orthoFrame_single_two]
        have h1 := hbd y' hy'd z (abs_lt.mpr ⟨by linarith [hz.1], by linarith [hz.2]⟩)
        exact ⟨by simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; nlinarith [sq_nonneg z],
          by simpa using hz.1, by simp only [Matrix.cons_val]; linarith [hz.2]⟩)
    (by
      refine measure_mono_null ?_ (volume_circle2D_zero' hR.le)
      intro y ⟨hycl, hyU⟩
      have hcl : closure Hlo ⊆ Metric.closedBall (0 : Space) R :=
        closure_minimal (inter_subset_left.trans Metric.ball_subset_closedBall)
          Metric.isClosed_closedBall
      have h1 := hcl hycl.1
      rw [orthoFrame_single_two, Metric.mem_closedBall, dist_zero_right] at h1
      have hle : y 0 ^ 2 + y 1 ^ 2 ≤ R ^ 2 := by
        have h2 := (sq_le_sq₀ (norm_nonneg _) hR.le).mpr h1
        rw [norm_sq_eq_sum_coords] at h2; simpa using h2
      exact le_antisymm hle (not_lt.mp hyU))
    tHlo tC
  have hglue2 := plane_gluing_has_surface_factor hs hrot hblk (mHlo.union mC) (bHlo.union bC)
    mHtop bHtop (v := EuclideanSpace.single 2 1) (by simp) h
    (fun x hx => by
      rw [inner_eq_sum_coords]
      rcases hx with hx1 | hx2
      · have hx1' : x 2 < 0 := hx1.2
        simp; linarith
      · simpa using hx2.2.2)
    (fun x hx => by
      obtain ⟨y, hy, rfl⟩ := hx
      have hy2 : 0 ≤ y 2 := hy.2
      rw [inner_eq_sum_coords]
      simp only [PiLp.add_apply, PiLp.single_apply, show (0 : Fin 3) ≠ 2 by decide,
        show (1 : Fin 3) ≠ 2 by decide, ite_false, ite_true, mul_zero, add_zero, zero_add, mul_one]
      linarith)
    hUopen
    (fun y hy => by
      obtain ⟨r, hr0, hrh, hbd⟩ := hdisk_thick y hy
      refine ⟨r, hr0, fun y' hy'd z hz => ?_, fun y' hy'd z hz => ?_⟩
      · rw [orthoFrame_single_two]
        right
        have h1 := hbd y' hy'd (z - h) (abs_lt.mpr ⟨by linarith [hz.1], by linarith [hz.2]⟩)
        exact ⟨by simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; nlinarith [sq_nonneg (z - h)],
          by simp only [Matrix.cons_val]; linarith [hz.1], by simpa using hz.2⟩
      · rw [orthoFrame_single_two]
        refine ⟨WithLp.toLp 2 ![y' 0, y' 1, z - h], ⟨?_, by simp; linarith [hz.1]⟩, ?_⟩
        · rw [Metric.mem_ball, dist_zero_right]
          refine (sq_lt_sq₀ (norm_nonneg _) hR.le).mp ?_
          rw [norm_sq_eq_sum_coords]
          simpa using hbd y' hy'd (z - h) (abs_lt.mpr ⟨by linarith [hz.1], by linarith [hz.2]⟩)
        · ext k; fin_cases k <;> simp)
    (by
      refine measure_mono_null ?_ (volume_circle2D_zero' hR.le)
      intro y ⟨hycl, hyU⟩
      have hcl : closure H_top ⊆ Metric.closedBall (EuclideanSpace.single 2 h) R :=
        closure_minimal (by
          rintro _ ⟨z, hz, rfl⟩
          have hz1 := hz.1
          rw [Metric.mem_ball, dist_zero_right] at hz1
          rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_right]
          exact hz1.le)
          Metric.isClosed_closedBall
      have h1 := hcl hycl.2
      rw [orthoFrame_single_two, Metric.mem_closedBall, dist_eq_norm] at h1
      have hle : y 0 ^ 2 + y 1 ^ 2 ≤ R ^ 2 := by
        have h2 := (sq_le_sq₀ (norm_nonneg _) hR.le).mpr h1
        rw [norm_sq_eq_sum_coords] at h2
        simpa [PiLp.sub_apply, PiLp.single_apply] using h2
      exact le_antisymm hle (not_lt.mp hyU))
    hglue1 tHtop
  refine hglue2.trans_eq ?_
  rw [hUvol, hemisphereWallArea, cylWallArea, capsuleWallArea]
  congr 1; ring

theorem convexWallArea_capsule {R h : ℝ} (hR : 0 < R) (hh : 0 < h) :
    convexWallArea (capsule R h) = capsuleWallArea R h := by
  obtain ⟨σ₀, hσ₀, hs₀, hrot₀, hnull₀, hshare₀, hblk₀, hmono₀⟩ := repairedIso_one_bundle
  have hchar (x : Space) :
      x ∈ capsule R h ↔ ∃ t ∈ Icc (0 : ℝ) h, ‖x - EuclideanSpace.single 2 t‖ < R := by
    constructor
    · rintro ((hb0 | hc) | hbh)
      · refine ⟨0, ⟨le_rfl, hh.le⟩, ?_⟩
        rw [show (EuclideanSpace.single 2 (0 : ℝ) : Space) = 0 by simp, sub_zero]
        simpa [Metric.mem_ball, dist_zero_right] using hb0
      · refine ⟨x 2, ⟨hc.2.1, hc.2.2.le⟩, ?_⟩
        refine (sq_lt_sq₀ (norm_nonneg _) hR.le).mp ?_
        rw [norm_sq_eq_sum_coords]
        simpa [PiLp.sub_apply, PiLp.single_apply] using hc.1
      · exact ⟨h, ⟨hh.le, le_rfl⟩, by simpa [Metric.mem_ball, dist_eq_norm] using hbh⟩
    · rintro ⟨t, ⟨ht0, hth⟩, hlt⟩
      have hsq : x 0 ^ 2 + x 1 ^ 2 + (x 2 - t) ^ 2 < R ^ 2 := by
        have h1 := (sq_lt_sq₀ (norm_nonneg _) hR.le).mpr hlt
        rw [norm_sq_eq_sum_coords] at h1
        simpa [PiLp.sub_apply, PiLp.single_apply] using h1
      rcases lt_or_ge (x 2) 0 with hz0 | hz0
      · left; left
        rw [Metric.mem_ball, dist_zero_right]
        refine (sq_lt_sq₀ (norm_nonneg _) hR.le).mp ?_
        rw [norm_sq_eq_sum_coords]; nlinarith
      · rcases lt_or_ge (x 2) h with hzh | hzh
        · exact Or.inl (Or.inr ⟨by nlinarith [sq_nonneg (x 2 - t)], hz0, hzh⟩)
        · right
          rw [Metric.mem_ball, dist_eq_norm]
          refine (sq_lt_sq₀ (norm_nonneg _) hR.le).mp ?_
          rw [norm_sq_eq_sum_coords]
          simp only [PiLp.sub_apply, PiLp.single_apply, show (0 : Fin 3) ≠ 2 by decide,
            show (1 : Fin 3) ≠ 2 by decide, ite_false, ite_true, sub_zero]
          nlinarith
  have hconv : Convex ℝ (capsule R h) := by
    intro x hx y hy a b ha hb hab
    obtain ⟨tx, htx, hlt_x⟩ := (hchar x).mp hx
    obtain ⟨ty, hty, hlt_y⟩ := (hchar y).mp hy
    refine (hchar _).mpr ⟨a * tx + b * ty, ⟨by nlinarith [htx.1, hty.1], by nlinarith [htx.2, hty.2]⟩, ?_⟩
    have hsub : (a • x + b • y) - EuclideanSpace.single 2 (a * tx + b * ty) =
        a • (x - EuclideanSpace.single 2 tx) + b • (y - EuclideanSpace.single 2 ty) := by
      ext j; fin_cases j
      · simp
      · simp
      · simp; ring
    rw [hsub]
    have htri := norm_add_le (a • (x - EuclideanSpace.single 2 tx))
      (b • (y - EuclideanSpace.single 2 ty))
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg ha,
      abs_of_nonneg hb] at htri
    rcases ha.eq_or_lt with rfl | ha'
    · have hb1 : b = 1 := by linarith
      subst hb1; linarith
    · rcases hb.eq_or_lt with rfl | hb'
      · have ha1 : a = 1 := by linarith
        subst ha1; linarith
      · nlinarith
  obtain ⟨-, mC, bC, -⟩ := cyl_props hR hh
  have mCap : MeasurableSet (capsule R h) :=
    (Metric.isOpen_ball.measurableSet.union mC).union Metric.isOpen_ball.measurableSet
  have bCap : Bornology.IsBounded (capsule R h) :=
    (Metric.isBounded_ball.union bC).union Metric.isBounded_ball
  have t1 := convexBody_has_surface_factor_of_factor hs₀ hrot₀ hnull₀ one_pos hshare₀
    tendsto_const_nhds hblk₀ hmono₀ hconv mCap bCap hR (fun x hx => Or.inl (Or.inl hx))
  have t2 := capsule_has_surface_factor_of_factor hs₀ hrot₀ hnull₀ one_pos hshare₀
    tendsto_const_nhds hblk₀ hmono₀ hR hh (LinearIsometryEquiv.refl ℝ Space) 0
  have heq : ((· + (0 : Space)) '' ((LinearIsometryEquiv.refl ℝ Space) '' capsule R h)) =
      capsule R h := by ext x; simp
  rw [heq] at t2
  exact mul_left_cancel₀ hσ₀.ne' (tendsto_nhds_unique t1 t2)

private theorem volume_diff_interior_convex_zero {K : Set Space} (hconv : Convex ℝ K)
    (bK : Bornology.IsBounded K) {r : ℝ} (hr : 0 < r) (hball : Metric.ball (0 : Space) r ⊆ K) :
    volume (K \ interior K) = 0 := by
  have hle_mu (n : ℕ) :
      ENNReal.ofReal (((1 + 1 / ((n : ℝ) + 1))⁻¹) ^ 3) * volume K ≤ volume (interior K) := by
    set μ : ℝ := 1 + 1 / ((n : ℝ) + 1) with hμdef
    have hμ1 : 1 < μ := by
      rw [hμdef]
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      linarith
    have hμ0 : 0 < μ := by linarith
    have hball' : Metric.ball (0 : Space) (μ⁻¹ * r) ⊆ grown μ⁻¹ K := fun z hz => by
      refine ⟨μ • z, hball ?_, inv_smul_smul₀ hμ0.ne' z⟩
      rw [Metric.mem_ball, dist_zero_right] at hz ⊢
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hμ0]
      have h1 := mul_lt_mul_of_pos_left hz hμ0
      rwa [← mul_assoc, mul_inv_cancel₀ hμ0.ne', one_mul] at h1
    have hgg : grown μ (grown μ⁻¹ K) = K := by
      ext x; simp only [grown, mem_image]
      constructor
      · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩; rwa [smul_inv_smul₀ hμ0.ne']
      · intro hx; exact ⟨μ⁻¹ • x, ⟨x, hx, rfl⟩, smul_inv_smul₀ hμ0.ne' x⟩
    have hconv' : Convex ℝ (grown μ⁻¹ K) := hconv.smul μ⁻¹
    have hsub : grown μ⁻¹ K ⊆ interior K := by
      have h1 := subset_closure.trans
        (closure_subset_interior_grown hconv' (mul_pos (inv_pos.mpr hμ0) hr) hball' hμ1)
      rwa [hgg] at h1
    have hvol : volume (grown μ⁻¹ K) = ENNReal.ofReal ((μ⁻¹) ^ 3) * volume K := by
      have hsm := Measure.addHaar_smul volume μ⁻¹ K
      have hfr : Module.finrank ℝ Space = 3 := by simp [Space]
      rw [hfr, abs_of_pos (pow_pos (inv_pos.mpr hμ0) 3)] at hsm
      exact hsm
    rw [← hvol]
    exact measure_mono hsub
  have hten_real : Tendsto (fun n : ℕ => ((1 + 1 / ((n : ℝ) + 1))⁻¹) ^ 3) atTop (𝓝 (1 : ℝ)) := by
    have h1 : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have h2 : Tendsto (fun n : ℕ => 1 + 1 / ((n : ℝ) + 1)) atTop (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add h1
    rw [add_zero] at h2
    have h3 : Tendsto (fun n : ℕ => (1 + 1 / ((n : ℝ) + 1))⁻¹) atTop (𝓝 (1 : ℝ)⁻¹) :=
      h2.inv₀ one_ne_zero
    simpa using h3.pow 3
  have hten : Tendsto (fun n : ℕ => ENNReal.ofReal (((1 + 1 / ((n : ℝ) + 1))⁻¹) ^ 3) * volume K)
      atTop (𝓝 (volume K)) := by
    have h1 : Tendsto (fun n : ℕ => ENNReal.ofReal (((1 + 1 / ((n : ℝ) + 1))⁻¹) ^ 3))
        atTop (𝓝 (ENNReal.ofReal 1)) := (ENNReal.continuous_ofReal.tendsto 1).comp hten_real
    rw [ENNReal.ofReal_one] at h1
    simpa [one_mul] using
      ENNReal.Tendsto.mul_const h1 (Or.inr (vol_ne_top bK))
  have hK_le : volume K ≤ volume (interior K) :=
    le_of_tendsto hten (Eventually.of_forall hle_mu)
  rw [measure_sdiff interior_subset isOpen_interior.measurableSet.nullMeasurableSet
    (vol_ne_top (bK.subset interior_subset))]
  exact tsub_eq_zero_of_le hK_le

open scoped Pointwise in
private theorem open_convex_slice_closure_diff_null {A : Set Space} (hAopen : IsOpen A)
    (hAconv : Convex ℝ A) (bA : Bornology.IsBounded A) (w : Space) (d : ℝ)
    {y₀ : Fin 2 → ℝ} (hy₀ : orthoFrame w (WithLp.toLp 2 ![y₀ 0, y₀ 1, d]) ∈ A) :
    volume ({y : Fin 2 → ℝ | orthoFrame w (WithLp.toLp 2 ![y 0, y 1, d]) ∈ closure A} \
      {y : Fin 2 → ℝ | orthoFrame w (WithLp.toLp 2 ![y 0, y 1, d]) ∈ A}) = 0 := by
  let R := orthoFrame w
  let lift (y : Fin 2 → ℝ) : Space := R (WithLp.toLp 2 ![y 0, y 1, d])
  let U : Set (Fin 2 → ℝ) := {y | lift y ∈ A}
  let Ks : Set (Fin 2 → ℝ) := {y | lift y ∈ closure A}
  have hlift_cont : Continuous lift :=
    R.continuous.comp ((PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi fun k => by
      fin_cases k
      · exact continuous_apply 0
      · exact continuous_apply 1
      · exact continuous_const))
  have hUopen : IsOpen U := hAopen.preimage hlift_cont
  have hUsubKs : U ⊆ Ks := fun y hy => subset_closure hy
  obtain ⟨M, hM⟩ := (Metric.isBounded_iff_subset_closedBall 0).mp bA
  have hKsbdd : Bornology.IsBounded Ks := by
    have hclM : closure A ⊆ Metric.closedBall 0 M := closure_minimal hM Metric.isClosed_closedBall
    refine (Metric.isBounded_iff_subset_closedBall 0).mpr ⟨M, fun y hy => ?_⟩
    have h1 := hclM hy
    rw [Metric.mem_closedBall, dist_zero_right, R.norm_map] at h1
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg ((norm_nonneg _).trans h1)]
    intro k
    have hk : ‖(WithLp.toLp 2 ![y 0, y 1, d] : Space) k.castSucc‖ ≤
        ‖(WithLp.toLp 2 ![y 0, y 1, d] : Space)‖ := PiLp.norm_apply_le _ _
    fin_cases k <;> exact hk.trans h1
  obtain ⟨ρ, hρ0, hball⟩ := Metric.isOpen_iff.mp hAopen (lift y₀) hy₀
  have hhom (t : ℝ) (ht0 : 0 < t) (ht1 : t < 1) :
      (fun y : Fin 2 → ℝ => (1 - t) • y₀ + t • y) '' Ks ⊆ U := by
    rintro _ ⟨y, hy, rfl⟩
    have h1t : 0 < 1 - t := by linarith
    obtain ⟨q, hqA, hqz⟩ := Metric.mem_closure_iff.mp hy ((1 - t) / t * ρ) (by positivity)
    let u : Space := lift y₀ + (t / (1 - t)) • (lift y - q)
    have huA : u ∈ A := by
      refine hball ?_
      rw [Metric.mem_ball, dist_eq_norm]
      have hsub : u - lift y₀ = (t / (1 - t)) • (lift y - q) := by simp [u]
      rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
      rw [dist_eq_norm] at hqz
      have h1 := mul_lt_mul_of_pos_left hqz (show 0 < t / (1 - t) by positivity)
      have h2 : t / (1 - t) * ((1 - t) / t * ρ) = ρ := by field_simp [ht0.ne', h1t.ne']
      linarith
    have hconv_pt : (1 - t) • u + t • q ∈ A := hAconv huA hqA h1t.le ht0.le (by ring)
    have heq1 : (1 - t) • u + t • q = (1 - t) • lift y₀ + t • lift y := by
      have hc : (1 - t) * (t / (1 - t)) = t := by field_simp [h1t.ne']
      calc (1 - t) • u + t • q
          = (1 - t) • lift y₀ + ((1 - t) * (t / (1 - t))) • (lift y - q) + t • q := by
            simp only [u, smul_add, smul_smul]
        _ = (1 - t) • lift y₀ + t • (lift y - q) + t • q := by rw [hc]
        _ = (1 - t) • lift y₀ + t • lift y := by rw [smul_sub]; abel
    have heq2 : lift ((1 - t) • y₀ + t • y) = (1 - t) • lift y₀ + t • lift y := by
      simp only [lift, ← R.map_smul, ← R.map_add]
      congr 1; ext j; fin_cases j
      · simp
      · simp
      · simp; ring
    change lift ((1 - t) • y₀ + t • y) ∈ A
    rw [heq2, ← heq1]
    exact hconv_pt
  have hle_n (n : ℕ) : ENNReal.ofReal ((1 - 1 / ((n : ℝ) + 2)) ^ 2) * volume Ks ≤ volume U := by
    set t : ℝ := 1 - 1 / ((n : ℝ) + 2) with htdef
    have ht0 : 0 < t := by
      rw [htdef]; have : (1 : ℝ) / ((n : ℝ) + 2) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
      linarith
    have ht1 : t < 1 := by
      rw [htdef]
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
      linarith
    have himg : (fun y : Fin 2 → ℝ => (1 - t) • y₀ + t • y) '' Ks =
        (fun z => (1 - t) • y₀ + z) '' ((t • ·) '' Ks) := by
      ext z; simp only [mem_image]
      constructor
      · rintro ⟨y, hy, rfl⟩; exact ⟨t • y, ⟨y, hy, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩; exact ⟨y, hy, rfl⟩
    have hvol : volume ((fun y : Fin 2 → ℝ => (1 - t) • y₀ + t • y) '' Ks) =
        ENNReal.ofReal (t ^ 2) * volume Ks := by
      rw [himg, image_add_left, measure_preimage_add]
      have hsm := Measure.addHaar_smul volume t Ks
      have hfr : Module.finrank ℝ (Fin 2 → ℝ) = 2 := by simp
      rw [hfr, abs_of_pos (pow_pos ht0 2)] at hsm
      exact hsm
    rw [← hvol]
    exact measure_mono (hhom t ht0 ht1)
  have hten_real : Tendsto (fun n : ℕ => (1 - 1 / ((n : ℝ) + 2)) ^ 2) atTop (𝓝 (1 : ℝ)) := by
    have h1' : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) := by
      refine (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).congr fun n => ?_
      simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]
      ring
    have h2 : Tendsto (fun n : ℕ => 1 - 1 / ((n : ℝ) + 2)) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub h1'
    rw [sub_zero] at h2
    simpa using h2.pow 2
  have hten : Tendsto (fun n : ℕ => ENNReal.ofReal ((1 - 1 / ((n : ℝ) + 2)) ^ 2) * volume Ks)
      atTop (𝓝 (volume Ks)) := by
    have h1 : Tendsto (fun n : ℕ => ENNReal.ofReal ((1 - 1 / ((n : ℝ) + 2)) ^ 2))
        atTop (𝓝 (ENNReal.ofReal 1)) := (ENNReal.continuous_ofReal.tendsto 1).comp hten_real
    rw [ENNReal.ofReal_one] at h1
    simpa [one_mul] using ENNReal.Tendsto.mul_const h1 (Or.inr hKsbdd.measure_lt_top.ne)
  have hKs_le : volume Ks ≤ volume U := le_of_tendsto hten (Eventually.of_forall hle_n)
  rw [measure_sdiff hUsubKs hUopen.measurableSet.nullMeasurableSet
    (hKsbdd.subset hUsubKs).measure_lt_top.ne]
  exact tsub_eq_zero_of_le hKs_le

private theorem open_convex_plane_cut_step {s : Set Space → ℝ} {σ : ℝ}
    (hs : IsRegionEntropy s) (hrot : RotationInvariant s) (hblk : HasBlockSurfaceFactor s σ)
    {m : ℕ} {u : Fin m → Space} {c : Fin m → ℝ} (hu : ∀ i, ‖u i‖ = 1)
    {A : Set Space} (hAopen : IsOpen A) (hAconv : Convex ℝ A) (bA : Bornology.IsBounded A)
    (hPne : (polySet u c).Nonempty) (hPA : polySet u c ⊆ A) (k : Fin m)
    (hFU : ∀ y ∈ facet2D u c k (orthoFrame (u k)),
      orthoFrame (u k) (WithLp.toLp 2 ![y 0, y 1, c k]) ∈ A)
    {η : ℝ} (hη : 0 < η) :
    ∀ᶠ t in atTop,
      perSquare s (A \ polySet u c) t -
        perSquare s ((A ∩ {x : Space | inner ℝ x (u k) < c k}) \ polySet u c) t ≥
      perSquare s A t - perSquare s (A ∩ {x : Space | inner ℝ x (u k) < c k}) t +
        2 * σ * volume.real (facet2D u c k (orthoFrame (u k))) - η := by
  have hσ0 : 0 ≤ σ :=
    factor_nonneg hs.toIsBlockEntropy (hasSurfaceFactor_of_hasBlockSurfaceFactor hblk)
  let R := orthoFrame (u k)
  have hR : R (EuclideanSpace.single 2 1) = u k := orthoFrame_apply_two (hu k)
  let lift (y : Fin 2 → ℝ) : Space := R (WithLp.toLp 2 ![y 0, y 1, c k])
  let U : Set (Fin 2 → ℝ) := {y | lift y ∈ A}
  let F : Set (Fin 2 → ℝ) := facet2D u c k R
  let A' : Set Space := A ∩ {x : Space | inner ℝ x (u k) < c k}
  let B : Set Space := A ∩ {x : Space | c k ≤ inner ℝ x (u k)}
  let D : Set Space := A \ polySet u c
  let D' : Set Space := A' \ polySet u c
  have hA'B : A' ∪ B = A := by
    ext x; simp only [A', B, mem_union, mem_inter_iff, mem_ofPred_eq]
    exact ⟨fun h => h.elim And.left And.left, fun hx =>
      (lt_or_ge (inner ℝ x (u k)) (c k)).elim (fun h => Or.inl ⟨hx, h⟩) (fun h => Or.inr ⟨hx, h⟩)⟩
  have hD'B : D' ∪ B = D := by
    ext x; simp only [D', D, A', B, mem_union, Set.mem_sdiff, mem_inter_iff, mem_ofPred_eq]
    constructor
    · rintro (⟨⟨hxA, _⟩, hxP⟩ | ⟨hxA, hge⟩)
      · exact ⟨hxA, hxP⟩
      · exact ⟨hxA, fun hxP => not_lt_of_ge hge (hxP k)⟩
    · rintro ⟨hxA, hxP⟩
      rcases lt_or_ge (inner ℝ x (u k)) (c k) with hlt | hge
      · exact Or.inl ⟨⟨hxA, hlt⟩, hxP⟩
      · exact Or.inr ⟨hxA, hge⟩
  by_cases hUne : U.Nonempty
  · obtain ⟨y₀, hy₀⟩ := hUne
    have mA' : MeasurableSet A' := hAopen.measurableSet.inter
      ((Continuous.inner (𝕜 := ℝ) continuous_id continuous_const).measurable measurableSet_Iio)
    have bA' : Bornology.IsBounded A' := bA.subset inter_subset_left
    have mB : MeasurableSet B := hAopen.measurableSet.inter
      ((Continuous.inner (𝕜 := ℝ) continuous_id continuous_const).measurable measurableSet_Ici)
    have bB : Bornology.IsBounded B := bA.subset inter_subset_left
    have mD' : MeasurableSet D' := mA'.diff (polySet_measurable u c)
    have bD' : Bornology.IsBounded D' := bA'.subset Set.sdiff_subset
    have hlift_cont : Continuous lift :=
      R.continuous.comp ((PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi fun j => by
        fin_cases j
        · exact continuous_apply 0
        · exact continuous_apply 1
        · exact continuous_const))
    have hUopen : IsOpen U := hAopen.preimage hlift_cont
    have hFopen : IsOpen F := by
      have heq : F = ⋂ (j : Fin m) (_ : j ≠ k), {y : Fin 2 → ℝ | inner ℝ (lift y) (u j) < c j} := by
        ext y; simp [F, facet2D, lift]
      rw [heq]
      exact isOpen_iInter_of_finite fun j => isOpen_iInter_of_finite fun _ =>
        isOpen_lt (Continuous.inner (𝕜 := ℝ) hlift_cont continuous_const) continuous_const
    have hFsubU : F ⊆ U := fun y hy => hFU y hy
    have hnullA : volume ({y : Fin 2 → ℝ | lift y ∈ closure A} \ U) = 0 :=
      open_convex_slice_closure_diff_null hAopen hAconv bA (u k) (c k) hy₀
    have hA_ten := plane_gluing_shared_tendsto hs hrot hblk mA' bA' mB bB (hu k) (c k)
      (fun x hx => hx.2) (fun x hx => hx.2) hUopen
      (fun y hy => by
        obtain ⟨ρ, hρ0, hball⟩ := Metric.isOpen_iff.mp hAopen (lift y) hy
        refine ⟨ρ / 3, by linarith, fun y' hy'd z hz => ?_, fun y' hy'd z hz => ?_⟩
        · have hmem : R (WithLp.toLp 2 ![y' 0, y' 1, z]) ∈ A := by
            refine hball ?_
            rw [Metric.mem_ball, dist_eq_norm, ← R.map_sub, R.norm_map]
            refine (sq_lt_sq₀ (norm_nonneg _) hρ0.le).mp ?_
            rw [norm_sq_eq_sum_coords]
            simp only [PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
            rw [dist_pi_lt_iff (show 0 < ρ / 3 by linarith)] at hy'd
            have h0 : |y' 0 - y 0| < ρ / 3 := by simpa [Real.dist_eq] using hy'd 0
            have h1 : |y' 1 - y 1| < ρ / 3 := by simpa [Real.dist_eq] using hy'd 1
            have h2 : |z - c k| < ρ / 3 := abs_lt.mpr ⟨by linarith [hz.1], by linarith [hz.2]⟩
            rw [← sq_abs (y' 0 - y 0), ← sq_abs (y' 1 - y 1), ← sq_abs (z - c k)]
            nlinarith [abs_nonneg (y' 0 - y 0), abs_nonneg (y' 1 - y 1), abs_nonneg (z - c k)]
          refine ⟨hmem, ?_⟩
          change inner ℝ (R (WithLp.toLp 2 ![y' 0, y' 1, z])) (u k) < c k
          rw [inner_apply_two_eq hR, R.symm_apply_apply]
          simpa using hz.2
        · have hmem : R (WithLp.toLp 2 ![y' 0, y' 1, z]) ∈ A := by
            refine hball ?_
            rw [Metric.mem_ball, dist_eq_norm, ← R.map_sub, R.norm_map]
            refine (sq_lt_sq₀ (norm_nonneg _) hρ0.le).mp ?_
            rw [norm_sq_eq_sum_coords]
            simp only [PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
            rw [dist_pi_lt_iff (show 0 < ρ / 3 by linarith)] at hy'd
            have h0 : |y' 0 - y 0| < ρ / 3 := by simpa [Real.dist_eq] using hy'd 0
            have h1 : |y' 1 - y 1| < ρ / 3 := by simpa [Real.dist_eq] using hy'd 1
            have h2 : |z - c k| < ρ / 3 := abs_lt.mpr ⟨by linarith [hz.1], by linarith [hz.2]⟩
            rw [← sq_abs (y' 0 - y 0), ← sq_abs (y' 1 - y 1), ← sq_abs (z - c k)]
            nlinarith [abs_nonneg (y' 0 - y 0), abs_nonneg (y' 1 - y 1), abs_nonneg (z - c k)]
          refine ⟨hmem, ?_⟩
          change c k ≤ inner ℝ (R (WithLp.toLp 2 ![y' 0, y' 1, z])) (u k)
          rw [inner_apply_two_eq hR, R.symm_apply_apply]
          simpa using hz.1)
      (by
        refine measure_mono_null ?_ hnullA
        rintro y ⟨hcl, hyU⟩
        exact ⟨closure_mono inter_subset_left hcl.2, hyU⟩)
    rw [hA'B] at hA_ten
    have hD_up := plane_gluing_shared_limsup hs hrot hblk mD' bD' mB bB (hu k) (c k)
      (fun x hx => hx.1.2) (fun x hx => hx.2) (show 0 < η / 2 by linarith)
    rw [hD'B] at hD_up
    let KD : Set (Fin 2 → ℝ) := {y | lift y ∈ closure D' ∩ closure B}
    have hKD_disj_F : Disjoint KD F := by
      rw [Set.disjoint_left]
      intro y hyKD hyF
      have hopenP : IsOpen (⋂ (j : Fin m) (_ : j ≠ k), {x : Space | inner ℝ x (u j) < c j}) :=
        isOpen_iInter_of_finite fun j => isOpen_iInter_of_finite fun _ =>
          isOpen_lt (Continuous.inner (𝕜 := ℝ) continuous_id continuous_const) continuous_const
      have hmemP : lift y ∈ ⋂ (j : Fin m) (_ : j ≠ k), {x : Space | inner ℝ x (u j) < c j} :=
        mem_iInter₂.mpr fun j hj => hyF j hj
      obtain ⟨r, hr0, hballP⟩ := Metric.isOpen_iff.mp hopenP (lift y) hmemP
      obtain ⟨x, hxD', hxd⟩ := Metric.mem_closure_iff.mp hyKD.1 r hr0
      have hxP : x ∈ polySet u c := fun j => by
        by_cases hjk : j = k
        · subst hjk; exact hxD'.1.2
        · have h1 := hballP (Metric.mem_ball.mpr (by simpa [dist_comm] using hxd))
          exact mem_iInter₂.mp h1 j hjk
      exact hxD'.2 hxP
    have hKD_diff_null : volume (KD \ U) = 0 := by
      refine measure_mono_null ?_ hnullA
      rintro y ⟨hyKD, hyU⟩
      exact ⟨closure_mono inter_subset_left hyKD.2, hyU⟩
    have hUbdd : Bornology.IsBounded U := by
      obtain ⟨M, hM⟩ := (Metric.isBounded_iff_subset_closedBall 0).mp bA
      refine (Metric.isBounded_iff_subset_closedBall 0).mpr ⟨M, fun y hy => ?_⟩
      have h1 := hM hy
      rw [Metric.mem_closedBall, dist_zero_right, R.norm_map] at h1
      rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg ((norm_nonneg _).trans h1)]
      intro j
      have hj : ‖(WithLp.toLp 2 ![y 0, y 1, c k] : Space) j.castSucc‖ ≤
          ‖(WithLp.toLp 2 ![y 0, y 1, c k] : Space)‖ := PiLp.norm_apply_le _ _
      fin_cases j <;> exact hj.trans h1
    have hKD_vol : volume.real KD ≤ volume.real U - volume.real F := by
      have h1 : volume KD ≤ volume (U \ F) := by
        calc volume KD ≤ volume (KD ∩ U ∪ KD \ U) :=
              measure_mono fun y hy => by
                by_cases h : y ∈ U
                · exact Or.inl ⟨hy, h⟩
                · exact Or.inr ⟨hy, h⟩
          _ ≤ volume (KD ∩ U) + volume (KD \ U) := measure_union_le _ _
          _ = volume (KD ∩ U) := by rw [hKD_diff_null, add_zero]
          _ ≤ volume (U \ F) := measure_mono fun y ⟨hyK, hyU⟩ =>
              ⟨hyU, fun hyF => hKD_disj_F.le_bot ⟨hyK, hyF⟩⟩
      have h2 : volume.real KD ≤ volume.real (U \ F) :=
        ENNReal.toReal_mono (hUbdd.subset Set.sdiff_subset).measure_lt_top.ne h1
      have h3 : volume.real (U \ F) = volume.real U - volume.real F :=
        measureReal_sdiff hFsubU hFopen.measurableSet hUbdd.measure_lt_top.ne
      linarith
    have hA_ev := eventually_atTop.mpr ((Metric.tendsto_atTop.mp hA_ten) (η / 2) (by linarith))
    filter_upwards [hA_ev, hD_up] with t htA htD
    rw [Real.dist_eq, abs_lt] at htA
    have hKD_eq : {y : Fin 2 → ℝ |
        orthoFrame (u k) (WithLp.toLp 2 ![y 0, y 1, c k]) ∈ closure D' ∩ closure B} = KD := rfl
    rw [hKD_eq] at htD
    have hmul : 2 * σ * volume.real KD ≤ 2 * σ * (volume.real U - volume.real F) :=
      mul_le_mul_of_nonneg_left hKD_vol (by positivity)
    linarith
  · have hUempty : U = ∅ := Set.not_nonempty_iff_eq_empty.mp hUne
    have hFempty : F = ∅ := Set.eq_empty_of_subset (fun y hy => hUempty ▸ hFU y hy) rfl
    have hBempty : B = ∅ := by
      refine eq_empty_of_forall_notMem fun x hx => ?_
      obtain ⟨p, hpP⟩ := hPne
      have hpA : p ∈ A := hPA hpP
      have hplt : inner ℝ p (u k) < c k := hpP k
      have hxge : c k ≤ inner ℝ x (u k) := hx.2
      set lam : ℝ := (c k - inner ℝ p (u k)) / (inner ℝ x (u k) - inner ℝ p (u k))
      have hden : 0 < inner ℝ x (u k) - inner ℝ p (u k) := by linarith
      have hlam0 : 0 ≤ lam := div_nonneg (by linarith) hden.le
      have hlam1 : lam ≤ 1 := (div_le_one hden).mpr (by linarith)
      let z : Space := (1 - lam) • p + lam • x
      have hzA : z ∈ A := hAconv hpA hx.1 (by linarith) hlam0 (by ring)
      have hz_in : inner ℝ z (u k) = c k := by
        simp only [z, inner_add_left, inner_smul_left, conj_trivial, lam]
        field_simp [hden.ne']; ring
      let y : Fin 2 → ℝ := fun j => (R.symm z) j.castSucc
      have hlift_y : lift y = z := by
        apply R.symm.injective
        rw [R.symm_apply_apply]
        ext j; fin_cases j
        · rfl
        · rfl
        · change c k = (R.symm z) 2
          rw [← inner_apply_two_eq hR, hz_in]
      have hyU : y ∈ U := by change lift y ∈ A; rwa [hlift_y]
      exact hUne ⟨y, hyU⟩
    have hA'eq : A' = A := by rw [← hA'B, hBempty, union_empty]
    have hD'eq : D' = D := by rw [← hD'B, hBempty, union_empty]
    filter_upwards with t
    change perSquare s D t - perSquare s D' t ≥
      perSquare s A t - perSquare s A' t + 2 * σ * volume.real F - η
    rw [hA'eq, hD'eq, hFempty]
    simp only [Measure.real, measure_empty, ENNReal.toReal_zero, mul_zero, sub_self, add_zero]
    linarith

private theorem convex_open_shell_polytope_liminf {s : Set Space → ℝ} {σ : ℝ}
    (hs : IsRegionEntropy s) (hrot : RotationInvariant s) (hblk : HasBlockSurfaceFactor s σ)
    {K₂' : Set Space} (hK₂open : IsOpen K₂') (hK₂conv : Convex ℝ K₂')
    (bK₂ : Bornology.IsBounded K₂')
    {m : ℕ} {u : Fin m → Space} {c : Fin m → ℝ} (hu : ∀ i, ‖u i‖ = 1)
    (hPne : (polySet u c).Nonempty) (hclP : closure (polySet u c) ⊆ K₂') {η : ℝ} (hη : 0 < η) :
    ∀ᶠ t in atTop,
      perSquare s (K₂' \ polySet u c) t ≥
      perSquare s K₂' t - perSquare s (polySet u c) t + 2 * σ * polyWallArea u c - η := by
  let A_step (n : ℕ) : Set Space :=
    K₂' ∩ ⋂ (i : Fin m) (_ : i.val < n), {x : Space | inner ℝ x (u i) < c i}
  have hAopen (n : ℕ) : IsOpen (A_step n) := hK₂open.inter
    (isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun _ =>
      isOpen_lt (Continuous.inner (𝕜 := ℝ) continuous_id continuous_const) continuous_const)
  have hAconv (n : ℕ) : Convex ℝ (A_step n) := hK₂conv.inter (convex_iInter fun i =>
    convex_iInter fun _ => fun x hx y hy a b ha hb hab => by
      simp only [mem_ofPred_eq, inner_add_left, inner_smul_left, conj_trivial] at hx hy ⊢
      have h1 : a * c i + b * c i = c i := by rw [← add_mul, hab, one_mul]
      rcases ha.eq_or_lt with rfl | ha'
      · have hb1 : b = 1 := by linarith
        subst hb1; simpa using hy
      · rcases hb.eq_or_lt with rfl | hb'
        · have ha1 : a = 1 := by linarith
          subst ha1; simpa using hx
        · linarith [mul_lt_mul_of_pos_left hx ha', mul_lt_mul_of_pos_left hy hb'])
  have hAbdd (n : ℕ) : Bornology.IsBounded (A_step n) := bK₂.subset inter_subset_left
  have hPsub (n : ℕ) : polySet u c ⊆ A_step n := fun x hx =>
    ⟨hclP (subset_closure hx), mem_iInter₂.mpr fun i _ => hx i⟩
  have hfacet_cl (k : Fin m) (y : Fin 2 → ℝ) (hy : y ∈ facet2D u c k (orthoFrame (u k))) :
      orthoFrame (u k) (WithLp.toLp 2 ![y 0, y 1, c k]) ∈ closure (polySet u c) := by
    let z := orthoFrame (u k) (WithLp.toLp 2 ![y 0, y 1, c k])
    have hzk : inner ℝ z (u k) = c k := by
      rw [inner_apply_two_eq (orthoFrame_apply_two (hu k))]
      simp [z]
    rw [Metric.mem_closure_iff]
    intro ρ hρ
    have hev (j : Fin m) : ∀ᶠ r in 𝓝[>] (0 : ℝ), inner ℝ (z - r • u k) (u j) < c j := by
      by_cases hjk : j = k
      · subst hjk
        filter_upwards [self_mem_nhdsWithin] with r hr
        rw [inner_sub_left, inner_smul_left, conj_trivial, hzk, real_inner_self_eq_norm_sq, hu j]
        have hr' : 0 < r := hr
        nlinarith
      · have hcont : Continuous fun r : ℝ => inner ℝ (z - r • u k) (u j) :=
          Continuous.inner (𝕜 := ℝ) (continuous_const.sub (continuous_id.smul continuous_const))
            continuous_const
        have hlt0 : inner ℝ (z - (0 : ℝ) • u k) (u j) < c j := by
          simpa [z] using hy j hjk
        exact (hcont.continuousAt.eventually (Iio_mem_nhds hlt0)).filter_mono nhdsWithin_le_nhds
    have hall : ∀ᶠ r in 𝓝[>] (0 : ℝ), (∀ j : Fin m, inner ℝ (z - r • u k) (u j) < c j) ∧
        r < ρ :=
      (Filter.eventually_all.mpr hev).and (nhdsWithin_le_nhds (Iio_mem_nhds hρ))
    obtain ⟨r, ⟨hrP, hrρ⟩, hr0⟩ := (hall.and self_mem_nhdsWithin).exists
    have hr0' : 0 < r := hr0
    refine ⟨z - r • u k, hrP, ?_⟩
    rw [dist_eq_norm, sub_sub_cancel, norm_smul, Real.norm_eq_abs, abs_of_pos hr0', hu k, mul_one]
    exact hrρ
  have hstep_ind : ∀ n : ℕ, n ≤ m → ∀ e > 0, ∀ᶠ t in atTop,
      perSquare s (A_step 0 \ polySet u c) t - perSquare s (A_step n \ polySet u c) t ≥
      perSquare s (A_step 0) t - perSquare s (A_step n) t +
        2 * σ * (∑ i : Fin m, if i.val < n then
          volume.real (facet2D u c i (orthoFrame (u i))) else 0) - e := by
    intro n
    induction n with
    | zero =>
      intro _ e he
      filter_upwards with t
      simp only [Nat.not_lt_zero, ↓reduceIte, Finset.sum_const_zero, mul_zero, sub_self, add_zero]
      linarith
    | succ n ih =>
      intro hnm e he
      have hih := ih (Nat.le_of_succ_le hnm) (e / 2) (by linarith)
      let k : Fin m := ⟨n, hnm⟩
      have hAsucc : A_step (n + 1) = A_step n ∩ {x : Space | inner ℝ x (u k) < c k} := by
        ext x
        simp only [A_step, mem_inter_iff, mem_iInter, mem_ofPred_eq]
        constructor
        · rintro ⟨hxK, hall⟩
          exact ⟨⟨hxK, fun i hi => hall i (Nat.lt_succ_of_lt hi)⟩, hall k (Nat.lt_succ_self n)⟩
        · rintro ⟨⟨hxK, hall⟩, hxk⟩
          refine ⟨hxK, fun i hi => ?_⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | heq
          · exact hall i hlt
          · have : i = k := Fin.ext heq; exact this ▸ hxk
      have hFU : ∀ y ∈ facet2D u c k (orthoFrame (u k)),
          orthoFrame (u k) (WithLp.toLp 2 ![y 0, y 1, c k]) ∈ A_step n := fun y hy =>
        ⟨hclP (hfacet_cl k y hy), mem_iInter₂.mpr fun i hi =>
          hy i (fun heq => by have := congrArg Fin.val heq; dsimp only [k] at this; omega)⟩
      have hst := open_convex_plane_cut_step hs hrot hblk hu (hAopen n) (hAconv n) (hAbdd n)
        hPne (hPsub n) k hFU (show 0 < e / 2 by linarith)
      rw [← hAsucc] at hst
      have hsum : (∑ i : Fin m, if i.val < n + 1 then
            volume.real (facet2D u c i (orthoFrame (u i))) else 0) =
          (∑ i : Fin m, if i.val < n then
            volume.real (facet2D u c i (orthoFrame (u i))) else 0) +
          volume.real (facet2D u c k (orthoFrame (u k))) := by
        have hterm : volume.real (facet2D u c k (orthoFrame (u k))) =
            ∑ i : Fin m, if i = k then volume.real (facet2D u c i (orthoFrame (u i))) else 0 := by
          simp
        rw [hterm, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases hlt : i.val < n
        · have hne : i ≠ k := fun h => by have := congrArg Fin.val h; dsimp only [k] at this; omega
          simp [hlt, Nat.lt_succ_of_lt hlt, hne]
        · by_cases hik : i = k
          · subst hik; simp [k]
          · have hnot : ¬ i.val < n + 1 := fun h => hik (Fin.ext (by dsimp only [k]; omega))
            simp [hlt, hik, hnot]
      filter_upwards [hih, hst] with t ht1 ht2
      rw [hsum]
      linarith
  have hA0 : A_step 0 = K₂' := by ext x; simp [A_step]
  have hAm : A_step m = polySet u c := by
    ext x
    simp only [A_step, mem_inter_iff, mem_iInter, mem_ofPred_eq, polySet]
    exact ⟨fun ⟨_, hall⟩ i => hall i i.isLt, fun hx => ⟨hclP (subset_closure hx), fun i _ => hx i⟩⟩
  have hsum_m : (∑ i : Fin m, if i.val < m then
      volume.real (facet2D u c i (orthoFrame (u i))) else 0) = polyWallArea u c := by
    rw [polyWallArea]
    exact Finset.sum_congr rfl fun i _ => by simp [i.isLt]
  have hmain := hstep_ind m le_rfl (η / 2) (by linarith)
  have hemp : Tendsto (perSquare s ∅) atTop (𝓝 0) := by
    simpa [blockWallArea_empty, mul_zero] using
      tendsto_div_sq_of_hasBlockSurfaceFactor hblk empty_mem_blocks
  have hemp_ev := eventually_atTop.mpr ((Metric.tendsto_atTop.mp hemp) (η / 2) (by linarith))
  filter_upwards [hmain, hemp_ev] with t ht hte
  rw [hA0, hAm, hsum_m, Set.sdiff_self] at ht
  rw [Real.dist_eq, sub_zero, abs_lt] at hte
  linarith

theorem convex_shell_has_surface_factor_of_factor {s : Set Space → ℝ} {ε σ : ℝ} {η : ℝ → ℝ}
    (hs : IsRegionEntropy s) (hrot : RotationInvariant s) (hnull : NullInsensitive s)
    (hε : 0 < ε) (hshare : ShareFadesAcross s ε η) (hη : Tendsto η atTop (𝓝 0))
    (hblk : HasBlockSurfaceFactor s σ) (hmono : ConvexMonotone s)
    {K₁ K₂ : Set Space} (hconv₁ : Convex ℝ K₁) (mK₁ : MeasurableSet K₁)
    {x₁ : Space} {r₁ : ℝ} (hr₁ : 0 < r₁) (hball₁ : Metric.ball x₁ r₁ ⊆ K₁)
    (hconv₂ : Convex ℝ K₂) (mK₂ : MeasurableSet K₂) (bK₂ : Bornology.IsBounded K₂)
    {δ : ℝ} (hδ : 0 < δ) (hclear : ∀ x ∈ K₁, Metric.ball x δ ⊆ K₂) :
    Tendsto (perSquare s (K₂ \ K₁)) atTop
      (𝓝 (σ * (convexWallArea K₂ + convexWallArea K₁))) := by
  have hK₁subK₂ : K₁ ⊆ K₂ := fun x hx => hclear x hx (Metric.mem_ball_self hδ)
  have bK₁ : Bornology.IsBounded K₁ := bK₂.subset hK₁subK₂
  let K₁₀ : Set Space := (· + (-x₁)) '' K₁
  let K₂₀ : Set Space := (· + (-x₁)) '' K₂
  have hconv_sh {K : Set Space} (hc : Convex ℝ K) : Convex ℝ ((· + (-x₁)) '' K) := by
    intro a ha b hb u v hu hv huv
    obtain ⟨x, hx, rfl⟩ := ha; obtain ⟨y, hy, rfl⟩ := hb
    refine ⟨u • x + v • y, hc hx hy hu hv huv, ?_⟩
    have h1 : u • (-x₁) + v • (-x₁) = -x₁ := by rw [← add_smul, huv, one_smul]
    simp only [smul_add]
    rw [show u • x + u • (-x₁) + (v • y + v • (-x₁)) =
        u • x + v • y + (u • (-x₁) + v • (-x₁)) by abel, h1]
  have hconv₁₀ : Convex ℝ K₁₀ := hconv_sh hconv₁
  have hconv₂₀ : Convex ℝ K₂₀ := hconv_sh hconv₂
  have mK₁₀ : MeasurableSet K₁₀ := measurableSet_shift' (-x₁) mK₁
  have mK₂₀ : MeasurableSet K₂₀ := measurableSet_shift' (-x₁) mK₂
  have bK₁₀ : Bornology.IsBounded K₁₀ := isBounded_shift' (-x₁) bK₁
  have bK₂₀ : Bornology.IsBounded K₂₀ := isBounded_shift' (-x₁) bK₂
  have hball₁₀ : Metric.ball (0 : Space) r₁ ⊆ K₁₀ := fun z hz => by
    refine ⟨z + x₁, hball₁ ?_, by simp⟩
    rw [Metric.mem_ball, dist_zero_right] at hz
    rwa [Metric.mem_ball, dist_eq_norm, add_sub_cancel_right]
  have hclear₀ : ∀ x ∈ K₁₀, Metric.ball x δ ⊆ K₂₀ := by
    rintro _ ⟨x, hx, rfl⟩ z hz
    refine ⟨z + x₁, hclear x hx ?_, by simp⟩
    rw [Metric.mem_ball, dist_eq_norm] at hz ⊢
    have : z + x₁ - x = z - (x + -x₁) := by abel
    rwa [this]
  have hK₁₀sub : K₁₀ ⊆ K₂₀ := fun x hx => hclear₀ x hx (Metric.mem_ball_self hδ)
  have hball₂₀ : Metric.ball (0 : Space) r₁ ⊆ K₂₀ := hball₁₀.trans hK₁₀sub
  suffices hgoal : Tendsto (perSquare s (K₂₀ \ K₁₀)) atTop
      (𝓝 (σ * (convexWallArea K₂₀ + convexWallArea K₁₀))) by
    rw [convexWallArea_shift K₂ (-x₁), convexWallArea_shift K₁ (-x₁)] at hgoal
    refine hgoal.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with t ht
    have hdiff : K₂₀ \ K₁₀ = (· + (-x₁)) '' (K₂ \ K₁) :=
      (image_sdiff (add_left_injective (-x₁)) K₂ K₁).symm
    rw [hdiff]
    exact perSquare_shift hs (mK₂.diff mK₁) (bK₂.subset Set.sdiff_subset) (-x₁) ht
  let K₂' : Set Space := interior K₂₀
  have hK₂'open : IsOpen K₂' := isOpen_interior
  have hK₂'conv : Convex ℝ K₂' := hconv₂₀.interior
  have mK₂' : MeasurableSet K₂' := hK₂'open.measurableSet
  have bK₂' : Bornology.IsBounded K₂' := bK₂₀.subset interior_subset
  have hnullK₂ : volume (K₂₀ \ K₂') = 0 := volume_diff_interior_convex_zero hconv₂₀ bK₂₀ hr₁ hball₂₀
  have hper_eq : ∀ᶠ t in atTop, perSquare s (K₂₀ \ K₁₀) t = perSquare s (K₂' \ K₁₀) t := by
    filter_upwards [eventually_gt_atTop 0] with t ht
    simp only [perSquare]; congr 1
    refine hnull _ _ (measurableSet_grown' ht (mK₂₀.diff mK₁₀))
      (isBounded_grown' t (bK₂₀.subset Set.sdiff_subset))
      (measurableSet_grown' ht (mK₂'.diff mK₁₀)) (isBounded_grown' t (bK₂'.subset Set.sdiff_subset)) ?_
    dsimp only [grown]
    rw [← image_symmDiff (smul_right_injective Space ht.ne')]
    refine measure_mono_null (image_mono (t := K₂₀ \ K₂') (fun x hx => ?_)) ?_
    · simp only [mem_symmDiff, Set.mem_sdiff] at hx
      rcases hx with ⟨⟨h1, h2⟩, h3⟩ | ⟨⟨h1, h2⟩, h3⟩
      · exact ⟨h1, fun h' => h3 ⟨h', h2⟩⟩
      · exact False.elim (h3 ⟨interior_subset h1, h2⟩)
    · have hsm := Measure.addHaar_smul volume t (K₂₀ \ K₂')
      rw [hnullK₂, mul_zero] at hsm; exact hsm
  have hper_K₂_eq : ∀ᶠ t in atTop, perSquare s K₂' t = perSquare s K₂₀ t := by
    filter_upwards [eventually_gt_atTop 0] with t ht
    simp only [perSquare]; congr 1
    refine hnull _ _ (measurableSet_grown' ht mK₂') (isBounded_grown' t bK₂')
      (measurableSet_grown' ht mK₂₀) (isBounded_grown' t bK₂₀) ?_
    dsimp only [grown]
    rw [← image_symmDiff (smul_right_injective Space ht.ne')]
    refine measure_mono_null (image_mono (t := K₂₀ \ K₂') (fun x hx => ?_)) ?_
    · rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact False.elim (h2 (interior_subset h1))
      · exact ⟨h1, h2⟩
    · have hsm := Measure.addHaar_smul volume t (K₂₀ \ K₂')
      rw [hnullK₂, mul_zero] at hsm; exact hsm
  have tK₁ : Tendsto (perSquare s K₁₀) atTop (𝓝 (σ * convexWallArea K₁₀)) :=
    convexBody_has_surface_factor_of_factor hs hrot hnull hε hshare hη hblk hmono
      hconv₁₀ mK₁₀ bK₁₀ hr₁ hball₁₀
  have tK₂ : Tendsto (perSquare s K₂₀) atTop (𝓝 (σ * convexWallArea K₂₀)) :=
    convexBody_has_surface_factor_of_factor hs hrot hnull hε hshare hη hblk hmono
      hconv₂₀ mK₂₀ bK₂₀ hr₁ hball₂₀
  have tK₂' : Tendsto (perSquare s K₂') atTop (𝓝 (σ * convexWallArea K₂₀)) :=
    tK₂.congr' (hper_K₂_eq.mono fun _ h => h.symm)
  obtain ⟨M₀, hM₀⟩ := (Metric.isBounded_iff_subset_closedBall 0).mp bK₂₀
  set M : ℝ := max M₀ 0 + 1 with hMdef
  have hMpos : 0 < M := by positivity
  set μ : ℝ := 1 + δ / (4 * M) with hμdef
  have hμ1 : 1 < μ := by
    rw [hμdef]
    have hpos : 0 < δ / (4 * M) := by positivity
    linarith
  obtain ⟨m, u, c, hu, hinj, hbP, hK₁subP, hPsubμ⟩ :=
    exists_polytope_sandwich hconv₁₀ bK₁₀ hr₁ hball₁₀ hμ1
  let P : Set Space := polySet u c
  have mP : MeasurableSet P := polySet_measurable u c
  have hPne : P.Nonempty := ⟨0, hK₁subP (hball₁₀ (Metric.mem_ball_self hr₁))⟩
  have hclP : closure P ⊆ K₂' := fun z hz => by
    have hzcl : z ∈ closure (grown μ K₁₀) := closure_mono hPsubμ hz
    obtain ⟨w, ⟨y, hyK₁, rfl⟩, hzw⟩ := Metric.mem_closure_iff.mp hzcl (δ / 4) (by positivity)
    have hyM : ‖y‖ ≤ M := by
      have h1 := hM₀ (hK₁₀sub hyK₁)
      rw [Metric.mem_closedBall, dist_zero_right] at h1
      exact h1.trans ((le_max_left M₀ 0).trans (by linarith))
    have hwy : ‖μ • y - y‖ ≤ δ / 4 := by
      have hsub : μ • y - y = (δ / (4 * M)) • y := by
        rw [hμdef, add_smul, one_smul]; abel
      rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
      calc (δ / (4 * M)) * ‖y‖ ≤ (δ / (4 * M)) * M :=
            mul_le_mul_of_nonneg_left hyM (by positivity)
        _ = δ / 4 := by field_simp [hMpos.ne']
    rw [mem_interior]
    refine ⟨Metric.ball z (δ / 4), fun q hq => hclear₀ y hyK₁ ?_, Metric.isOpen_ball,
      Metric.mem_ball_self (by positivity)⟩
    rw [Metric.mem_ball, dist_eq_norm] at hq ⊢
    rw [dist_eq_norm] at hzw
    have htri : ‖q - y‖ ≤ ‖q - z‖ + ‖z - μ • y‖ + ‖μ • y - y‖ := by
      have h1 : q - y = (q - z) + ((z - μ • y) + (μ • y - y)) := by abel
      rw [h1]
      linarith [norm_add_le (q - z) ((z - μ • y) + (μ • y - y)),
        norm_add_le (z - μ • y) (μ • y - y)]
    linarith
  have hPsubK₂' : P ⊆ K₂' := subset_closure.trans hclP
  have hK₁subK₂' : K₁₀ ⊆ K₂' := hK₁subP.trans hPsubK₂'
  let aC : Fin 3 → ℝ := fun _ => -(M + 2)
  let bC : Fin 3 → ℝ := fun _ => M + 2
  let C : Set Space := cuboid aC bC
  have habC : ∀ j, aC j < bC j := fun _ => by simp only [aC, bC]; linarith
  have hK₂_clearC : ∀ x ∈ K₂₀, ∀ j, aC j + 1 ≤ x j ∧ x j ≤ bC j - 1 := fun x hx j => by
    have h1 := hM₀ hx
    rw [Metric.mem_closedBall, dist_zero_right] at h1
    have h2 : |x j| ≤ M₀ :=
      le_trans (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x j) h1
    have hMle : M₀ ≤ max M₀ 0 := le_max_left _ _
    simp only [aC, bC]
    exact ⟨by linarith [abs_le.mp h2], by linarith [abs_le.mp h2]⟩
  have hK₂'subC : K₂' ⊆ C := fun x hx j => by
    have h1 := hK₂_clearC x (interior_subset hx) j; exact ⟨by linarith, by linarith⟩
  have tCK₁ := box_diff_has_surface_factor hs hblk habC mK₁₀ one_pos
    (fun x hx => hK₂_clearC x (hK₁₀sub hx)) tK₁
  have tP := polytope_has_surface_factor_of_factor hs hrot hnull hε hshare hη hblk hu hinj hbP
  have tCP := box_diff_has_surface_factor hs hblk habC mP one_pos
    (fun x hx => hK₂_clearC x (interior_subset (hPsubK₂' hx))) tP
  suffices hgoal' : Tendsto (perSquare s (K₂' \ K₁₀)) atTop
      (𝓝 (σ * (convexWallArea K₂₀ + convexWallArea K₁₀))) by
    exact hgoal'.congr' (hper_eq.mono fun _ h => h.symm)
  rw [Metric.tendsto_atTop]
  intro e he
  have hup_ten : Tendsto (fun t => perSquare s K₂' t + perSquare s K₁₀ t) atTop
      (𝓝 (σ * (convexWallArea K₂₀ + convexWallArea K₁₀))) := by
    refine (tK₂'.add tK₁).trans_eq ?_; ring
  have hup_ev := eventually_atTop.mpr ((Metric.tendsto_atTop.mp hup_ten) e he)
  have hlo_aux := convex_open_shell_polytope_liminf hs hrot hblk hK₂'open hK₂'conv bK₂' hu hPne
    hclP (show 0 < e / 4 by linarith)
  have hlo_comb : Tendsto (fun t => perSquare s (C \ K₁₀) t - perSquare s (C \ P) t +
      perSquare s K₂' t - perSquare s P t + 2 * σ * polyWallArea u c) atTop
      (𝓝 (σ * (convexWallArea K₂₀ + convexWallArea K₁₀))) := by
    have h1 := (((tCK₁.sub tCP).add tK₂').sub tP).add
      (tendsto_const_nhds (x := 2 * σ * polyWallArea u c))
    refine h1.trans_eq ?_; ring
  have hlo_ev := eventually_atTop.mpr ((Metric.tendsto_atTop.mp hlo_comb) (e / 2) (by linarith))
  have hall : ∀ᶠ t in atTop,
      dist (perSquare s (K₂' \ K₁₀) t) (σ * (convexWallArea K₂₀ + convexWallArea K₁₀)) < e := by
    filter_upwards [hup_ev, hlo_aux, hlo_ev, eventually_gt_atTop 0] with t htu hta htl ht0
    rw [Real.dist_eq, abs_lt] at htu htl ⊢
    have htri := hs.triangle (grown t (K₂' \ K₁₀)) (grown t K₁₀)
      (measurableSet_grown' ht0 (mK₂'.diff mK₁₀))
      (isBounded_grown' t (bK₂'.subset Set.sdiff_subset))
      (measurableSet_grown' ht0 mK₁₀) (isBounded_grown' t bK₁₀)
      (disjoint_image_of_injective (smul_right_injective Space ht0.ne') disjoint_sdiff_self_left)
    rw [← grown_union, Set.sdiff_union_of_subset hK₁subK₂'] at htri
    have hle_up : perSquare s (K₂' \ K₁₀) t ≤ perSquare s K₂' t + perSquare s K₁₀ t := by
      simp only [perSquare, ← add_div]
      exact div_le_div_of_nonneg_right htri (sq_nonneg t)
    have hssa := hs.strongSubadditive (grown t (K₂' \ K₁₀)) (grown t (C \ P))
      (measurableSet_grown' ht0 (mK₂'.diff mK₁₀))
      (isBounded_grown' t (bK₂'.subset Set.sdiff_subset))
      (measurableSet_grown' ht0 ((measurableSet_cuboid aC bC).diff mP))
      (isBounded_grown' t ((isBounded_cuboid aC bC).subset Set.sdiff_subset))
    have hunion : (K₂' \ K₁₀) ∪ (C \ P) = C \ K₁₀ := by
      ext x; simp only [mem_union, Set.mem_sdiff]
      constructor
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · exact ⟨hK₂'subC h1, h2⟩
        · exact ⟨h1, fun h => h2 (hK₁subP h)⟩
      · rintro ⟨hC, hK₁⟩
        by_cases hP : x ∈ P
        · exact Or.inl ⟨hPsubK₂' hP, hK₁⟩
        · exact Or.inr ⟨hC, hP⟩
    have hinter : (K₂' \ K₁₀) ∩ (C \ P) = K₂' \ P := by
      ext x; simp only [mem_inter_iff, Set.mem_sdiff]
      exact ⟨fun ⟨⟨h1, _⟩, ⟨_, h2⟩⟩ => ⟨h1, h2⟩,
        fun ⟨h1, h2⟩ => ⟨⟨h1, fun h => h2 (hK₁subP h)⟩, ⟨hK₂'subC h1, h2⟩⟩⟩
    rw [← grown_union, hunion] at hssa
    have hinter_g : grown t (K₂' \ K₁₀) ∩ grown t (C \ P) = grown t (K₂' \ P) := by
      dsimp only [grown]
      rw [← image_inter (smul_right_injective Space ht0.ne'), hinter]
    rw [hinter_g] at hssa
    have hle_lo : perSquare s (C \ K₁₀) t + perSquare s (K₂' \ P) t ≤
        perSquare s (K₂' \ K₁₀) t + perSquare s (C \ P) t := by
      simp only [perSquare, ← add_div]
      exact div_le_div_of_nonneg_right hssa (sq_nonneg t)
    exact ⟨by linarith, by linarith⟩
  exact eventually_atTop.mp hall

theorem sphericalShell_has_surface_factor_of_factor {s : Set Space → ℝ} {ε σ : ℝ} {η : ℝ → ℝ}
    (hs : IsRegionEntropy s) (hrot : RotationInvariant s) (hnull : NullInsensitive s)
    (hε : 0 < ε) (hshare : ShareFadesAcross s ε η) (hη : Tendsto η atTop (𝓝 0))
    (hblk : HasBlockSurfaceFactor s σ) (hmono : ConvexMonotone s)
    {R₁ R₂ : ℝ} (hR₁ : 0 < R₁) (v₁ v₂ : Space) (hfit : ‖v₁ - v₂‖ + R₁ < R₂) :
    Tendsto (perSquare s (Metric.ball v₂ R₂ \ Metric.ball v₁ R₁)) atTop
      (𝓝 (σ * sphericalShellWallArea R₁ R₂)) := by
  have hR₂ : 0 < R₂ := by linarith [norm_nonneg (v₁ - v₂)]
  set δ := R₂ - (‖v₁ - v₂‖ + R₁)
  have hδ : 0 < δ := by dsimp only [δ]; linarith
  have hclear : ∀ x ∈ Metric.ball v₁ R₁, Metric.ball x δ ⊆ Metric.ball v₂ R₂ := by
    intro x hx z hz
    rw [Metric.mem_ball] at hx hz ⊢
    have h1 : dist z v₂ ≤ dist z x + dist x v₁ + dist v₁ v₂ := by
      linarith [dist_triangle z v₁ v₂, dist_triangle z x v₁]
    rw [dist_eq_norm v₁ v₂] at h1
    linarith
  have hten := convex_shell_has_surface_factor_of_factor hs hrot hnull hε hshare hη hblk hmono
    (convex_ball v₁ R₁) Metric.isOpen_ball.measurableSet hR₁ Subset.rfl
    (convex_ball v₂ R₂) Metric.isOpen_ball.measurableSet Metric.isBounded_ball hδ hclear
  rwa [convexWallArea_ball hR₂ v₂, convexWallArea_ball hR₁ v₁, ← sphericalShellWallArea] at hten

theorem annularCyl_has_surface_factor_of_factor {s : Set Space → ℝ} {ε σ : ℝ} {η : ℝ → ℝ}
    (hs : IsRegionEntropy s) (hrot : RotationInvariant s) (hnull : NullInsensitive s)
    (hε : 0 < ε) (hshare : ShareFadesAcross s ε η) (hη : Tendsto η atTop (𝓝 0))
    (hblk : HasBlockSurfaceFactor s σ) (hmono : ConvexMonotone s)
    {R₁ R₂ h : ℝ} (hR₁ : 0 < R₁) (hR : R₁ < R₂) (hh : 0 < h)
    (Q : Space ≃ₗᵢ[ℝ] Space) (v : Space) :
    Tendsto (perSquare s ((· + v) '' (Q '' annularCyl R₁ R₂ h))) atTop
      (𝓝 (σ * annularCylWallArea R₁ R₂ h)) := by
  have hR₂ : 0 < R₂ := lt_trans hR₁ hR
  obtain ⟨hconv1, mC1, bC1, hball1⟩ := cyl_props hR₁ hh
  obtain ⟨hconv2, mC2, bC2, _⟩ := cyl_props hR₂ hh
  obtain ⟨hconv3, mC3, bC3, _⟩ := cyl_props hR₂ (show 0 < 3 * h by positivity)
  have mA : MeasurableSet (annularCyl R₁ R₂ h) := mC2.diff mC1
  have bA : Bornology.IsBounded (annularCyl R₁ R₂ h) := bC2.subset Set.sdiff_subset
  suffices hgoal : Tendsto (perSquare s (annularCyl R₁ R₂ h)) atTop
      (𝓝 (σ * annularCylWallArea R₁ R₂ h)) by
    refine hgoal.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with t ht
    exact (perSquare_shift_rot hs hrot mA bA Q v ht).symm
  let Dbot : Set Space := (· + EuclideanSpace.single 2 (-h)) '' cyl R₂ h
  let Dtop : Set Space := (· + EuclideanSpace.single 2 h) '' cyl R₂ h
  let BigCyl : Set Space := (· + EuclideanSpace.single 2 (-h)) '' cyl R₂ (3 * h)
  have hmem_sh (r H z₀ : ℝ) (x : Space) :
      x ∈ (· + EuclideanSpace.single 2 z₀) '' cyl r H ↔
        x 0 ^ 2 + x 1 ^ 2 < r ^ 2 ∧ z₀ ≤ x 2 ∧ x 2 < z₀ + H := by
    constructor
    · rintro ⟨y, ⟨hy1, hy2, hy3⟩, rfl⟩
      simp only [PiLp.add_apply, PiLp.single_apply, show (0 : Fin 3) ≠ 2 by decide,
        show (1 : Fin 3) ≠ 2 by decide, ite_false, ite_true, add_zero]
      exact ⟨hy1, by linarith, by linarith⟩
    · rintro ⟨h1, h2, h3⟩
      refine ⟨x - EuclideanSpace.single 2 z₀, ⟨?_, ?_, ?_⟩, sub_add_cancel _ _⟩
      · simp only [PiLp.sub_apply, PiLp.single_apply, show (0 : Fin 3) ≠ 2 by decide,
          show (1 : Fin 3) ≠ 2 by decide, ite_false, sub_zero]; exact h1
      · simp only [PiLp.sub_apply, PiLp.single_apply, ite_true]; linarith
      · simp only [PiLp.sub_apply, PiLp.single_apply, ite_true]; linarith
  have hpart : Dbot ∪ (annularCyl R₁ R₂ h ∪ Dtop) = BigCyl \ cyl R₁ h := by
    ext x
    simp only [Dbot, Dtop, BigCyl, annularCyl, mem_union, Set.mem_sdiff, hmem_sh]
    constructor
    · rintro (⟨h1, h2, h3⟩ | (⟨⟨h1, h2, h3⟩, h4⟩ | ⟨h1, h2, h3⟩))
      · exact ⟨⟨h1, h2, by linarith⟩, fun hc => by linarith [hc.2.1]⟩
      · exact ⟨⟨h1, by linarith, by linarith⟩, h4⟩
      · exact ⟨⟨h1, by linarith, by linarith⟩, fun hc => by linarith [hc.2.2]⟩
    · rintro ⟨⟨h1, h2, h3⟩, h4⟩
      rcases lt_or_ge (x 2) 0 with hz0 | hz0
      · exact Or.inl ⟨h1, h2, by linarith⟩
      · rcases lt_or_ge (x 2) h with hzh | hzh
        · exact Or.inr (Or.inl ⟨⟨h1, hz0, hzh⟩, h4⟩)
        · exact Or.inr (Or.inr ⟨h1, hzh, by linarith⟩)
  have hconvBig : Convex ℝ BigCyl := by
    intro a ha b hb u v hu hv huv
    obtain ⟨x, hx, rfl⟩ := ha; obtain ⟨y, hy, rfl⟩ := hb
    refine ⟨u • x + v • y, hconv3 hx hy hu hv huv, ?_⟩
    have h1 : u • (EuclideanSpace.single 2 (-h) : Space) +
        v • (EuclideanSpace.single 2 (-h) : Space) = EuclideanSpace.single 2 (-h) := by
      rw [← add_smul, huv, one_smul]
    simp only [smul_add]
    rw [show u • x + u • (EuclideanSpace.single 2 (-h) : Space) +
        (v • y + v • (EuclideanSpace.single 2 (-h) : Space)) =
        u • x + v • y + (u • (EuclideanSpace.single 2 (-h) : Space) +
          v • (EuclideanSpace.single 2 (-h) : Space)) by abel, h1]
  have hclear : ∀ x ∈ cyl R₁ h, Metric.ball x (min (R₂ - R₁) h) ⊆ BigCyl := by
    intro x hx z hz
    rw [Metric.mem_ball, dist_eq_norm] at hz
    have hδ1 : min (R₂ - R₁) h ≤ R₂ - R₁ := min_le_left _ _
    have hδ2 : min (R₂ - R₁) h ≤ h := min_le_right _ _
    have hzx : ‖z - x‖ < R₂ - R₁ := lt_of_lt_of_le hz hδ1
    have hzx_h : ‖z - x‖ < h := lt_of_lt_of_le hz hδ2
    have hsq_diff : (z 0 - x 0) ^ 2 + (z 1 - x 1) ^ 2 < (R₂ - R₁) ^ 2 := by
      have h1 := (sq_lt_sq₀ (norm_nonneg _) (by linarith)).mpr hzx
      rw [norm_sq_eq_sum_coords] at h1
      simp only [PiLp.sub_apply] at h1
      nlinarith [sq_nonneg (z 2 - x 2)]
    have hz2 : |z 2 - x 2| < h :=
      lt_of_le_of_lt (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (z - x) 2) hzx_h
    rw [hmem_sh]
    refine ⟨?_, by linarith [(abs_lt.mp hz2).1, hx.2.1], by linarith [(abs_lt.mp hz2).2, hx.2.2]⟩
    have hr1 : √(x 0 ^ 2 + x 1 ^ 2) < R₁ := (Real.sqrt_lt' hR₁).mpr hx.1
    have hr2 : √((z 0 - x 0) ^ 2 + (z 1 - x 1) ^ 2) < R₂ - R₁ :=
      (Real.sqrt_lt' (by linarith)).mpr hsq_diff
    have hcs : ((z 0 - x 0) * x 0 + (z 1 - x 1) * x 1) ^ 2 ≤
        ((z 0 - x 0) ^ 2 + (z 1 - x 1) ^ 2) * (x 0 ^ 2 + x 1 ^ 2) := by
      nlinarith [sq_nonneg ((z 0 - x 0) * x 1 - (z 1 - x 1) * x 0)]
    have hcross : (z 0 - x 0) * x 0 + (z 1 - x 1) * x 1 ≤
        √((z 0 - x 0) ^ 2 + (z 1 - x 1) ^ 2) * √(x 0 ^ 2 + x 1 ^ 2) := by
      rw [← Real.sqrt_mul (by positivity)]
      exact Real.le_sqrt_of_sq_le hcs
    have hprod : √((z 0 - x 0) ^ 2 + (z 1 - x 1) ^ 2) * √(x 0 ^ 2 + x 1 ^ 2) <
        (R₂ - R₁) * R₁ :=
      mul_lt_mul'' hr2 hr1 (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    nlinarith [hx.1, hsq_diff, hcross, hprod]
  have tShell := convex_shell_has_surface_factor_of_factor hs hrot hnull hε hshare hη hblk hmono
    hconv1 mC1 (lt_min (by positivity) (by positivity)) hball1
    hconvBig (measurableSet_shift' _ mC3) (isBounded_shift' _ bC3)
    (lt_min (by linarith) hh) hclear
  rw [convexWallArea_shift, convexWallArea_cyl hR₂ (show 0 < 3 * h by positivity),
    convexWallArea_cyl hR₁ hh] at tShell
  have tCyl2 : Tendsto (perSquare s (cyl R₂ h)) atTop (𝓝 (σ * cylWallArea R₂ h)) := by
    have h1 := cyl_has_surface_factor_of_factor hs hrot hnull hε hshare hη hblk hmono hR₂ hh
      (LinearIsometryEquiv.refl ℝ Space) 0
    have heq : ((· + (0 : Space)) '' ((LinearIsometryEquiv.refl ℝ Space) '' cyl R₂ h)) =
        cyl R₂ h := by ext x; simp
    rwa [heq] at h1
  have tDbot : Tendsto (perSquare s Dbot) atTop (𝓝 (σ * cylWallArea R₂ h)) := by
    refine tCyl2.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with t ht
    exact (perSquare_shift hs mC2 bC2 _ ht).symm
  have tDtop : Tendsto (perSquare s Dtop) atTop (𝓝 (σ * cylWallArea R₂ h)) := by
    refine tCyl2.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with t ht
    exact (perSquare_shift hs mC2 bC2 _ ht).symm
  let U : Set (Fin 2 → ℝ) := {y | R₁ ^ 2 < y 0 ^ 2 + y 1 ^ 2 ∧ y 0 ^ 2 + y 1 ^ 2 < R₂ ^ 2}
  have hUopen : IsOpen U :=
    (isOpen_lt continuous_const (((continuous_apply 0).pow 2).add ((continuous_apply 1).pow 2))).inter
      (isOpen_lt (((continuous_apply 0).pow 2).add ((continuous_apply 1).pow 2)) continuous_const)
  have hUvol : volume.real U = Real.pi * (R₂ ^ 2 - R₁ ^ 2) := by
    let D1 : Set (Fin 2 → ℝ) := {y | y 0 ^ 2 + y 1 ^ 2 < R₁ ^ 2}
    let D2 : Set (Fin 2 → ℝ) := {y | y 0 ^ 2 + y 1 ^ 2 < R₂ ^ 2}
    let C1 : Set (Fin 2 → ℝ) := {y | y 0 ^ 2 + y 1 ^ 2 = R₁ ^ 2}
    have hD1sub : D1 ⊆ D2 := fun y hy => by
      change y 0 ^ 2 + y 1 ^ 2 < R₁ ^ 2 at hy
      change y 0 ^ 2 + y 1 ^ 2 < R₂ ^ 2
      nlinarith
    have hC1sub : C1 ⊆ D2 \ D1 := fun y hy => by
      change y 0 ^ 2 + y 1 ^ 2 = R₁ ^ 2 at hy
      exact ⟨by change y 0 ^ 2 + y 1 ^ 2 < R₂ ^ 2; nlinarith,
        fun h => by change y 0 ^ 2 + y 1 ^ 2 < R₁ ^ 2 at h; linarith⟩
    have hUeq : U = (D2 \ D1) \ C1 := by
      ext y; simp only [U, D1, D2, C1, Set.mem_sdiff, mem_ofPred_eq]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨⟨h2, by linarith⟩, by linarith⟩
      · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨lt_of_le_of_ne (not_lt.mp h2) (Ne.symm h3), h1⟩
    have mD1 : MeasurableSet D1 :=
      (isOpen_lt (((continuous_apply 0).pow 2).add ((continuous_apply 1).pow 2))
        continuous_const).measurableSet
    have mC1' : MeasurableSet C1 :=
      (isClosed_eq (((continuous_apply 0).pow 2).add ((continuous_apply 1).pow 2))
        continuous_const).measurableSet
    have hD2fin : volume D2 ≠ ⊤ := by rw [volume_disk2D' hR₂.le]; exact ENNReal.ofReal_ne_top
    rw [hUeq, measureReal_sdiff hC1sub mC1'
        (measure_ne_top_of_subset Set.sdiff_subset hD2fin),
      measureReal_sdiff hD1sub mD1 hD2fin, Measure.real, Measure.real, Measure.real,
      volume_disk2D' hR₂.le, volume_disk2D' hR₁.le, volume_circle2D_zero' hR₁.le,
      ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity),
      ENNReal.toReal_zero]
    ring
  have hann_thick (y : Fin 2 → ℝ) (hy : y ∈ U) :
      ∃ r > 0, r ≤ h ∧ ∀ y' : Fin 2 → ℝ, dist y' y < r →
        R₁ ^ 2 < y' 0 ^ 2 + y' 1 ^ 2 ∧ y' 0 ^ 2 + y' 1 ^ 2 < R₂ ^ 2 := by
    obtain ⟨r, hr0, hballU⟩ := Metric.isOpen_iff.mp hUopen y hy
    exact ⟨min r h, lt_min hr0 hh, min_le_right _ _,
      fun y' hy' => hballU (Metric.mem_ball.mpr (lt_of_lt_of_le hy' (min_le_left _ _)))⟩
  have hcl_ann {Z : Set Space} (hZ : Z ⊆ {x : Space | R₁ ^ 2 ≤ x 0 ^ 2 + x 1 ^ 2 ∧
      x 0 ^ 2 + x 1 ^ 2 ≤ R₂ ^ 2}) (z : Space) (hz : z ∈ closure Z) :
      R₁ ^ 2 ≤ z 0 ^ 2 + z 1 ^ 2 ∧ z 0 ^ 2 + z 1 ^ 2 ≤ R₂ ^ 2 := by
    have hcl : IsClosed {x : Space | R₁ ^ 2 ≤ x 0 ^ 2 + x 1 ^ 2 ∧ x 0 ^ 2 + x 1 ^ 2 ≤ R₂ ^ 2} :=
      (isClosed_le continuous_const
        (((EuclideanSpace.proj (0 : Fin 3) : Space →L[ℝ] ℝ).continuous.pow 2).add
          ((EuclideanSpace.proj (1 : Fin 3) : Space →L[ℝ] ℝ).continuous.pow 2))).inter
      (isClosed_le
        (((EuclideanSpace.proj (0 : Fin 3) : Space →L[ℝ] ℝ).continuous.pow 2).add
          ((EuclideanSpace.proj (1 : Fin 3) : Space →L[ℝ] ℝ).continuous.pow 2)) continuous_const)
    exact closure_minimal hZ hcl hz
  have hnull_ann (X₁ X₂ : Set Space)
      (hsub : ∀ y : Fin 2 → ℝ,
        orthoFrame (EuclideanSpace.single 2 1) (WithLp.toLp 2 ![y 0, y 1, 0]) ∈
          closure X₁ ∩ closure X₂ →
        R₁ ^ 2 ≤ y 0 ^ 2 + y 1 ^ 2 ∧ y 0 ^ 2 + y 1 ^ 2 ≤ R₂ ^ 2) :
      volume ({y : Fin 2 → ℝ |
        orthoFrame (EuclideanSpace.single 2 1) (WithLp.toLp 2 ![y 0, y 1, 0]) ∈
          closure X₁ ∩ closure X₂} \ U) = 0 := by
    refine measure_mono_null (fun y ⟨hcl, hyU⟩ => ?_)
      (measure_union_null (volume_circle2D_zero' hR₁.le) (volume_circle2D_zero' hR₂.le))
    have ⟨hlo, hhi⟩ := hsub y hcl
    rcases eq_or_lt_of_le hlo with heq1 | hlt1
    · exact Or.inl heq1.symm
    · rcases eq_or_lt_of_le hhi with heq2 | hlt2
      · exact Or.inr heq2
      · exact False.elim (hyU ⟨hlt1, hlt2⟩)
  have hsh1 := plane_gluing_shared_tendsto hs hrot hblk
    (measurableSet_shift' _ mC2) (isBounded_shift' _ bC2)
    (mA.union (measurableSet_shift' _ mC2)) (bA.union (isBounded_shift' _ bC2))
    (v := EuclideanSpace.single 2 1) (by simp) 0
    (fun x hx => by rw [inner_eq_sum_coords]; simp; linarith [((hmem_sh R₂ h (-h) x).mp hx).2.2])
    (fun x hx => by
      rw [inner_eq_sum_coords]
      simp only [PiLp.single_apply, show (0 : Fin 3) ≠ 2 by decide,
        show (1 : Fin 3) ≠ 2 by decide, ite_false, ite_true, mul_zero, add_zero, zero_add, mul_one]
      rcases hx with hx1 | hx2
      · exact hx1.1.2.1
      · linarith [((hmem_sh R₂ h h x).mp hx2).2.1])
    hUopen
    (fun y hy => by
      obtain ⟨r, hr0, hrh, hbd⟩ := hann_thick y hy
      refine ⟨r, hr0, fun y' hy' z hz => ?_, fun y' hy' z hz => ?_⟩
      · rw [orthoFrame_single_two, hmem_sh]
        exact ⟨by simpa using (hbd y' hy').2, by simp; linarith [hz.1], by simp; linarith [hz.2]⟩
      · rw [orthoFrame_single_two]; left
        refine ⟨⟨by simpa using (hbd y' hy').2, by simpa using hz.1,
          by simp; linarith [hz.2]⟩, fun hc => ?_⟩
        have h1 := (hbd y' hy').1
        have h2 := hc.1
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h2
        linarith)
    (hnull_ann Dbot (annularCyl R₁ R₂ h ∪ Dtop) fun y ⟨hcl1, hcl2⟩ => by
      have hcl_A : closure (annularCyl R₁ R₂ h) ⊆
          {x : Space | R₁ ^ 2 ≤ x 0 ^ 2 + x 1 ^ 2 ∧ x 0 ^ 2 + x 1 ^ 2 ≤ R₂ ^ 2} :=
        closure_minimal (fun x ⟨hx2, hx1⟩ =>
          ⟨not_lt.mp fun hlt => hx1 ⟨hlt, hx2.2.1, hx2.2.2⟩, hx2.1.le⟩)
          ((isClosed_le continuous_const
            (((EuclideanSpace.proj (0 : Fin 3) : Space →L[ℝ] ℝ).continuous.pow 2).add
              ((EuclideanSpace.proj (1 : Fin 3) : Space →L[ℝ] ℝ).continuous.pow 2))).inter
          (isClosed_le
            (((EuclideanSpace.proj (0 : Fin 3) : Space →L[ℝ] ℝ).continuous.pow 2).add
              ((EuclideanSpace.proj (1 : Fin 3) : Space →L[ℝ] ℝ).continuous.pow 2))
            continuous_const))
      have hcl_top : closure Dtop ⊆ {x : Space | h ≤ x 2} :=
        closure_minimal (fun x hx => ((hmem_sh R₂ h h x).mp hx).2.1)
          (isClosed_le continuous_const (EuclideanSpace.proj (2 : Fin 3) : Space →L[ℝ] ℝ).continuous)
      rw [closure_union] at hcl2
      rcases hcl2 with hA' | hT'
      · have h1 := hcl_A hA'
        rw [orthoFrame_single_two] at h1; simpa using h1
      · have h1 := hcl_top hT'
        rw [orthoFrame_single_two] at h1
        have h1' : h ≤ 0 := by simpa using h1
        linarith)
  rw [hpart, hUvol] at hsh1
  have tMid : Tendsto (perSquare s (annularCyl R₁ R₂ h ∪ Dtop)) atTop
      (𝓝 (σ * (cylWallArea R₂ (3 * h) + cylWallArea R₁ h) - σ * cylWallArea R₂ h +
        2 * σ * (Real.pi * (R₂ ^ 2 - R₁ ^ 2)))) := by
    refine ((tShell.sub tDbot).add hsh1).congr fun t => by ring
  have hsh2 := plane_gluing_shared_tendsto hs hrot hblk mA bA
    (measurableSet_shift' _ mC2) (isBounded_shift' _ bC2)
    (v := EuclideanSpace.single 2 1) (by simp) h
    (fun x hx => by rw [inner_eq_sum_coords]; simpa using hx.1.2.2)
    (fun x hx => by rw [inner_eq_sum_coords]; simpa using ((hmem_sh R₂ h h x).mp hx).2.1)
    hUopen
    (fun y hy => by
      obtain ⟨r, hr0, hrh, hbd⟩ := hann_thick y hy
      refine ⟨r, hr0, fun y' hy' z hz => ?_, fun y' hy' z hz => ?_⟩
      · rw [orthoFrame_single_two]
        refine ⟨⟨by simpa using (hbd y' hy').2, by simp; linarith [hz.1],
          by simpa using hz.2⟩, fun hc => ?_⟩
        have h1 := (hbd y' hy').1
        have h2 := hc.1
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h2
        linarith
      · rw [orthoFrame_single_two, hmem_sh]
        exact ⟨by simpa using (hbd y' hy').2, by simpa using hz.1, by simp; linarith [hz.2]⟩)
    (by
      refine measure_mono_null (fun y ⟨hcl, hyU⟩ => ?_)
        (measure_union_null (volume_circle2D_zero' hR₁.le) (volume_circle2D_zero' hR₂.le))
      have h1 := hcl_ann (Z := annularCyl R₁ R₂ h) (fun x hx =>
        ⟨not_lt.mp fun hlt => hx.2 ⟨hlt, hx.1.2.1, hx.1.2.2⟩, hx.1.1.le⟩) _ hcl.1
      rw [orthoFrame_single_two] at h1
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h1
      rcases eq_or_lt_of_le h1.1 with heq1 | hlt1
      · exact Or.inl heq1.symm
      · rcases eq_or_lt_of_le h1.2 with heq2 | hlt2
        · exact Or.inr heq2
        · exact False.elim (hyU ⟨hlt1, hlt2⟩))
  rw [hUvol] at hsh2
  have tFinal : Tendsto (perSquare s (annularCyl R₁ R₂ h)) atTop
      (𝓝 ((σ * (cylWallArea R₂ (3 * h) + cylWallArea R₁ h) - σ * cylWallArea R₂ h +
        2 * σ * (Real.pi * (R₂ ^ 2 - R₁ ^ 2))) - σ * cylWallArea R₂ h +
        2 * σ * (Real.pi * (R₂ ^ 2 - R₁ ^ 2)))) := by
    refine ((tMid.sub tDtop).add hsh2).congr fun t => by ring
  refine tFinal.trans_eq ?_
  rw [cylWallArea, cylWallArea, cylWallArea, annularCylWallArea]
  ring

theorem spool_has_surface_factor_of_factor {s : Set Space → ℝ} {ε σ : ℝ} {η : ℝ → ℝ}
    (hs : IsRegionEntropy s) (hrot : RotationInvariant s) (hnull : NullInsensitive s)
    (hε : 0 < ε) (hshare : ShareFadesAcross s ε η) (hη : Tendsto η atTop (𝓝 0))
    (hblk : HasBlockSurfaceFactor s σ) (hmono : ConvexMonotone s)
    {R₁ h₁ R₂ h₂ : ℝ} (hR₁ : 0 < R₁) (hR : R₁ < R₂) (hh₁ : 0 < h₁) (hh₂ : 0 < h₂)
    (Q : Space ≃ₗᵢ[ℝ] Space) (v : Space) :
    Tendsto (perSquare s ((· + v) '' (Q '' spool R₁ h₁ R₂ h₂))) atTop
      (𝓝 (σ * spoolWallArea R₁ h₁ R₂ h₂)) := by
  have hR₂ : 0 < R₂ := lt_trans hR₁ hR
  obtain ⟨-, mC1, bC1, -⟩ := cyl_props hR₁ hh₁
  obtain ⟨-, mC2, bC2, -⟩ := cyl_props hR₂ hh₂
  let mid : Set Space := (· + EuclideanSpace.single 2 h₂) '' cyl R₁ h₁
  let top : Set Space := (· + EuclideanSpace.single 2 (h₂ + h₁)) '' cyl R₂ h₂
  have mMid : MeasurableSet mid := measurableSet_shift' _ mC1
  have bMid : Bornology.IsBounded mid := isBounded_shift' _ bC1
  have mTop : MeasurableSet top := measurableSet_shift' _ mC2
  have bTop : Bornology.IsBounded top := isBounded_shift' _ bC2
  have mSp : MeasurableSet (spool R₁ h₁ R₂ h₂) := (mC2.union mMid).union mTop
  have bSp : Bornology.IsBounded (spool R₁ h₁ R₂ h₂) := (bC2.union bMid).union bTop
  suffices hgoal : Tendsto (perSquare s (spool R₁ h₁ R₂ h₂)) atTop
      (𝓝 (σ * spoolWallArea R₁ h₁ R₂ h₂)) by
    refine hgoal.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with t ht
    exact (perSquare_shift_rot hs hrot mSp bSp Q v ht).symm
  have tCyl (R H : ℝ) (hR0 : 0 < R) (hH0 : 0 < H) :
      Tendsto (perSquare s (cyl R H)) atTop (𝓝 (σ * cylWallArea R H)) := by
    have h1 := cyl_has_surface_factor_of_factor hs hrot hnull hε hshare hη hblk hmono hR0 hH0
      (LinearIsometryEquiv.refl ℝ Space) 0
    have heq : ((· + (0 : Space)) '' ((LinearIsometryEquiv.refl ℝ Space) '' cyl R H)) = cyl R H := by
      ext x; simp
    rwa [heq] at h1
  have tBot := tCyl R₂ h₂ hR₂ hh₂
  have tMid : Tendsto (perSquare s mid) atTop (𝓝 (σ * cylWallArea R₁ h₁)) := by
    refine (tCyl R₁ h₁ hR₁ hh₁).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with t ht
    exact (perSquare_shift hs mC1 bC1 _ ht).symm
  have tTop : Tendsto (perSquare s top) atTop (𝓝 (σ * cylWallArea R₂ h₂)) := by
    refine tBot.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with t ht
    exact (perSquare_shift hs mC2 bC2 _ ht).symm
  have hmem_sh (r H z₀ : ℝ) (x : Space) :
      x ∈ (· + EuclideanSpace.single 2 z₀) '' cyl r H ↔
        x 0 ^ 2 + x 1 ^ 2 < r ^ 2 ∧ z₀ ≤ x 2 ∧ x 2 < z₀ + H := by
    constructor
    · rintro ⟨y, ⟨hy1, hy2, hy3⟩, rfl⟩
      simp only [PiLp.add_apply, PiLp.single_apply, show (0 : Fin 3) ≠ 2 by decide,
        show (1 : Fin 3) ≠ 2 by decide, ite_false, ite_true, add_zero]
      exact ⟨hy1, by linarith, by linarith⟩
    · rintro ⟨h1, h2, h3⟩
      refine ⟨x - EuclideanSpace.single 2 z₀, ⟨?_, ?_, ?_⟩, sub_add_cancel _ _⟩
      · simp only [PiLp.sub_apply, PiLp.single_apply, show (0 : Fin 3) ≠ 2 by decide,
          show (1 : Fin 3) ≠ 2 by decide, ite_false, sub_zero]; exact h1
      · simp only [PiLp.sub_apply, PiLp.single_apply, ite_true]; linarith
      · simp only [PiLp.sub_apply, PiLp.single_apply, ite_true]; linarith
  let U : Set (Fin 2 → ℝ) := {y | y 0 ^ 2 + y 1 ^ 2 < R₁ ^ 2}
  have hUopen : IsOpen U :=
    isOpen_lt (((continuous_apply 0).pow 2).add ((continuous_apply 1).pow 2)) continuous_const
  have hUvol : volume.real U = Real.pi * R₁ ^ 2 := by
    rw [Measure.real, volume_disk2D' hR₁.le, ENNReal.toReal_ofReal (by positivity)]
  have hdisk_r (y : Fin 2 → ℝ) (hy : y ∈ U) :
      ∃ r > 0, r ≤ min h₁ h₂ ∧ ∀ y' : Fin 2 → ℝ, dist y' y < r → y' 0 ^ 2 + y' 1 ^ 2 < R₁ ^ 2 := by
    obtain ⟨r, hr0, hballU⟩ := Metric.isOpen_iff.mp hUopen y hy
    exact ⟨min r (min h₁ h₂), lt_min hr0 (lt_min hh₁ hh₂), min_le_right _ _,
      fun y' hy' => hballU (Metric.mem_ball.mpr (lt_of_lt_of_le hy' (min_le_left _ _)))⟩
  have hcl_mid : closure mid ⊆ {x : Space | x 0 ^ 2 + x 1 ^ 2 ≤ R₁ ^ 2} :=
    closure_minimal (fun x hx => ((hmem_sh R₁ h₁ h₂ x).mp hx).1.le)
      (isClosed_le (((EuclideanSpace.proj (0 : Fin 3) : Space →L[ℝ] ℝ).continuous.pow 2).add
        ((EuclideanSpace.proj (1 : Fin 3) : Space →L[ℝ] ℝ).continuous.pow 2)) continuous_const)
  have hglue1 := plane_gluing_has_surface_factor hs hrot hblk mC2 bC2 mMid bMid
    (v := EuclideanSpace.single 2 1) (by simp) h₂
    (fun x hx => by rw [inner_eq_sum_coords]; simpa using hx.2.2)
    (fun x hx => by rw [inner_eq_sum_coords]; simpa using ((hmem_sh R₁ h₁ h₂ x).mp hx).2.1)
    hUopen
    (fun y hy => by
      obtain ⟨r, hr0, hrh, hbd⟩ := hdisk_r y hy
      have hr1 : r ≤ h₁ := hrh.trans (min_le_left _ _)
      have hr2 : r ≤ h₂ := hrh.trans (min_le_right _ _)
      refine ⟨r, hr0, fun y' hy' z hz => ?_, fun y' hy' z hz => ?_⟩
      · rw [orthoFrame_single_two]
        have h1 := hbd y' hy'
        exact ⟨by simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; nlinarith,
          by simp; linarith [hz.1], by simpa using hz.2⟩
      · rw [orthoFrame_single_two, hmem_sh]
        exact ⟨by simpa using hbd y' hy', by simpa using hz.1, by simp; linarith [hz.2]⟩)
    (by
      refine measure_mono_null (fun y ⟨hcl, hyU⟩ => ?_) (volume_circle2D_zero' hR₁.le)
      have h1 := hcl_mid hcl.2
      rw [orthoFrame_single_two] at h1
      have hle : y 0 ^ 2 + y 1 ^ 2 ≤ R₁ ^ 2 := by simpa using h1
      exact le_antisymm hle (not_lt.mp hyU))
    tBot tMid
  have hglue2 := plane_gluing_has_surface_factor hs hrot hblk (mC2.union mMid) (bC2.union bMid)
    mTop bTop (v := EuclideanSpace.single 2 1) (by simp) (h₂ + h₁)
    (fun x hx => by
      rw [inner_eq_sum_coords]
      simp only [PiLp.single_apply, show (0 : Fin 3) ≠ 2 by decide,
        show (1 : Fin 3) ≠ 2 by decide, ite_false, ite_true, mul_zero, add_zero, zero_add, mul_one]
      rcases hx with hx1 | hx2
      · linarith [hx1.2.2]
      · exact ((hmem_sh R₁ h₁ h₂ x).mp hx2).2.2)
    (fun x hx => by
      rw [inner_eq_sum_coords]; simpa using ((hmem_sh R₂ h₂ (h₂ + h₁) x).mp hx).2.1)
    hUopen
    (fun y hy => by
      obtain ⟨r, hr0, hrh, hbd⟩ := hdisk_r y hy
      have hr1 : r ≤ h₁ := hrh.trans (min_le_left _ _)
      have hr2 : r ≤ h₂ := hrh.trans (min_le_right _ _)
      refine ⟨r, hr0, fun y' hy' z hz => ?_, fun y' hy' z hz => ?_⟩
      · rw [orthoFrame_single_two]; right; rw [hmem_sh]
        exact ⟨by simpa using hbd y' hy', by simp; linarith [hz.1], by simpa using hz.2⟩
      · rw [orthoFrame_single_two, hmem_sh]
        have h1 := hbd y' hy'
        exact ⟨by simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; nlinarith,
          by simpa using hz.1, by simp; linarith [hz.2]⟩)
    (by
      refine measure_mono_null (fun y ⟨hcl, hyU⟩ => ?_) (volume_circle2D_zero' hR₁.le)
      have hcl_bot : closure (cyl R₂ h₂) ⊆ {x : Space | x 2 ≤ h₂} :=
        closure_minimal (fun x hx => hx.2.2.le)
          (isClosed_le (EuclideanSpace.proj (2 : Fin 3) : Space →L[ℝ] ℝ).continuous continuous_const)
      have h1 := hcl.1
      rw [closure_union] at h1
      rcases h1 with hB | hM
      · have h2 := hcl_bot hB
        rw [orthoFrame_single_two] at h2
        have h2' : h₂ + h₁ ≤ h₂ := by simpa using h2
        linarith
      · have h2 := hcl_mid hM
        rw [orthoFrame_single_two] at h2
        have hle : y 0 ^ 2 + y 1 ^ 2 ≤ R₁ ^ 2 := by simpa using h2
        exact le_antisymm hle (not_lt.mp hyU))
    hglue1 tTop
  refine hglue2.trans_eq ?_
  rw [hUvol, cylWallArea, cylWallArea, spoolWallArea]
  ring

theorem nestedBallInShell_has_surface_factor_of_factor {s : Set Space → ℝ} {ε σ : ℝ} {η : ℝ → ℝ}
    (hs : IsRegionEntropy s) (hrot : RotationInvariant s) (hnull : NullInsensitive s)
    (hε : 0 < ε) (hshare : ShareFadesAcross s ε η) (hη : Tendsto η atTop (𝓝 0))
    (hblk : HasBlockSurfaceFactor s σ) (hmono : ConvexMonotone s)
    {R₀ R₁ R₂ : ℝ} (hR₀ : 0 < R₀) (h01 : R₀ < R₁) (h12 : R₁ < R₂) (v : Space) :
    Tendsto (perSquare s ((· + v) '' nestedBallInShell R₀ R₁ R₂)) atTop
      (𝓝 (σ * nestedBallInShellWallArea R₀ R₁ R₂)) := by
  have hR₁ : 0 < R₁ := lt_trans hR₀ h01
  have mSh : MeasurableSet (sphericalShell R₁ R₂) :=
    Metric.isOpen_ball.measurableSet.diff Metric.isOpen_ball.measurableSet
  have bSh : Bornology.IsBounded (sphericalShell R₁ R₂) :=
    Metric.isBounded_ball.subset Set.sdiff_subset
  have mN : MeasurableSet (nestedBallInShell R₀ R₁ R₂) :=
    Metric.isOpen_ball.measurableSet.union mSh
  have bN : Bornology.IsBounded (nestedBallInShell R₀ R₁ R₂) :=
    Metric.isBounded_ball.union bSh
  suffices hgoal : Tendsto (perSquare s (nestedBallInShell R₀ R₁ R₂)) atTop
      (𝓝 (σ * nestedBallInShellWallArea R₀ R₁ R₂)) by
    refine hgoal.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with t ht
    exact (perSquare_shift hs mN bN v ht).symm
  have t0 := ball_has_surface_factor_of_factor hs hrot hnull hε hshare hη hblk hmono hR₀ (0 : Space)
  have t1 := sphericalShell_has_surface_factor_of_factor hs hrot hnull hε hshare hη hblk hmono
    hR₁ (0 : Space) (0 : Space) (by simpa using h12)
  have hsep : ∀ x ∈ Metric.ball (0 : Space) R₀, ∀ y ∈ sphericalShell R₁ R₂,
      R₁ - R₀ ≤ ‖x - y‖ := by
    intro x hx y hy
    rw [Metric.mem_ball, dist_zero_right] at hx
    have hy1 : R₁ ≤ ‖y‖ := by
      have hnot := hy.2
      rw [Metric.mem_ball, dist_zero_right] at hnot
      exact not_lt.mp hnot
    have htri : ‖y‖ ≤ ‖x‖ + ‖x - y‖ := by
      calc ‖y‖ = ‖x - (x - y)‖ := by congr 1; abel
        _ ≤ ‖x‖ + ‖x - y‖ := norm_sub_le _ _
    linarith
  have hu := separated_union_has_surface_factor hs hblk Metric.isOpen_ball.measurableSet
    Metric.isBounded_ball mSh bSh (by linarith : 0 < R₁ - R₀) hsep t0 t1
  refine hu.trans_eq ?_
  rw [sphericalShellWallArea, nestedBallInShellWallArea]
  ring

private theorem sameInAllDirections_of_rot {s : Set Space → ℝ}
    (hrot : RotationInvariant s) : SameInAllDirections s := by
  intro L σ
  let P : Space ≃ₗᵢ[ℝ] Space :=
    { toFun := fun x => WithLp.toLp 2 (x ∘ σ)
      invFun := fun x => WithLp.toLp 2 (x ∘ σ.symm)
      left_inv := fun x => by ext j; simp
      right_inv := fun x => by ext j; simp
      map_add' := fun _ _ => by ext j; rfl
      map_smul' := fun _ _ => by ext j; rfl
      norm_map' := fun x => by
        change ‖(WithLp.toLp 2 (x ∘ σ) : Space)‖ = ‖x‖
        refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
        exact Equiv.sum_comp σ fun j => ‖x j‖ ^ 2 }
  have hbox : box (L ∘ σ) = P '' box L := by
    ext x
    constructor
    · intro hx
      refine ⟨WithLp.toLp 2 (x ∘ σ.symm), fun j => ?_, ?_⟩
      · have hj := hx (σ.symm j)
        simpa [box, cuboid] using hj
      · ext j; simp [P]
    · rintro ⟨y, hy, rfl⟩ j
      exact hy (σ j)
  rw [hbox]
  exact hrot P (box L) (measurableSet_cuboid 0 L) (isBounded_cuboid 0 L)

theorem entropy_has_smoothAndNonConvex_factor {S : Set (Fin 4 → ℝ) → ℝ≥0∞} {ε : ℝ}
    {S₀ : ℝ≥0∞} {η : ℝ → ℝ} (hε : 0 < ε) (hS₀ : S₀ ≠ ⊤)
    (hcell : ∀ Γ, IsCellEntropyUpTo S ε S₀ Γ) (hreg : IsRegionEntropy (atRest S))
    (hrot : RotationInvariant (atRest S)) (hnull : NullInsensitive (atRest S))
    (hshare : ShareFadesAcross (atRest S) ε η) (hη : Tendsto η atTop (𝓝 0))
    (hmono : ConvexMonotone (atRest S)) :
    ∃ σ, 0 ≤ σ ∧ HasBlockSurfaceFactor (atRest S) σ ∧
      (0 < σ ↔ ∃ X ∈ blocks, 0 < atRest S X) ∧
      (∀ {K : Set Space}, Convex ℝ K → MeasurableSet K → Bornology.IsBounded K →
        (∃ (x₀ : Space) (r : ℝ), 0 < r ∧ Metric.ball x₀ r ⊆ K) →
        Tendsto (perSquare (atRest S) K) atTop (𝓝 (σ * convexWallArea K))) ∧
      (∀ {R h : ℝ}, 0 < R → 0 < h → ∀ (Q : Space ≃ₗᵢ[ℝ] Space) (v : Space),
        Tendsto (perSquare (atRest S) ((· + v) '' (Q '' capsule R h))) atTop
          (𝓝 (σ * capsuleWallArea R h))) ∧
      (∀ {K₁ K₂ : Set Space}, Convex ℝ K₁ → MeasurableSet K₁ →
        (∃ (x₁ : Space) (r₁ : ℝ), 0 < r₁ ∧ Metric.ball x₁ r₁ ⊆ K₁) →
        Convex ℝ K₂ → MeasurableSet K₂ → Bornology.IsBounded K₂ →
        (∃ δ > 0, ∀ x ∈ K₁, Metric.ball x δ ⊆ K₂) →
        Tendsto (perSquare (atRest S) (K₂ \ K₁)) atTop
          (𝓝 (σ * (convexWallArea K₂ + convexWallArea K₁)))) ∧
      (∀ {R₁ R₂ : ℝ}, 0 < R₁ → ∀ (v₁ v₂ : Space), ‖v₁ - v₂‖ + R₁ < R₂ →
        Tendsto (perSquare (atRest S) (Metric.ball v₂ R₂ \ Metric.ball v₁ R₁)) atTop
          (𝓝 (σ * sphericalShellWallArea R₁ R₂))) ∧
      (∀ {R₁ R₂ h : ℝ}, 0 < R₁ → R₁ < R₂ → 0 < h → ∀ (Q : Space ≃ₗᵢ[ℝ] Space) (v : Space),
        Tendsto (perSquare (atRest S) ((· + v) '' (Q '' annularCyl R₁ R₂ h))) atTop
          (𝓝 (σ * annularCylWallArea R₁ R₂ h))) ∧
      (∀ {R₁ h₁ R₂ h₂ : ℝ}, 0 < R₁ → R₁ < R₂ → 0 < h₁ → 0 < h₂ →
        ∀ (Q : Space ≃ₗᵢ[ℝ] Space) (v : Space),
          Tendsto (perSquare (atRest S) ((· + v) '' (Q '' spool R₁ h₁ R₂ h₂))) atTop
            (𝓝 (σ * spoolWallArea R₁ h₁ R₂ h₂))) ∧
      (∀ {R₀ R₁ R₂ : ℝ}, 0 < R₀ → R₀ < R₁ → R₁ < R₂ → ∀ (v : Space),
        Tendsto (perSquare (atRest S) ((· + v) '' nestedBallInShell R₀ R₁ R₂)) atTop
          (𝓝 (σ * nestedBallInShellWallArea R₀ R₁ R₂))) ∧
      (∀ {n : ℕ} (K : Fin n → Set Space),
        (∀ i, Convex ℝ (K i) ∧ MeasurableSet (K i) ∧ Bornology.IsBounded (K i) ∧
          ∃ (x₀ : Space) (r : ℝ), 0 < r ∧ Metric.ball x₀ r ⊆ K i) →
        (∀ i j : Fin n, i ≠ j → ∃ δ > 0, ∀ x ∈ K i, ∀ y ∈ K j, δ ≤ ‖x - y‖) →
        Tendsto (perSquare (atRest S) (⋃ i : Fin n, K i)) atTop
          (𝓝 (σ * ∑ i : Fin n, convexWallArea (K i)))) := by
  have hturn := sameInAllDirections_of_rot hrot
  obtain ⟨σ, hσ0, -, hblk, hpos⟩ :=
    entropy_has_block_factor hε hS₀ hcell hreg.toIsBlockEntropy hshare hη hturn
  refine ⟨σ, hσ0, hblk, hpos, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro K hconv mK bK ⟨x₀, r, hr, hball⟩
    exact convexBody_has_surface_factor_of_factor hreg hrot hnull hε hshare hη hblk hmono
      hconv mK bK hr hball
  · exact fun hR hh Q v =>
      capsule_has_surface_factor_of_factor hreg hrot hnull hε hshare hη hblk hmono hR hh Q v
  · rintro K₁ K₂ hconv₁ mK₁ ⟨x₁, r₁, hr₁, hball₁⟩ hconv₂ mK₂ bK₂ ⟨δ, hδ, hclear⟩
    exact convex_shell_has_surface_factor_of_factor hreg hrot hnull hε hshare hη hblk hmono
      hconv₁ mK₁ hr₁ hball₁ hconv₂ mK₂ bK₂ hδ hclear
  · exact fun hR₁ v₁ v₂ hfit =>
      sphericalShell_has_surface_factor_of_factor hreg hrot hnull hε hshare hη hblk hmono
        hR₁ v₁ v₂ hfit
  · exact fun hR₁ hR hh Q v =>
      annularCyl_has_surface_factor_of_factor hreg hrot hnull hε hshare hη hblk hmono
        hR₁ hR hh Q v
  · exact fun hR₁ hR hh₁ hh₂ Q v =>
      spool_has_surface_factor_of_factor hreg hrot hnull hε hshare hη hblk hmono
        hR₁ hR hh₁ hh₂ Q v
  · exact fun hR₀ h01 h12 v =>
      nestedBallInShell_has_surface_factor_of_factor hreg hrot hnull hε hshare hη hblk hmono
        hR₀ h01 h12 v
  · intro n K hK hsep
    have hu : (⋃ i : Fin n, K i) = ⋃ i ∈ (Finset.univ : Finset (Fin n)), K i := by simp
    rw [hu]
    have h1 := finset_separated_union_has_surface_factor hreg hblk Finset.univ K
      (fun i => σ * convexWallArea (K i))
      (fun i _ => (hK i).2.1) (fun i _ => (hK i).2.2.1)
      (fun i _ j _ hij => hsep i j hij)
      (fun i _ => by
        obtain ⟨x₀, r, hr, hball⟩ := (hK i).2.2.2
        exact convexBody_has_surface_factor_of_factor hreg hrot hnull hε hshare hη hblk hmono
          (hK i).1 (hK i).2.1 (hK i).2.2.1 hr hball)
    simpa only [Finset.mul_sum] using h1

theorem isotropic_witness_smooth_and_nonconvex {ε : ℝ} (hε : 0 < ε) :
    ∃ σ : ℝ, 0 < σ ∧
      HasBlockSurfaceFactor (atRest (repairedIso ε)) σ ∧
      Tendsto (perSquare (atRest (repairedIso ε)) (ellipsoid 1 2 3)) atTop
        (𝓝 (σ * convexWallArea (ellipsoid 1 2 3))) ∧
      Tendsto (perSquare (atRest (repairedIso ε)) (capsule 1 2)) atTop
        (𝓝 (σ * capsuleWallArea 1 2)) ∧
      Tendsto (perSquare (atRest (repairedIso ε)) (sphericalShell 1 2)) atTop
        (𝓝 (σ * sphericalShellWallArea 1 2)) ∧
      Tendsto (perSquare (atRest (repairedIso ε)) (annularCyl 1 2 3)) atTop
        (𝓝 (σ * annularCylWallArea 1 2 3)) ∧
      Tendsto (perSquare (atRest (repairedIso ε)) (spool 1 2 3 1)) atTop
        (𝓝 (σ * spoolWallArea 1 2 3 1)) ∧
      Tendsto (perSquare (atRest (repairedIso ε)) (nestedBallInShell 1 2 3)) atTop
        (𝓝 (σ * nestedBallInShellWallArea 1 2 3)) := by
  obtain ⟨S₀, hS₀, hcell, hreg, hrot, hnull, hshare, hmono, X, hXblk, hXpos⟩ :=
    isotropic_witness_meets_all_convex hε
  obtain ⟨σ, -, hblk, hpos, -, hcap, -, hsph, hann, hspool, hnest, -⟩ :=
    entropy_has_smoothAndNonConvex_factor hε hS₀ hcell hreg hrot hnull hshare
      tendsto_const_nhds hmono
  have htriv (Z : Set Space) :
      ((· + (0 : Space)) '' ((LinearIsometryEquiv.refl ℝ Space) '' Z)) = Z := by
    ext x; simp
  have htriv0 (Z : Set Space) : ((· + (0 : Space)) '' Z) = Z := by ext x; simp
  refine ⟨σ, hpos.mpr ⟨X, hXblk, hXpos⟩, hblk, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h1 := ellipsoid_has_surface_factor_of_factor hreg hrot hnull hε hshare
      tendsto_const_nhds hblk hmono (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) < 2)
      (by norm_num : (0 : ℝ) < 3) (LinearIsometryEquiv.refl ℝ Space) 0
    rwa [htriv] at h1
  · have h1 := hcap (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) < 2)
      (LinearIsometryEquiv.refl ℝ Space) 0
    rwa [htriv] at h1
  · exact hsph (R₁ := 1) (R₂ := 2) (by norm_num) (0 : Space) (0 : Space)
      (by simp only [sub_self, norm_zero, zero_add]; norm_num)
  · have h1 := hann (by norm_num : (0 : ℝ) < 1) (by norm_num : (1 : ℝ) < 2)
      (by norm_num : (0 : ℝ) < 3) (LinearIsometryEquiv.refl ℝ Space) 0
    rwa [htriv] at h1
  · have h1 := hspool (by norm_num : (0 : ℝ) < 1) (by norm_num : (1 : ℝ) < 3)
      (by norm_num : (0 : ℝ) < 2) (by norm_num : (0 : ℝ) < 1)
      (LinearIsometryEquiv.refl ℝ Space) 0
    rwa [htriv] at h1
  · have h1 := hnest (by norm_num : (0 : ℝ) < 1) (by norm_num : (1 : ℝ) < 2)
      (by norm_num : (2 : ℝ) < 3) (0 : Space)
    rwa [htriv0] at h1

private theorem symmDiff_sub_of_sameObservers {ε : ℝ} {X Y : Set Space} {R : Set (Fin 4 → ℝ)}
    (h : SameObservers (slice 0 X) (slice 0 Y ∪ R)) {a : Space} (ha : ‖a‖ ≤ ε) :
    symmDiff X ((· + a) '' X) ⊆
      symmDiff Y ((· + a) '' Y) ∪ (near ε R ∪ (· + a) '' near ε R) := by
  have hYX := subset_of_sameObservers h
  rintro z (⟨hz, hz'⟩ | ⟨⟨w, hw, rfl⟩, hz⟩)
  · have h1' : z - a ∉ X := fun h1' => hz' ⟨z - a, h1', sub_add_cancel z a⟩
    by_cases hzY : z ∈ Y
    · refine Or.inl (Or.inl ⟨hzY, ?_⟩)
      rintro ⟨w, hw, rfl⟩; exact h1' (by simpa using hYX hw)
    · exact Or.inr (Or.inl (mem_near h hz hzY h1' (by simpa using ha)))
  · by_cases hwY : w ∈ Y
    · exact Or.inl (Or.inr ⟨⟨w, hwY, rfl⟩, fun h1' => hz (hYX h1')⟩)
    · exact Or.inr (Or.inr ⟨w, mem_near h hw hwY hz (by simpa using ha), rfl⟩)

private theorem atRest_repairedAxisRegion_gen {ε : ℝ} (hε : 0 < ε) {X : Set Space}
    (mX : MeasurableSet X) (bX : Bornology.IsBounded X) :
    atRest (repairedAxisRegion ε) X = neighbourPairs ε X := by
  have h0 : 0 ≤ neighbourPairs ε X := Finset.sum_nonneg fun _ _ => measureReal_nonneg
  have hle : repairedAxisRegion ε (slice 0 X) = ENNReal.ofReal (neighbourPairs ε X) := by
    refine le_antisymm ?_ (le_iInf₂ fun p hp => ?_)
    · refine (iInf₂_le (f := fun (p : Set Space × Set (Fin 4 → ℝ)) _ =>
          ENNReal.ofReal (neighbourPairs ε p.1) + 6 * volume (near ε p.2))
        (X, ∅) ⟨mX, bX, fun e w _ => by simp⟩).trans_eq ?_
      simp [near]
    · have hnn (W : Set Space) (i : Fin 3) : 0 ≤ cutPairs (EuclideanSpace.single i ε) W :=
        measureReal_nonneg
      rw [neighbourPairs, neighbourPairs, ENNReal.ofReal_sum_of_nonneg fun i _ => hnn _ i,
        ENNReal.ofReal_sum_of_nonneg fun i _ => hnn _ i]
      have hcut (i : Fin 3) : ENNReal.ofReal (cutPairs (EuclideanSpace.single i ε) X) ≤
          ENNReal.ofReal (cutPairs (EuclideanSpace.single i ε) p.1) + 2 * volume (near ε p.2) := by
        have hof (W : Set Space) (bW : Bornology.IsBounded W) :
            ENNReal.ofReal (cutPairs (EuclideanSpace.single i ε) W) =
              volume (symmDiff W ((· + (EuclideanSpace.single i ε : Space)) '' W)) :=
          ofReal_measureReal (measure_ne_top_of_subset symmDiff_subset_union
            (bW.union (isBounded_shift' _ bW)).measure_lt_top.ne)
        rw [hof _ bX, hof _ hp.2.1]
        have hnorm : ‖(EuclideanSpace.single i ε : Space)‖ ≤ ε := by
          simp [Real.norm_eq_abs, abs_of_pos hε]
        have hsub := symmDiff_sub_of_sameObservers hp.2.2 hnorm
        refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
        gcongr
        refine (measure_union_le _ _).trans_eq ?_
        rw [image_add_right, measure_preimage_add_right, two_mul]
      refine (Finset.sum_le_sum fun i _ => hcut i).trans_eq ?_
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, ← mul_assoc]
      norm_num
  rw [atRest, hle, ENNReal.toReal_ofReal h0]

theorem axis_rules_fail_on_nonconvex_shells {ε R₁ R₂ h : ℝ} (hε : 0 < ε) (hR₁ : 0 < R₁)
    (hR : R₁ < R₂) (hh : 0 < h) :
    ∃ S₀ : ℝ≥0∞, S₀ ≠ ⊤ ∧
      (∀ Γ, IsCellEntropyUpTo (repairedAxisRegion ε) ε S₀ Γ) ∧
      IsRegionEntropy (atRest (repairedAxisRegion ε)) ∧
      NullInsensitive (atRest (repairedAxisRegion ε)) ∧
      ShareFadesAcross (atRest (repairedAxisRegion ε)) ε 0 ∧
      SameInAllDirections (atRest (repairedAxisRegion ε)) ∧
      ConvexMonotone (atRest (repairedAxisRegion ε)) ∧
      HasBlockSurfaceFactor (atRest (repairedAxisRegion ε)) ε ∧
      ¬ RotationInvariant (atRest (repairedAxisRegion ε)) ∧
      Tendsto (perSquare (atRest (repairedAxisRegion ε)) (sphericalShell R₁ R₂)) atTop
        (𝓝 (6 * Real.pi * (R₂ ^ 2 + R₁ ^ 2) * ε)) ∧
      ε * sphericalShellWallArea R₁ R₂ < 6 * Real.pi * (R₂ ^ 2 + R₁ ^ 2) * ε ∧
      Tendsto (perSquare (atRest (repairedAxisRegion ε)) (annularCyl R₁ R₂ h)) atTop
        (𝓝 ((2 * Real.pi * (R₂ ^ 2 - R₁ ^ 2) + 8 * (R₂ + R₁) * h) * ε)) ∧
      ε * annularCylWallArea R₁ R₂ h <
        (2 * Real.pi * (R₂ ^ 2 - R₁ ^ 2) + 8 * (R₂ + R₁) * h) * ε := by
  have hR₂ : 0 < R₂ := lt_trans hR₁ hR
  obtain ⟨S₀, hS₀, hcell, hreg, hnull, hshare, hturn, hmono, hblk, hnotrot,
    htenCyl1, -, htenBall1, -⟩ := axis_rules_fail_on_round_bodies hε hR₁ hh
  obtain ⟨-, -, -, -, -, -, -, -, -, -, htenCyl2, -, htenBall2, -⟩ :=
    axis_rules_fail_on_round_bodies hε hR₂ hh
  obtain ⟨-, mC1, bC1, -⟩ := cyl_props hR₁ hh
  obtain ⟨-, mC2, bC2, -⟩ := cyl_props hR₂ hh
  have hat {X : Set Space} (mX : MeasurableSet X) (bX : Bornology.IsBounded X) :=
    atRest_repairedAxisRegion_gen hε mX bX
  have hgrown_ball (R t : ℝ) (ht : 0 < t) :
      grown t (Metric.ball (0 : Space) R) = Metric.ball (0 : Space) (t * R) := by
    ext x
    simp only [grown, mem_image, Metric.mem_ball, dist_zero_right]
    constructor
    · rintro ⟨y, hy, rfl⟩
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht]
      exact mul_lt_mul_of_pos_left hy ht
    · intro hx
      refine ⟨t⁻¹ • x, ?_, smul_inv_smul₀ ht.ne' x⟩
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ht)]
      have h1 := mul_lt_mul_of_pos_left hx (inv_pos.mpr ht)
      rwa [← mul_assoc, inv_mul_cancel₀ ht.ne', one_mul] at h1
  have hgrown_cyl (R H t : ℝ) (ht : 0 < t) :
      grown t (cyl R H) = cyl (t * R) (t * H) := by
    ext x
    simp only [grown, cyl, mem_image, mem_ofPred_eq]
    constructor
    · rintro ⟨y, ⟨h1, h2, h3⟩, rfl⟩
      simp only [PiLp.smul_apply, smul_eq_mul]
      exact ⟨by nlinarith [sq_pos_of_pos ht], mul_nonneg ht.le h2, mul_lt_mul_of_pos_left h3 ht⟩
    · rintro ⟨h1, h2, h3⟩
      refine ⟨t⁻¹ • x, ⟨?_, ?_, ?_⟩, smul_inv_smul₀ ht.ne' x⟩
      · simp only [PiLp.smul_apply, smul_eq_mul]
        have hts : 0 < (t⁻¹) ^ 2 := sq_pos_of_pos (inv_pos.mpr ht)
        have hmul := mul_lt_mul_of_pos_left h1 hts
        have hL : (t⁻¹) ^ 2 * (x 0 ^ 2 + x 1 ^ 2) = (t⁻¹ * x 0) ^ 2 + (t⁻¹ * x 1) ^ 2 := by ring
        have hR' : (t⁻¹) ^ 2 * (t * R) ^ 2 = R ^ 2 := by field_simp [ht.ne']
        linarith
      · simp only [PiLp.smul_apply, smul_eq_mul]; exact mul_nonneg (inv_nonneg.mpr ht.le) h2
      · simp only [PiLp.smul_apply, smul_eq_mul]
        have h1 := mul_lt_mul_of_pos_left h3 (inv_pos.mpr ht)
        rwa [← mul_assoc, inv_mul_cancel₀ ht.ne', one_mul] at h1
  have hcut_diff {A B : Set Space} {a : Space} (mA : MeasurableSet A) (bA : Bornology.IsBounded A)
      (mB : MeasurableSet B) (bB : Bornology.IsBounded B)
      (hin : ∀ x, x ∈ A ∨ x ∈ (· + a) '' A → x ∈ B ∧ x ∈ (· + a) '' B) :
      cutPairs a (B \ A) = cutPairs a B + cutPairs a A := by
    let sh (Z : Set Space) := (· + a) '' Z
    have hdisj : Disjoint (symmDiff B (sh B)) (symmDiff A (sh A)) :=
      Set.disjoint_left.mpr fun x hxB hxA => by
        have h1 : x ∈ A ∨ x ∈ sh A := hxA.elim (fun h => Or.inl h.1) (fun h => Or.inr h.1)
        have ⟨hB1, hB2⟩ := hin x h1
        exact hxB.elim (fun h => h.2 hB2) (fun h => h.2 hB1)
    have hsd : symmDiff (B \ A) (sh (B \ A)) = symmDiff B (sh B) ∪ symmDiff A (sh A) := by
      rw [show sh (B \ A) = sh B \ sh A from image_sdiff (add_left_injective a) B A]
      ext x
      simp only [mem_symmDiff, Set.mem_sdiff, mem_union]
      by_cases h1 : x ∈ A ∨ x ∈ sh A
      · have ⟨hB1, hB2⟩ := hin x h1; tauto
      · push Not at h1; tauto
    rw [cutPairs, cutPairs, cutPairs, hsd, measureReal_union hdisj
      (mA.symmDiff (measurableSet_shift' a mA))
      (vol_ne_top ((bB.union (isBounded_shift' a bB)).subset symmDiff_subset_union))
      (vol_ne_top ((bA.union (isBounded_shift' a bA)).subset symmDiff_subset_union))]
  have htenShell : Tendsto (perSquare (atRest (repairedAxisRegion ε)) (sphericalShell R₁ R₂))
      atTop (𝓝 (6 * Real.pi * (R₂ ^ 2 + R₁ ^ 2) * ε)) := by
    have hadd : Tendsto (fun t =>
        perSquare (atRest (repairedAxisRegion ε)) (Metric.ball (0 : Space) R₂) t +
        perSquare (atRest (repairedAxisRegion ε)) (Metric.ball (0 : Space) R₁) t)
        atTop (𝓝 (6 * Real.pi * (R₂ ^ 2 + R₁ ^ 2) * ε)) := by
      refine (htenBall2.add htenBall1).trans_eq ?_; ring
    refine hadd.congr' ?_
    filter_upwards [eventually_gt_atTop (ε / (R₂ - R₁))] with t ht
    have ht0 : 0 < t := lt_trans (by positivity) ht
    have hgap : ε < t * (R₂ - R₁) := (div_lt_iff₀ (by linarith)).mp ht
    rw [perSquare, perSquare, perSquare, ← add_div, sphericalShell,
      hat (measurableSet_grown' ht0 Metric.isOpen_ball.measurableSet)
        (isBounded_grown' t Metric.isBounded_ball),
      hat (measurableSet_grown' ht0 Metric.isOpen_ball.measurableSet)
        (isBounded_grown' t Metric.isBounded_ball),
      hat (measurableSet_grown' ht0 (Metric.isOpen_ball.measurableSet.diff
        Metric.isOpen_ball.measurableSet))
        (isBounded_grown' t (Metric.isBounded_ball.subset Set.sdiff_subset)),
      grown_sdiff ht0, hgrown_ball R₂ t ht0, hgrown_ball R₁ t ht0]
    congr 1
    rw [neighbourPairs, neighbourPairs, neighbourPairs, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => (hcut_diff Metric.isOpen_ball.measurableSet
      Metric.isBounded_ball Metric.isOpen_ball.measurableSet Metric.isBounded_ball fun x hx => ?_).symm
    have hnorm : ‖(EuclideanSpace.single i ε : Space)‖ = ε := by
      simp [Real.norm_eq_abs, abs_of_pos hε]
    have hxlt : ‖x‖ < t * R₁ + ε ∧ ‖x - EuclideanSpace.single i ε‖ < t * R₁ + ε := by
      rcases hx with hx1 | ⟨y, hy1, rfl⟩
      · rw [Metric.mem_ball, dist_zero_right] at hx1
        exact ⟨by linarith, by linarith [norm_sub_le x (EuclideanSpace.single i ε)]⟩
      · rw [Metric.mem_ball, dist_zero_right] at hy1
        rw [add_sub_cancel_right]
        exact ⟨by linarith [norm_add_le y (EuclideanSpace.single i ε)], by linarith⟩
    refine ⟨?_, ⟨x - EuclideanSpace.single i ε, ?_, sub_add_cancel _ _⟩⟩
    · rw [Metric.mem_ball, dist_zero_right]; linarith
    · rw [Metric.mem_ball, dist_zero_right]; linarith
  have htenAnn : Tendsto (perSquare (atRest (repairedAxisRegion ε)) (annularCyl R₁ R₂ h))
      atTop (𝓝 ((2 * Real.pi * (R₂ ^ 2 - R₁ ^ 2) + 8 * (R₂ + R₁) * h) * ε)) := by
    have hcomb : Tendsto (fun t =>
        perSquare (atRest (repairedAxisRegion ε)) (cyl R₂ h) t +
        perSquare (atRest (repairedAxisRegion ε)) (cyl R₁ h) t - 4 * Real.pi * R₁ ^ 2 * ε)
        atTop (𝓝 ((2 * Real.pi * (R₂ ^ 2 - R₁ ^ 2) + 8 * (R₂ + R₁) * h) * ε)) := by
      refine ((htenCyl2.add htenCyl1).sub tendsto_const_nhds).trans_eq ?_; ring
    refine hcomb.congr' ?_
    filter_upwards [eventually_gt_atTop (ε / min (R₂ - R₁) h)] with t ht
    have hmin0 : 0 < min (R₂ - R₁) h := lt_min (by linarith) hh
    have ht0 : 0 < t := lt_trans (by positivity) ht
    have hgap : ε < t * min (R₂ - R₁) h := (div_lt_iff₀ hmin0).mp ht
    have hgapR : ε < t * (R₂ - R₁) :=
      lt_of_lt_of_le hgap (mul_le_mul_of_nonneg_left (min_le_left _ _) ht0.le)
    have hgaph : ε < t * h :=
      lt_of_lt_of_le hgap (mul_le_mul_of_nonneg_left (min_le_right _ _) ht0.le)
    rw [perSquare, perSquare, perSquare, annularCyl,
      hat (measurableSet_grown' ht0 mC2) (isBounded_grown' t bC2),
      hat (measurableSet_grown' ht0 mC1) (isBounded_grown' t bC1),
      hat (measurableSet_grown' ht0 (mC2.diff mC1)) (isBounded_grown' t (bC2.subset Set.sdiff_subset)),
      grown_sdiff ht0, hgrown_cyl R₂ h t ht0, hgrown_cyl R₁ h t ht0]
    obtain ⟨-, mC1t, bC1t, -⟩ := cyl_props (mul_pos ht0 hR₁) (mul_pos ht0 hh)
    obtain ⟨-, mC2t, bC2t, -⟩ := cyl_props (mul_pos ht0 hR₂) (mul_pos ht0 hh)
    have hcut01 (i : Fin 3) (hi : i ≠ 2) :
        cutPairs (EuclideanSpace.single i ε) (cyl (t * R₂) (t * h) \ cyl (t * R₁) (t * h)) =
        cutPairs (EuclideanSpace.single i ε) (cyl (t * R₂) (t * h)) +
        cutPairs (EuclideanSpace.single i ε) (cyl (t * R₁) (t * h)) := by
      refine hcut_diff mC1t bC1t mC2t bC2t fun x hx => ?_
      have hmem_z : 0 ≤ x 2 ∧ x 2 < t * h := by
        rcases hx with hx1 | ⟨y, hy1, rfl⟩
        · exact ⟨hx1.2.1, hx1.2.2⟩
        · simp only [PiLp.add_apply, PiLp.single_apply, hi.symm, ite_false, add_zero]
          exact ⟨hy1.2.1, hy1.2.2⟩
      have hrad (v : Space) (hv : v 0 ^ 2 + v 1 ^ 2 < (t * R₁) ^ 2) (s : ℝ) (hs : |s| ≤ ε) :
          (v 0 + if i = 0 then s else 0) ^ 2 + (v 1 + if i = 1 then s else 0) ^ 2 < (t * R₂) ^ 2 := by
        have h0 : |v 0| < t * R₁ := by
          have : v 0 ^ 2 < (t * R₁) ^ 2 := by nlinarith [sq_nonneg (v 1)]
          exact (sq_lt_sq₀ (abs_nonneg _) (by positivity)).mp (by simpa [sq_abs] using this)
        have h1 : |v 1| < t * R₁ := by
          have : v 1 ^ 2 < (t * R₁) ^ 2 := by nlinarith [sq_nonneg (v 0)]
          exact (sq_lt_sq₀ (abs_nonneg _) (by positivity)).mp (by simpa [sq_abs] using this)
        fin_cases i
        · simp only [↓reduceIte, Fin.zero_eta, Fin.reduceEq, add_zero]
          have hvs : v 0 * s ≤ |v 0| * ε :=
            (le_abs_self _).trans ((abs_mul (v 0) s).le.trans
              (mul_le_mul_of_nonneg_left hs (abs_nonneg _)))
          have hs2 : s ^ 2 ≤ ε ^ 2 := by
            rw [← sq_abs s]; exact sq_le_sq₀ (abs_nonneg _) hε.le |>.mpr hs
          nlinarith [mul_pos ht0 hR₁, sq_nonneg (v 0), sq_nonneg (v 1)]
        · simp only [Fin.mk_one, Fin.reduceEq, ↓reduceIte, add_zero]
          have hvs : v 1 * s ≤ |v 1| * ε :=
            (le_abs_self _).trans ((abs_mul (v 1) s).le.trans
              (mul_le_mul_of_nonneg_left hs (abs_nonneg _)))
          have hs2 : s ^ 2 ≤ ε ^ 2 := by
            rw [← sq_abs s]; exact sq_le_sq₀ (abs_nonneg _) hε.le |>.mpr hs
          nlinarith [mul_pos ht0 hR₁, sq_nonneg (v 0), sq_nonneg (v 1)]
        · exact False.elim (hi rfl)
      have hrad_both : x 0 ^ 2 + x 1 ^ 2 < (t * R₂) ^ 2 ∧
          (x - EuclideanSpace.single i ε) 0 ^ 2 + (x - EuclideanSpace.single i ε) 1 ^ 2 <
            (t * R₂) ^ 2 := by
        rcases hx with hx1 | ⟨y, hy1, rfl⟩
        · refine ⟨lt_trans hx1.1 (by nlinarith [mul_pos ht0 hR₁]), ?_⟩
          have h1 := hrad x hx1.1 (-ε) (by rw [abs_neg, abs_of_pos hε])
          refine lt_of_eq_of_lt ?_ h1
          fin_cases i <;> simp [PiLp.sub_apply] <;> ring
        · refine ⟨?_, by rw [add_sub_cancel_right]; exact lt_trans hy1.1 (by nlinarith [mul_pos ht0 hR₁])⟩
          have h1 := hrad y hy1.1 ε (by rw [abs_of_pos hε])
          refine lt_of_eq_of_lt ?_ h1
          fin_cases i <;> simp [PiLp.add_apply]
      refine ⟨⟨hrad_both.1, hmem_z.1, hmem_z.2⟩, ⟨x - EuclideanSpace.single i ε, ⟨hrad_both.2, ?_, ?_⟩,
        sub_add_cancel _ _⟩⟩
      · simp only [PiLp.sub_apply, PiLp.single_apply, hi.symm, ite_false, sub_zero]; exact hmem_z.1
      · simp only [PiLp.sub_apply, PiLp.single_apply, hi.symm, ite_false, sub_zero]; exact hmem_z.2
    have hcut2 : cutPairs (EuclideanSpace.single 2 ε) (cyl (t * R₂) (t * h) \ cyl (t * R₁) (t * h)) =
        cutPairs (EuclideanSpace.single 2 ε) (cyl (t * R₂) (t * h)) -
        cutPairs (EuclideanSpace.single 2 ε) (cyl (t * R₁) (t * h)) := by
      let sh (Z : Set Space) := (· + (EuclideanSpace.single 2 ε : Space)) '' Z
      have hsh_cyl (r : ℝ) (x : Space) : x ∈ sh (cyl r (t * h)) ↔
          x 0 ^ 2 + x 1 ^ 2 < r ^ 2 ∧ ε ≤ x 2 ∧ x 2 < t * h + ε := by
        constructor
        · rintro ⟨y, ⟨h1, h2, h3⟩, rfl⟩
          simp only [PiLp.add_apply, PiLp.single_apply, show (0 : Fin 3) ≠ 2 by decide,
            show (1 : Fin 3) ≠ 2 by decide, ite_false, ite_true, add_zero]
          exact ⟨h1, by linarith, by linarith⟩
        · rintro ⟨h1, h2, h3⟩
          refine ⟨x - EuclideanSpace.single 2 ε, ⟨?_, ?_, ?_⟩, sub_add_cancel _ _⟩
          · simp only [PiLp.sub_apply, PiLp.single_apply, show (0 : Fin 3) ≠ 2 by decide,
              show (1 : Fin 3) ≠ 2 by decide, ite_false, sub_zero]; exact h1
          · simp only [PiLp.sub_apply, PiLp.single_apply, ite_true]; linarith
          · simp only [PiLp.sub_apply, PiLp.single_apply, ite_true]; linarith
      have hsub : symmDiff (cyl (t * R₁) (t * h)) (sh (cyl (t * R₁) (t * h))) ⊆
          symmDiff (cyl (t * R₂) (t * h)) (sh (cyl (t * R₂) (t * h))) := by
        intro x hx
        rw [mem_symmDiff, hsh_cyl] at hx
        rw [mem_symmDiff, hsh_cyl]
        simp only [cyl, mem_ofPred_eq] at hx ⊢
        rcases hx with ⟨⟨h1, h2, h3⟩, hn⟩ | ⟨⟨h1, h2, h3⟩, hn⟩
        · exact Or.inl ⟨⟨lt_trans h1 (by nlinarith [mul_pos ht0 hR₁]), h2, h3⟩,
            fun ⟨_, h4, h5⟩ => hn ⟨h1, h4, h5⟩⟩
        · exact Or.inr ⟨⟨lt_trans h1 (by nlinarith [mul_pos ht0 hR₁]), h2, h3⟩,
            fun ⟨_, h4, h5⟩ => hn ⟨h1, h4, h5⟩⟩
      have hsd : symmDiff (cyl (t * R₂) (t * h) \ cyl (t * R₁) (t * h))
            (sh (cyl (t * R₂) (t * h) \ cyl (t * R₁) (t * h))) =
          symmDiff (cyl (t * R₂) (t * h)) (sh (cyl (t * R₂) (t * h))) \
          symmDiff (cyl (t * R₁) (t * h)) (sh (cyl (t * R₁) (t * h))) := by
        rw [show sh (cyl (t * R₂) (t * h) \ cyl (t * R₁) (t * h)) =
            sh (cyl (t * R₂) (t * h)) \ sh (cyl (t * R₁) (t * h)) from
          image_sdiff (add_left_injective _) _ _]
        ext x
        rw [mem_symmDiff, Set.mem_sdiff, Set.mem_sdiff, Set.mem_sdiff, mem_symmDiff, mem_symmDiff,
          hsh_cyl, hsh_cyl]
        simp only [cyl, mem_ofPred_eq]
        have himp : x 0 ^ 2 + x 1 ^ 2 < (t * R₁) ^ 2 → x 0 ^ 2 + x 1 ^ 2 < (t * R₂) ^ 2 :=
          fun h1 => lt_trans h1 (by nlinarith [mul_pos ht0 hR₁])
        generalize (x 0 ^ 2 + x 1 ^ 2 < (t * R₁) ^ 2) = p1 at himp ⊢
        generalize (x 0 ^ 2 + x 1 ^ 2 < (t * R₂) ^ 2) = p2 at himp ⊢
        generalize (0 ≤ x 2 ∧ x 2 < t * h) = q1
        generalize (ε ≤ x 2 ∧ x 2 < t * h + ε) = q2
        tauto
      rw [cutPairs, cutPairs, cutPairs, hsd, measureReal_sdiff hsub
        (mC1t.symmDiff (measurableSet_shift' _ mC1t))
        (vol_ne_top ((bC2t.union (isBounded_shift' _ bC2t)).subset symmDiff_subset_union))]
    have hcut2_val : cutPairs (EuclideanSpace.single 2 ε) (cyl (t * R₁) (t * h)) =
        2 * Real.pi * R₁ ^ 2 * ε * t ^ 2 := by
      let D : Set (Fin 2 → ℝ) := {y | y 0 ^ 2 + y 1 ^ 2 < (t * R₁) ^ 2}
      have mD : MeasurableSet D :=
        (isOpen_lt (((continuous_apply 0).pow 2).add ((continuous_apply 1).pow 2))
          continuous_const).measurableSet
      have hpre : symmDiff (cyl (t * R₁) (t * h))
            ((· + (EuclideanSpace.single 2 ε : Space)) '' cyl (t * R₁) (t * h)) =
          spaceToProd2 ⁻¹' ((Ico 0 ε ∪ Ico (t * h) (t * h + ε)) ×ˢ D) := by
        ext x
        have hsp : spaceToProd2 x = (x 2, ![x 0, x 1]) := by
          apply spaceToProd2.symm.injective
          rw [spaceToProd2.symm_apply_apply, spaceToProd2_symm_apply]
          ext k; fin_cases k <;> rfl
        have hsh : x ∈ (· + (EuclideanSpace.single 2 ε : Space)) '' cyl (t * R₁) (t * h) ↔
            x 0 ^ 2 + x 1 ^ 2 < (t * R₁) ^ 2 ∧ ε ≤ x 2 ∧ x 2 < t * h + ε := by
          constructor
          · rintro ⟨y, ⟨h1, h2, h3⟩, rfl⟩
            simp only [PiLp.add_apply, PiLp.single_apply, show (0 : Fin 3) ≠ 2 by decide,
              show (1 : Fin 3) ≠ 2 by decide, ite_false, ite_true, add_zero]
            exact ⟨h1, by linarith, by linarith⟩
          · rintro ⟨h1, h2, h3⟩
            refine ⟨x - EuclideanSpace.single 2 ε, ⟨?_, ?_, ?_⟩, sub_add_cancel _ _⟩
            · simp only [PiLp.sub_apply, PiLp.single_apply, show (0 : Fin 3) ≠ 2 by decide,
                show (1 : Fin 3) ≠ 2 by decide, ite_false, sub_zero]; exact h1
            · simp only [PiLp.sub_apply, PiLp.single_apply, ite_true]; linarith
            · simp only [PiLp.sub_apply, PiLp.single_apply, ite_true]; linarith
        rw [mem_symmDiff, hsh]
        simp only [cyl, mem_ofPred_eq, mem_preimage, hsp, mem_prod,
          mem_union, mem_Ico, D, Matrix.cons_val_zero, Matrix.cons_val_one]
        constructor
        · rintro (⟨⟨h1, h2, h3⟩, hn⟩ | ⟨⟨h1, h2, h3⟩, hn⟩)
          · exact ⟨Or.inl ⟨h2, not_le.mp fun hge => hn ⟨h1, hge, by linarith⟩⟩, h1⟩
          · exact ⟨Or.inr ⟨not_lt.mp fun hlt => hn ⟨h1, by linarith, hlt⟩, h3⟩, h1⟩
        · rintro ⟨⟨h1, h2⟩ | ⟨h1, h2⟩, h3⟩
          · exact Or.inl ⟨⟨h3, h1, lt_trans h2 hgaph⟩, fun ⟨_, hge, _⟩ => by linarith⟩
          · exact Or.inr ⟨⟨h3, by linarith, h2⟩, fun ⟨_, _, hlt⟩ => by linarith⟩
      have hdisjI : Disjoint (Ico (0 : ℝ) ε) (Ico (t * h) (t * h + ε)) :=
        Set.disjoint_left.mpr fun z h1 h2 => by linarith [h1.2, h2.1]
      rw [cutPairs, Measure.real, hpre,
        spaceToProd2_measurePreserving.measure_preimage
          ((measurableSet_Ico.union measurableSet_Ico).prod mD).nullMeasurableSet,
        Measure.prod_prod, measure_union hdisjI measurableSet_Ico, Real.volume_Ico,
        Real.volume_Ico, sub_zero, add_sub_cancel_left, volume_disk2D' (mul_pos ht0 hR₁).le,
        ← ENNReal.ofReal_add hε.le hε.le, ← ENNReal.ofReal_mul (by positivity),
        ENNReal.toReal_ofReal (by positivity)]
      ring
    rw [neighbourPairs, neighbourPairs, neighbourPairs, Fin.sum_univ_three, Fin.sum_univ_three,
      Fin.sum_univ_three, hcut01 0 (by decide), hcut01 1 (by decide), hcut2, hcut2_val]
    field_simp [ht0.ne']
    ring
  exact ⟨S₀, hS₀, hcell, hreg, hnull, hshare, hturn, hmono, hblk, hnotrot, htenShell,
    (mul_lt_mul_of_pos_left (sphericalShellWallArea_lt_axisStaircase hR₁ hR₂) hε).trans_eq (by ring),
    htenAnn,
    (mul_lt_mul_of_pos_left (annularCylWallArea_lt_axisStaircase hR₁ hR₂ hh) hε).trans_eq (by ring)⟩

private theorem integrableOn_restricted_symmDiff (ε : ℝ) {X S : Set Space}
    (mX : MeasurableSet X) (bX : Bornology.IsBounded X) (mS : MeasurableSet S) :
    IntegrableOn (fun v : Space => volume.real (symmDiff X ((· + v) '' X) ∩ S))
      (Metric.closedBall (0 : Space) ε) volume := by
  let E : Set (Space × Space) :=
    (((Prod.snd ⁻¹' X) \ ((fun p : Space × Space => p.2 - p.1) ⁻¹' X)) ∪
     (((fun p : Space × Space => p.2 - p.1) ⁻¹' X) \ (Prod.snd ⁻¹' X))) ∩ (Prod.snd ⁻¹' S)
  have m1 : MeasurableSet (Prod.snd ⁻¹' X : Set (Space × Space)) := continuous_snd.measurable mX
  have m2 : MeasurableSet ((fun p : Space × Space => p.2 - p.1) ⁻¹' X) :=
    (continuous_snd.sub continuous_fst).measurable mX
  have m3 : MeasurableSet (Prod.snd ⁻¹' S : Set (Space × Space)) := continuous_snd.measurable mS
  have mE : MeasurableSet E := ((m1.diff m2).union (m2.diff m1)).inter m3
  have hsec (v : Space) : Prod.mk v ⁻¹' E = symmDiff X ((· + v) '' X) ∩ S := by
    ext x
    simp only [E, mem_preimage, mem_inter_iff, mem_union, Set.mem_sdiff, mem_symmDiff,
      image_add_right]
    rfl
  have hm : Measurable (fun v : Space => volume.real (symmDiff X ((· + v) '' X) ∩ S)) := by
    have h1 : (fun v : Space => volume.real (symmDiff X ((· + v) '' X) ∩ S)) =
        fun v => (volume (Prod.mk v ⁻¹' E)).toReal := by
      funext v; rw [Measure.real, hsec v]
    rw [h1]
    exact (measurable_measure_prodMk_left mE).ennreal_toReal
  have hbd : ∀ v : Space, ‖volume.real (symmDiff X ((· + v) '' X) ∩ S)‖ ≤ 2 * volume.real X := by
    intro v
    rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
    have h1 : volume.real (symmDiff X ((· + v) '' X) ∩ S) ≤
        volume.real (X ∪ (· + v) '' X) :=
      measureReal_mono (inter_subset_left.trans symmDiff_subset_union)
        (vol_ne_top (bX.union (isBounded_shift' v bX)))
    have h2 : volume.real (X ∪ (· + v) '' X) ≤ volume.real X + volume.real ((· + v) '' X) :=
      measureReal_union_le X ((· + v) '' X)
    have h3 : volume.real ((· + v) '' X) = volume.real X := by
      rw [Measure.real, Measure.real, image_add_right, measure_preimage_add_right]
    linarith
  exact (integrableOn_const Metric.isBounded_closedBall.measure_lt_top.ne).mono'
    hm.aestronglyMeasurable (ae_of_all _ hbd)

private theorem restricted_symmDiff_ssa {X Y S : Set Space} (a : Space)
    (mX : MeasurableSet X) (bX : Bornology.IsBounded X)
    (mY : MeasurableSet Y) (bY : Bornology.IsBounded Y) (mS : MeasurableSet S) :
    volume.real (symmDiff (X ∪ Y) ((· + a) '' (X ∪ Y)) ∩ S) +
      volume.real (symmDiff (X ∩ Y) ((· + a) '' (X ∩ Y)) ∩ S) ≤
    volume.real (symmDiff X ((· + a) '' X) ∩ S) +
      volume.real (symmDiff Y ((· + a) '' Y) ∩ S) := by
  let sh (Z : Set Space) := (· + a) '' Z
  let A := symmDiff X (sh X) ∩ S
  let B := symmDiff Y (sh Y) ∩ S
  let C := symmDiff (X ∪ Y) (sh (X ∪ Y)) ∩ S
  let D := symmDiff (X ∩ Y) (sh (X ∩ Y)) ∩ S
  have mA : MeasurableSet A := (mX.symmDiff (measurableSet_shift' a mX)).inter mS
  have mB : MeasurableSet B := (mY.symmDiff (measurableSet_shift' a mY)).inter mS
  have mC : MeasurableSet C :=
    ((mX.union mY).symmDiff (measurableSet_shift' a (mX.union mY))).inter mS
  have mD : MeasurableSet D :=
    ((mX.inter mY).symmDiff (measurableSet_shift' a (mX.inter mY))).inter mS
  have fA : volume A ≠ ⊤ :=
    vol_ne_top ((bX.union (isBounded_shift' a bX)).subset (inter_subset_left.trans symmDiff_subset_union))
  have fB : volume B ≠ ⊤ :=
    vol_ne_top ((bY.union (isBounded_shift' a bY)).subset (inter_subset_left.trans symmDiff_subset_union))
  have fC : volume C ≠ ⊤ :=
    vol_ne_top (((bX.union bY).union (isBounded_shift' a (bX.union bY))).subset
      (inter_subset_left.trans symmDiff_subset_union))
  have fD : volume D ≠ ⊤ :=
    vol_ne_top (((bX.subset inter_subset_left).union
      (isBounded_shift' a (bX.subset inter_subset_left))).subset
      (inter_subset_left.trans symmDiff_subset_union))
  have hshU : sh (X ∪ Y) = sh X ∪ sh Y := image_union _ X Y
  have hshI : sh (X ∩ Y) = sh X ∩ sh Y := image_inter (add_left_injective a)
  have hUsub : C ∪ D ⊆ A ∪ B := by
    intro x hx
    simp only [A, B, C, D, hshU, hshI, mem_union, mem_inter_iff, mem_symmDiff] at hx ⊢
    tauto
  have hIsub : C ∩ D ⊆ A ∩ B := by
    intro x hx
    simp only [A, B, C, D, hshU, hshI, mem_union, mem_inter_iff, mem_symmDiff] at hx ⊢
    tauto
  have h1 := measureReal_union_add_inter (μ := volume) (s := C) (t := D) mD fC fD
  have h2 := measureReal_union_add_inter (μ := volume) (s := A) (t := B) mB fA fB
  have hle1 : volume.real (C ∪ D) ≤ volume.real (A ∪ B) :=
    measureReal_mono hUsub (measure_union_ne_top fA fB)
  have hle2 : volume.real (C ∩ D) ≤ volume.real (A ∩ B) :=
    measureReal_mono hIsub (measure_ne_top_of_subset inter_subset_left fA)
  linarith

private theorem atRest_repairedIso_gen {ε : ℝ} (hε : 0 < ε) {X : Set Space}
    (mX : MeasurableSet X) (bX : Bornology.IsBounded X) :
    atRest (repairedIso ε) X = isoPairs ε X := by
  have h0 : 0 ≤ isoPairs ε X :=
    setIntegral_nonneg measurableSet_closedBall fun _ _ => measureReal_nonneg
  have hle : repairedIso ε (slice 0 X) = ENNReal.ofReal (isoPairs ε X) := by
    refine le_antisymm ?_ (le_iInf₂ fun p hp => ?_)
    · refine (iInf₂_le (f := fun (p : Set Space × Set (Fin 4 → ℝ)) _ =>
          ENNReal.ofReal (isoPairs ε p.1) +
            2 * volume (Metric.closedBall (0 : Space) ε) * volume (near ε p.2))
        (X, ∅) ⟨mX, bX, fun e w _ => by simp⟩).trans_eq ?_
      simp [near]
    · by_cases htop : volume (near ε p.2) = ⊤
      · have hballpos : 0 < volume (Metric.closedBall (0 : Space) ε) :=
          lt_of_lt_of_le (Metric.measure_ball_pos volume 0 hε)
            (measure_mono Metric.ball_subset_closedBall)
        have h2pos : 2 * volume (Metric.closedBall (0 : Space) ε) ≠ 0 :=
          mul_ne_zero (by norm_num) hballpos.ne'
        rw [htop, ENNReal.mul_top h2pos, add_top]
        exact le_top
      · have hpt : ∀ v ∈ Metric.closedBall (0 : Space) ε,
            cutPairs v X ≤ cutPairs v p.1 + 2 * volume.real (near ε p.2) := fun v hv => by
          rw [Metric.mem_closedBall, dist_zero_right] at hv
          have hsub := symmDiff_sub_of_sameObservers hp.2.2 hv
          have fY : volume (symmDiff p.1 ((· + v) '' p.1)) ≠ ⊤ :=
            vol_ne_top ((hp.2.1.union (isBounded_shift' v hp.2.1)).subset symmDiff_subset_union)
          have fN : volume (near ε p.2 ∪ (· + v) '' near ε p.2) ≠ ⊤ := by
            refine measure_union_ne_top htop ?_
            rw [image_add_right, measure_preimage_add_right]; exact htop
          have h1 : volume.real (symmDiff X ((· + v) '' X)) ≤
              volume.real (symmDiff p.1 ((· + v) '' p.1) ∪
                (near ε p.2 ∪ (· + v) '' near ε p.2)) :=
            measureReal_mono hsub (measure_union_ne_top fY fN)
          have h2 : volume.real (symmDiff p.1 ((· + v) '' p.1) ∪
                (near ε p.2 ∪ (· + v) '' near ε p.2)) ≤
              volume.real (symmDiff p.1 ((· + v) '' p.1)) +
                volume.real (near ε p.2 ∪ (· + v) '' near ε p.2) := measureReal_union_le _ _
          have h3 : volume.real (near ε p.2 ∪ (· + v) '' near ε p.2) ≤
              volume.real (near ε p.2) + volume.real ((· + v) '' near ε p.2) :=
            measureReal_union_le _ _
          have h4 : volume.real ((· + v) '' near ε p.2) = volume.real (near ε p.2) := by
            rw [Measure.real, Measure.real, image_add_right, measure_preimage_add_right]
          rw [cutPairs, cutPairs]; linarith
        have iX : IntegrableOn (fun v => cutPairs v X) (Metric.closedBall 0 ε) volume := by
          simpa [cutPairs] using integrableOn_restricted_symmDiff ε mX bX MeasurableSet.univ
        have iY : IntegrableOn (fun v => cutPairs v p.1) (Metric.closedBall 0 ε) volume := by
          simpa [cutPairs] using integrableOn_restricted_symmDiff ε hp.1 hp.2.1 MeasurableSet.univ
        have hint : isoPairs ε X ≤
            isoPairs ε p.1 + 2 * volume.real (Metric.closedBall (0 : Space) ε) *
              volume.real (near ε p.2) := by
          have h1 := setIntegral_mono_on iX
            (iY.add (integrableOn_const Metric.isBounded_closedBall.measure_lt_top.ne))
            measurableSet_closedBall hpt
          simp only [Pi.add_apply] at h1
          rw [integral_add iY (integrableOn_const Metric.isBounded_closedBall.measure_lt_top.ne),
            setIntegral_const, smul_eq_mul] at h1
          rw [isoPairs, isoPairs]; linarith
        have hY0 : 0 ≤ isoPairs ε p.1 :=
          setIntegral_nonneg measurableSet_closedBall fun _ _ => measureReal_nonneg
        refine (ENNReal.ofReal_le_ofReal hint).trans_eq ?_
        rw [ENNReal.ofReal_add hY0 (by positivity), ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat,
          ofReal_measureReal Metric.isBounded_closedBall.measure_lt_top.ne,
          ofReal_measureReal htop]
  rw [atRest, hle, ENNReal.toReal_ofReal h0]

private theorem atRest_repairedHalfIso {ε : ℝ} (hε : 0 < ε) {X : Set Space}
    (mX : MeasurableSet X) (bX : Bornology.IsBounded X) :
    atRest (repairedHalfIso ε) X = halfIsoPairs ε X := by
  let H : Set Space := {x : Space | 0 ≤ x 0 + x 1 + x 2}
  have mH : MeasurableSet H :=
    (isClosed_le continuous_const
      ((((EuclideanSpace.proj (0 : Fin 3) : Space →L[ℝ] ℝ).continuous).add
        ((EuclideanSpace.proj (1 : Fin 3) : Space →L[ℝ] ℝ).continuous)).add
        ((EuclideanSpace.proj (2 : Fin 3) : Space →L[ℝ] ℝ).continuous))).measurableSet
  have h0 : 0 ≤ halfIsoPairs ε X := setIntegral_nonneg measurableSet_closedBall fun _ _ =>
    add_nonneg measureReal_nonneg measureReal_nonneg
  have hle : repairedHalfIso ε (slice 0 X) = ENNReal.ofReal (halfIsoPairs ε X) := by
    refine le_antisymm ?_ (le_iInf₂ fun p hp => ?_)
    · refine (iInf₂_le (f := fun (p : Set Space × Set (Fin 4 → ℝ)) _ =>
          ENNReal.ofReal (halfIsoPairs ε p.1) +
            4 * volume (Metric.closedBall (0 : Space) ε) * volume (near ε p.2))
        (X, ∅) ⟨mX, bX, fun e w _ => by simp⟩).trans_eq ?_
      simp [near]
    · by_cases htop : volume (near ε p.2) = ⊤
      · have hballpos : 0 < volume (Metric.closedBall (0 : Space) ε) :=
          lt_of_lt_of_le (Metric.measure_ball_pos volume 0 hε)
            (measure_mono Metric.ball_subset_closedBall)
        have h4pos : 4 * volume (Metric.closedBall (0 : Space) ε) ≠ 0 :=
          mul_ne_zero (by norm_num) hballpos.ne'
        rw [htop, ENNReal.mul_top h4pos, add_top]
        exact le_top
      · have hpt : ∀ v ∈ Metric.closedBall (0 : Space) ε,
            halfCutPairs v X ≤ halfCutPairs v p.1 + 4 * volume.real (near ε p.2) := fun v hv => by
          rw [Metric.mem_closedBall, dist_zero_right] at hv
          have hsub := symmDiff_sub_of_sameObservers hp.2.2 hv
          have fY : volume (symmDiff p.1 ((· + v) '' p.1)) ≠ ⊤ :=
            vol_ne_top ((hp.2.1.union (isBounded_shift' v hp.2.1)).subset symmDiff_subset_union)
          have fN : volume (near ε p.2 ∪ (· + v) '' near ε p.2) ≠ ⊤ := by
            refine measure_union_ne_top htop ?_
            rw [image_add_right, measure_preimage_add_right]; exact htop
          have hNvol : volume.real (near ε p.2 ∪ (· + v) '' near ε p.2) ≤
              2 * volume.real (near ε p.2) := by
            have h3 := measureReal_union_le (μ := volume) (near ε p.2) ((· + v) '' near ε p.2)
            have h4 : volume.real ((· + v) '' near ε p.2) = volume.real (near ε p.2) := by
              rw [Measure.real, Measure.real, image_add_right, measure_preimage_add_right]
            linarith
          have hcut1 : cutPairs v X ≤ cutPairs v p.1 + 2 * volume.real (near ε p.2) := by
            have h1 := measureReal_mono hsub (measure_union_ne_top fY fN)
            have h2 := measureReal_union_le (μ := volume)
              (symmDiff p.1 ((· + v) '' p.1)) (near ε p.2 ∪ (· + v) '' near ε p.2)
            rw [cutPairs, cutPairs]; linarith
          have hcut2 : volume.real (symmDiff X ((· + v) '' X) ∩ H) ≤
              volume.real (symmDiff p.1 ((· + v) '' p.1) ∩ H) + 2 * volume.real (near ε p.2) := by
            have hsubH : symmDiff X ((· + v) '' X) ∩ H ⊆
                (symmDiff p.1 ((· + v) '' p.1) ∩ H) ∪ (near ε p.2 ∪ (· + v) '' near ε p.2) := by
              rintro z ⟨hz, hzH⟩
              rcases hsub hz with h1 | h2
              · exact Or.inl ⟨h1, hzH⟩
              · exact Or.inr h2
            have h1 := measureReal_mono hsubH
              (measure_union_ne_top (measure_ne_top_of_subset inter_subset_left fY) fN)
            have h2 := measureReal_union_le (μ := volume)
              (symmDiff p.1 ((· + v) '' p.1) ∩ H) (near ε p.2 ∪ (· + v) '' near ε p.2)
            linarith
          rw [halfCutPairs, halfCutPairs]; linarith
        have iX : IntegrableOn (fun v => halfCutPairs v X) (Metric.closedBall 0 ε) volume := by
          have i1 : IntegrableOn (fun v => cutPairs v X) (Metric.closedBall 0 ε) volume := by
            simpa [cutPairs] using integrableOn_restricted_symmDiff ε mX bX MeasurableSet.univ
          exact i1.add (integrableOn_restricted_symmDiff ε mX bX mH)
        have iY : IntegrableOn (fun v => halfCutPairs v p.1) (Metric.closedBall 0 ε) volume := by
          have i1 : IntegrableOn (fun v => cutPairs v p.1) (Metric.closedBall 0 ε) volume := by
            simpa [cutPairs] using integrableOn_restricted_symmDiff ε hp.1 hp.2.1 MeasurableSet.univ
          exact i1.add (integrableOn_restricted_symmDiff ε hp.1 hp.2.1 mH)
        have hint : halfIsoPairs ε X ≤
            halfIsoPairs ε p.1 + 4 * volume.real (Metric.closedBall (0 : Space) ε) *
              volume.real (near ε p.2) := by
          have h1 := setIntegral_mono_on iX
            (iY.add (integrableOn_const Metric.isBounded_closedBall.measure_lt_top.ne))
            measurableSet_closedBall hpt
          simp only [Pi.add_apply] at h1
          rw [integral_add iY (integrableOn_const Metric.isBounded_closedBall.measure_lt_top.ne),
            setIntegral_const, smul_eq_mul] at h1
          rw [halfIsoPairs, halfIsoPairs]; linarith
        have hY0 : 0 ≤ halfIsoPairs ε p.1 := setIntegral_nonneg measurableSet_closedBall fun _ _ =>
          add_nonneg measureReal_nonneg measureReal_nonneg
        refine (ENNReal.ofReal_le_ofReal hint).trans_eq ?_
        rw [ENNReal.ofReal_add hY0 (by positivity), ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4), ENNReal.ofReal_ofNat,
          ofReal_measureReal Metric.isBounded_closedBall.measure_lt_top.ne,
          ofReal_measureReal htop]
  rw [atRest, hle, ENNReal.toReal_ofReal h0]

theorem inhomogeneous_breaks_universal_factor {ε R : ℝ} (hε : 0 < ε) (hR : 0 < R) :
    ∃ S₀ : ℝ≥0∞, S₀ ≠ ⊤ ∧
      (∀ Γ, IsCellEntropyUpTo (repairedHalfIso ε) ε S₀ Γ) ∧
      (∀ X, MeasurableSet X → Bornology.IsBounded X → 0 ≤ atRest (repairedHalfIso ε) X) ∧
      (∀ X Y, MeasurableSet X → Bornology.IsBounded X → MeasurableSet Y → Bornology.IsBounded Y →
        atRest (repairedHalfIso ε) (X ∪ Y) + atRest (repairedHalfIso ε) (X ∩ Y) ≤
          atRest (repairedHalfIso ε) X + atRest (repairedHalfIso ε) Y) ∧
      (∀ X Y, MeasurableSet X → Bornology.IsBounded X → MeasurableSet Y → Bornology.IsBounded Y →
        Disjoint X Y →
        atRest (repairedHalfIso ε) X ≤
          atRest (repairedHalfIso ε) (X ∪ Y) + atRest (repairedHalfIso ε) Y) ∧
      NullInsensitive (atRest (repairedHalfIso ε)) ∧
      ShareFadesAcross (atRest (repairedHalfIso ε)) ε 0 ∧
      SameInAllDirections (atRest (repairedHalfIso ε)) ∧
      ¬ IsRegionEntropy (atRest (repairedHalfIso ε)) ∧
      ∃ L : ℝ, 0 < L ∧
        Tendsto (perSquare (atRest (repairedHalfIso ε))
          (Metric.ball (WithLp.toLp 2 ![-2 * R, -2 * R, -2 * R]) R)) atTop (𝓝 L) ∧
        Tendsto (perSquare (atRest (repairedHalfIso ε))
          (Metric.ball (WithLp.toLp 2 ![2 * R, 2 * R, 2 * R]) R)) atTop (𝓝 (2 * L)) := by
  let H : Set Space := {x : Space | 0 ≤ x 0 + x 1 + x 2}
  have mH : MeasurableSet H :=
    (isClosed_le continuous_const
      ((((EuclideanSpace.proj (0 : Fin 3) : Space →L[ℝ] ℝ).continuous).add
        ((EuclideanSpace.proj (1 : Fin 3) : Space →L[ℝ] ℝ).continuous)).add
        ((EuclideanSpace.proj (2 : Fin 3) : Space →L[ℝ] ℝ).continuous))).measurableSet
  have hat {X : Set Space} (mX : MeasurableSet X) (bX : Bornology.IsBounded X) :=
    atRest_repairedHalfIso hε mX bX
  have iHalf {X : Set Space} (mX : MeasurableSet X) (bX : Bornology.IsBounded X) :
      IntegrableOn (fun v => halfCutPairs v X) (Metric.closedBall 0 ε) volume := by
    have i1 : IntegrableOn (fun v => cutPairs v X) (Metric.closedBall 0 ε) volume := by
      simpa [cutPairs] using integrableOn_restricted_symmDiff ε mX bX MeasurableSet.univ
    exact i1.add (integrableOn_restricted_symmDiff ε mX bX mH)
  have hnn : ∀ X, MeasurableSet X → Bornology.IsBounded X → 0 ≤ halfIsoPairs ε X :=
    fun _ _ _ => setIntegral_nonneg measurableSet_closedBall fun _ _ =>
      add_nonneg measureReal_nonneg measureReal_nonneg
  have hssa : ∀ X Y, MeasurableSet X → Bornology.IsBounded X → MeasurableSet Y →
      Bornology.IsBounded Y →
      halfIsoPairs ε (X ∪ Y) + halfIsoPairs ε (X ∩ Y) ≤
        halfIsoPairs ε X + halfIsoPairs ε Y := by
    intro X Y mX bX mY bY
    have iU := iHalf (mX.union mY) (bX.union bY)
    have iI := iHalf (mX.inter mY) (bX.subset inter_subset_left)
    have iX := iHalf mX bX
    have iY := iHalf mY bY
    rw [halfIsoPairs, halfIsoPairs, halfIsoPairs, halfIsoPairs,
      ← integral_add iU iI, ← integral_add iX iY]
    refine setIntegral_mono_on (iU.add iI) (iX.add iY) measurableSet_closedBall fun v _ => ?_
    have h1 := restricted_symmDiff_ssa v mX bX mY bY MeasurableSet.univ
    have h2 := restricted_symmDiff_ssa v mX bX mY bY mH
    simp only [inter_univ] at h1
    rw [halfCutPairs, halfCutPairs, halfCutPairs, halfCutPairs, cutPairs, cutPairs, cutPairs,
      cutPairs]
    linarith
  have htri : ∀ X Y, MeasurableSet X → Bornology.IsBounded X → MeasurableSet Y →
      Bornology.IsBounded Y → Disjoint X Y →
      halfIsoPairs ε X ≤ halfIsoPairs ε (X ∪ Y) + halfIsoPairs ε Y := by
    intro X Y mX bX mY bY hdisj
    have iX := iHalf mX bX
    have iU := iHalf (mX.union mY) (bX.union bY)
    have iY := iHalf mY bY
    rw [halfIsoPairs, halfIsoPairs, halfIsoPairs, ← integral_add iU iY]
    refine setIntegral_mono_on iX (iU.add iY) measurableSet_closedBall fun v _ => ?_
    have htriS (S : Set Space) :
        volume.real (symmDiff X ((· + v) '' X) ∩ S) ≤
          volume.real (symmDiff (X ∪ Y) ((· + v) '' (X ∪ Y)) ∩ S) +
            volume.real (symmDiff Y ((· + v) '' Y) ∩ S) := by
      have hdisj' : Disjoint ((· + v) '' X) ((· + v) '' Y) :=
        (disjoint_image_iff (add_left_injective v)).mpr hdisj
      have hsub : symmDiff X ((· + v) '' X) ∩ S ⊆
          (symmDiff (X ∪ Y) ((· + v) '' (X ∪ Y)) ∩ S) ∪ (symmDiff Y ((· + v) '' Y) ∩ S) := by
        intro x hx
        have a1 : x ∈ X → x ∉ Y := fun a b => hdisj.le_bot ⟨a, b⟩
        have a2 : x ∈ (· + v) '' X → x ∉ (· + v) '' Y := fun a b => hdisj'.le_bot ⟨a, b⟩
        simp only [image_union, mem_union, mem_inter_iff, mem_symmDiff] at hx ⊢
        tauto
      have fU : volume (symmDiff (X ∪ Y) ((· + v) '' (X ∪ Y)) ∩ S) ≠ ⊤ :=
        vol_ne_top (((bX.union bY).union (isBounded_shift' v (bX.union bY))).subset
          (inter_subset_left.trans symmDiff_subset_union))
      have fY : volume (symmDiff Y ((· + v) '' Y) ∩ S) ≠ ⊤ :=
        vol_ne_top ((bY.union (isBounded_shift' v bY)).subset
          (inter_subset_left.trans symmDiff_subset_union))
      exact (measureReal_mono hsub (measure_union_ne_top fU fY)).trans (measureReal_union_le _ _)
    have h1 := htriS Set.univ
    have h2 := htriS H
    simp only [inter_univ] at h1
    rw [halfCutPairs, halfCutPairs, halfCutPairs, cutPairs, cutPairs, cutPairs]; linarith
  have hS₀ : 4 * volume (Metric.closedBall (0 : Space) ε) * ENNReal.ofReal (6 * ε ^ 3) ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofNat_ne_top
      Metric.isBounded_closedBall.measure_lt_top.ne) ENNReal.ofReal_ne_top
  have hcell : ∀ Γ, IsCellEntropyUpTo (repairedHalfIso ε) ε
      (4 * volume (Metric.closedBall (0 : Space) ε) * ENNReal.ofReal (6 * ε ^ 3)) Γ := fun Γ =>
    { subadditive := fun A B _ => by
        conv_rhs => simp only [repairedHalfIso, ENNReal.iInf_add, ENNReal.add_iInf]
        refine le_iInf₂ fun p hp => le_iInf₂ fun q hq => ?_
        have h1 : SameObservers (A ∪ B) (slice 0 (q.1 ∪ p.1) ∪ (q.2 ∪ p.2)) := fun e w hw => by
          rw [slice_zero_union]; simp only [meets_union, hq.2.2 e w hw, hp.2.2 e w hw]; tauto
        refine (iInf₂_le (f := fun (p : Set Space × Set (Fin 4 → ℝ)) _ =>
            ENNReal.ofReal (halfIsoPairs ε p.1) +
              4 * volume (Metric.closedBall (0 : Space) ε) * volume (near ε p.2))
          (q.1 ∪ p.1, q.2 ∪ p.2) ⟨hq.1.union hp.1, hq.2.1.union hp.2.1, h1⟩).trans ?_
        have h2 : ENNReal.ofReal (halfIsoPairs ε (q.1 ∪ p.1)) ≤
            ENNReal.ofReal (halfIsoPairs ε q.1) + ENNReal.ofReal (halfIsoPairs ε p.1) := by
          rw [← ENNReal.ofReal_add (hnn _ hq.1 hq.2.1) (hnn _ hp.1 hp.2.1)]
          have h3 := hssa _ _ hq.1 hq.2.1 hp.1 hp.2.1
          have h4 := hnn _ (hq.1.inter hp.1) (hq.2.1.subset inter_subset_left)
          exact ENNReal.ofReal_le_ofReal (by linarith)
        have h3 : volume (near ε (q.2 ∪ p.2)) ≤ volume (near ε q.2) + volume (near ε p.2) := by
          rw [near_union]; exact measure_union_le _ _
        calc _ ≤ ENNReal.ofReal (halfIsoPairs ε q.1) + ENNReal.ofReal (halfIsoPairs ε p.1) +
              4 * volume (Metric.closedBall (0 : Space) ε) *
                (volume (near ε q.2) + volume (near ε p.2)) := by gcongr
          _ = _ := by ring
      bending := fun X τ v hv hτ hedge => by
        have h := sameObservers_bend hv hτ hedge
        have h1 : ∀ p : Set Space × Set (Fin 4 → ℝ),
            (MeasurableSet p.1 ∧ Bornology.IsBounded p.1 ∧
              SameObservers (slice τ X) (slice 0 p.1 ∪ p.2)) ↔
            (MeasurableSet p.1 ∧ Bornology.IsBounded p.1 ∧
              SameObservers (slice 0 X) (slice 0 p.1 ∪ p.2)) := fun p =>
          and_congr_right fun _ => and_congr_right fun _ =>
            ⟨fun hB e w hw => (h e w hw).symm.trans (hB e w hw),
             fun hB e w hw => (h e w hw).trans (hB e w hw)⟩
        simp only [repairedHalfIso, h1]
      cell_le := fun i η _ a A hA => by
        refine (iInf₂_le (f := fun (p : Set Space × Set (Fin 4 → ℝ)) _ =>
            ENNReal.ofReal (halfIsoPairs ε p.1) +
              4 * volume (Metric.closedBall (0 : Space) ε) * volume (near ε p.2))
          (∅, (· + a) '' (boostAlong i η '' A))
          ⟨MeasurableSet.empty, Bornology.isBounded_empty, fun e w _ => by simp [slice]⟩).trans ?_
        have h0 : halfIsoPairs ε ∅ = 0 := by simp [halfIsoPairs, halfCutPairs, cutPairs]
        rw [h0, ENNReal.ofReal_zero, zero_add]
        gcongr
        exact volume_near_cell_le hε i η a hA }
  have hnull : NullInsensitive (atRest (repairedHalfIso ε)) := by
    intro X Y mX bX mY bY hXY
    rw [hat mX bX, hat mY bY]
    refine setIntegral_congr_fun measurableSet_closedBall fun v _ => ?_
    have hnullS (S : Set Space) :
        volume.real (symmDiff X ((· + v) '' X) ∩ S) =
          volume.real (symmDiff Y ((· + v) '' Y) ∩ S) := by
      have hsh0 : volume (symmDiff ((· + v) '' X) ((· + v) '' Y)) = 0 := by
        rw [← image_symmDiff (add_left_injective v), image_add_right, measure_preimage_add_right]
        exact hXY
      have hsd : volume (symmDiff (symmDiff X ((· + v) '' X) ∩ S)
            (symmDiff Y ((· + v) '' Y) ∩ S)) = 0 := by
        refine measure_mono_null (fun x hx => ?_) (measure_union_null hXY hsh0)
        simp only [mem_symmDiff, mem_inter_iff, mem_union] at hx ⊢
        tauto
      have hveq : volume (symmDiff X ((· + v) '' X) ∩ S) =
          volume (symmDiff Y ((· + v) '' Y) ∩ S) :=
        measure_congr (ae_eq_set.mpr ⟨measure_mono_null Set.subset_union_left hsd,
          measure_mono_null Set.subset_union_right hsd⟩)
      simp only [Measure.real, hveq]
    have h1 := hnullS Set.univ
    have h2 := hnullS H
    simp only [inter_univ] at h1
    rw [halfCutPairs, halfCutPairs, cutPairs, cutPairs, h1, h2]
  have hshare : ShareFadesAcross (atRest (repairedHalfIso ε)) ε 0 := by
    intro L i u v u' v' _ _ hgap _
    have hb := slab_mem_blocks L i
    have m1 := measurableSet_of_mem_blocks (hb u v)
    have b1 := isBounded_of_mem_blocks (hb u v)
    have m2 := measurableSet_of_mem_blocks (hb u' v')
    have b2 := isBounded_of_mem_blocks (hb u' v')
    rw [shared, slab_union, hat m1 b1, hat m2 b2, hat (m1.union m2) (b1.union b2)]
    have hadd : halfIsoPairs ε (slab L i (Ico u v) ∪ slab L i (Ico u' v')) =
        halfIsoPairs ε (slab L i (Ico u v)) + halfIsoPairs ε (slab L i (Ico u' v')) := by
      rw [halfIsoPairs, halfIsoPairs, halfIsoPairs, ← integral_add (iHalf m1 b1) (iHalf m2 b2)]
      refine setIntegral_congr_fun measurableSet_closedBall fun w hw => ?_
      rw [Metric.mem_closedBall, dist_zero_right] at hw
      have hsep : ∀ x ∈ slab L i (Ico u v), ∀ y ∈ slab L i (Ico u' v'), ‖w‖ < ‖x - y‖ :=
        fun x hx y hy => hw.trans_lt (hgap.trans_lt (gap_lt_norm hx hy))
      have haddS (S : Set Space) (mS : MeasurableSet S) :
          volume.real (symmDiff (slab L i (Ico u v) ∪ slab L i (Ico u' v'))
              ((· + w) '' (slab L i (Ico u v) ∪ slab L i (Ico u' v'))) ∩ S) =
          volume.real (symmDiff (slab L i (Ico u v)) ((· + w) '' slab L i (Ico u v)) ∩ S) +
          volume.real (symmDiff (slab L i (Ico u' v')) ((· + w) '' slab L i (Ico u' v')) ∩ S) := by
        let X := slab L i (Ico u v)
        let Y := slab L i (Ico u' v')
        have hXY : Disjoint X Y := Set.disjoint_left.mpr fun x hx hy => by
          have := hsep x hx x hy; simp at this; linarith [norm_nonneg w]
        have hXY' : Disjoint ((· + w) '' X) ((· + w) '' Y) :=
          (disjoint_image_iff (add_left_injective w)).mpr hXY
        have hXsY : Disjoint X ((· + w) '' Y) := Set.disjoint_left.mpr fun x hx ⟨y, hy, hyx⟩ => by
          have h1 := hsep x hx y hy
          have h2 : x - y = w := by rw [← hyx]; exact add_sub_cancel_left y w
          rw [h2] at h1; exact lt_irrefl _ h1
        have hYsX : Disjoint Y ((· + w) '' X) := Set.disjoint_left.mpr fun y hy ⟨x, hx, hxy⟩ => by
          have h1 := hsep x hx y hy
          have h2 : x - y = -w := by rw [← hxy]; exact sub_add_cancel_left x w
          rw [h2, norm_neg] at h1; exact lt_irrefl _ h1
        have hdisj : Disjoint (symmDiff X ((· + w) '' X) ∩ S) (symmDiff Y ((· + w) '' Y) ∩ S) :=
          Set.disjoint_left.mpr fun x ⟨hx1, _⟩ ⟨hx2, _⟩ => by
            have a1 : x ∈ X → x ∉ Y := fun a b => hXY.le_bot ⟨a, b⟩
            have a2 : x ∈ (· + w) '' X → x ∉ (· + w) '' Y := fun a b => hXY'.le_bot ⟨a, b⟩
            have a3 : x ∈ X → x ∉ (· + w) '' Y := fun a b => hXsY.le_bot ⟨a, b⟩
            have a4 : x ∈ Y → x ∉ (· + w) '' X := fun a b => hYsX.le_bot ⟨a, b⟩
            simp only [mem_symmDiff] at hx1 hx2; tauto
        have hsd : symmDiff (X ∪ Y) ((· + w) '' (X ∪ Y)) ∩ S =
            (symmDiff X ((· + w) '' X) ∩ S) ∪ (symmDiff Y ((· + w) '' Y) ∩ S) := by
          ext x
          have a1 : x ∈ X → x ∉ Y := fun a b => hXY.le_bot ⟨a, b⟩
          have a2 : x ∈ (· + w) '' X → x ∉ (· + w) '' Y := fun a b => hXY'.le_bot ⟨a, b⟩
          have a3 : x ∈ X → x ∉ (· + w) '' Y := fun a b => hXsY.le_bot ⟨a, b⟩
          have a4 : x ∈ Y → x ∉ (· + w) '' X := fun a b => hYsX.le_bot ⟨a, b⟩
          simp only [image_union, mem_union, mem_inter_iff, mem_symmDiff]; tauto
        rw [hsd, measureReal_union hdisj ((m2.symmDiff (measurableSet_shift' w m2)).inter mS)
          (vol_ne_top ((b1.union (isBounded_shift' w b1)).subset
            (inter_subset_left.trans symmDiff_subset_union)))
          (vol_ne_top ((b2.union (isBounded_shift' w b2)).subset
            (inter_subset_left.trans symmDiff_subset_union)))]
      have h1 := haddS Set.univ MeasurableSet.univ
      have h2 := haddS H mH
      simp only [inter_univ] at h1
      rw [halfCutPairs, halfCutPairs, halfCutPairs, cutPairs, cutPairs, cutPairs]; linarith
    rw [hadd]; simp
  have hturn : SameInAllDirections (atRest (repairedHalfIso ε)) := by
    intro L τ
    have mb (M : Fin 3 → ℝ) : MeasurableSet (box M) := measurableSet_cuboid 0 M
    have bb (M : Fin 3 → ℝ) : Bornology.IsBounded (box M) := isBounded_cuboid 0 M
    rw [hat (mb (L ∘ τ)) (bb (L ∘ τ)), hat (mb L) (bb L)]
    let P : Space ≃ₗᵢ[ℝ] Space :=
      { toFun := fun x => WithLp.toLp 2 fun j => x (τ j)
        invFun := fun x => WithLp.toLp 2 fun j => x (τ.symm j)
        left_inv := fun x => by ext j; simp
        right_inv := fun x => by ext j; simp
        map_add' := fun x y => by ext j; simp
        map_smul' := fun r x => by ext j; simp
        norm_map' := fun x => by
          refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
          rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
          exact Equiv.sum_comp τ fun j => ‖x j‖ ^ 2 }
    have hPbox : box (L ∘ τ) = P '' box L := by
      ext x
      rw [P.image_eq_preimage_symm]
      constructor
      · intro hx j
        have h1 := hx (τ.symm j)
        change 0 ≤ x (τ.symm j) ∧ x (τ.symm j) < L j
        simpa [Function.comp_apply] using h1
      · intro hx j
        have h1 := hx (τ j)
        change 0 ≤ x (τ.symm (τ j)) ∧ x (τ.symm (τ j)) < L (τ j) at h1
        simpa using h1
    have hPH : P.symm ⁻¹' H = H := by
      ext x
      have hsum : ∑ j : Fin 3, (P.symm x) j = ∑ j : Fin 3, x j :=
        Equiv.sum_comp τ.symm fun j => x j
      simp only [Fin.sum_univ_three] at hsum
      simp only [mem_preimage, H, mem_ofPred_eq, hsum]
    have hcut_P (v : Space) : halfCutPairs v (P '' box L) = halfCutPairs (P.symm v) (box L) := by
      have hsh : (· + v) '' (P '' box L) = P '' ((· + P.symm v) '' box L) := by
        ext x; simp only [mem_image]
        constructor
        · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
          exact ⟨y + P.symm v, ⟨y, hy, rfl⟩, by rw [P.map_add, P.apply_symm_apply]⟩
        · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
          exact ⟨P y, ⟨y, hy, rfl⟩, by rw [P.map_add, P.apply_symm_apply]⟩
      have hsd : symmDiff (P '' box L) ((· + v) '' (P '' box L)) =
          P.symm ⁻¹' symmDiff (box L) ((· + P.symm v) '' box L) := by
        rw [hsh, ← image_symmDiff P.injective, P.image_eq_preimage_symm]
      have mSD : MeasurableSet (symmDiff (box L) ((· + P.symm v) '' box L)) :=
        (measurableSet_cuboid 0 L).symmDiff (measurableSet_shift' _ (measurableSet_cuboid 0 L))
      have h1 : cutPairs v (P '' box L) = cutPairs (P.symm v) (box L) := by
        rw [cutPairs, cutPairs, Measure.real, Measure.real, hsd,
          P.symm.measurePreserving.measure_preimage mSD.nullMeasurableSet]
      have h2 : volume.real (symmDiff (P '' box L) ((· + v) '' (P '' box L)) ∩ H) =
          volume.real (symmDiff (box L) ((· + P.symm v) '' box L) ∩ H) := by
        have hinter : symmDiff (P '' box L) ((· + v) '' (P '' box L)) ∩ H =
            P.symm ⁻¹' (symmDiff (box L) ((· + P.symm v) '' box L) ∩ H) := by
          rw [hsd, preimage_inter, hPH]
        rw [Measure.real, Measure.real, hinter,
          P.symm.measurePreserving.measure_preimage (mSD.inter mH).nullMeasurableSet]
      rw [halfCutPairs, halfCutPairs, h1, h2]
    have hballP : P.symm ⁻¹' Metric.closedBall (0 : Space) ε = Metric.closedBall (0 : Space) ε := by
      ext v; simp [Metric.mem_closedBall, dist_zero_right]
    rw [hPbox, halfIsoPairs, halfIsoPairs]
    have h1 : (∫ v in Metric.closedBall (0 : Space) ε, halfCutPairs v (P '' box L)) =
        ∫ v in P.symm ⁻¹' Metric.closedBall (0 : Space) ε, halfCutPairs (P.symm v) (box L) := by
      rw [hballP]
      exact setIntegral_congr_fun measurableSet_closedBall fun v _ => hcut_P v
    rw [h1]
    exact P.symm.measurePreserving.setIntegral_preimage_emb
      P.symm.toHomeomorph.isOpenEmbedding.measurableEmbedding
      (fun v => halfCutPairs v (box L)) (Metric.closedBall (0 : Space) ε)
  obtain ⟨S₀', hS₀', hcell', hreg', hrot', hnull', hshare', hmono', X', hXblk', hXpos'⟩ :=
    isotropic_witness_meets_all_convex hε
  obtain ⟨σ₀, -, hblk₀, hpos₀, -, hball₀⟩ :=
    entropy_has_roundBody_factor hε hS₀' hcell' hreg' hrot' hnull' hshare'
      tendsto_const_nhds hmono'
  have hσ₀pos : 0 < σ₀ := hpos₀.mpr ⟨X', hXblk', hXpos'⟩
  let vNeg : Space := WithLp.toLp 2 ![-2 * R, -2 * R, -2 * R]
  let vPos : Space := WithLp.toLp 2 ![2 * R, 2 * R, 2 * R]
  set L : ℝ := σ₀ * ballWallArea R
  have hLpos : 0 < L := mul_pos hσ₀pos (by rw [ballWallArea]; positivity)
  have hneg_ten : Tendsto (perSquare (atRest (repairedHalfIso ε)) (Metric.ball vNeg R))
      atTop (𝓝 L) := by
    refine (hball₀ hR vNeg).congr' ?_
    filter_upwards [eventually_gt_atTop (ε / R)] with t ht
    have ht0 : 0 < t := lt_trans (by positivity) ht
    have hgap : ε < t * R := (div_lt_iff₀ hR).mp ht
    rw [perSquare, perSquare,
      atRest_repairedIso_gen hε (measurableSet_grown' ht0 Metric.isOpen_ball.measurableSet)
        (isBounded_grown' t Metric.isBounded_ball),
      hat (measurableSet_grown' ht0 Metric.isOpen_ball.measurableSet)
        (isBounded_grown' t Metric.isBounded_ball)]
    congr 1
    rw [isoPairs, halfIsoPairs]
    refine setIntegral_congr_fun measurableSet_closedBall fun w hw => ?_
    rw [Metric.mem_closedBall, dist_zero_right] at hw
    have hemp : symmDiff (grown t (Metric.ball vNeg R))
        ((· + w) '' grown t (Metric.ball vNeg R)) ∩ H = ∅ := by
      refine eq_empty_of_forall_notMem fun x ⟨hx, hxH⟩ => ?_
      have hxsum : x 0 + x 1 + x 2 < 0 := by
        have hball_sum (y : Space) (hy : y ∈ Metric.ball vNeg R) :
            y 0 + y 1 + y 2 < -3 * R := by
          rw [Metric.mem_ball, dist_eq_norm] at hy
          have hc (j : Fin 3) : |y j - vNeg j| < R :=
            lt_of_le_of_lt (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (y - vNeg) j) hy
          have h0 := (abs_lt.mp (hc 0)).2; have h1 := (abs_lt.mp (hc 1)).2
          have h2 := (abs_lt.mp (hc 2)).2
          simp only [vNeg, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h0 h1 h2
          linarith
        rcases hx with ⟨⟨y, hy, rfl⟩, _⟩ | ⟨⟨_, ⟨y, hy, rfl⟩, rfl⟩, _⟩
        · have hy' := hball_sum y hy
          simp only [PiLp.smul_apply, smul_eq_mul]; nlinarith
        · have hy' := hball_sum y hy
          have hwj (j : Fin 3) : |w j| ≤ ε :=
            le_trans (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le w j) hw
          have hw0 := (abs_le.mp (hwj 0)).2; have hw1 := (abs_le.mp (hwj 1)).2
          have hw2 := (abs_le.mp (hwj 2)).2
          simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; nlinarith
      have hxge : 0 ≤ x 0 + x 1 + x 2 := hxH
      linarith
    rw [halfCutPairs, hemp, Measure.real, measure_empty, ENNReal.toReal_zero, add_zero]
  have hpos_ten : Tendsto (perSquare (atRest (repairedHalfIso ε)) (Metric.ball vPos R))
      atTop (𝓝 (2 * L)) := by
    refine ((hball₀ hR vPos).const_mul 2).congr' ?_
    filter_upwards [eventually_gt_atTop (ε / R)] with t ht
    have ht0 : 0 < t := lt_trans (by positivity) ht
    have hgap : ε < t * R := (div_lt_iff₀ hR).mp ht
    rw [perSquare, perSquare, mul_div_assoc',
      atRest_repairedIso_gen hε (measurableSet_grown' ht0 Metric.isOpen_ball.measurableSet)
        (isBounded_grown' t Metric.isBounded_ball),
      hat (measurableSet_grown' ht0 Metric.isOpen_ball.measurableSet)
        (isBounded_grown' t Metric.isBounded_ball)]
    congr 1
    rw [isoPairs, halfIsoPairs, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_closedBall fun w hw => ?_
    rw [Metric.mem_closedBall, dist_zero_right] at hw
    have hsubH : symmDiff (grown t (Metric.ball vPos R))
        ((· + w) '' grown t (Metric.ball vPos R)) ⊆ H := by
      intro x hx
      change 0 ≤ x 0 + x 1 + x 2
      have hball_sum (y : Space) (hy : y ∈ Metric.ball vPos R) :
          3 * R < y 0 + y 1 + y 2 := by
        rw [Metric.mem_ball, dist_eq_norm] at hy
        have hc (j : Fin 3) : |y j - vPos j| < R :=
          lt_of_le_of_lt (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (y - vPos) j) hy
        have h0 := (abs_lt.mp (hc 0)).1; have h1 := (abs_lt.mp (hc 1)).1
        have h2 := (abs_lt.mp (hc 2)).1
        simp only [vPos, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h0 h1 h2
        linarith
      rcases hx with ⟨⟨y, hy, rfl⟩, _⟩ | ⟨⟨_, ⟨y, hy, rfl⟩, rfl⟩, _⟩
      · have hy' := hball_sum y hy
        simp only [PiLp.smul_apply, smul_eq_mul]; nlinarith
      · have hy' := hball_sum y hy
        have hwj (j : Fin 3) : |w j| ≤ ε :=
          le_trans (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le w j) hw
        have hw0 := (abs_le.mp (hwj 0)).1; have hw1 := (abs_le.mp (hwj 1)).1
        have hw2 := (abs_le.mp (hwj 2)).1
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; nlinarith
    rw [halfCutPairs, inter_eq_left.mpr hsubH, ← cutPairs]; ring
  have hnotreg : ¬ IsRegionEntropy (atRest (repairedHalfIso ε)) := fun hreg => by
    have hsh : Metric.ball vPos R = (· + (vPos - vNeg)) '' Metric.ball vNeg R := by
      ext x; simp only [mem_image, Metric.mem_ball, dist_eq_norm]
      constructor
      · intro hx
        refine ⟨x - (vPos - vNeg), ?_, sub_add_cancel _ _⟩
        have : x - (vPos - vNeg) - vNeg = x - vPos := by abel
        rwa [this]
      · rintro ⟨y, hy, rfl⟩
        have : y + (vPos - vNeg) - vPos = y - vNeg := by abel
        rwa [this]
    have heq_ten : Tendsto (perSquare (atRest (repairedHalfIso ε)) (Metric.ball vPos R))
        atTop (𝓝 L) := by
      refine hneg_ten.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with t ht
      rw [hsh]
      exact (perSquare_shift hreg Metric.isOpen_ball.measurableSet Metric.isBounded_ball _ ht).symm
    have h2L : L = 2 * L := tendsto_nhds_unique heq_ten hpos_ten
    linarith
  exact ⟨_, hS₀, hcell,
    fun X mX bX => by rw [hat mX bX]; exact hnn X mX bX,
    fun X Y mX bX mY bY => by
      rw [hat mX bX, hat mY bY, hat (mX.union mY) (bX.union bY),
        hat (mX.inter mY) (bX.subset inter_subset_left)]
      exact hssa X Y mX bX mY bY,
    fun X Y mX bX mY bY hd => by
      rw [hat mX bX, hat mY bY, hat (mX.union mY) (bX.union bY)]
      exact htri X Y mX bX mY bY hd,
    hnull, hshare, hturn, hnotreg, L, hLpos, hneg_ten, hpos_ten⟩

theorem irregular_open_set_diverges {ε : ℝ} (hε : 0 < ε) :
    IsOpen infiniteAreaBalls ∧ MeasurableSet infiniteAreaBalls ∧
      Bornology.IsBounded infiniteAreaBalls ∧ infiniteAreaBalls ⊆ box 1 ∧
      Tendsto (perSquare (atRest (repairedIso ε)) infiniteAreaBalls) atTop atTop := by
  have hopen : IsOpen infiniteAreaBalls :=
    isOpen_iUnion fun _ => isOpen_iUnion fun _ => isOpen_iUnion fun _ => Metric.isOpen_ball
  have hmeas : MeasurableSet infiniteAreaBalls := hopen.measurableSet
  have hball_coord (k : ℕ) (i j : Fin (2 ^ (k + 1))) {x : Space}
      (hx : x ∈ Metric.ball (slabBallCenter k i.val j.val) (slabBallRadius k)) :
      (5 / 4 : ℝ) * (2 : ℝ)⁻¹ ^ (k + 1) < x 0 ∧ x 0 < (7 / 4 : ℝ) * (2 : ℝ)⁻¹ ^ (k + 1) ∧
      ((i.val : ℝ) + 1 / 4) * (2 : ℝ)⁻¹ ^ (k + 1) < x 1 ∧
        x 1 < ((i.val : ℝ) + 3 / 4) * (2 : ℝ)⁻¹ ^ (k + 1) ∧
      ((j.val : ℝ) + 1 / 4) * (2 : ℝ)⁻¹ ^ (k + 1) < x 2 ∧
        x 2 < ((j.val : ℝ) + 3 / 4) * (2 : ℝ)⁻¹ ^ (k + 1) := by
    rw [Metric.mem_ball, dist_eq_norm] at hx
    have hrad : slabBallRadius k = (1 / 4 : ℝ) * (2 : ℝ)⁻¹ ^ (k + 1) := by
      rw [slabBallRadius, show k + 3 = (k + 1) + 2 by omega, pow_add]; norm_num; ring
    have hc (a : Fin 3) : |x a - slabBallCenter k i.val j.val a| <
        (1 / 4 : ℝ) * (2 : ℝ)⁻¹ ^ (k + 1) := by
      rw [← hrad]
      exact lt_of_le_of_lt
        (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x - slabBallCenter k i.val j.val) a)
        hx
    have h0 := abs_lt.mp (hc 0); have h1 := abs_lt.mp (hc 1); have h2 := abs_lt.mp (hc 2)
    simp only [slabBallCenter, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      at h0 h1 h2
    exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
  have hsub : infiniteAreaBalls ⊆ box 1 := by
    intro x hx
    obtain ⟨k, i, j, hxb⟩ := by simpa [infiniteAreaBalls] using hx
    have hc := hball_coord k i j hxb
    have hp : (0 : ℝ) < (2 : ℝ)⁻¹ ^ (k + 1) := by positivity
    have hple : (2 : ℝ)⁻¹ ^ (k + 1) ≤ 1 / 2 := by
      rw [pow_succ']
      have hle1 : (2 : ℝ)⁻¹ ^ k ≤ 1 := pow_le_one₀ (by positivity) (by norm_num)
      linarith
    have hi1 : ((i.val : ℝ) + 1) * (2 : ℝ)⁻¹ ^ (k + 1) ≤ 1 := by
      have hi : ((i.val : ℝ) + 1) ≤ ((2 ^ (k + 1) : ℕ) : ℝ) := by exact_mod_cast i.isLt
      have hinv : ((2 ^ (k + 1) : ℕ) : ℝ) * (2 : ℝ)⁻¹ ^ (k + 1) = 1 := by
        rw [Nat.cast_pow, Nat.cast_ofNat, ← mul_pow]; norm_num
      nlinarith
    have hj1 : ((j.val : ℝ) + 1) * (2 : ℝ)⁻¹ ^ (k + 1) ≤ 1 := by
      have hj : ((j.val : ℝ) + 1) ≤ ((2 ^ (k + 1) : ℕ) : ℝ) := by exact_mod_cast j.isLt
      have hinv : ((2 ^ (k + 1) : ℕ) : ℝ) * (2 : ℝ)⁻¹ ^ (k + 1) = 1 := by
        rw [Nat.cast_pow, Nat.cast_ofNat, ← mul_pow]; norm_num
      nlinarith
    intro a; fin_cases a
    · simp only [Fin.zero_eta, Pi.zero_apply, Pi.one_apply]
      exact ⟨by linarith, by linarith⟩
    · simp only [Fin.mk_one, Pi.zero_apply, Pi.one_apply]
      have : (0 : ℝ) ≤ i.val := Nat.cast_nonneg _
      exact ⟨by nlinarith, by nlinarith⟩
    · simp only [Fin.reduceFinMk, Pi.zero_apply, Pi.one_apply]
      have : (0 : ℝ) ≤ j.val := Nat.cast_nonneg _
      exact ⟨by nlinarith, by nlinarith⟩
  have hbdd : Bornology.IsBounded infiniteAreaBalls := (isBounded_cuboid 0 1).subset hsub
  obtain ⟨S₀, hS₀, hcell, hreg, hrot, hnull, hshare, hmono, X₀, hXblk, hXpos⟩ :=
    isotropic_witness_meets_all_convex hε
  obtain ⟨σ, hσ0, hblk, hpos, -, hball_ten⟩ :=
    entropy_has_roundBody_factor hε hS₀ hcell hreg hrot hnull hshare tendsto_const_nhds hmono
  have hσpos : 0 < σ := hpos.mpr ⟨X₀, hXblk, hXpos⟩
  have hdiv : Tendsto (perSquare (atRest (repairedIso ε)) infiniteAreaBalls) atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro M
    obtain ⟨K, hK⟩ := exists_nat_gt ((M + 1) / (σ * (Real.pi / 4)))
    let Idx := (k : Fin K) × Fin (2 ^ (k.val + 1)) × Fin (2 ^ (k.val + 1))
    let B (p : Idx) : Set Space :=
      Metric.ball (slabBallCenter p.1.val p.2.1.val p.2.2.val) (slabBallRadius p.1.val)
    let U_K : Set Space := ⋃ p ∈ (Finset.univ : Finset Idx), B p
    let Rest_K : Set Space := infiniteAreaBalls \ U_K
    have hsep_B : ∀ p ∈ (Finset.univ : Finset Idx), ∀ q ∈ (Finset.univ : Finset Idx), p ≠ q →
        ∃ δ > 0, ∀ x ∈ B p, ∀ y ∈ B q, δ ≤ ‖x - y‖ := by
      intro p _ q _ hpq
      by_cases hk : p.1 = q.1
      · refine ⟨(1 / 2 : ℝ) * (2 : ℝ)⁻¹ ^ (p.1.val + 1), by positivity, fun x hx y hy => ?_⟩
        have hxc := hball_coord p.1.val p.2.1 p.2.2 hx
        have hyc := hball_coord q.1.val q.2.1 q.2.2 hy
        have hq_pow : (2 : ℝ)⁻¹ ^ (q.1.val + 1) = (2 : ℝ)⁻¹ ^ (p.1.val + 1) := by
          rw [congrArg Fin.val hk]
        rw [hq_pow] at hyc
        have hne : p.2.1.val ≠ q.2.1.val ∨ p.2.2.val ≠ q.2.2.val := by
          by_contra! h
          apply hpq
          cases p with | mk pk p2 =>
          cases q with | mk qk q2 =>
          dsimp only at hk h
          subst hk
          congr 1
          exact Prod.ext (Fin.ext h.1) (Fin.ext h.2)
        have hpos : (0 : ℝ) < (2 : ℝ)⁻¹ ^ (p.1.val + 1) := by positivity
        rcases hne with hi | hj
        · have habs : (1 / 2 : ℝ) * (2 : ℝ)⁻¹ ^ (p.1.val + 1) ≤ |x 1 - y 1| := by
            rcases lt_or_gt_of_ne hi with hlt | hgt
            · have h1 : (p.2.1.val : ℝ) + 1 ≤ (q.2.1.val : ℝ) := by
                exact_mod_cast Nat.succ_le_of_lt hlt
              rw [abs_sub_comm]
              exact le_trans (by nlinarith) (le_abs_self _)
            · have h1 : (q.2.1.val : ℝ) + 1 ≤ (p.2.1.val : ℝ) := by
                exact_mod_cast Nat.succ_le_of_lt hgt
              exact le_trans (by nlinarith) (le_abs_self _)
          exact habs.trans (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x - y) 1)
        · have habs : (1 / 2 : ℝ) * (2 : ℝ)⁻¹ ^ (p.1.val + 1) ≤ |x 2 - y 2| := by
            rcases lt_or_gt_of_ne hj with hlt | hgt
            · have h1 : (p.2.2.val : ℝ) + 1 ≤ (q.2.2.val : ℝ) := by
                exact_mod_cast Nat.succ_le_of_lt hlt
              rw [abs_sub_comm]
              exact le_trans (by nlinarith) (le_abs_self _)
            · have h1 : (q.2.2.val : ℝ) + 1 ≤ (p.2.2.val : ℝ) := by
                exact_mod_cast Nat.succ_le_of_lt hgt
              exact le_trans (by nlinarith) (le_abs_self _)
          exact habs.trans (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x - y) 2)
      · have hne : p.1.val ≠ q.1.val := fun h => hk (Fin.ext h)
        refine ⟨(3 / 8 : ℝ) * (2 : ℝ)⁻¹ ^ (max p.1.val q.1.val + 1), by positivity,
          fun x hx y hy => ?_⟩
        have hxc := hball_coord p.1.val p.2.1 p.2.2 hx
        have hyc := hball_coord q.1.val q.2.1 q.2.2 hy
        have h0_bound : (3 / 8 : ℝ) * (2 : ℝ)⁻¹ ^ (max p.1.val q.1.val + 1) ≤ |x 0 - y 0| := by
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have hqle : (2 : ℝ)⁻¹ ^ (q.1.val + 1) ≤ (1 / 2 : ℝ) * (2 : ℝ)⁻¹ ^ (p.1.val + 1) := by
              calc (2 : ℝ)⁻¹ ^ (q.1.val + 1)
                  ≤ (2 : ℝ)⁻¹ ^ ((p.1.val + 1) + 1) :=
                    pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega)
                _ = (1 / 2 : ℝ) * (2 : ℝ)⁻¹ ^ (p.1.val + 1) := by rw [pow_succ']; norm_num
            have hmle : (2 : ℝ)⁻¹ ^ (max p.1.val q.1.val + 1) ≤ (2 : ℝ)⁻¹ ^ (p.1.val + 1) :=
              pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega)
            exact le_trans (by linarith) (le_abs_self _)
          · have hple : (2 : ℝ)⁻¹ ^ (p.1.val + 1) ≤ (1 / 2 : ℝ) * (2 : ℝ)⁻¹ ^ (q.1.val + 1) := by
              calc (2 : ℝ)⁻¹ ^ (p.1.val + 1)
                  ≤ (2 : ℝ)⁻¹ ^ ((q.1.val + 1) + 1) :=
                    pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega)
                _ = (1 / 2 : ℝ) * (2 : ℝ)⁻¹ ^ (q.1.val + 1) := by rw [pow_succ']; norm_num
            have hmle : (2 : ℝ)⁻¹ ^ (max p.1.val q.1.val + 1) ≤ (2 : ℝ)⁻¹ ^ (q.1.val + 1) :=
              pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega)
            rw [abs_sub_comm]
            exact le_trans (by linarith) (le_abs_self _)
        exact h0_bound.trans (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x - y) 0)
    have hU_ten := finset_separated_union_has_surface_factor hreg hblk
      (Finset.univ : Finset Idx) B (fun p => σ * ballWallArea (slabBallRadius p.1.val))
      (fun _ _ => Metric.isOpen_ball.measurableSet) (fun _ _ => Metric.isBounded_ball) hsep_B
      (fun p _ => hball_ten (by rw [slabBallRadius]; positivity) _)
    have hU_sum : (∑ p : Idx, σ * ballWallArea (slabBallRadius p.1.val)) =
        σ * ((K : ℝ) * (Real.pi / 4)) := by
      rw [← Finset.mul_sum]
      congr 1
      rw [Fintype.sum_sigma]
      have hterm (k : Fin K) :
          (∑ pq : Fin (2 ^ (k.val + 1)) × Fin (2 ^ (k.val + 1)),
            ballWallArea (slabBallRadius k.val)) = Real.pi / 4 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul,
          ballWallArea, slabBallRadius, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
        have hpow : (2 : ℝ)⁻¹ ^ (k.val + 3) = (2 : ℝ)⁻¹ ^ (k.val + 1) * (1 / 4 : ℝ) := by
          rw [show k.val + 3 = (k.val + 1) + 2 by omega, pow_add]; norm_num
        have hinv : (2 : ℝ) ^ (k.val + 1) * (2 : ℝ)⁻¹ ^ (k.val + 1) = 1 := by
          rw [← mul_pow]; norm_num
        rw [hpow]
        calc ((2 : ℝ) ^ (k.val + 1) * (2 : ℝ) ^ (k.val + 1)) *
            (4 * Real.pi * ((2 : ℝ)⁻¹ ^ (k.val + 1) * (1 / 4)) ^ 2)
            = ((2 : ℝ) ^ (k.val + 1) * (2 : ℝ)⁻¹ ^ (k.val + 1)) ^ 2 * (Real.pi / 4) := by ring
          _ = 1 ^ 2 * (Real.pi / 4) := by rw [hinv]
          _ = Real.pi / 4 := by ring
      simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [hU_sum] at hU_ten
    have mU : MeasurableSet U_K :=
      Finset.measurableSet_biUnion _ fun _ _ => Metric.isOpen_ball.measurableSet
    have hUsub : U_K ⊆ infiniteAreaBalls := by
      intro x hx
      obtain ⟨p, -, hxp⟩ := mem_iUnion₂.mp hx
      exact mem_iUnion.mpr ⟨p.1.val, mem_iUnion.mpr ⟨p.2.1, mem_iUnion.mpr ⟨p.2.2, hxp⟩⟩⟩
    have bU : Bornology.IsBounded U_K := hbdd.subset hUsub
    have hsep_UR : ∀ x ∈ U_K, ∀ y ∈ Rest_K,
        (3 / 8 : ℝ) * (2 : ℝ)⁻¹ ^ K ≤ ‖x - y‖ := by
      intro x hx y hy
      obtain ⟨p, -, hxp⟩ := mem_iUnion₂.mp hx
      obtain ⟨k', i', j', hyb⟩ := by simpa [infiniteAreaBalls] using hy.1
      have hk' : K ≤ k' := by
        by_contra! hlt
        exact hy.2 (mem_iUnion₂.mpr ⟨⟨⟨k', hlt⟩, i', j'⟩, Finset.mem_univ _, hyb⟩)
      have hxc := hball_coord p.1.val p.2.1 p.2.2 hxp
      have hyc := hball_coord k' i' j' hyb
      have hpx : (2 : ℝ)⁻¹ ^ K ≤ (2 : ℝ)⁻¹ ^ (p.1.val + 1) :=
        pow_le_pow_of_le_one (by positivity) (by norm_num) p.1.isLt
      have hqy : (2 : ℝ)⁻¹ ^ (k' + 1) ≤ (1 / 2 : ℝ) * (2 : ℝ)⁻¹ ^ K := by
        calc (2 : ℝ)⁻¹ ^ (k' + 1)
            ≤ (2 : ℝ)⁻¹ ^ (K + 1) :=
              pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega)
          _ = (1 / 2 : ℝ) * (2 : ℝ)⁻¹ ^ K := by rw [pow_succ']; norm_num
      have h0 : (3 / 8 : ℝ) * (2 : ℝ)⁻¹ ^ K ≤ |x 0 - y 0| :=
        le_trans (by linarith) (le_abs_self _)
      exact h0.trans (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x - y) 0)
    have hsh0 := separated_shared_isLittleO hreg hblk mU bU (hmeas.diff mU)
      (hbdd.subset Set.sdiff_subset) (by positivity : 0 < (3 / 8 : ℝ) * (2 : ℝ)⁻¹ ^ K) hsep_UR
    have hsh_ten : Tendsto (fun t => perSquare (atRest (repairedIso ε)) U_K t +
        perSquare (atRest (repairedIso ε)) Rest_K t -
        perSquare (atRest (repairedIso ε)) infiniteAreaBalls t) atTop (𝓝 0) := by
      have hunion : U_K ∪ Rest_K = infiniteAreaBalls := Set.union_sdiff_cancel hUsub
      rw [← hunion]
      have h1 := hsh0.tendsto_div_nhds_zero
      refine h1.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with t ht
      simp only [perSquare, add_div, sub_div, grown_union, Rest_K]
    have hU_ev := eventually_atTop.mpr ((Metric.tendsto_atTop.mp hU_ten) (1 / 2) (by norm_num))
    have hsh_ev := eventually_atTop.mpr ((Metric.tendsto_atTop.mp hsh_ten) (1 / 2) (by norm_num))
    have hall : ∀ᶠ t in atTop, M ≤ perSquare (atRest (repairedIso ε)) infiniteAreaBalls t := by
      filter_upwards [hU_ev, hsh_ev, eventually_gt_atTop 0] with t htU htS ht0
      rw [Real.dist_eq, abs_lt] at htU
      rw [Real.dist_eq, sub_zero, abs_lt] at htS
      have hRnn : 0 ≤ perSquare (atRest (repairedIso ε)) Rest_K t :=
        div_nonneg (hreg.nonneg _ (measurableSet_grown' ht0 (hmeas.diff mU))
          (isBounded_grown' t (hbdd.subset Set.sdiff_subset))) (sq_nonneg t)
      have hKM : M + 1 < σ * ((K : ℝ) * (Real.pi / 4)) := by
        have h1 := (div_lt_iff₀ (show 0 < σ * (Real.pi / 4) by positivity)).mp hK
        linarith
      linarith
    exact eventually_atTop.mp hall
  exact ⟨hopen, hmeas, hbdd, hsub, hdiv⟩

assert_no_sorry hemisphereWallArea_smul
assert_no_sorry capsuleWallArea_smul
assert_no_sorry sphericalShellWallArea_smul
assert_no_sorry annularCylWallArea_smul
assert_no_sorry spoolWallArea_smul
assert_no_sorry nestedBallInShellWallArea_smul
assert_no_sorry sphericalShellWallArea_lt_axisStaircase
assert_no_sorry annularCylWallArea_lt_axisStaircase
assert_no_sorry not_convex_sphericalShell
assert_no_sorry not_convex_annularCyl
assert_no_sorry not_convex_spool
assert_no_sorry ellipsoid_convex_bounded_interior
assert_no_sorry separated_shared_isLittleO
assert_no_sorry separated_union_has_surface_factor
assert_no_sorry finset_separated_union_has_surface_factor
assert_no_sorry plane_gluing_shared_tendsto
assert_no_sorry plane_gluing_has_surface_factor
assert_no_sorry box_diff_has_surface_factor
assert_no_sorry convexWallArea_mono
assert_no_sorry convexWallArea_polySet
assert_no_sorry convexBody_has_surface_factor_of_factor
assert_no_sorry convexWallArea_ball
assert_no_sorry convexWallArea_cyl
assert_no_sorry convexWallArea_hemisphere
assert_no_sorry convexWallArea_ellipsoid_bounds
assert_no_sorry ellipsoid_has_surface_factor_of_factor
assert_no_sorry capsule_has_surface_factor_of_factor
assert_no_sorry convexWallArea_capsule
assert_no_sorry convex_shell_has_surface_factor_of_factor
assert_no_sorry sphericalShell_has_surface_factor_of_factor
assert_no_sorry annularCyl_has_surface_factor_of_factor
assert_no_sorry spool_has_surface_factor_of_factor
assert_no_sorry nestedBallInShell_has_surface_factor_of_factor
assert_no_sorry entropy_has_smoothAndNonConvex_factor
assert_no_sorry isotropic_witness_smooth_and_nonconvex
assert_no_sorry axis_rules_fail_on_nonconvex_shells
assert_no_sorry inhomogeneous_breaks_universal_factor
assert_no_sorry irregular_open_set_diverges

assert_pure_kernel convexWallArea
assert_pure_kernel ellipsoid
assert_pure_kernel hemisphere
assert_pure_kernel hemisphereWallArea
assert_pure_kernel capsule
assert_pure_kernel capsuleWallArea
assert_pure_kernel sphericalShell
assert_pure_kernel sphericalShellWallArea
assert_pure_kernel annularCyl
assert_pure_kernel annularCylWallArea
assert_pure_kernel spool
assert_pure_kernel spoolWallArea
assert_pure_kernel nestedBallInShell
assert_pure_kernel nestedBallInShellWallArea
assert_pure_kernel halfCutPairs
assert_pure_kernel halfIsoPairs
assert_pure_kernel repairedHalfIso
assert_pure_kernel slabBallCenter
assert_pure_kernel slabBallRadius
assert_pure_kernel infiniteAreaBalls
assert_pure_kernel hemisphereWallArea_smul
assert_pure_kernel capsuleWallArea_smul
assert_pure_kernel sphericalShellWallArea_smul
assert_pure_kernel annularCylWallArea_smul
assert_pure_kernel spoolWallArea_smul
assert_pure_kernel nestedBallInShellWallArea_smul
assert_pure_kernel sphericalShellWallArea_lt_axisStaircase
assert_pure_kernel annularCylWallArea_lt_axisStaircase
assert_pure_kernel not_convex_sphericalShell
assert_pure_kernel not_convex_annularCyl
assert_pure_kernel not_convex_spool
assert_pure_kernel ellipsoid_convex_bounded_interior
assert_pure_kernel separated_shared_isLittleO
assert_pure_kernel separated_union_has_surface_factor
assert_pure_kernel finset_separated_union_has_surface_factor
assert_pure_kernel plane_gluing_shared_tendsto
assert_pure_kernel plane_gluing_has_surface_factor
assert_pure_kernel box_diff_has_surface_factor
assert_pure_kernel convexWallArea_mono
assert_pure_kernel convexWallArea_polySet
assert_pure_kernel convexBody_has_surface_factor_of_factor
assert_pure_kernel convexWallArea_ball
assert_pure_kernel convexWallArea_cyl
assert_pure_kernel convexWallArea_hemisphere
assert_pure_kernel convexWallArea_ellipsoid_bounds
assert_pure_kernel ellipsoid_has_surface_factor_of_factor
assert_pure_kernel capsule_has_surface_factor_of_factor
assert_pure_kernel convexWallArea_capsule
assert_pure_kernel convex_shell_has_surface_factor_of_factor
assert_pure_kernel sphericalShell_has_surface_factor_of_factor
assert_pure_kernel annularCyl_has_surface_factor_of_factor
assert_pure_kernel spool_has_surface_factor_of_factor
assert_pure_kernel nestedBallInShell_has_surface_factor_of_factor
assert_pure_kernel entropy_has_smoothAndNonConvex_factor
assert_pure_kernel isotropic_witness_smooth_and_nonconvex
assert_pure_kernel axis_rules_fail_on_nonconvex_shells
assert_pure_kernel inhomogeneous_breaks_universal_factor
assert_pure_kernel irregular_open_set_diverges

assert_statement_coupled separated_shared_isLittleO
  [IsRegionEntropy, HasBlockSurfaceFactor, grown]
assert_statement_coupled separated_union_has_surface_factor
  [IsRegionEntropy, HasBlockSurfaceFactor, perSquare]
assert_statement_coupled finset_separated_union_has_surface_factor
  [IsRegionEntropy, HasBlockSurfaceFactor, perSquare]
assert_statement_coupled plane_gluing_shared_tendsto
  [IsRegionEntropy, RotationInvariant, HasBlockSurfaceFactor, perSquare, orthoFrame]
assert_statement_coupled plane_gluing_has_surface_factor
  [IsRegionEntropy, RotationInvariant, HasBlockSurfaceFactor, perSquare, orthoFrame]
assert_statement_coupled box_diff_has_surface_factor
  [IsRegionEntropy, HasBlockSurfaceFactor, perSquare, cuboid, wallArea]
set_option maxHeartbeats 1600000 in
assert_statement_coupled convexBody_has_surface_factor_of_factor
  [IsRegionEntropy, RotationInvariant, NullInsensitive, ShareFadesAcross,
    HasBlockSurfaceFactor, ConvexMonotone, perSquare, convexWallArea]
set_option maxHeartbeats 1600000 in
assert_statement_coupled ellipsoid_has_surface_factor_of_factor
  [IsRegionEntropy, RotationInvariant, NullInsensitive, ShareFadesAcross,
    HasBlockSurfaceFactor, ConvexMonotone, perSquare, ellipsoid, convexWallArea]
set_option maxHeartbeats 2400000 in
assert_statement_coupled capsule_has_surface_factor_of_factor
  [IsRegionEntropy, RotationInvariant, NullInsensitive, ShareFadesAcross,
    HasBlockSurfaceFactor, ConvexMonotone, perSquare, capsule, capsuleWallArea]
set_option maxHeartbeats 1600000 in
assert_statement_coupled convex_shell_has_surface_factor_of_factor
  [IsRegionEntropy, RotationInvariant, NullInsensitive, ShareFadesAcross,
    HasBlockSurfaceFactor, ConvexMonotone, perSquare, convexWallArea]
assert_statement_coupled sphericalShell_has_surface_factor_of_factor
  [IsRegionEntropy, RotationInvariant, NullInsensitive, ShareFadesAcross,
    HasBlockSurfaceFactor, ConvexMonotone, perSquare, sphericalShellWallArea]
set_option maxHeartbeats 1600000 in
assert_statement_coupled annularCyl_has_surface_factor_of_factor
  [IsRegionEntropy, RotationInvariant, NullInsensitive, ShareFadesAcross,
    HasBlockSurfaceFactor, ConvexMonotone, perSquare, annularCyl, annularCylWallArea]
assert_statement_coupled spool_has_surface_factor_of_factor
  [IsRegionEntropy, RotationInvariant, NullInsensitive, ShareFadesAcross,
    HasBlockSurfaceFactor, ConvexMonotone, perSquare, spool, spoolWallArea]
set_option maxHeartbeats 1600000 in
assert_statement_coupled nestedBallInShell_has_surface_factor_of_factor
  [IsRegionEntropy, RotationInvariant, NullInsensitive, ShareFadesAcross,
    HasBlockSurfaceFactor, ConvexMonotone, perSquare, nestedBallInShell, nestedBallInShellWallArea]
set_option maxHeartbeats 3200000 in
assert_statement_coupled entropy_has_smoothAndNonConvex_factor
  [IsCellEntropyUpTo, IsRegionEntropy, RotationInvariant, NullInsensitive, ShareFadesAcross,
    ConvexMonotone, atRest, HasBlockSurfaceFactor, blocks, perSquare, convexWallArea,
    capsule, capsuleWallArea, sphericalShellWallArea, annularCyl, annularCylWallArea,
    spool, spoolWallArea, nestedBallInShell, nestedBallInShellWallArea]
assert_statement_coupled isotropic_witness_smooth_and_nonconvex
  [repairedIso, atRest, HasBlockSurfaceFactor, perSquare, ellipsoid, convexWallArea,
    capsule, capsuleWallArea, sphericalShell, sphericalShellWallArea, annularCyl,
    annularCylWallArea, spool, spoolWallArea, nestedBallInShell, nestedBallInShellWallArea]
assert_statement_coupled axis_rules_fail_on_nonconvex_shells
  [repairedAxisRegion, IsCellEntropyUpTo, IsRegionEntropy, NullInsensitive, ShareFadesAcross,
    SameInAllDirections, ConvexMonotone, HasBlockSurfaceFactor, RotationInvariant, atRest,
    perSquare, sphericalShell, sphericalShellWallArea, annularCyl, annularCylWallArea]
assert_statement_coupled inhomogeneous_breaks_universal_factor
  [repairedHalfIso, IsCellEntropyUpTo, IsRegionEntropy, NullInsensitive, ShareFadesAcross,
    SameInAllDirections, atRest, perSquare]
assert_statement_coupled irregular_open_set_diverges
  [infiniteAreaBalls, box, repairedIso, atRest, perSquare]

end PhysProof.Gravity.SmoothAndNonConvexSurfaceFactor
