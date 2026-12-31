import PhysProof.Physics.Gravity.RoundBodySurfaceFactor

/-! Smooth and Non-Convex Surface Factor — Under round-body rules (shift, O(3), fading, convex monotonicity), convex bodies, separated unions, plane-glued bodies, and convex shells share one factor; flat space, factor size unfixed. -/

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
  rw [sphericalShellWallArea, ballWallArea, ballWallArea]
  have h1 : 0 < R₁ ^ 2 := sq_pos_of_pos hR₁
  have h2 : 0 < R₂ ^ 2 := sq_pos_of_pos hR₂
  nlinarith [Real.pi_pos]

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
      simp [u] at h0 h1 h2 <;> linarith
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
    · push_neg at hex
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
  sorry

theorem sphericalShell_has_surface_factor_of_factor {s : Set Space → ℝ} {ε σ : ℝ} {η : ℝ → ℝ}
    (hs : IsRegionEntropy s) (hrot : RotationInvariant s) (hnull : NullInsensitive s)
    (hε : 0 < ε) (hshare : ShareFadesAcross s ε η) (hη : Tendsto η atTop (𝓝 0))
    (hblk : HasBlockSurfaceFactor s σ) (hmono : ConvexMonotone s)
    {R₁ R₂ : ℝ} (hR₁ : 0 < R₁) (v₁ v₂ : Space) (hfit : ‖v₁ - v₂‖ + R₁ < R₂) :
    Tendsto (perSquare s (Metric.ball v₂ R₂ \ Metric.ball v₁ R₁)) atTop
      (𝓝 (σ * sphericalShellWallArea R₁ R₂)) := by
  sorry

theorem annularCyl_has_surface_factor_of_factor {s : Set Space → ℝ} {ε σ : ℝ} {η : ℝ → ℝ}
    (hs : IsRegionEntropy s) (hrot : RotationInvariant s) (hnull : NullInsensitive s)
    (hε : 0 < ε) (hshare : ShareFadesAcross s ε η) (hη : Tendsto η atTop (𝓝 0))
    (hblk : HasBlockSurfaceFactor s σ) (hmono : ConvexMonotone s)
    {R₁ R₂ h : ℝ} (hR₁ : 0 < R₁) (hR : R₁ < R₂) (hh : 0 < h)
    (Q : Space ≃ₗᵢ[ℝ] Space) (v : Space) :
    Tendsto (perSquare s ((· + v) '' (Q '' annularCyl R₁ R₂ h))) atTop
      (𝓝 (σ * annularCylWallArea R₁ R₂ h)) := by
  sorry

theorem spool_has_surface_factor_of_factor {s : Set Space → ℝ} {ε σ : ℝ} {η : ℝ → ℝ}
    (hs : IsRegionEntropy s) (hrot : RotationInvariant s) (hnull : NullInsensitive s)
    (hε : 0 < ε) (hshare : ShareFadesAcross s ε η) (hη : Tendsto η atTop (𝓝 0))
    (hblk : HasBlockSurfaceFactor s σ) (hmono : ConvexMonotone s)
    {R₁ h₁ R₂ h₂ : ℝ} (hR₁ : 0 < R₁) (hR : R₁ < R₂) (hh₁ : 0 < h₁) (hh₂ : 0 < h₂)
    (Q : Space ≃ₗᵢ[ℝ] Space) (v : Space) :
    Tendsto (perSquare s ((· + v) '' (Q '' spool R₁ h₁ R₂ h₂))) atTop
      (𝓝 (σ * spoolWallArea R₁ h₁ R₂ h₂)) := by
  sorry

theorem nestedBallInShell_has_surface_factor_of_factor {s : Set Space → ℝ} {ε σ : ℝ} {η : ℝ → ℝ}
    (hs : IsRegionEntropy s) (hrot : RotationInvariant s) (hnull : NullInsensitive s)
    (hε : 0 < ε) (hshare : ShareFadesAcross s ε η) (hη : Tendsto η atTop (𝓝 0))
    (hblk : HasBlockSurfaceFactor s σ) (hmono : ConvexMonotone s)
    {R₀ R₁ R₂ : ℝ} (hR₀ : 0 < R₀) (h01 : R₀ < R₁) (h12 : R₁ < R₂) (v : Space) :
    Tendsto (perSquare s ((· + v) '' nestedBallInShell R₀ R₁ R₂)) atTop
      (𝓝 (σ * nestedBallInShellWallArea R₀ R₁ R₂)) := by
  sorry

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
  sorry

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
  sorry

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
  sorry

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
  sorry

theorem irregular_open_set_diverges {ε : ℝ} (hε : 0 < ε) :
    IsOpen infiniteAreaBalls ∧ MeasurableSet infiniteAreaBalls ∧
      Bornology.IsBounded infiniteAreaBalls ∧ infiniteAreaBalls ⊆ box 1 ∧
      Tendsto (perSquare (atRest (repairedIso ε)) infiniteAreaBalls) atTop atTop := by
  sorry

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

end PhysProof.Gravity.SmoothAndNonConvexSurfaceFactor
