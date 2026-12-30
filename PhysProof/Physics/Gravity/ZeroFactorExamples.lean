import PhysProof.Physics.Gravity.PositiveSurfaceFactor
import PhysProof.Physics.Gravity.SurfaceFactorExample

/-! What a Factor Above Zero Needs — One secret known everywhere breaks only fading, one particle at a fixed place only the sameness of places; both have entropy, but factor 0. With a suitable limit per cell, each factor above 0 occurs. -/

open Set Filter Topology Asymptotics PhysProof.Gravity.CellEntropyBound
  PhysProof.Gravity.CellEntropyLimitedFrames PhysProof.Gravity.CellEntropyExamples
  PhysProof.Gravity.BoxEntropy PhysProof.Gravity.LargeBoxEntropy
  PhysProof.Gravity.OneSurfaceFactor PhysProof.Gravity.BoxEntropyExamples
  PhysProof.Gravity.BoxEntropyGrid PhysProof.Gravity.SurfaceFactorExample
open scoped ENNReal

noncomputable section

namespace PhysProof.Gravity.ZeroFactorExamples

open Classical in
def oneSecret (A : Set (Fin 4 → ℝ)) : ℝ≥0∞ := if A.Nonempty then 1 else 0

open Classical in
theorem atRest_oneSecret (X : Set Space) : atRest oneSecret X = if X.Nonempty then 1 else 0 := by
  rw [atRest, oneSecret, slice, image_nonempty]
  split_ifs <;> simp

theorem hasSurfaceFactor_zero_of_le {s : Set Space → ℝ} {K : ℝ}
    (h : ∀ L, |s (box L)| ≤ K) : HasSurfaceFactor s 0 := fun L _ => by
  simp only [zero_mul, sub_zero]
  refine IsBigO.trans_isLittleO (g := fun _ => K) (.of_bound 1 (.of_forall fun t => ?_))
    (isLittleO_const_left.mpr (.inr ?_))
  · rw [one_mul, Real.norm_eq_abs]
    exact (h _).trans (le_abs_self K)
  · exact tendsto_norm_atTop_atTop.comp (tendsto_pow_atTop two_ne_zero)

theorem box_nonempty_iff (L : Fin 3 → ℝ) : (box L).Nonempty ↔ ∀ j, 0 < L j := by
  constructor
  · rintro ⟨x, hx⟩ j
    exact (hx j).1.trans_lt (hx j).2
  · exact fun h => ⟨0, fun j => ⟨le_rfl, by simpa using h j⟩⟩

theorem box_turned_nonempty_iff (L : Fin 3 → ℝ) (σ : Equiv.Perm (Fin 3)) :
    (box (L ∘ σ)).Nonempty ↔ (box L).Nonempty := by
  rw [box_nonempty_iff, box_nonempty_iff]
  exact σ.forall_congr_left.trans (by simp)

theorem one_secret_breaks_only_fading {ε : ℝ} (hε : 0 < ε) :
    ∃ S : Set (Fin 4 → ℝ) → ℝ≥0∞, (∀ Γ, IsCellEntropyUpTo S ε 1 Γ) ∧
      IsBlockEntropy (atRest S) ∧ SameInAllDirections (atRest S) ∧
        HasSurfaceFactor (atRest S) 0 ∧ (∀ X : Set Space, X.Nonempty → atRest S X = 1) ∧
          ∀ η : ℝ → ℝ, Tendsto η atTop (𝓝 0) → ¬ ShareFadesAcross (atRest S) ε η := by
  classical
  refine ⟨oneSecret, fun Γ => ⟨fun A B _ => ?_, fun X τ v _ _ _ => ?_, fun i η _ a A _ => ?_⟩,
    ⟨fun X _ => ?_, fun X _ Y _ => ?_, fun X _ Y _ _ => ?_, fun a X _ => ?_⟩, fun L σ => ?_,
    hasSurfaceFactor_zero_of_le (K := 1) fun L => ?_, fun X hX => ?_, fun η hη h => ?_⟩
  · simp only [oneSecret, union_nonempty]
    split_ifs <;> simp_all
  · simp only [oneSecret, slice, image_nonempty]
  · rw [oneSecret]
    split_ifs <;> simp
  · rw [atRest_oneSecret]
    split_ifs <;> norm_num
  · simp only [atRest_oneSecret, union_nonempty]
    have h1 : (X ∩ Y).Nonempty → X.Nonempty ∧ Y.Nonempty := fun h => ⟨h.left, h.right⟩
    split_ifs <;> first | (exfalso; tauto) | norm_num
  · simp only [atRest_oneSecret, union_nonempty]
    split_ifs <;> first | (exfalso; tauto) | norm_num
  · simp only [atRest_oneSecret, image_nonempty]
  · simp only [atRest_oneSecret, box_turned_nonempty_iff]
  · rw [atRest_oneSecret]
    split_ifs <;> norm_num
  · rw [atRest_oneSecret, ite_eq_left hX]
  · obtain ⟨g, h1, h2⟩ := (((tendsto_order.mp hη).2 (1 / ε ^ 2) (by positivity)).and
      (eventually_ge_atTop ε)).exists
    have h3 := h (fun _ => ε) 0 0 ε (ε + g) (ε + g + ε) (fun _ _ => le_rfl) (by linarith)
      (by linarith) (by linarith)
    have hne (u : ℝ) (hu : 0 ≤ u) : (slab (fun _ => ε) 0 (Ico u (u + ε))).Nonempty :=
      ⟨EuclideanSpace.single 0 u, by simp [hε], fun j hj => by simp [hj, hε]⟩
    have h4 := hne 0 le_rfl
    have h5 := hne (ε + g) (by linarith)
    rw [zero_add] at h4
    rw [shared, slab_union] at h3
    simp only [atRest_oneSecret, union_nonempty, h4, h5, true_or, ite_true,
      Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ (0 : Fin 3)),
      Finset.card_univ, Fintype.card_fin] at h3
    have h6 := mul_lt_mul_of_pos_right h1 (show 0 < ε ^ 2 by positivity)
    rw [div_mul_cancel₀ _ (by positivity)] at h6
    norm_num at h3
    linarith

def Passes (A : Set (Fin 4 → ℝ)) (x : Space) : Prop := ∃ t, event t x ∈ A

open Classical in
def oneParticle (A : Set (Fin 4 → ℝ)) : ℝ≥0∞ := if Passes A 0 then 1 else 0

theorem passes_slice (τ : Space → ℝ) (X : Set Space) (x : Space) :
    Passes (slice τ X) x ↔ x ∈ X := by
  constructor
  · rintro ⟨t, y, hy, h⟩
    have h1 : y = x := by
      ext j
      simpa [event] using congrFun h j.succ
    exact h1 ▸ hy
  · exact fun h => ⟨τ x, x, h, rfl⟩

open Classical in
theorem atRest_oneParticle (X : Set Space) : atRest oneParticle X = if 0 ∈ X then 1 else 0 := by
  rw [atRest, oneParticle, passes_slice]
  split_ifs <;> simp

theorem one_particle_breaks_only_sameness {ε : ℝ} (hε : 0 < ε) :
    ∃ S : Set (Fin 4 → ℝ) → ℝ≥0∞, (∀ Γ, IsCellEntropyUpTo S ε 1 Γ) ∧
      (∀ X, 0 ≤ atRest S X) ∧
        (∀ X Y, atRest S (X ∪ Y) + atRest S (X ∩ Y) ≤ atRest S X + atRest S Y) ∧
          (∀ X Y, Disjoint X Y → atRest S (X ∪ Y) = atRest S X + atRest S Y) ∧
            ShareFadesAcross (atRest S) ε 0 ∧ SameInAllDirections (atRest S) ∧
              (∀ T : Space ≃ Space, T 0 = 0 → ∀ X, atRest S (T '' X) = atRest S X) ∧
                HasSurfaceFactor (atRest S) 0 ∧
                  (∀ L : Fin 3 → ℝ, (∀ j, 0 < L j) → atRest S (box L) = 1) ∧
                    ∃ a : Space, atRest S ((· + a) '' box 1) = 0 := by
  classical
  have hbox (L : Fin 3 → ℝ) : (0 : Space) ∈ box L ↔ (box L).Nonempty :=
    ⟨fun h => ⟨0, h⟩, fun h j => ⟨le_rfl, by simpa using (box_nonempty_iff L).mp h j⟩⟩
  have hadd (X Y : Set Space) (h : Disjoint X Y) :
      atRest oneParticle (X ∪ Y) = atRest oneParticle X + atRest oneParticle Y := by
    have h1 : ¬ ((0 : Space) ∈ X ∧ (0 : Space) ∈ Y) := fun h2 => h.le_bot h2
    simp only [atRest_oneParticle, mem_union]
    by_cases h2 : (0 : Space) ∈ X <;> by_cases h3 : (0 : Space) ∈ Y <;> simp_all
  refine ⟨oneParticle, fun Γ => ⟨fun A B _ => ?_, fun X τ v _ _ _ => ?_, fun i η _ a A _ => ?_⟩,
    fun X => ?_, fun X Y => ?_, hadd, fun L i u v u' v' _ _ hgap _ => ?_, fun L σ => ?_,
    fun T hT X => ?_, hasSurfaceFactor_zero_of_le (K := 1) fun L => ?_, fun L hL => ?_,
    WithLp.toLp 2 fun _ => 1, ?_⟩
  · have h1 : Passes (A ∪ B) 0 ↔ Passes A 0 ∨ Passes B 0 := by
      simp only [Passes, mem_union, exists_or]
    simp only [oneParticle, h1]
    by_cases h2 : Passes A 0 <;> by_cases h3 : Passes B 0 <;> simp [h2, h3]
  · simp only [oneParticle, passes_slice]
  · rw [oneParticle]
    split_ifs <;> simp
  · rw [atRest_oneParticle]
    split_ifs <;> norm_num
  · simp only [atRest_oneParticle, mem_union, mem_inter_iff]
    by_cases h1 : (0 : Space) ∈ X <;> by_cases h2 : (0 : Space) ∈ Y <;> simp [h1, h2]
  · rw [shared, slab_union, hadd]
    · simp
    · exact disjoint_left.mpr fun x hx hy => by linarith [hx.1.2, hy.1.1]
  · simp only [atRest_oneParticle, hbox, box_turned_nonempty_iff]
  · have h1 : (0 : Space) ∈ T '' X ↔ (0 : Space) ∈ X := by
      rw [← hT, T.injective.mem_set_image, hT]
    simp only [atRest_oneParticle, h1]
  · rw [atRest_oneParticle]
    split_ifs <;> norm_num
  · rw [atRest_oneParticle, ite_eq_left ((hbox L).mpr ((box_nonempty_iff L).mpr hL))]
  · rw [atRest_oneParticle, ite_eq_right]
    rintro ⟨x, hx, h2⟩
    have h3 := congrFun (congrArg WithLp.ofLp h2) 0
    have h4 := (hx 0).1
    simp only [PiLp.add_apply, Pi.zero_apply, PiLp.zero_apply] at h3 h4
    linarith

theorem nothing_meets_all (ε : ℝ) :
    (∀ Γ, IsCellEntropyUpTo (fun _ => 0) ε 0 Γ) ∧ IsBlockEntropy (atRest fun _ => 0) ∧
      ShareFadesAcross (atRest fun _ => 0) ε 0 ∧ SameInAllDirections (atRest fun _ => 0) ∧
        HasSurfaceFactor (atRest fun _ => 0) 0 := by
  have h0 (X : Set Space) : atRest (fun _ => 0) X = 0 := rfl
  exact ⟨fun Γ => ⟨by simp, by simp, by simp⟩, ⟨by simp [h0], by simp [h0], by simp [h0],
    by simp [h0]⟩, fun L i u v u' v' _ _ _ _ => by simp [shared, h0], fun L σ => rfl,
    hasSurfaceFactor_zero_of_le (K := 0) fun L => by simp [h0]⟩

section

variable {ε R : ℝ}

theorem neighbourPairs_thin_le (hR : 0 < R) {w : ℝ} (hwR : w ≤ R)
    {L : Fin 3 → ℝ} {i : Fin 3} (hL : ∀ j ≠ i, 0 < L j) :
    neighbourPairs R (slab L i (Ico 0 w)) ≤ 6 * R * ∏ j ∈ Finset.univ.erase i, L j := by
  rw [slab_eq_box, neighbourPairs]
  have h (k : Fin 3) : cutPairs (EuclideanSpace.single k R) (box (Function.update L i w)) ≤
      2 * (R * ∏ j ∈ Finset.univ.erase i, L j) := by
    rw [cutPairs_box hR, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    refine mul_le_mul_of_nonneg_left (mul_le_mul ?_ (Finset.prod_le_prod₀ ?_ ?_) ?_ hR.le)
      two_pos.le
    · split_ifs <;> simp [hwR, hR.le]
    · intro j _
      split_ifs <;> positivity
    · intro j hj
      have hj' := Finset.ne_of_mem_erase hj
      have := hL j hj'
      simp only [Function.update_of_ne hj']
      split_ifs
      · exact max_le (min_le_left _ _) this.le
      · exact max_le le_rfl this.le
    · exact Finset.prod_nonneg fun j _ => by split_ifs <;> positivity
  refine (Finset.sum_le_sum fun k _ => h k).trans (le_of_eq ?_)
  simp
  ring

theorem neighbourPairs_fades (hε : 0 < ε) (hR : 0 < R) :
    ShareFadesAcross (neighbourPairs R) ε fun g => if g < R then 12 * R else 0 := by
  intro L i u v u' v' hL h1 h2 h3
  have hs := neighbourPairs_isBlockEntropy R
  have hb := slab_mem_blocks L i
  beta_reduce
  split_ifs with hg
  · have hL0 : ∀ j ≠ i, 0 < L j := fun j hj => hε.trans_le (hL j hj)
    set m := min v' (u' + R) with hm
    have hm1 : u' < m := lt_min (by linarith) (by linarith)
    have hm2 : m ≤ v' := min_le_left _ _
    have e : slab L i (Ico u' v') = slab L i (Ico u' m) ∪ slab L i (Ico m v') := by
      rw [← slab_union, Ico_union_Ico_eq_Ico hm1.le hm2]
    have k1 := hs.strongSubadditive _ (hb u' m) _ (hb m v')
    have k0 := hs.nonneg _ (inter_mem_blocks (hb u' m) (hb m v'))
    have k2 : neighbourPairs R (slab L i (Ico u v) ∪ slab L i (Ico m v')) =
        neighbourPairs R (slab L i (Ico u v)) + neighbourPairs R (slab L i (Ico m v')) := by
      rcases le_or_gt v' (u' + R) with h | h
      · have h0 : slab L i (Ico m v') = ∅ := by
          rw [show m = v' from min_eq_left h, Ico_self]
          ext x
          simp [slab]
        rw [h0, union_empty]
        simp [neighbourPairs, cutPairs]
      · have h0 : m = u' + R := min_eq_right h.le
        refine neighbourPairs_union (hb _ _) (hb _ _) fun x hx y hy => ?_
        have := gap_lt_norm hx hy
        rw [abs_of_pos hR]
        linarith
    have hd : Disjoint (slab L i (Ico u v) ∪ slab L i (Ico m v')) (slab L i (Ico u' m)) := by
      rw [Set.disjoint_left]
      rintro x (hx | hx) hy
      · linarith [hx.1.2, hy.1.1]
      · linarith [hx.1.1, hy.1.2]
    have k3 := hs.triangle _ (union_mem_blocks (hb u v) (hb m v')) _ (hb u' m) hd
    have k4 := neighbourPairs_thin_le hR (w := m - u')
      (by linarith [min_le_right v' (u' + R)]) hL0
    rw [← entropy_slab_eq hs L i u' m] at k4
    rw [shared, slab_union, e]
    rw [union_assoc, union_comm (slab L i (Ico m v'))] at k3
    linarith
  · have h4 : neighbourPairs R (slab L i (Ico u v) ∪ slab L i (Ico u' v')) = _ :=
      neighbourPairs_union (hb _ _) (hb _ _) fun x hx y hy => by
        have := gap_lt_norm hx hy
        rw [abs_of_pos hR]
        linarith
    rw [shared, slab_union, h4]
    simp

theorem neighbourPairs_really_shares (hε : 0 < ε) :
    ¬ ShareFadesAcross (neighbourPairs (3 * ε)) ε 0 := by
  intro hf
  have hR : 0 < 3 * ε := by positivity
  have h := hf (fun _ => ε) 0 0 (2 * ε) (3 * ε) (5 * ε) (fun _ _ => le_rfl) (by linarith)
    (by linarith) (by linarith)
  have hb := slab_mem_blocks (fun _ => ε) 0
  rw [shared, slab_union] at h
  simp only [Pi.zero_apply, zero_mul, neighbourPairs, Fin.sum_univ_three] at h
  set A := slab (fun _ => ε) 0 (Ico 0 (2 * ε)) with hA
  set B := slab (fun _ => ε) 0 (Ico (3 * ε) (5 * ε)) with hB
  set C := slab (fun _ => ε) 0 (Ico (6 * ε) (8 * ε)) with hC
  set a : Space := EuclideanSpace.single 0 (3 * ε) with ha
  have k1 := union_le (cutPairs_isBlockEntropy (EuclideanSpace.single 1 (3 * ε)))
    (hb 0 (2 * ε)) (hb (3 * ε) (5 * ε))
  have k2 := union_le (cutPairs_isBlockEntropy (EuclideanSpace.single 2 (3 * ε)))
    (hb 0 (2 * ε)) (hb (3 * ε) (5 * ε))
  have hbox : cutPairs a (box (Function.update (fun _ => ε) 0 (2 * ε))) = 4 * ε ^ 3 := by
    rw [cutPairs_box hR, Fin.prod_univ_three]
    simp only [Function.update_self, ite_true, ne_eq, Fin.reduceEq, not_false_eq_true,
      Function.update_of_ne, ite_false, max_eq_left hε.le,
      min_eq_left (show 2 * ε ≤ 3 * ε by linarith), max_eq_left (show 0 ≤ 2 * ε by positivity)]
    ring
  have a0 : cutPairs a A = 4 * ε ^ 3 := by rw [hA, slab_eq_box, hbox]
  have b0 : cutPairs a B = 4 * ε ^ 3 := by
    rw [hB, entropy_slab_eq (cutPairs_isBlockEntropy _), slab_eq_box,
      show 5 * ε - 3 * ε = 2 * ε by ring, hbox]
  have u0 : cutPairs a (A ∪ B) ≤ 4 * ε ^ 3 := by
    have hs (u v : ℝ) : (· + a) '' slab (fun _ => ε) 0 (Ico u v) =
        slab (fun _ => ε) 0 (Ico (u + 3 * ε) (v + 3 * ε)) := by
      ext x
      rw [image_add_right, mem_preimage]
      refine and_congr ?_ (forall₂_congr fun j hj => ?_)
      · have h0 : a 0 = 3 * ε := by simp [ha]
        simp only [PiLp.add_apply, PiLp.neg_apply, h0, mem_Ico]
        constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
      · simp [ha, hj]
    have hm : (· + a) '' (A ∪ B) = B ∪ C := by
      rw [image_union, hA, hB, hC, hs, hs]
      congr 3 <;> ring_nf
    have hsub : symmDiff (A ∪ B) ((· + a) '' (A ∪ B)) ⊆ A ∪ C := by
      intro x hx
      rw [hm, mem_symmDiff] at hx
      simp only [mem_union] at hx ⊢
      tauto
    refine (MeasureTheory.measureReal_mono hsub (volume_ne_top_of_mem_blocks
      (union_mem_blocks (hb _ _) (hb _ _)))).trans
        ((MeasureTheory.measureReal_union_le _ _).trans (le_of_eq ?_))
    rw [hA, hC, slab_Ico, slab_Ico, volume_real_cuboid, volume_real_cuboid, Fin.prod_univ_three,
      Fin.prod_univ_three]
    simp only [Function.update_self, ne_eq, Fin.reduceEq, not_false_eq_true,
      Function.update_of_ne, Pi.zero_apply, sub_zero, max_eq_left hε.le,
      show 8 * ε - 6 * ε = 2 * ε by ring, max_eq_left (show 0 ≤ 2 * ε by positivity)]
    ring
  have h3 : 0 < ε ^ 3 := by positivity
  linarith

end

theorem every_positive_factor_occurs {ε σ : ℝ} (hε : 0 < ε) (hσ : 0 < σ) :
    ∃ (S : Set (Fin 4 → ℝ) → ℝ≥0∞) (S₀ : ℝ≥0∞) (η : ℝ → ℝ), S₀ ≠ ⊤ ∧
      (∀ Γ, IsCellEntropyUpTo S ε S₀ Γ) ∧ IsBlockEntropy (atRest S) ∧
        ShareFadesAcross (atRest S) ε η ∧ Tendsto η atTop (𝓝 0) ∧
          ¬ ShareFadesAcross (atRest S) ε 0 ∧ SameInAllDirections (atRest S) ∧
            HasSurfaceFactor (atRest S) σ := by
  set R := 3 * ε with hR
  have hR0 : 0 < R := by positivity
  set c := σ / R with hc
  have hc0 : 0 < c := by positivity
  have hr (X : Set Space) (hX : X ∈ blocks) :
      atRest (fun A => ENNReal.ofReal c * repairedPairs R A) X = c * neighbourPairs R X := by
    rw [← atRest_repairedPairs hR0 hX]
    simp only [atRest, ENNReal.toReal_mul, ENNReal.toReal_ofReal hc0.le]
  have h1 := isCellEntropyUpTo_repairedPairs hR0
  have h2 := neighbourPairs_isBlockEntropy R
  have hb (L : Fin 3 → ℝ) : box L ∈ blocks := cuboid_mem_blocks 0 L
  have hshared (L : Fin 3 → ℝ) (i : Fin 3) (u v u' v' : ℝ) :
      shared (atRest fun A => ENNReal.ofReal c * repairedPairs R A) L i u v u' v' =
        c * shared (neighbourPairs R) L i u v u' v' := by
    have h3 := slab_mem_blocks L i
    simp only [shared, slab_union]
    rw [hr _ (h3 u v), hr _ (h3 u' v'), hr _ (union_mem_blocks (h3 u v) (h3 u' v'))]
    ring
  refine ⟨fun A => ENNReal.ofReal c * repairedPairs R A,
    ENNReal.ofReal c * ENNReal.ofReal (36 * R ^ 3), fun g => c * if g < R then 12 * R else 0,
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top,
    fun Γ => ⟨fun A B h => ?_, fun X τ v hv hτ hf => ?_, fun i η hη a A hA => ?_⟩,
    ⟨fun X hX => ?_, fun X hX Y hY => ?_, fun X hX Y hY hd => ?_, fun a X hX => ?_⟩,
    fun L i u v u' v' hL h6 h7 h8 => ?_, ?_, fun h => ?_, fun L τ => ?_, fun L hL => ?_⟩
  · rw [← mul_add]
    exact mul_le_mul_right ((h1 Γ).subadditive A B h) _
  · exact congrArg _ ((h1 Γ).bending X τ v hv hτ hf)
  · refine mul_le_mul_right ((h1 Γ).cell_le i η hη a A (hA.trans (image_mono ?_))) _
    exact fun x hx j => ⟨(hx j).1, (hx j).2.trans_le (by linarith)⟩
  · rw [hr X hX]
    exact mul_nonneg hc0.le (h2.nonneg X hX)
  · rw [hr _ hX, hr _ hY, hr _ (union_mem_blocks hX hY), hr _ (inter_mem_blocks hX hY),
      ← mul_add, ← mul_add]
    exact mul_le_mul_of_nonneg_left (h2.strongSubadditive X hX Y hY) hc0.le
  · rw [hr _ hX, hr _ hY, hr _ (union_mem_blocks hX hY), ← mul_add]
    exact mul_le_mul_of_nonneg_left (h2.triangle X hX Y hY hd) hc0.le
  · rw [hr _ hX, hr _ (shift_mem_blocks a hX), h2.shift a X hX]
  · rw [hshared, mul_assoc]
    exact mul_le_mul_of_nonneg_left (neighbourPairs_fades hε hR0 L i u v u' v' hL h6 h7 h8) hc0.le
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop R] with g hg
    rw [ite_eq_right (not_lt.mpr hg), mul_zero]
  · refine neighbourPairs_really_shares hε fun L i u v u' v' hL h6 h7 h8 => ?_
    have h9 := h L i u v u' v' hL h6 h7 h8
    rw [hshared, Pi.zero_apply, zero_mul] at h9
    rw [Pi.zero_apply, zero_mul]
    exact nonpos_of_mul_nonpos_right h9 hc0
  · rw [hr _ (hb _), hr _ (hb _), neighbourPairs_sameInAllDirections hR0 L τ]
  · refine (Asymptotics.isLittleO_zero _ _).congr' ?_ .rfl
    filter_upwards [eventually_le_smul hL R] with t ht
    rw [hr _ (hb _), neighbourPairs_box hR0 ht, ← mul_assoc, hc, div_mul_cancel₀ _ hR0.ne',
      sub_self]

assert_no_sorry one_secret_breaks_only_fading
assert_pure_kernel one_secret_breaks_only_fading
assert_pure_kernel one_particle_breaks_only_sameness
assert_pure_kernel nothing_meets_all
assert_pure_kernel every_positive_factor_occurs

end PhysProof.Gravity.ZeroFactorExamples
