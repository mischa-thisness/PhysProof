import PhysProof.Physics.Gravity.PositiveSurfaceFactor
import PhysProof.Physics.Gravity.SurfaceFactorExample

/-! What a Factor Above Zero Needs — One secret known everywhere breaks only fading, one entangled pair in empty space only sameness of all places; both have entropy but factor zero. With all assumptions met, every factor above zero occurs. -/

open Set Filter Topology Asymptotics PhysProof.Gravity.CellEntropyBound
  PhysProof.Gravity.CellEntropyLimitedFrames PhysProof.Gravity.CellEntropyExamples
  PhysProof.Gravity.BoxEntropy PhysProof.Gravity.LargeBoxEntropy
  PhysProof.Gravity.OneSurfaceFactor PhysProof.Gravity.BoxEntropyExamples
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
def onePair (d : Space) (A : Set (Fin 4 → ℝ)) : ℝ≥0∞ :=
  if (Passes A 0 ↔ Passes A d) then 0 else 1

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
theorem atRest_onePair (d : Space) (X : Set Space) :
    atRest (onePair d) X = if (0 ∈ X ↔ d ∈ X) then 0 else 1 := by
  rw [atRest, onePair, passes_slice, passes_slice]
  split_ifs <;> simp

open Classical in
theorem split_union_le (p q p' q' : Prop) :
    (if (p ∨ p' ↔ q ∨ q') then 0 else 1 : ℝ) + (if (p ∧ p' ↔ q ∧ q') then 0 else 1) ≤
      (if (p ↔ q) then 0 else 1) + if (p' ↔ q') then 0 else 1 := by
  by_cases h1 : p <;> by_cases h2 : q <;> by_cases h3 : p' <;> by_cases h4 : q' <;>
    simp [h1, h2, h3, h4]

open Classical in
theorem split_le_union {p q p' q' : Prop} (h : ¬ (p ∧ p')) (h' : ¬ (q ∧ q')) :
    (if (p ↔ q) then 0 else 1 : ℝ) ≤
      (if (p ∨ p' ↔ q ∨ q') then 0 else 1) + if (p' ↔ q') then 0 else 1 := by
  by_cases h1 : p <;> by_cases h2 : q <;> by_cases h3 : p' <;> by_cases h4 : q' <;>
    simp_all

open Classical in
theorem split_shared_le {p q p' q' : Prop} (hp : ¬ (p ∧ p')) (hq : ¬ (q ∧ q'))
    (h : ¬ (p ∧ q')) (h' : ¬ (q ∧ p')) :
    (if (p ↔ q) then 0 else 1 : ℝ) + (if (p' ↔ q') then 0 else 1) -
      (if (p ∨ p' ↔ q ∨ q') then 0 else 1) ≤ 0 := by
  by_cases h1 : p <;> by_cases h2 : q <;> by_cases h3 : p' <;> by_cases h4 : q' <;>
    simp_all

theorem one_pair_breaks_only_sameness {ε : ℝ} (hε : 0 < ε) :
    ∃ (S : Set (Fin 4 → ℝ) → ℝ≥0∞) (η : ℝ → ℝ), (∀ Γ, IsCellEntropyUpTo S ε 1 Γ) ∧
      (∀ X, 0 ≤ atRest S X) ∧
        (∀ X Y, atRest S (X ∪ Y) + atRest S (X ∩ Y) ≤ atRest S X + atRest S Y) ∧
          (∀ X Y, Disjoint X Y → atRest S X ≤ atRest S (X ∪ Y) + atRest S Y) ∧
            ShareFadesAcross (atRest S) ε η ∧ Tendsto η atTop (𝓝 0) ∧
              SameInAllDirections (atRest S) ∧ HasSurfaceFactor (atRest S) 0 ∧
                (∀ L : Fin 3 → ℝ, (∀ j, 0 < L j) → atRest S (box L) = 1) ∧
                  ∃ a : Space, atRest S ((· + a) '' box 1) = 0 := by
  classical
  set d : Space := WithLp.toLp 2 fun _ => -1 with hd
  have hbox (L : Fin 3 → ℝ) : atRest (onePair d) (box L) = if (box L).Nonempty then 1 else 0 := by
    have h1 : d ∉ box L := fun h => by
      have := (h 0).1
      simp only [hd, Pi.zero_apply] at this
      linarith
    have h2 : (0 : Space) ∈ box L ↔ (box L).Nonempty := by
      rw [box_nonempty_iff]
      exact ⟨fun h j => by simpa using (h j).2, fun h j => ⟨le_rfl, by simpa using h j⟩⟩
    simp only [atRest_onePair, h1, iff_false, h2, ite_not]
  refine ⟨onePair d, fun g => if g < 1 then 2 / ε ^ 2 else 0,
    fun Γ => ⟨fun A B _ => ?_, fun X τ v _ _ _ => ?_, fun i η _ a A _ => ?_⟩,
    fun X => ?_, fun X Y => ?_, fun X Y hXY => ?_, fun L i u v u' v' hL h1 h2 h3 => ?_, ?_,
    fun L σ => ?_, hasSurfaceFactor_zero_of_le (K := 1) fun L => ?_, fun L hL => ?_,
    WithLp.toLp 2 fun _ => 1, ?_⟩
  · have h1 (x : Space) : Passes (A ∪ B) x ↔ Passes A x ∨ Passes B x := by
      simp only [Passes, mem_union, exists_or]
    have h2 (p q p' q' : Prop) : (if (p ∨ p' ↔ q ∨ q') then 0 else 1 : ℝ≥0∞) ≤
        (if (p ↔ q) then 0 else 1) + if (p' ↔ q') then 0 else 1 := by
      by_cases k1 : p <;> by_cases k2 : q <;> by_cases k3 : p' <;> by_cases k4 : q' <;>
        simp [k1, k2, k3, k4]
    simp only [onePair, h1]
    exact h2 _ _ _ _
  · simp only [onePair, passes_slice]
  · rw [onePair]
    split_ifs <;> simp
  · rw [atRest_onePair]
    split_ifs <;> norm_num
  · simp only [atRest_onePair, mem_union, mem_inter_iff]
    exact split_union_le _ _ _ _
  · have h1 (x : Space) : ¬ (x ∈ X ∧ x ∈ Y) := fun h => hXY.le_bot h
    simp only [atRest_onePair, mem_union]
    exact split_le_union (h1 0) (h1 d)
  · have hd0 : d i = -1 := rfl
    have hface : ε ^ 2 ≤ ∏ j ∈ Finset.univ.erase i, L j := by
      have h4 : ∏ j ∈ Finset.univ.erase i, ε ≤ ∏ j ∈ Finset.univ.erase i, L j := by
        gcongr with j hj
        exact hL j (Finset.ne_of_mem_erase hj)
      simpa using h4
    have h4 : (0 : Space) ∈ slab L i (Ico u v) → d ∈ slab L i (Ico u' v') → u' - v < 1 :=
      fun h5 h6 => by
        have h7 := h5.1.2
        have h8 := h6.1.1
        rw [hd0] at h8
        simp only [PiLp.zero_apply] at h7
        linarith
    have h5 : d ∈ slab L i (Ico u v) → (0 : Space) ∈ slab L i (Ico u' v') → u' - v < 1 :=
      fun h5 h6 => by
        have h7 := h5.1.2
        have h8 := h6.1.1
        rw [hd0] at h7
        simp only [PiLp.zero_apply] at h8
        linarith
    rw [shared, slab_union]
    beta_reduce
    split_ifs with hg
    · have h6 := mul_le_mul_of_nonneg_left hface (show 0 ≤ 2 / ε ^ 2 by positivity)
      rw [div_mul_cancel₀ _ (by positivity)] at h6
      refine le_trans ?_ h6
      simp only [atRest_onePair]
      split_ifs <;> norm_num
    · rw [zero_mul]
      simp only [atRest_onePair, mem_union]
      have h6 (x : Space) : ¬ (x ∈ slab L i (Ico u v) ∧ x ∈ slab L i (Ico u' v')) := fun h => by
        linarith [h.1.1.2, h.2.1.1]
      exact split_shared_le (h6 0) (h6 d) (fun h => hg (h4 h.1 h.2)) fun h => hg (h5 h.1 h.2)
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with g hg
    rw [ite_eq_right (not_lt.mpr hg)]
  · rw [hbox, hbox]
    simp only [box_turned_nonempty_iff]
  · rw [hbox]
    split_ifs <;> norm_num
  · rw [hbox, ite_eq_left ((box_nonempty_iff L).mpr hL)]
  · have h1 (c : ℝ) (hc : c < 1) :
        (WithLp.toLp 2 fun _ => c : Space) ∉ (· + (WithLp.toLp 2 fun _ => 1 : Space)) '' box 1 := by
      rintro ⟨x, hx, h2⟩
      have h3 := congrFun (congrArg WithLp.ofLp h2) 0
      have h4 := (hx 0).1
      simp only [PiLp.add_apply, Pi.zero_apply] at h3 h4
      linarith
    have h2 := h1 0 one_pos
    have h3 := h1 (-1) (by norm_num)
    rw [show (WithLp.toLp 2 fun _ => 0 : Space) = 0 from rfl] at h2
    rw [atRest_onePair, ite_eq_left (iff_of_false h2 h3)]

theorem nothing_meets_all (ε : ℝ) :
    (∀ Γ, IsCellEntropyUpTo (fun _ => 0) ε 0 Γ) ∧ IsBlockEntropy (atRest fun _ => 0) ∧
      ShareFadesAcross (atRest fun _ => 0) ε 0 ∧ SameInAllDirections (atRest fun _ => 0) ∧
        HasSurfaceFactor (atRest fun _ => 0) 0 := by
  have h0 (X : Set Space) : atRest (fun _ => 0) X = 0 := rfl
  exact ⟨fun Γ => ⟨by simp, by simp, by simp⟩, ⟨by simp [h0], by simp [h0], by simp [h0],
    by simp [h0]⟩, fun L i u v u' v' _ _ _ _ => by simp [shared, h0], fun L σ => rfl,
    hasSurfaceFactor_zero_of_le (K := 0) fun L => by simp [h0]⟩

theorem every_positive_factor_occurs {ε σ : ℝ} (hε : 0 < ε) (hσ : 0 < σ) :
    ∃ (S : Set (Fin 4 → ℝ) → ℝ≥0∞) (S₀ : ℝ≥0∞), S₀ ≠ ⊤ ∧ (∀ Γ, IsCellEntropyUpTo S ε S₀ Γ) ∧
      IsBlockEntropy (atRest S) ∧ ShareFadesAcross (atRest S) ε 0 ∧
        SameInAllDirections (atRest S) ∧ HasSurfaceFactor (atRest S) σ := by
  obtain ⟨S, S₀, h0, h1, h2, h3, h4, h5⟩ := SurfaceFactorExample.surface_law_with_factor hε
  set c := σ / ε with hc
  have hc0 : 0 < c := by positivity
  have hr (X : Set Space) : atRest (fun A => ENNReal.ofReal c * S A) X = c * atRest S X := by
    simp only [atRest, ENNReal.toReal_mul, ENNReal.toReal_ofReal hc0.le]
  refine ⟨fun A => ENNReal.ofReal c * S A, ENNReal.ofReal c * S₀,
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top h0, fun Γ => ⟨fun A B h => ?_,
      fun X τ v hv hτ hf => ?_, fun i η hη a A hA => ?_⟩, ⟨fun X hX => ?_, fun X hX Y hY => ?_,
        fun X hX Y hY hd => ?_, fun a X hX => ?_⟩, fun L i u v u' v' hL h6 h7 h8 => ?_,
    fun L τ => ?_, fun L hL => ?_⟩
  · rw [← mul_add]
    exact mul_le_mul_right ((h1 Γ).subadditive A B h) _
  · exact congrArg _ ((h1 Γ).bending X τ v hv hτ hf)
  · exact mul_le_mul_right ((h1 Γ).cell_le i η hη a A hA) _
  · rw [hr]
    exact mul_nonneg hc0.le (h2.nonneg X hX)
  · simp only [hr, ← mul_add]
    exact mul_le_mul_of_nonneg_left (h2.strongSubadditive X hX Y hY) hc0.le
  · simp only [hr, ← mul_add]
    exact mul_le_mul_of_nonneg_left (h2.triangle X hX Y hY hd) hc0.le
  · simp only [hr, h2.shift a X hX]
  · have h9 := h3 L i u v u' v' hL h6 h7 h8
    simp only [shared, hr, Pi.zero_apply, zero_mul] at h9 ⊢
    nlinarith
  · simp only [hr]
    rw [h4 L τ]
  · refine ((h5 L hL).const_mul_left c).congr_left fun t => ?_
    rw [hr, hc]
    field_simp

assert_no_sorry one_secret_breaks_only_fading
assert_pure_kernel one_secret_breaks_only_fading
assert_pure_kernel nothing_meets_all
assert_pure_kernel every_positive_factor_occurs

end PhysProof.Gravity.ZeroFactorExamples
