import PhysProof.Analysis.UnboundedOperator.BorelPVM
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Util.AssertNoSorry

/-! Bounded-Borel Integration (BorelPVM) — The bounded-symbol integration layer at Borel grade — the missing pipe the uniqueness recon identified. -/

open MeasureTheory Set Function
open scoped ENNReal

namespace PhysProof

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H]

namespace BorelPVM

theorem proj_subset (E : BorelPVM H) {S T : Set ℝ}
    (hS : MeasurableSet S) (hT : MeasurableSet T) (h : S ⊆ T) :
    (E.proj S hS).toClm.comp (E.proj T hT).toClm = (E.proj S hS).toClm := by
  have hinter := E.proj_inter S T hS hT
  rw [E.proj_congr (Set.inter_eq_left.mpr h) (hS.inter hT) hS] at hinter
  exact hinter.symm

theorem proj_commute (E : BorelPVM H) {S T : Set ℝ}
    (hS : MeasurableSet S) (hT : MeasurableSet T) :
    (E.proj S hS).toClm.comp (E.proj T hT).toClm =
      (E.proj T hT).toClm.comp (E.proj S hS).toClm := by
  rw [← E.proj_inter S T hS hT, ← E.proj_inter T S hT hS,
    E.proj_congr (Set.inter_comm S T) (hS.inter hT) (hT.inter hS)]

theorem proj_subset_zero (E : BorelPVM H) {S T : Set ℝ}
    (hS : MeasurableSet S) (hT : MeasurableSet T) (h : S ⊆ T)
    (hzero : E.proj T hT = OrthogonalProjection.zero) :
    E.proj S hS = OrthogonalProjection.zero := by
  have hcomp := E.proj_subset hS hT h
  rw [hzero] at hcomp
  simp only [OrthogonalProjection.zero, ContinuousLinearMap.comp_zero] at hcomp
  have hclm_zero : (E.proj S hS).toClm = 0 := hcomp.symm
  cases h_eq : E.proj S hS
  simp only [OrthogonalProjection.zero, OrthogonalProjection.mk.injEq]
  rw [h_eq] at hclm_zero
  exact hclm_zero

private def coveringFamily : ℕ → Set ℝ :=
  fun k =>
    let half : ℝ := ↑(k / 2 : ℕ)
    if k % 2 = 0
    then Ico half (half + 1)
    else Ico (-half - 1) (-half)

private theorem coveringFamily_measurable (k : ℕ) :
    MeasurableSet (coveringFamily k) := by
  simp only [coveringFamily]
  split_ifs <;> exact measurableSet_Ico

private theorem unit_Ico_disjoint {a b : ℝ} (h : a + 1 ≤ b ∨ b + 1 ≤ a) :
    Disjoint (Ico a (a + 1)) (Ico b (b + 1)) := by
  rw [Set.Ico_disjoint_Ico]
  rcases h with h | h
  · calc min (a + 1) (b + 1) ≤ a + 1 := min_le_left _ _
      _ ≤ b := h
      _ ≤ max a b := le_max_right _ _
  · calc min (a + 1) (b + 1) ≤ b + 1 := min_le_right _ _
      _ ≤ a := h
      _ ≤ max a b := le_max_left _ _

private def coveringLeftR (k : ℕ) : ℝ :=
  if k % 2 = 0 then ↑(k / 2 : ℕ) else -(↑(k / 2 : ℕ) : ℝ) - 1

private theorem coveringFamily_eq (k : ℕ) :
    coveringFamily k = Ico (coveringLeftR k) (coveringLeftR k + 1) := by
  simp only [coveringFamily, coveringLeftR]
  split_ifs with hk
  · rfl
  · congr 1; ring

private theorem coveringLeftR_injective : Function.Injective coveringLeftR := by
  intro i j hij
  simp only [coveringLeftR] at hij
  split_ifs at hij with hi hj hj
  ·
    have h12 : (i / 2 : ℕ) = j / 2 := by
      have := hij; push_cast at this; exact_mod_cast this
    omega
  ·
    have h1 : (0 : ℝ) ≤ (↑(i / 2 : ℕ) : ℝ) := Nat.cast_nonneg _
    have h2 : (0 : ℝ) ≤ (↑(j / 2 : ℕ) : ℝ) := Nat.cast_nonneg _
    linarith
  ·
    have h1 : (0 : ℝ) ≤ (↑(j / 2 : ℕ) : ℝ) := Nat.cast_nonneg _
    have h2 : (0 : ℝ) ≤ (↑(i / 2 : ℕ) : ℝ) := Nat.cast_nonneg _
    linarith
  ·
    have h12 : (↑(i / 2 : ℕ) : ℝ) = ↑(j / 2 : ℕ) := by linarith
    have : (i / 2 : ℕ) = j / 2 := by exact_mod_cast h12
    omega

private theorem coveringFamily_disjoint :
    Pairwise (Disjoint on coveringFamily) := by
  intro i j hij
  simp only [Function.onFun, coveringFamily_eq]
  apply unit_Ico_disjoint
  have hne : coveringLeftR i ≠ coveringLeftR j :=
    fun h => hij (coveringLeftR_injective h)
  simp only [coveringLeftR] at hne ⊢
  split_ifs at hne ⊢ with hi hj hj
  ·
    have hne' : i / 2 ≠ j / 2 := fun h => hne (congrArg (Nat.cast (R := ℝ)) h)
    rcases Nat.lt_or_gt_of_ne hne' with h | h
    · left
      have : (↑(i / 2 : ℕ) : ℝ) + 1 ≤ ↑(j / 2 : ℕ) := by exact_mod_cast h
      linarith
    · right
      have : (↑(j / 2 : ℕ) : ℝ) + 1 ≤ ↑(i / 2 : ℕ) := by exact_mod_cast h
      linarith
  ·
    right
    have h1 : (0 : ℝ) ≤ (↑(i / 2 : ℕ) : ℝ) := Nat.cast_nonneg _
    have h2 : (0 : ℝ) ≤ (↑(j / 2 : ℕ) : ℝ) := Nat.cast_nonneg _
    linarith
  ·
    left
    have h1 : (0 : ℝ) ≤ (↑(i / 2 : ℕ) : ℝ) := Nat.cast_nonneg _
    have h2 : (0 : ℝ) ≤ (↑(j / 2 : ℕ) : ℝ) := Nat.cast_nonneg _
    linarith
  ·
    have hne' : i / 2 ≠ j / 2 := fun h => hne (by rw [h])
    rcases Nat.lt_or_gt_of_ne hne' with h | h
    · right
      have : (↑(i / 2 : ℕ) : ℝ) + 1 ≤ ↑(j / 2 : ℕ) := by exact_mod_cast h
      linarith
    · left
      have : (↑(j / 2 : ℕ) : ℝ) + 1 ≤ ↑(i / 2 : ℕ) := by exact_mod_cast h
      linarith

private theorem coveringFamily_iUnion_eq :
    ⋃ k, coveringFamily k = Set.univ := by
  ext t
  simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
  by_cases ht : 0 ≤ t
  ·
    set n := ⌊t⌋.toNat
    have hn : (n : ℤ) = ⌊t⌋ := Int.toNat_of_nonneg (Int.floor_nonneg.mpr ht)
    have hn_R : (↑n : ℝ) = (↑⌊t⌋ : ℝ) := by
      have : (↑n : ℝ) = (↑(n : ℤ) : ℝ) := by push_cast; ring
      rw [this, hn]
    have hn_lo : (↑n : ℝ) ≤ t := by rw [hn_R]; exact Int.floor_le t
    have hn_hi : t < (↑n : ℝ) + 1 := by
      rw [hn_R]; exact_mod_cast Int.lt_floor_add_one t
    refine ⟨2 * n, ?_⟩
    simp only [coveringFamily, Nat.mul_mod_right, ↓reduceIte,
      Nat.mul_div_cancel_left _ two_pos]
    exact ⟨hn_lo, hn_hi⟩
  ·
    push_neg at ht
    set a := ⌊t⌋ with ha_def
    have ha_neg : a < 0 := by
      rw [ha_def]
      exact Int.floor_lt.mpr (show t < (0 : ℤ) by exact_mod_cast ht)
    have ha_lo : (↑a : ℝ) ≤ t := Int.floor_le t
    have ha_hi : t < (↑a : ℝ) + 1 := Int.lt_floor_add_one t
    set n := (-a - 1).toNat
    have hn : (n : ℤ) = -a - 1 := Int.toNat_of_nonneg (by omega)
    refine ⟨2 * n + 1, ?_⟩
    simp only [coveringFamily]
    have hmod : (2 * n + 1) % 2 ≠ 0 := by omega
    simp only [hmod, ↓reduceIte]
    have hdiv : (2 * n + 1) / 2 = n := by omega
    rw [hdiv]
    have hn_R : (↑n : ℝ) = -(↑a : ℝ) - 1 := by
      have : (↑n : ℝ) = (↑(n : ℤ) : ℝ) := by push_cast; ring
      rw [this, hn]; push_cast; ring
    constructor
    · linarith
    · linarith

private theorem coveringFamily_partial_union (n : ℕ) :
    ⋃ k ∈ Finset.range (2 * n), coveringFamily k = Ico (-(n : ℝ)) n := by
  ext t
  simp only [Set.mem_iUnion, Finset.mem_range, Set.mem_Ico]
  constructor
  ·
    rintro ⟨k, hk, ht_mem⟩
    rw [coveringFamily_eq] at ht_mem
    simp only [Set.mem_Ico] at ht_mem
    simp only [coveringLeftR] at ht_mem
    split_ifs at ht_mem with hk_even
    ·
      have hnn : (0 : ℝ) ≤ (↑(k / 2 : ℕ) : ℝ) := Nat.cast_nonneg _
      constructor
      · linarith
      · have h1 : k / 2 < n := Nat.div_lt_of_lt_mul (by omega)
        have : (↑(k / 2 : ℕ) : ℝ) + 1 ≤ (↑n : ℝ) := by exact_mod_cast h1
        linarith
    ·
      have h1 : k / 2 < n := Nat.div_lt_of_lt_mul (by omega)
      have hnn : (0 : ℝ) ≤ (↑(k / 2 : ℕ) : ℝ) := Nat.cast_nonneg _
      have hle : (↑(k / 2 : ℕ) : ℝ) + 1 ≤ (↑n : ℝ) := by exact_mod_cast h1
      constructor
      · linarith
      · linarith
  ·
    rintro ⟨ht_lo, ht_hi⟩
    by_cases ht0 : 0 ≤ t
    ·
      set m := ⌊t⌋.toNat
      have hm : (m : ℤ) = ⌊t⌋ := Int.toNat_of_nonneg (Int.floor_nonneg.mpr ht0)
      have hm_R : (↑m : ℝ) = (↑⌊t⌋ : ℝ) := by
        have : (↑m : ℝ) = (↑(m : ℤ) : ℝ) := by push_cast; ring
        rw [this, hm]
      have hm_lt : m < n := by
        have h1 : ⌊t⌋ < (n : ℤ) := Int.floor_lt.mpr (by exact_mod_cast ht_hi)
        have : (m : ℤ) < n := by rw [hm]; exact h1
        exact_mod_cast this
      refine ⟨2 * m, by omega, ?_⟩
      simp only [coveringFamily, Nat.mul_mod_right, ↓reduceIte,
        Nat.mul_div_cancel_left _ two_pos]
      constructor
      · rw [hm_R]; exact Int.floor_le t
      · rw [hm_R]; exact_mod_cast Int.lt_floor_add_one t
    ·
      push_neg at ht0
      set a := ⌊t⌋
      have ha_neg : a < 0 :=
        Int.floor_lt.mpr (show t < (0 : ℤ) by exact_mod_cast ht0)
      set m := (-a - 1).toNat
      have hm : (m : ℤ) = -a - 1 := Int.toNat_of_nonneg (by omega)
      have hm_lt : m < n := by
        have h1 : -(n : ℤ) ≤ a := Int.le_floor.mpr (by exact_mod_cast ht_lo)
        have : (m : ℤ) < n := by rw [hm]; omega
        exact_mod_cast this
      refine ⟨2 * m + 1, by omega, ?_⟩
      simp only [coveringFamily]
      have hmod : (2 * m + 1) % 2 ≠ 0 := by omega
      simp only [hmod, ↓reduceIte]
      have hdiv : (2 * m + 1) / 2 = m := by omega
      rw [hdiv]
      have hm_R : (↑m : ℝ) = -(↑a : ℝ) - 1 := by
        have : (↑m : ℝ) = (↑(m : ℤ) : ℝ) := by push_cast; ring
        rw [this, hm]; push_cast; ring
      constructor
      · have : (↑a : ℝ) ≤ t := Int.floor_le t
        linarith
      · have : t < (↑a : ℝ) + 1 := Int.lt_floor_add_one t
        linarith

private theorem coveringFamily_partial_sum (E : BorelPVM H) (n : ℕ) (x : H) :
    Finset.sum (Finset.range (2 * n))
      (fun k => (E.proj (coveringFamily k)
        (coveringFamily_measurable k)).toClm x) =
    (E.proj (Ico (-(n : ℝ)) n) measurableSet_Ico).toClm x := by
  classical
  set g : ℕ → Set ℝ := fun k => if k < 2 * n then coveringFamily k else ∅
    with hg_def
  have hgm : ∀ i, MeasurableSet (g i) := by
    intro i
    simp only [hg_def]
    split_ifs
    · exact coveringFamily_measurable i
    · exact MeasurableSet.empty
  have hg_disj : Pairwise (Disjoint on g) := by
    intro i j hij
    simp only [Function.onFun, hg_def]
    split_ifs with hi hj hj
    · exact coveringFamily_disjoint hij
    · exact disjoint_empty _
    · exact Set.empty_disjoint _
    · exact disjoint_empty _
  have hg_tail : ∀ k, 2 * n ≤ k → g k = ∅ := by
    intro k hk; simp [hg_def, not_lt.mpr hk]
  have hg_union : ⋃ k, g k = Ico (-(n : ℝ)) n := by
    rw [show ⋃ k, g k = ⋃ k ∈ Finset.range (2 * n), coveringFamily k from by
      ext t
      simp only [Set.mem_iUnion, hg_def, Finset.mem_range]
      constructor
      · rintro ⟨k, hk_mem⟩
        split_ifs at hk_mem with hk
        · exact ⟨k, hk, hk_mem⟩
        · simp at hk_mem
      · rintro ⟨k, hk, hk_mem⟩; exact ⟨k, by simp [hk, hk_mem]⟩]
    exact coveringFamily_partial_union n
  have hfin := E.proj_finite_sum (2 * n) g hgm hg_disj hg_tail x
  rw [E.proj_congr hg_union (MeasurableSet.iUnion hgm) measurableSet_Ico]
    at hfin
  rw [← hfin]
  apply Finset.sum_congr rfl
  intro k hk
  rw [Finset.mem_range] at hk
  rw [E.proj_congr (show coveringFamily k = g k by simp [hg_def, hk])
    (coveringFamily_measurable k) (hgm k)]

theorem sum_norm_sq_proj_le (E : BorelPVM H) (n : ℕ) (x : H) :
    Finset.sum (Finset.range (2 * n * 2^n))
      (fun k => let ik := (-(n : ℤ) * 2^n + k : ℤ)
        ‖(E.proj (Ico ((ik : ℝ) / 2^n) ((ik + 1 : ℝ) / 2^n))
            measurableSet_Ico).toClm x‖ *
        ‖(E.proj (Ico ((ik : ℝ) / 2^n) ((ik + 1 : ℝ) / 2^n))
            measurableSet_Ico).toClm x‖)
      ≤ ‖x‖ * ‖x‖ := by
  set S := Finset.range (2 * n * 2^n) with hS_def
  set v : ℕ → H := fun k =>
    let ik := (-(n : ℤ) * 2^n + k : ℤ)
    (E.proj (Ico ((ik : ℝ) / 2^n) ((ik + 1 : ℝ) / 2^n))
      measurableSet_Ico).toClm x with hv_def
  have hortho : ∀ i ∈ S, ∀ j ∈ S, i ≠ j →
      @inner ℂ H _ (v i) (v j) = 0 := by
    intro i _ j _ hij
    simp only [v]
    apply E.inner_proj_disjoint
    apply ProjectionValuedMeasure.ico_dyadic_disjoint n
    omega
  have hpyth := ProjectionValuedMeasure.norm_sq_sum_orthogonal S v hortho
  set w := Finset.sum S v with hw_def
  have hinner_eq : ∀ k, @inner ℂ H _ (v k) (v k) = @inner ℂ H _ x (v k) := by
    intro k
    simp only [v]
    set ik := (-(n : ℤ) * 2^n + k : ℤ)
    set P := E.proj (Ico ((ik : ℝ) / 2^n) ((ik + 1 : ℝ) / 2^n))
      measurableSet_Ico
    calc @inner ℂ H _ (P.toClm x) (P.toClm x)
        = @inner ℂ H _ x (P.toClm (P.toClm x)) := by rw [P.self_adjoint]
      _ = @inner ℂ H _ x (P.toClm x) := by rw [P.apply_apply]
  have hwnorm_eq : ‖w‖ * ‖w‖ = RCLike.re (@inner ℂ H _ x w) := by
    rw [hpyth]
    have hre : Finset.sum S (fun k => ‖v k‖ * ‖v k‖) =
        Finset.sum S (fun k => RCLike.re (@inner ℂ H _ x (v k))) := by
      congr 1; ext k
      rw [show ‖v k‖ * ‖v k‖ = RCLike.re (@inner ℂ H _ (v k) (v k)) from
        (inner_self_eq_norm_mul_norm (𝕜 := ℂ) (v k)).symm, hinner_eq]
    rw [hre, ← map_sum, inner_sum]
  have hCS : RCLike.re (@inner ℂ H _ x w) ≤ ‖x‖ * ‖w‖ :=
    le_trans (RCLike.re_le_norm _) (norm_inner_le_norm x w)
  have hw_le : ‖w‖ ≤ ‖x‖ := by
    by_cases hw : ‖w‖ = 0
    · rw [hw]; exact norm_nonneg x
    · have hwpos : 0 < ‖w‖ := lt_of_le_of_ne (norm_nonneg w) (Ne.symm hw)
      nlinarith
  calc Finset.sum S (fun k => ‖v k‖ * ‖v k‖)
      = ‖w‖ * ‖w‖ := hpyth.symm
    _ ≤ ‖x‖ * ‖x‖ := mul_le_mul hw_le hw_le (norm_nonneg w) (norm_nonneg x)

theorem norm_stepApprox_le (E : BorelPVM H)
    (f : ℝ → ℂ) (C : ℝ) (hC : 0 ≤ C)
    (hf : ∀ t, ‖f t‖ ≤ C) (n : ℕ) (x : H) :
    ‖(stepApprox E f n) x‖ ≤ C * ‖x‖ := by
  have happly : (stepApprox E f n) x =
      Finset.sum (Finset.range (2 * n * 2^n)) (fun k =>
        let ik := (-(n : ℤ) * (2 : ℤ)^n + k : ℤ)
        f ((ik : ℝ) / (2 : ℝ)^n) •
          (E.proj (Ico ((ik : ℝ) / 2^n) ((ik + 1 : ℝ) / 2^n))
            measurableSet_Ico).toClm x) := by
    simp only [stepApprox, ContinuousLinearMap.sum_apply,
      ContinuousLinearMap.smul_apply]
    congr 1; ext k; push_cast; ring_nf
  rw [happly]
  set S := Finset.range (2 * n * 2^n) with hS_def
  set pv : ℕ → H := fun k =>
    let ik := (-(n : ℤ) * (2 : ℤ)^n + k : ℤ)
    (E.proj (Ico ((ik : ℝ) / 2^n) ((ik + 1 : ℝ) / 2^n))
      measurableSet_Ico).toClm x with hpv_def
  set w : ℕ → H := fun k =>
    let ik := (-(n : ℤ) * (2 : ℤ)^n + k : ℤ)
    f ((ik : ℝ) / (2 : ℝ)^n) • pv k with hw_def
  have hortho_pv : ∀ i ∈ S, ∀ j ∈ S, i ≠ j →
      @inner ℂ H _ (pv i) (pv j) = 0 := by
    intro i _ j _ hij
    simp only [pv]
    apply E.inner_proj_disjoint
    apply ProjectionValuedMeasure.ico_dyadic_disjoint n
    omega
  have hortho : ∀ i ∈ S, ∀ j ∈ S, i ≠ j →
      @inner ℂ H _ (w i) (w j) = 0 := by
    intro i hi j hj hij
    simp only [w, inner_smul_left, inner_smul_right]
    rw [hortho_pv i hi j hj hij]
    ring
  have hpyth := ProjectionValuedMeasure.norm_sq_sum_orthogonal S w hortho
  suffices hsq : ‖Finset.sum S w‖ * ‖Finset.sum S w‖ ≤
      C * C * (‖x‖ * ‖x‖) by
    have h1 := norm_nonneg (Finset.sum S w)
    have h2 := mul_nonneg hC (norm_nonneg x)
    by_contra hcon
    push_neg at hcon
    have hlt : C * ‖x‖ < ‖Finset.sum S w‖ := hcon
    have hsq_lt : C * C * (‖x‖ * ‖x‖) <
        ‖Finset.sum S w‖ * ‖Finset.sum S w‖ := by nlinarith
    linarith
  rw [hpyth]
  have key : ∀ a b : ℝ, 0 ≤ a → a ≤ C → 0 ≤ b →
      a * b * (a * b) ≤ C * C * (b * b) := by
    intro a b ha0 haC hb0
    have hab : a * b * (a * b) = a * a * (b * b) := by ring
    rw [hab]
    exact mul_le_mul (mul_le_mul haC haC ha0 hC) le_rfl (mul_self_nonneg _)
      (mul_self_nonneg _)
  have hbound : ∀ k, ‖w k‖ * ‖w k‖ ≤ C * C * (‖pv k‖ * ‖pv k‖) := by
    intro k
    simp only [w, norm_smul]
    exact key _ _ (norm_nonneg _) (hf _) (norm_nonneg _)
  have hsum : Finset.sum S (fun i => ‖w i‖ * ‖w i‖) ≤
      C * C * Finset.sum S (fun i => ‖pv i‖ * ‖pv i‖) := by
    calc Finset.sum S (fun i => ‖w i‖ * ‖w i‖)
        ≤ Finset.sum S (fun i => C * C * (‖pv i‖ * ‖pv i‖)) :=
          Finset.sum_le_sum (fun k _ => hbound k)
      _ = C * C * Finset.sum S (fun i => ‖pv i‖ * ‖pv i‖) := by
          rw [← Finset.mul_sum]
  have hbessel : Finset.sum S (fun i => ‖pv i‖ * ‖pv i‖) ≤ ‖x‖ * ‖x‖ :=
    E.sum_norm_sq_proj_le n x
  linarith [mul_le_mul_of_nonneg_left hbessel (mul_self_nonneg (a := C))]

theorem norm_stepApprox_outer_le (E : BorelPVM H)
    (f : ℝ → ℂ) (C : ℝ) (hC : 0 ≤ C) (hf : ∀ t, ‖f t‖ ≤ C)
    (n m : ℕ) (x : H) :
    ‖(stepApprox E f m) x -
        (stepApprox E f m)
          ((E.proj (Ico (-(n : ℝ)) n) measurableSet_Ico).toClm x)‖ ≤
      C * ‖x - (E.proj (Ico (-(n : ℝ)) n) measurableSet_Ico).toClm x‖ := by
  rw [← map_sub]
  exact E.norm_stepApprox_le f C hC hf m _

theorem norm_stepApprox_diff_le (E : BorelPVM H)
    (f : ℝ → ℂ) (C : ℝ) (hC : 0 ≤ C)
    (hf : ∀ t, ‖f t‖ ≤ C) (n m : ℕ) (x : H) :
    ‖(stepApprox E f m) x - (stepApprox E f n) x‖ ≤
    C * ‖x - (E.proj (Ico (-(n : ℝ)) n) measurableSet_Ico).toClm x‖ +
    ‖(stepApprox E f m)
        ((E.proj (Ico (-(n : ℝ)) n) measurableSet_Ico).toClm x) -
      (stepApprox E f n) x‖ := by
  have hdecomp : (stepApprox E f m) x - (stepApprox E f n) x =
      ((stepApprox E f m) x -
        (stepApprox E f m)
          ((E.proj (Ico (-(n : ℝ)) n) measurableSet_Ico).toClm x)) +
      ((stepApprox E f m)
          ((E.proj (Ico (-(n : ℝ)) n) measurableSet_Ico).toClm x) -
        (stepApprox E f n) x) := by
    abel
  rw [hdecomp]
  calc ‖_ + _‖
      ≤ ‖(stepApprox E f m) x -
            (stepApprox E f m)
              ((E.proj (Ico (-(n : ℝ)) n) measurableSet_Ico).toClm x)‖ +
          ‖(stepApprox E f m)
              ((E.proj (Ico (-(n : ℝ)) n) measurableSet_Ico).toClm x) -
            (stepApprox E f n) x‖ := norm_add_le _ _
    _ ≤ C * ‖x - (E.proj (Ico (-(n : ℝ)) n) measurableSet_Ico).toClm x‖ +
          ‖(stepApprox E f m)
              ((E.proj (Ico (-(n : ℝ)) n) measurableSet_Ico).toClm x) -
            (stepApprox E f n) x‖ := by
        gcongr
        exact E.norm_stepApprox_outer_le f C hC hf n m x

theorem tendsto_proj_Ico_to_id (E : BorelPVM H) (x : H) :
    Filter.Tendsto
      (fun (n : ℕ) => (E.proj (Ico (-(n : ℝ)) n) measurableSet_Ico).toClm x)
      Filter.atTop (nhds x) := by
  have htend := E.proj_iUnion_disjoint coveringFamily
    coveringFamily_measurable coveringFamily_disjoint x
  rw [E.proj_congr coveringFamily_iUnion_eq
    (MeasurableSet.iUnion coveringFamily_measurable) MeasurableSet.univ,
    E.proj_univ] at htend
  simp only [OrthogonalProjection.id, ContinuousLinearMap.id_apply] at htend
  have hsubseq :
      (fun (n : ℕ) =>
        (E.proj (Ico (-(n : ℝ)) n) measurableSet_Ico).toClm x) =
      (fun (n : ℕ) => Finset.sum (Finset.range (2 * n))
        (fun k => (E.proj (coveringFamily k)
          (coveringFamily_measurable k)).toClm x)) := by
    ext n; exact (coveringFamily_partial_sum E n x).symm
  rw [hsubseq]
  exact htend.comp (Filter.tendsto_atTop_atTop_of_monotone
    (fun a b h => by omega) (fun b => ⟨b, by omega⟩))

private theorem Ico_eq_biUnion_Ico_step (c h : ℝ) (hh : 0 ≤ h) (K : ℕ) :
    Ico c (c + K * h) =
      ⋃ i ∈ Finset.range K, Ico (c + i * h) (c + (i + 1) * h) := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.range_add_one, Finset.set_biUnion_insert, ← ih, Set.union_comm,
      Set.Ico_union_Ico_eq_Ico
        (le_add_of_nonneg_right (by positivity))
        (by linarith [hh])]
    congr 1
    push_cast
    ring

private theorem dyadic_coarse_eq_biUnion_fine {n m : ℕ} (hnm : n ≤ m) (a : ℤ) :
    Ico ((a : ℝ) / (2 : ℝ)^n) (((a : ℝ) + 1) / (2 : ℝ)^n) =
      ⋃ i ∈ Finset.range (2^(m-n)),
        Ico (((a * (2 : ℤ)^(m-n) + (i : ℤ) : ℤ) : ℝ) / (2 : ℝ)^m)
          ((((a * (2 : ℤ)^(m-n) + (i : ℤ) : ℤ) : ℝ) + 1) / (2 : ℝ)^m) := by
  have h2n : (0 : ℝ) < (2 : ℝ)^n := by positivity
  have h2m : (0 : ℝ) < (2 : ℝ)^m := by positivity
  have hpowR : (2 : ℝ)^n * (2 : ℝ)^(m-n) = (2 : ℝ)^m := by
    rw [← pow_add]; congr 1; omega
  have key := Ico_eq_biUnion_Ico_step ((a : ℝ) / (2 : ℝ)^n) (1 / (2 : ℝ)^m)
    (by positivity) (2^(m-n))
  have hend : (a : ℝ) / (2 : ℝ)^n + ((2^(m-n) : ℕ) : ℝ) * (1 / (2 : ℝ)^m) =
      ((a : ℝ) + 1) / (2 : ℝ)^n := by
    push_cast
    field_simp
    linear_combination hpowR
  rw [hend] at key
  rw [key]
  apply Set.iUnion₂_congr
  intro i _
  congr 1
  · push_cast
    field_simp
    linear_combination (-(a : ℝ)) * hpowR
  · push_cast
    field_simp
    linear_combination (-(a : ℝ)) * hpowR

private theorem proj_dyadic_coarse_apply (E : BorelPVM H) {n m : ℕ}
    (hnm : n ≤ m) (a : ℤ) (z : H) :
    (E.proj (Ico ((a : ℝ) / (2 : ℝ)^n) (((a : ℝ) + 1) / (2 : ℝ)^n))
      measurableSet_Ico).toClm z =
    Finset.sum (Finset.range (2^(m-n))) (fun i =>
      (E.proj (Ico (((a * (2 : ℤ)^(m-n) + (i : ℤ) : ℤ) : ℝ) / (2 : ℝ)^m)
          ((((a * (2 : ℤ)^(m-n) + (i : ℤ) : ℤ) : ℝ) + 1) / (2 : ℝ)^m))
        measurableSet_Ico).toClm z) := by
  classical
  set M := 2^(m-n) with hM_def
  set g : ℕ → Set ℝ := fun i =>
    if i < M
    then Ico (((a * (2 : ℤ)^(m-n) + (i : ℤ) : ℤ) : ℝ) / (2 : ℝ)^m)
      ((((a * (2 : ℤ)^(m-n) + (i : ℤ) : ℤ) : ℝ) + 1) / (2 : ℝ)^m)
    else ∅ with hg_def
  have hgm : ∀ i, MeasurableSet (g i) := by
    intro i
    simp only [hg_def]
    split_ifs
    · exact measurableSet_Ico
    · exact MeasurableSet.empty
  have hg_disj : Pairwise (Disjoint on g) := by
    intro i j hij
    simp only [Function.onFun, hg_def]
    split_ifs with hi hj hj
    · apply ProjectionValuedMeasure.ico_dyadic_disjoint m
      intro hcon
      exact hij (by exact_mod_cast add_left_cancel hcon)
    · exact disjoint_empty _
    · exact Set.empty_disjoint _
    · exact disjoint_empty _
  have hg_tail : ∀ k, M ≤ k → g k = ∅ := by
    intro k hk; simp [hg_def, not_lt.mpr hk]
  have hfin := E.proj_finite_sum M g hgm hg_disj hg_tail z
  have hg_union : ⋃ k, g k =
      Ico ((a : ℝ) / (2 : ℝ)^n) (((a : ℝ) + 1) / (2 : ℝ)^n) := by
    rw [show ⋃ k, g k = ⋃ i ∈ Finset.range M,
        Ico (((a * (2 : ℤ)^(m-n) + (i : ℤ) : ℤ) : ℝ) / (2 : ℝ)^m)
          ((((a * (2 : ℤ)^(m-n) + (i : ℤ) : ℤ) : ℝ) + 1) / (2 : ℝ)^m) from by
      ext t
      simp only [Set.mem_iUnion, hg_def, Finset.mem_range]
      constructor
      · rintro ⟨k, hk_mem⟩
        split_ifs at hk_mem with hk
        · exact ⟨k, hk, hk_mem⟩
        · simp at hk_mem
      · rintro ⟨k, hk, hk_mem⟩; exact ⟨k, by rw [if_pos hk]; exact hk_mem⟩]
    exact (dyadic_coarse_eq_biUnion_fine hnm a).symm
  rw [E.proj_congr hg_union (MeasurableSet.iUnion hgm) measurableSet_Ico]
    at hfin
  rw [← hfin]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.mem_range] at hi
  rw [E.proj_congr (show g i =
      Ico (((a * (2 : ℤ)^(m-n) + (i : ℤ) : ℤ) : ℝ) / (2 : ℝ)^m)
        ((((a * (2 : ℤ)^(m-n) + (i : ℤ) : ℤ) : ℝ) + 1) / (2 : ℝ)^m) from by
    simp only [hg_def]; rw [if_pos hi]) (hgm i) measurableSet_Ico]

private theorem stepApprox_apply_eq (E : BorelPVM H) (f : ℝ → ℂ) (n : ℕ)
    (x : H) :
    (stepApprox E f n) x =
      Finset.sum (Finset.range (2 * n * 2^n)) (fun k =>
        f (((-(n : ℤ) * (2 : ℤ)^n + (k : ℤ) : ℤ) : ℝ) / (2 : ℝ)^n) •
          (E.proj (Ico (((-(n : ℤ) * (2 : ℤ)^n + (k : ℤ) : ℤ) : ℝ) / (2 : ℝ)^n)
              ((((-(n : ℤ) * (2 : ℤ)^n + (k : ℤ) : ℤ) : ℝ) + 1) / (2 : ℝ)^n))
            measurableSet_Ico).toClm x) := by
  simp only [stepApprox, ContinuousLinearMap.sum_apply,
    ContinuousLinearMap.smul_apply]
  congr 1
  ext k
  push_cast
  ring_nf

private theorem stepApprox_coarse_apply_eq (E : BorelPVM H) (f : ℝ → ℂ)
    {n m : ℕ} (hnm : n ≤ m) (z : H) :
    (stepApprox E f n) z =
      Finset.sum (Finset.range (2 * n * 2^n) ×ˢ Finset.range (2^(m-n)))
        (fun p =>
          f (((-(n : ℤ) * (2 : ℤ)^n + (p.1 : ℤ) : ℤ) : ℝ) / (2 : ℝ)^n) •
            (E.proj (Ico
                ((((-(n : ℤ) * (2 : ℤ)^n + (p.1 : ℤ)) * (2 : ℤ)^(m-n)
                    + (p.2 : ℤ) : ℤ) : ℝ) / (2 : ℝ)^m)
                (((((-(n : ℤ) * (2 : ℤ)^n + (p.1 : ℤ)) * (2 : ℤ)^(m-n)
                    + (p.2 : ℤ) : ℤ) : ℝ) + 1) / (2 : ℝ)^m))
              measurableSet_Ico).toClm z) := by
  rw [stepApprox_apply_eq E f n z, Finset.sum_product]
  apply Finset.sum_congr rfl
  intro k hk
  rw [proj_dyadic_coarse_apply E hnm (-(n : ℤ) * (2 : ℤ)^n + (k : ℤ)) z,
    Finset.smul_sum]

theorem sum_norm_sq_proj_le_of_disjoint (E : BorelPVM H) {ι : Type*}
    (S : Finset ι) (g : ι → Set ℝ) (hg : ∀ i, MeasurableSet (g i))
    (hdisj : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Disjoint (g i) (g j)) (x : H) :
    Finset.sum S (fun i => ‖(E.proj (g i) (hg i)).toClm x‖ *
      ‖(E.proj (g i) (hg i)).toClm x‖) ≤ ‖x‖ * ‖x‖ := by
  set v : ι → H := fun i => (E.proj (g i) (hg i)).toClm x with hv_def
  have hortho : ∀ i ∈ S, ∀ j ∈ S, i ≠ j →
      @inner ℂ H _ (v i) (v j) = 0 := by
    intro i hi j hj hij
    simp only [v]
    exact E.inner_proj_disjoint (hg i) (hg j) (hdisj i hi j hj hij) x x
  have hpyth := ProjectionValuedMeasure.norm_sq_sum_orthogonal S v hortho
  set w := Finset.sum S v with hw_def
  have hinner_eq : ∀ k, @inner ℂ H _ (v k) (v k) = @inner ℂ H _ x (v k) := by
    intro k
    simp only [v]
    set P := E.proj (g k) (hg k)
    calc @inner ℂ H _ (P.toClm x) (P.toClm x)
        = @inner ℂ H _ x (P.toClm (P.toClm x)) := by rw [P.self_adjoint]
      _ = @inner ℂ H _ x (P.toClm x) := by rw [P.apply_apply]
  have hwnorm_eq : ‖w‖ * ‖w‖ = RCLike.re (@inner ℂ H _ x w) := by
    rw [hpyth]
    have hre : Finset.sum S (fun k => ‖v k‖ * ‖v k‖) =
        Finset.sum S (fun k => RCLike.re (@inner ℂ H _ x (v k))) := by
      congr 1; ext k
      rw [show ‖v k‖ * ‖v k‖ = RCLike.re (@inner ℂ H _ (v k) (v k)) from
        (inner_self_eq_norm_mul_norm (𝕜 := ℂ) (v k)).symm, hinner_eq]
    rw [hre, ← map_sum, inner_sum]
  have hCS : RCLike.re (@inner ℂ H _ x w) ≤ ‖x‖ * ‖w‖ :=
    le_trans (RCLike.re_le_norm _) (norm_inner_le_norm x w)
  have hw_le : ‖w‖ ≤ ‖x‖ := by
    by_cases hw : ‖w‖ = 0
    · rw [hw]; exact norm_nonneg x
    · have hwpos : 0 < ‖w‖ := lt_of_le_of_ne (norm_nonneg w) (Ne.symm hw)
      nlinarith
  calc Finset.sum S (fun i => ‖v i‖ * ‖v i‖)
      = ‖w‖ * ‖w‖ := hpyth.symm
    _ ≤ ‖x‖ * ‖x‖ := mul_le_mul hw_le hw_le (norm_nonneg w) (norm_nonneg x)

private theorem norm_sum_smul_proj_le (E : BorelPVM H) {ι : Type*}
    (S : Finset ι) (c : ι → ℂ) (g : ι → Set ℝ) (hg : ∀ i, MeasurableSet (g i))
    (hdisj : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Disjoint (g i) (g j))
    {B : ℝ} (hB : 0 ≤ B) (hc : ∀ i ∈ S, ‖c i‖ ≤ B) (x : H) :
    ‖Finset.sum S (fun i => c i • (E.proj (g i) (hg i)).toClm x)‖ ≤
      B * ‖x‖ := by
  set pv : ι → H := fun i => (E.proj (g i) (hg i)).toClm x with hpv_def
  set w : ι → H := fun i => c i • pv i with hw_def
  have hortho_pv : ∀ i ∈ S, ∀ j ∈ S, i ≠ j →
      @inner ℂ H _ (pv i) (pv j) = 0 := by
    intro i hi j hj hij
    simp only [pv]
    exact E.inner_proj_disjoint (hg i) (hg j) (hdisj i hi j hj hij) x x
  have hortho : ∀ i ∈ S, ∀ j ∈ S, i ≠ j →
      @inner ℂ H _ (w i) (w j) = 0 := by
    intro i hi j hj hij
    simp only [w, inner_smul_left, inner_smul_right]
    rw [hortho_pv i hi j hj hij]
    ring
  have hpyth := ProjectionValuedMeasure.norm_sq_sum_orthogonal S w hortho
  suffices hsq : ‖Finset.sum S w‖ * ‖Finset.sum S w‖ ≤
      B * B * (‖x‖ * ‖x‖) by
    have h1 := norm_nonneg (Finset.sum S w)
    have h2 := mul_nonneg hB (norm_nonneg x)
    by_contra hcon
    have hlt : B * ‖x‖ < ‖Finset.sum S w‖ := not_le.mp hcon
    have hsq_lt : B * B * (‖x‖ * ‖x‖) <
        ‖Finset.sum S w‖ * ‖Finset.sum S w‖ := by nlinarith
    linarith
  rw [hpyth]
  have key : ∀ a b : ℝ, 0 ≤ a → a ≤ B → 0 ≤ b →
      a * b * (a * b) ≤ B * B * (b * b) := by
    intro a b ha0 haB hb0
    have hab : a * b * (a * b) = a * a * (b * b) := by ring
    rw [hab]
    exact mul_le_mul (mul_le_mul haB haB ha0 hB) le_rfl (mul_self_nonneg _)
      (mul_self_nonneg _)
  have hbound : ∀ i ∈ S, ‖w i‖ * ‖w i‖ ≤ B * B * (‖pv i‖ * ‖pv i‖) := by
    intro i hi
    simp only [w, norm_smul]
    exact key _ _ (norm_nonneg _) (hc i hi) (norm_nonneg _)
  have hsum : Finset.sum S (fun i => ‖w i‖ * ‖w i‖) ≤
      B * B * Finset.sum S (fun i => ‖pv i‖ * ‖pv i‖) := by
    calc Finset.sum S (fun i => ‖w i‖ * ‖w i‖)
        ≤ Finset.sum S (fun i => B * B * (‖pv i‖ * ‖pv i‖)) :=
          Finset.sum_le_sum hbound
      _ = B * B * Finset.sum S (fun i => ‖pv i‖ * ‖pv i‖) := by
          rw [← Finset.mul_sum]
  have hbessel : Finset.sum S (fun i => ‖pv i‖ * ‖pv i‖) ≤ ‖x‖ * ‖x‖ :=
    sum_norm_sq_proj_le_of_disjoint E S g hg hdisj x
  linarith [mul_le_mul_of_nonneg_left hbessel (mul_self_nonneg (a := B))]

private theorem proj_apply_proj_eq_zero_of_inter_empty (E : BorelPVM H)
    {S T : Set ℝ} (hS : MeasurableSet S) (hT : MeasurableSet T)
    (h : S ∩ T = ∅) (x : H) :
    (E.proj S hS).toClm ((E.proj T hT).toClm x) = 0 := by
  have h1 : (E.proj (S ∩ T) (hS.inter hT)).toClm x =
      (E.proj S hS).toClm ((E.proj T hT).toClm x) := by
    rw [E.proj_inter S T hS hT]; rfl
  rw [← h1, E.proj_congr h (hS.inter hT) MeasurableSet.empty, E.proj_empty]
  simp [OrthogonalProjection.zero]

private theorem stepApprox_window_apply_eq (E : BorelPVM H) (f : ℝ → ℂ)
    {n m : ℕ} (hnm : n ≤ m) (x : H) :
    (stepApprox E f m)
        ((E.proj (Ico (-(n : ℝ)) n) measurableSet_Ico).toClm x) =
      Finset.sum (Finset.range (2 * n * 2^n) ×ˢ Finset.range (2^(m-n)))
        (fun p =>
          f ((((-(n : ℤ) * (2 : ℤ)^n + (p.1 : ℤ)) * (2 : ℤ)^(m-n)
              + (p.2 : ℤ) : ℤ) : ℝ) / (2 : ℝ)^m) •
            (E.proj (Ico
                ((((-(n : ℤ) * (2 : ℤ)^n + (p.1 : ℤ)) * (2 : ℤ)^(m-n)
                    + (p.2 : ℤ) : ℤ) : ℝ) / (2 : ℝ)^m)
                (((((-(n : ℤ) * (2 : ℤ)^n + (p.1 : ℤ)) * (2 : ℤ)^(m-n)
                    + (p.2 : ℤ) : ℤ) : ℝ) + 1) / (2 : ℝ)^m))
              measurableSet_Ico).toClm
              ((E.proj (Ico (-(n : ℝ)) n) measurableSet_Ico).toClm x)) := by
  have hpowN : (2 : ℕ)^n * 2^(m-n) = 2^m := by rw [← pow_add]; congr 1; omega
  have hpowZ : (2 : ℤ)^n * (2 : ℤ)^(m-n) = (2 : ℤ)^m := by
    rw [← pow_add]; congr 1; omega
  have h2m : (0 : ℝ) < (2 : ℝ)^m := by positivity
  rw [stepApprox_apply_eq E f m
    ((E.proj (Ico (-(n : ℝ)) n) measurableSet_Ico).toClm x)]
  calc Finset.sum (Finset.range (2 * m * 2^m)) (fun k =>
        f (((-(m : ℤ) * (2 : ℤ)^m + (k : ℤ) : ℤ) : ℝ) / (2 : ℝ)^m) •
          (E.proj (Ico
              (((-(m : ℤ) * (2 : ℤ)^m + (k : ℤ) : ℤ) : ℝ) / (2 : ℝ)^m)
              ((((-(m : ℤ) * (2 : ℤ)^m + (k : ℤ) : ℤ) : ℝ) + 1) / (2 : ℝ)^m))
            measurableSet_Ico).toClm
            ((E.proj (Ico (-(n : ℝ)) n) measurableSet_Ico).toClm x))
      = Finset.sum (Finset.Ico ((m - n) * 2^m) ((m + n) * 2^m)) (fun k =>
        f (((-(m : ℤ) * (2 : ℤ)^m + (k : ℤ) : ℤ) : ℝ) / (2 : ℝ)^m) •
          (E.proj (Ico
              (((-(m : ℤ) * (2 : ℤ)^m + (k : ℤ) : ℤ) : ℝ) / (2 : ℝ)^m)
              ((((-(m : ℤ) * (2 : ℤ)^m + (k : ℤ) : ℤ) : ℝ) + 1) / (2 : ℝ)^m))
            measurableSet_Ico).toClm
            ((E.proj (Ico (-(n : ℝ)) n) measurableSet_Ico).toClm x)) := by
        refine (Finset.sum_subset ?_ ?_).symm
        · intro k' hk'
          rw [Finset.mem_Ico] at hk'
          rw [Finset.mem_range]
          calc k' < (m + n) * 2^m := hk'.2
            _ ≤ 2 * m * 2^m := Nat.mul_le_mul_right _ (by omega)
        · intro k' _ hk''
          have hcell : Ico
              (((-(m : ℤ) * (2 : ℤ)^m + (k' : ℤ) : ℤ) : ℝ) / (2 : ℝ)^m)
              ((((-(m : ℤ) * (2 : ℤ)^m + (k' : ℤ) : ℤ) : ℝ) + 1) / (2 : ℝ)^m)
              ∩ Ico (-(n : ℝ)) (n : ℝ) = ∅ := by
            apply Set.eq_empty_iff_forall_notMem.mpr
            rintro t ⟨⟨ht1, ht2⟩, ht3, ht4⟩
            rcases Nat.lt_or_ge k' ((m + n) * 2^m) with hlt2 | hge
            · have hlt : k' < (m - n) * 2^m := by
                rcases Nat.lt_or_ge k' ((m - n) * 2^m) with h | h
                · exact h
                · exact absurd (Finset.mem_Ico.mpr ⟨h, hlt2⟩) hk''
              have hkZ : (k' : ℤ) < ((m : ℤ) - n) * (2 : ℤ)^m := by
                have hc1 : ((m - n : ℕ) : ℤ) = (m : ℤ) - n := by omega
                calc (k' : ℤ) < (((m - n) * 2^m : ℕ) : ℤ) := by
                      exact_mod_cast hlt
                  _ = ((m : ℤ) - n) * (2 : ℤ)^m := by push_cast [hc1]; ring
              have hz : ((((-(m : ℤ) * (2 : ℤ)^m + (k' : ℤ) : ℤ) : ℝ) + 1) /
                  (2 : ℝ)^m) ≤ -(n : ℝ) := by
                rw [div_le_iff₀ h2m]
                have hZ : -(m : ℤ) * (2 : ℤ)^m + (k' : ℤ) + 1 ≤
                    -(n : ℤ) * (2 : ℤ)^m := by linarith
                calc (((-(m : ℤ) * (2 : ℤ)^m + (k' : ℤ) : ℤ) : ℝ) + 1)
                    = ((-(m : ℤ) * (2 : ℤ)^m + (k' : ℤ) + 1 : ℤ) : ℝ) := by
                      push_cast; ring
                  _ ≤ ((-(n : ℤ) * (2 : ℤ)^m : ℤ) : ℝ) := by
                      exact_mod_cast hZ
                  _ = -(n : ℝ) * (2 : ℝ)^m := by push_cast; ring
              linarith
            · have hkZ : ((m : ℤ) + n) * (2 : ℤ)^m ≤ (k' : ℤ) := by
                calc ((m : ℤ) + n) * (2 : ℤ)^m
                    = (((m + n) * 2^m : ℕ) : ℤ) := by push_cast; ring
                  _ ≤ (k' : ℤ) := by exact_mod_cast hge
              have hz : (n : ℝ) ≤
                  ((-(m : ℤ) * (2 : ℤ)^m + (k' : ℤ) : ℤ) : ℝ) / (2 : ℝ)^m := by
                rw [le_div_iff₀ h2m]
                have hZ : (n : ℤ) * (2 : ℤ)^m ≤
                    -(m : ℤ) * (2 : ℤ)^m + (k' : ℤ) := by linarith
                calc (n : ℝ) * (2 : ℝ)^m
                    = (((n : ℤ) * (2 : ℤ)^m : ℤ) : ℝ) := by push_cast; ring
                  _ ≤ ((-(m : ℤ) * (2 : ℤ)^m + (k' : ℤ) : ℤ) : ℝ) := by
                      exact_mod_cast hZ
              linarith
          rw [proj_apply_proj_eq_zero_of_inter_empty E measurableSet_Ico
            measurableSet_Ico hcell x, smul_zero]
    _ = Finset.sum (Finset.range ((m + n) * 2^m - (m - n) * 2^m)) (fun r =>
        f (((-(m : ℤ) * (2 : ℤ)^m + ((m - n) * 2^m + r : ℕ) : ℤ) : ℝ) /
            (2 : ℝ)^m) •
          (E.proj (Ico
              (((-(m : ℤ) * (2 : ℤ)^m + ((m - n) * 2^m + r : ℕ) : ℤ) : ℝ) /
                (2 : ℝ)^m)
              ((((-(m : ℤ) * (2 : ℤ)^m + ((m - n) * 2^m + r : ℕ) : ℤ) : ℝ) + 1) /
                (2 : ℝ)^m))
            measurableSet_Ico).toClm
            ((E.proj (Ico (-(n : ℝ)) n) measurableSet_Ico).toClm x)) :=
      Finset.sum_Ico_eq_sum_range _ _ _
    _ = Finset.sum (Finset.range (2 * n * 2^n * 2^(m-n))) (fun r =>
        f (((-(m : ℤ) * (2 : ℤ)^m + ((m - n) * 2^m + r : ℕ) : ℤ) : ℝ) /
            (2 : ℝ)^m) •
          (E.proj (Ico
              (((-(m : ℤ) * (2 : ℤ)^m + ((m - n) * 2^m + r : ℕ) : ℤ) : ℝ) /
                (2 : ℝ)^m)
              ((((-(m : ℤ) * (2 : ℤ)^m + ((m - n) * 2^m + r : ℕ) : ℤ) : ℝ) + 1) /
                (2 : ℝ)^m))
            measurableSet_Ico).toClm
            ((E.proj (Ico (-(n : ℝ)) n) measurableSet_Ico).toClm x)) := by
      rw [show (m + n) * 2^m - (m - n) * 2^m = 2 * n * 2^n * 2^(m-n) from by
        rw [← Nat.sub_mul, mul_assoc, hpowN]
        congr 1
        omega]
    _ = Finset.sum (Finset.range (2 * n * 2^n) ×ˢ Finset.range (2^(m-n)))
        (fun p =>
          f ((((-(n : ℤ) * (2 : ℤ)^n + (p.1 : ℤ)) * (2 : ℤ)^(m-n)
              + (p.2 : ℤ) : ℤ) : ℝ) / (2 : ℝ)^m) •
            (E.proj (Ico
                ((((-(n : ℤ) * (2 : ℤ)^n + (p.1 : ℤ)) * (2 : ℤ)^(m-n)
                    + (p.2 : ℤ) : ℤ) : ℝ) / (2 : ℝ)^m)
                (((((-(n : ℤ) * (2 : ℤ)^n + (p.1 : ℤ)) * (2 : ℤ)^(m-n)
                    + (p.2 : ℤ) : ℤ) : ℝ) + 1) / (2 : ℝ)^m))
              measurableSet_Ico).toClm
              ((E.proj (Ico (-(n : ℝ)) n) measurableSet_Ico).toClm x)) := by
      refine (Finset.sum_nbij'
        (i := fun p : ℕ × ℕ => p.1 * 2^(m-n) + p.2)
        (j := fun r => (r / 2^(m-n), r % 2^(m-n))) ?_ ?_ ?_ ?_ ?_).symm
      · rintro ⟨p1, p2⟩ hp
        rw [Finset.mem_product] at hp
        obtain ⟨hp1, hp2⟩ := hp
        rw [Finset.mem_range] at hp1 hp2 ⊢
        have h5 : p1 + 1 ≤ 2 * n * 2^n := hp1
        calc p1 * 2^(m-n) + p2 < p1 * 2^(m-n) + 2^(m-n) :=
              Nat.add_lt_add_left hp2 _
          _ = (p1 + 1) * 2^(m-n) := by ring
          _ ≤ 2 * n * 2^n * 2^(m-n) := Nat.mul_le_mul_right _ h5
      · intro r hr
        rw [Finset.mem_range] at hr
        rw [Finset.mem_product]
        constructor
        · rw [Finset.mem_range]
          exact (Nat.div_lt_iff_lt_mul (by positivity)).mpr hr
        · rw [Finset.mem_range]
          exact Nat.mod_lt _ (by positivity)
      · rintro ⟨p1, p2⟩ hp
        rw [Finset.mem_product] at hp
        obtain ⟨hp1, hp2⟩ := hp
        rw [Finset.mem_range] at hp2
        dsimp only
        rw [Prod.mk.injEq]
        constructor
        · rw [mul_comm, Nat.mul_add_div (by positivity),
            Nat.div_eq_of_lt hp2, add_zero]
        · rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hp2]
      · intro r _
        dsimp only
        rw [mul_comm]
        exact Nat.div_add_mod r (2^(m-n))
      · rintro ⟨p1, p2⟩ _
        have hik : (-(m : ℤ) * (2 : ℤ)^m +
            (((m - n) * 2^m + (p1 * 2^(m-n) + p2) : ℕ) : ℤ) : ℤ) =
            (-(n : ℤ) * (2 : ℤ)^n + (p1 : ℤ)) * (2 : ℤ)^(m-n) + (p2 : ℤ) := by
          have hc1 : ((m - n : ℕ) : ℤ) = (m : ℤ) - n := by omega
          push_cast [hc1]
          linear_combination (n : ℤ) * hpowZ
        exact congrArg (fun j : ℤ =>
          f ((j : ℝ) / (2 : ℝ)^m) •
            (E.proj (Ico ((j : ℝ) / (2 : ℝ)^m) (((j : ℝ) + 1) / (2 : ℝ)^m))
              measurableSet_Ico).toClm
              ((E.proj (Ico (-(n : ℝ)) n) measurableSet_Ico).toClm x))
          hik.symm

theorem norm_stepApprox_window_diff_le (E : BorelPVM H) (f : ℝ → ℂ)
    {n m : ℕ} (hnm : n ≤ m) (x : H) {ε : ℝ}
    (hosc : ∀ s t : ℝ, |s - t| ≤ 1 / 2^n → ‖f s - f t‖ ≤ ε) :
    ‖(stepApprox E f m)
        ((E.proj (Ico (-(n : ℝ)) n) measurableSet_Ico).toClm x) -
      (stepApprox E f n)
        ((E.proj (Ico (-(n : ℝ)) n) measurableSet_Ico).toClm x)‖ ≤
      ε * ‖x‖ := by
  have h2n : (0 : ℝ) < (2 : ℝ)^n := by positivity
  have h2m : (0 : ℝ) < (2 : ℝ)^m := by positivity
  have hpowR : (2 : ℝ)^n * (2 : ℝ)^(m-n) = (2 : ℝ)^m := by
    rw [← pow_add]; congr 1; omega
  have hε : 0 ≤ ε := by
    have h0 := hosc 0 0 (by simp only [sub_self, abs_zero]; positivity)
    simpa using h0
  rw [stepApprox_window_apply_eq E f hnm x,
    stepApprox_coarse_apply_eq E f hnm
      ((E.proj (Ico (-(n : ℝ)) n) measurableSet_Ico).toClm x),
    ← Finset.sum_sub_distrib]
  simp only [← sub_smul]
  have hyx : ‖(E.proj (Ico (-(n : ℝ)) n) measurableSet_Ico).toClm x‖ ≤ ‖x‖ :=
    OrthogonalProjection.norm_apply_le _ x
  refine le_trans (norm_sum_smul_proj_le E
    (Finset.range (2 * n * 2^n) ×ˢ Finset.range (2^(m-n)))
    (fun p =>
      f ((((-(n : ℤ) * (2 : ℤ)^n + (p.1 : ℤ)) * (2 : ℤ)^(m-n)
          + (p.2 : ℤ) : ℤ) : ℝ) / (2 : ℝ)^m) -
        f (((-(n : ℤ) * (2 : ℤ)^n + (p.1 : ℤ) : ℤ) : ℝ) / (2 : ℝ)^n))
    (fun p => Ico
        ((((-(n : ℤ) * (2 : ℤ)^n + (p.1 : ℤ)) * (2 : ℤ)^(m-n)
            + (p.2 : ℤ) : ℤ) : ℝ) / (2 : ℝ)^m)
        (((((-(n : ℤ) * (2 : ℤ)^n + (p.1 : ℤ)) * (2 : ℤ)^(m-n)
            + (p.2 : ℤ) : ℤ) : ℝ) + 1) / (2 : ℝ)^m))
    (fun _ => measurableSet_Ico) ?_ hε ?_
    ((E.proj (Ico (-(n : ℝ)) n) measurableSet_Ico).toClm x))
    (mul_le_mul_of_nonneg_left hyx hε)
  ·
    rintro ⟨p1, p2⟩ hp ⟨q1, q2⟩ hq hpq
    simp only [Finset.mem_product, Finset.mem_range] at hp hq
    have hpowZ : (2 : ℤ)^n * (2 : ℤ)^(m-n) = (2 : ℤ)^m := by
      rw [← pow_add]; congr 1; omega
    apply ProjectionValuedMeasure.ico_dyadic_disjoint m
    intro hcon
    apply hpq
    have hM0 : (0 : ℤ) < (2 : ℤ)^(m-n) := by positivity
    have hp2 : (p2 : ℤ) < (2 : ℤ)^(m-n) := by
      calc (p2 : ℤ) < ((2^(m-n) : ℕ) : ℤ) := by exact_mod_cast hp.2
        _ = (2 : ℤ)^(m-n) := by push_cast; ring
    have hq2 : (q2 : ℤ) < (2 : ℤ)^(m-n) := by
      calc (q2 : ℤ) < ((2^(m-n) : ℕ) : ℤ) := by exact_mod_cast hq.2
        _ = (2 : ℤ)^(m-n) := by push_cast; ring
    have hp2' : (0 : ℤ) ≤ (p2 : ℤ) := Int.natCast_nonneg _
    have hq2' : (0 : ℤ) ≤ (q2 : ℤ) := Int.natCast_nonneg _
    have h1 : (p1 : ℤ) * (2 : ℤ)^(m-n) + p2 =
        (q1 : ℤ) * (2 : ℤ)^(m-n) + q2 := by linarith [hcon]
    have h11 : (p1 : ℤ) = (q1 : ℤ) := by
      rcases lt_trichotomy (p1 : ℤ) (q1 : ℤ) with hlt | heq | hgt
      · exfalso
        have hle : (p1 : ℤ) + 1 ≤ q1 := Int.add_one_le_iff.mpr hlt
        have h2 : ((p1 : ℤ) + 1) * (2 : ℤ)^(m-n) ≤
            (q1 : ℤ) * (2 : ℤ)^(m-n) :=
          mul_le_mul_of_nonneg_right hle (le_of_lt hM0)
        linarith [h1, h2, hp2, hq2']
      · exact heq
      · exfalso
        have hle : (q1 : ℤ) + 1 ≤ p1 := Int.add_one_le_iff.mpr hgt
        have h2 : ((q1 : ℤ) + 1) * (2 : ℤ)^(m-n) ≤
            (p1 : ℤ) * (2 : ℤ)^(m-n) :=
          mul_le_mul_of_nonneg_right hle (le_of_lt hM0)
        linarith [h1, h2, hq2, hp2']
    have h22 : (p2 : ℤ) = (q2 : ℤ) := by
      rw [h11] at h1
      linarith
    rw [Prod.mk.injEq]
    exact ⟨by exact_mod_cast h11, by exact_mod_cast h22⟩
  ·
    rintro ⟨p1, p2⟩ hp
    simp only [Finset.mem_product, Finset.mem_range] at hp
    apply hosc
    have hsplit : ((((-(n : ℤ) * (2 : ℤ)^n + (p1 : ℤ)) * (2 : ℤ)^(m-n)
        + (p2 : ℤ) : ℤ) : ℝ) / (2 : ℝ)^m) =
        (((-(n : ℤ) * (2 : ℤ)^n + (p1 : ℤ) : ℤ) : ℝ) / (2 : ℝ)^n) +
          (p2 : ℝ) / (2 : ℝ)^m := by
      push_cast
      field_simp
      linear_combination (-(n : ℝ) * 2^n + p1) * hpowR
    rw [hsplit, add_sub_cancel_left, abs_of_nonneg (by positivity),
      div_le_iff₀ h2m]
    have hkey : (1 : ℝ) / 2^n * 2^m = (2 : ℝ)^(m-n) := by
      field_simp
      linear_combination -hpowR
    have hp2R : (p2 : ℝ) ≤ (2 : ℝ)^(m-n) := by
      have h := hp.2
      have hlt : (p2 : ℝ) < ((2^(m-n) : ℕ) : ℝ) := by exact_mod_cast h
      calc (p2 : ℝ) ≤ ((2^(m-n) : ℕ) : ℝ) := le_of_lt hlt
        _ = (2 : ℝ)^(m-n) := by push_cast; ring
    calc (p2 : ℝ) ≤ (2 : ℝ)^(m-n) := hp2R
      _ = 1 / 2^n * 2^m := hkey.symm

theorem cauchySeq_stepApprox (E : BorelPVM H) (f : ℝ → ℂ) (C : ℝ)
    (hC : 0 ≤ C) (hf : ∀ t, ‖f t‖ ≤ C) (huc : UniformContinuous f) (x : H) :
    CauchySeq (fun n => (stepApprox E f n) x) := by
  rw [Metric.cauchySeq_iff']
  intro ε hε
  set ε₁ := ε / 2 / (‖x‖ + 1) with hε₁_def
  have hε₁ : 0 < ε₁ := by positivity
  obtain ⟨δ, hδ, hδf⟩ := Metric.uniformContinuous_iff.mp huc ε₁ hε₁
  obtain ⟨N₁, hN₁⟩ : ∃ N₁ : ℕ, (1 : ℝ) / 2^N₁ < δ := by
    obtain ⟨N₁, hN₁⟩ := exists_pow_lt_of_lt_one hδ
      (by norm_num : (1 : ℝ) / 2 < 1)
    exact ⟨N₁, by rwa [div_pow, one_pow] at hN₁⟩
  set η := ε / (4 * (C + 1)) with hη_def
  have hη : 0 < η := by positivity
  obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp (E.tendsto_proj_Ico_to_id x) η hη
  set N := max N₁ N₂ with hN_def
  refine ⟨N, fun m' hm' => ?_⟩
  have hosc : ∀ s t : ℝ, |s - t| ≤ 1 / 2^N → ‖f s - f t‖ ≤ ε₁ := by
    intro s t hst
    have hmono : (1 : ℝ) / 2^N ≤ 1 / 2^N₁ := by
      apply one_div_le_one_div_of_le (by positivity)
      exact pow_le_pow_right₀ one_le_two (le_max_left _ _)
    have hlt : dist s t < δ := by
      rw [Real.dist_eq]
      linarith
    have hd := hδf hlt
    rw [dist_eq_norm] at hd
    exact hd.le
  rw [dist_eq_norm]
  set y := (E.proj (Ico (-(N : ℝ)) N) measurableSet_Ico).toClm x with hy_def
  have hsplit : (stepApprox E f m') x - (stepApprox E f N) x =
      ((stepApprox E f m') x - (stepApprox E f m') y) +
        ((stepApprox E f m') y - (stepApprox E f N) y) +
        ((stepApprox E f N) y - (stepApprox E f N) x) := by
    abel
  have h1 : ‖(stepApprox E f m') x - (stepApprox E f m') y‖ ≤
      C * ‖x - y‖ := by
    rw [← map_sub]
    exact E.norm_stepApprox_le f C hC hf m' _
  have h3 : ‖(stepApprox E f N) y - (stepApprox E f N) x‖ ≤
      C * ‖x - y‖ := by
    rw [← map_sub, show y - x = -(x - y) from by abel, map_neg, norm_neg]
    exact E.norm_stepApprox_le f C hC hf N _
  have h2 : ‖(stepApprox E f m') y - (stepApprox E f N) y‖ ≤ ε₁ * ‖x‖ :=
    E.norm_stepApprox_window_diff_le f hm' x hosc
  have hxy : ‖x - y‖ < η := by
    have hd := hN₂ N (le_max_right _ _)
    rw [dist_eq_norm] at hd
    rw [show x - y = -(y - x) from by abel, norm_neg]
    exact hd
  have hb1 : C * ‖x - y‖ ≤ C * η := mul_le_mul_of_nonneg_left hxy.le hC
  have hb2 : C * η ≤ ε / 4 := by
    have hηval : η * (4 * (C + 1)) = ε := by
      rw [hη_def]; field_simp
    nlinarith [hηval, hη.le, hC]
  have hb3 : ε₁ * ‖x‖ < ε / 2 := by
    have hlt : ‖x‖ / (‖x‖ + 1) < 1 :=
      (div_lt_one (by positivity)).mpr (by linarith [norm_nonneg x])
    have heq : ε₁ * ‖x‖ = (ε / 2) * (‖x‖ / (‖x‖ + 1)) := by
      rw [hε₁_def]; ring
    rw [heq]
    calc (ε / 2) * (‖x‖ / (‖x‖ + 1)) < (ε / 2) * 1 :=
          mul_lt_mul_of_pos_left hlt (by positivity)
      _ = ε / 2 := mul_one _
  calc ‖(stepApprox E f m') x - (stepApprox E f N) x‖
      = ‖((stepApprox E f m') x - (stepApprox E f m') y) +
          ((stepApprox E f m') y - (stepApprox E f N) y) +
          ((stepApprox E f N) y - (stepApprox E f N) x)‖ := by rw [hsplit]
    _ ≤ ‖(stepApprox E f m') x - (stepApprox E f m') y‖ +
          ‖(stepApprox E f m') y - (stepApprox E f N) y‖ +
          ‖(stepApprox E f N) y - (stepApprox E f N) x‖ := norm_add₃_le
    _ < ε := by linarith [h1, h2, h3, hb1, hb2, hb3]

private theorem exists_stepApprox_limit (E : BorelPVM H) (f : ℝ → ℂ)
    (C : ℝ) (hC : 0 ≤ C) (hf : ∀ t, ‖f t‖ ≤ C) (huc : UniformContinuous f)
    (x : H) :
    ∃ y : H, Filter.Tendsto (fun n => (stepApprox E f n) x)
      Filter.atTop (nhds y) :=
  cauchySeq_tendsto_of_complete (cauchySeq_stepApprox E f C hC hf huc x)

noncomputable def integralBoundedB (E : BorelPVM H) (f : ℝ → ℂ) (C : ℝ)
    (hC : 0 ≤ C) (hf : ∀ t, ‖f t‖ ≤ C) (huc : UniformContinuous f) :
    H →L[ℂ] H :=
  LinearMap.mkContinuous
    { toFun := fun x => (exists_stepApprox_limit E f C hC hf huc x).choose
      map_add' := fun x y => by
        have hx := (exists_stepApprox_limit E f C hC hf huc x).choose_spec
        have hy := (exists_stepApprox_limit E f C hC hf huc y).choose_spec
        have hxy :=
          (exists_stepApprox_limit E f C hC hf huc (x + y)).choose_spec
        exact tendsto_nhds_unique hxy
          ((hx.add hy).congr fun k => (map_add (stepApprox E f k) x y).symm)
      map_smul' := fun c x => by
        simp only [RingHom.id_apply]
        have hx := (exists_stepApprox_limit E f C hC hf huc x).choose_spec
        have hcx :=
          (exists_stepApprox_limit E f C hC hf huc (c • x)).choose_spec
        exact tendsto_nhds_unique hcx
          ((hx.const_smul c).congr fun k =>
            (map_smul (stepApprox E f k) c x).symm) }
    C
    (fun x => by
      have hx := (exists_stepApprox_limit E f C hC hf huc x).choose_spec
      exact le_of_tendsto hx.norm
        (Filter.Eventually.of_forall fun k =>
          E.norm_stepApprox_le f C hC hf k x))

theorem integralBoundedB_tendsto (E : BorelPVM H) (f : ℝ → ℂ) (C : ℝ)
    (hC : 0 ≤ C) (hf : ∀ t, ‖f t‖ ≤ C) (huc : UniformContinuous f) (x : H) :
    Filter.Tendsto (fun n => (stepApprox E f n) x) Filter.atTop
      (nhds (integralBoundedB E f C hC hf huc x)) :=
  (exists_stepApprox_limit E f C hC hf huc x).choose_spec

theorem norm_integralBoundedB_le (E : BorelPVM H) (f : ℝ → ℂ) (C : ℝ)
    (hC : 0 ≤ C) (hf : ∀ t, ‖f t‖ ≤ C) (huc : UniformContinuous f) (x : H) :
    ‖integralBoundedB E f C hC hf huc x‖ ≤ C * ‖x‖ :=
  le_of_tendsto (integralBoundedB_tendsto E f C hC hf huc x).norm
    (Filter.Eventually.of_forall fun k => E.norm_stepApprox_le f C hC hf k x)

noncomputable def pvmSumB (E : BorelPVM H) (f : ℝ → ℂ) (n : ℕ)
    (x y : H) : ℂ :=
  Finset.sum (Finset.range (2 * n * 2^n)) (fun k =>
    f (((-(n : ℤ) * (2 : ℤ)^n + (k : ℤ) : ℤ) : ℝ) / (2 : ℝ)^n) *
      offDiagComplexMeasureB E x y
        (Ico (((-(n : ℤ) * (2 : ℤ)^n + (k : ℤ) : ℤ) : ℝ) / (2 : ℝ)^n)
          ((((-(n : ℤ) * (2 : ℤ)^n + (k : ℤ) : ℤ) : ℝ) + 1) / (2 : ℝ)^n)))

theorem inner_stepApprox_eq_pvmSumB (E : BorelPVM H) (f : ℝ → ℂ) (n : ℕ)
    (x y : H) :
    @inner ℂ H _ x ((stepApprox E f n) y) = pvmSumB E f n x y := by
  rw [stepApprox_apply_eq E f n y, inner_sum]
  simp only [pvmSumB]
  apply Finset.sum_congr rfl
  intro k _
  rw [inner_smul_right, offDiagComplexMeasureB_apply E x y measurableSet_Ico]

theorem inner_integralBoundedB_eq_lim (E : BorelPVM H) (f : ℝ → ℂ)
    (C : ℝ) (hC : 0 ≤ C) (hf : ∀ t, ‖f t‖ ≤ C) (huc : UniformContinuous f)
    (x y : H) :
    Filter.Tendsto (fun n => pvmSumB E f n x y) Filter.atTop
      (nhds (@inner ℂ H _ x (integralBoundedB E f C hC hf huc y))) := by
  have h : Filter.Tendsto (fun n => @inner ℂ H _ x ((stepApprox E f n) y))
      Filter.atTop
      (nhds (@inner ℂ H _ x (integralBoundedB E f C hC hf huc y))) :=
    Filter.Tendsto.inner tendsto_const_nhds
      (integralBoundedB_tendsto E f C hC hf huc y)
  exact h.congr (fun n => inner_stepApprox_eq_pvmSumB E f n x y)

theorem offDiagComplexMeasureB_proj_right (E : BorelPVM H) (x y : H)
    {S U : Set ℝ} (hS : MeasurableSet S) (hU : MeasurableSet U) :
    offDiagComplexMeasureB E x ((E.proj S hS).toClm y) U =
      offDiagComplexMeasureB E x y (U ∩ S) := by
  rw [offDiagComplexMeasureB_apply E x _ hU,
    offDiagComplexMeasureB_apply E x y (hU.inter hS),
    E.proj_inter U S hU hS]
  rfl

theorem scalarPVMMeasureB_proj (E : BorelPVM H) (w : H) {S : Set ℝ}
    (hS : MeasurableSet S) :
    scalarPVMMeasureB E ((E.proj S hS).toClm w) =
      (scalarPVMMeasureB E w).restrict S := by
  refine Measure.ext (fun U hU => ?_)
  rw [scalarPVMMeasureB_apply E _ U hU, Measure.restrict_apply hU,
    scalarPVMMeasureB_apply E w (U ∩ S) (hU.inter hS)]
  have hcomp : (E.proj U hU).toClm ((E.proj S hS).toClm w)
      = (E.proj (U ∩ S) (hU.inter hS)).toClm w := by
    rw [E.proj_inter U S hU hS]; rfl
  rw [hcomp]

theorem dyadic_cell_subset_Icc (n : ℕ) {k : ℕ} (hk : k < 2 * n * 2^n) :
    Ico (((-(n : ℤ) * (2 : ℤ)^n + (k : ℤ) : ℤ) : ℝ) / (2 : ℝ)^n)
        ((((-(n : ℤ) * (2 : ℤ)^n + (k : ℤ) : ℤ) : ℝ) + 1) / (2 : ℝ)^n)
      ⊆ Set.Icc (-(n : ℝ)) n := by
  have h2n : (0 : ℝ) < (2 : ℝ)^n := by positivity
  intro t ht
  obtain ⟨ht1, ht2⟩ := ht
  have hlo : -(n : ℝ) ≤ ((-(n : ℤ) * (2 : ℤ)^n + (k : ℤ) : ℤ) : ℝ) / (2 : ℝ)^n := by
    rw [le_div_iff₀ h2n]
    have hZ : (-(n : ℤ) * (2 : ℤ)^n : ℤ) ≤ -(n : ℤ) * (2 : ℤ)^n + (k : ℤ) :=
      le_add_of_nonneg_right (Int.natCast_nonneg k)
    calc -(n : ℝ) * (2 : ℝ)^n = ((-(n : ℤ) * (2 : ℤ)^n : ℤ) : ℝ) := by
          push_cast; ring
      _ ≤ ((-(n : ℤ) * (2 : ℤ)^n + (k : ℤ) : ℤ) : ℝ) := by exact_mod_cast hZ
  have hhi : ((((-(n : ℤ) * (2 : ℤ)^n + (k : ℤ) : ℤ) : ℝ) + 1) / (2 : ℝ)^n)
      ≤ (n : ℝ) := by
    rw [div_le_iff₀ h2n]
    have hkZ : (k : ℤ) < ((2 * n * 2^n : ℕ) : ℤ) := by exact_mod_cast hk
    have h2 : ((2 * n * 2^n : ℕ) : ℤ) = 2 * (n : ℤ) * (2 : ℤ)^n := by
      push_cast; ring
    rw [h2] at hkZ
    have hZ : -(n : ℤ) * (2 : ℤ)^n + (k : ℤ) + 1 ≤ (n : ℤ) * (2 : ℤ)^n := by
      linarith
    calc (((-(n : ℤ) * (2 : ℤ)^n + (k : ℤ) : ℤ) : ℝ) + 1)
        = ((-(n : ℤ) * (2 : ℤ)^n + (k : ℤ) + 1 : ℤ) : ℝ) := by push_cast; ring
      _ ≤ (((n : ℤ) * (2 : ℤ)^n : ℤ) : ℝ) := by exact_mod_cast hZ
      _ = (n : ℝ) * (2 : ℝ)^n := by push_cast; ring
  exact ⟨le_trans hlo ht1, le_trans (le_of_lt ht2) hhi⟩

theorem dyadic_biUnion_eq_Ico (n : ℕ) :
    (⋃ k ∈ Finset.range (2 * n * 2^n),
      Ico (((-(n : ℤ) * (2 : ℤ)^n + (k : ℤ) : ℤ) : ℝ) / (2 : ℝ)^n)
        ((((-(n : ℤ) * (2 : ℤ)^n + (k : ℤ) : ℤ) : ℝ) + 1) / (2 : ℝ)^n))
      = Ico (-(n : ℝ)) n := by
  have h2n : (0 : ℝ) < (2 : ℝ)^n := by positivity
  have key := Ico_eq_biUnion_Ico_step (-(n : ℝ)) (1 / (2 : ℝ)^n)
    (by positivity) (2 * n * 2^n)
  have hend : -(n : ℝ) + ((2 * n * 2^n : ℕ) : ℝ) * (1 / (2 : ℝ)^n)
      = (n : ℝ) := by
    push_cast
    field_simp
    ring
  rw [hend] at key
  rw [key]
  apply Set.iUnion₂_congr
  intro i _
  congr 1
  · push_cast
    field_simp
  · push_cast
    field_simp
    ring

theorem proj_window_apply_eq_sum (E : BorelPVM H) (n : ℕ) (v : H) :
    (E.proj (Ico (-(n : ℝ)) n) measurableSet_Ico).toClm v =
      Finset.sum (Finset.range (2 * n * 2^n)) (fun k =>
        (E.proj (Ico (((-(n : ℤ) * (2 : ℤ)^n + (k : ℤ) : ℤ) : ℝ) / (2 : ℝ)^n)
            ((((-(n : ℤ) * (2 : ℤ)^n + (k : ℤ) : ℤ) : ℝ) + 1) / (2 : ℝ)^n))
          measurableSet_Ico).toClm v) := by
  classical
  set K := 2 * n * 2^n with hK_def
  set g : ℕ → Set ℝ := fun k =>
    if k < K
    then Ico (((-(n : ℤ) * (2 : ℤ)^n + (k : ℤ) : ℤ) : ℝ) / (2 : ℝ)^n)
      ((((-(n : ℤ) * (2 : ℤ)^n + (k : ℤ) : ℤ) : ℝ) + 1) / (2 : ℝ)^n)
    else ∅ with hg_def
  have hgm : ∀ i, MeasurableSet (g i) := by
    intro i
    simp only [hg_def]
    split_ifs
    · exact measurableSet_Ico
    · exact MeasurableSet.empty
  have hg_disj : Pairwise (Disjoint on g) := by
    intro i j hij
    simp only [Function.onFun, hg_def]
    split_ifs with hi hj hj
    · apply ProjectionValuedMeasure.ico_dyadic_disjoint n
      intro hcon
      exact hij (by exact_mod_cast add_left_cancel hcon)
    · exact disjoint_empty _
    · exact Set.empty_disjoint _
    · exact disjoint_empty _
  have hg_tail : ∀ k, K ≤ k → g k = ∅ := by
    intro k hk; simp [hg_def, not_lt.mpr hk]
  have hfin := E.proj_finite_sum K g hgm hg_disj hg_tail v
  have hg_union : ⋃ k, g k = Ico (-(n : ℝ)) n := by
    rw [show ⋃ k, g k = ⋃ k ∈ Finset.range K,
        Ico (((-(n : ℤ) * (2 : ℤ)^n + (k : ℤ) : ℤ) : ℝ) / (2 : ℝ)^n)
          ((((-(n : ℤ) * (2 : ℤ)^n + (k : ℤ) : ℤ) : ℝ) + 1) / (2 : ℝ)^n) from by
      ext t
      simp only [Set.mem_iUnion, hg_def, Finset.mem_range]
      constructor
      · rintro ⟨k, hk_mem⟩
        split_ifs at hk_mem with hk
        · exact ⟨k, hk, hk_mem⟩
        · simp at hk_mem
      · rintro ⟨k, hk, hk_mem⟩; exact ⟨k, by rw [if_pos hk]; exact hk_mem⟩]
    exact dyadic_biUnion_eq_Ico n
  rw [E.proj_congr hg_union (MeasurableSet.iUnion hgm) measurableSet_Ico]
    at hfin
  rw [← hfin]
  apply Finset.sum_congr rfl
  intro k hk
  rw [Finset.mem_range] at hk
  rw [E.proj_congr (show g k =
      Ico (((-(n : ℤ) * (2 : ℤ)^n + (k : ℤ) : ℤ) : ℝ) / (2 : ℝ)^n)
        ((((-(n : ℤ) * (2 : ℤ)^n + (k : ℤ) : ℤ) : ℝ) + 1) / (2 : ℝ)^n) from by
    simp only [hg_def]; rw [if_pos hk]) (hgm k) measurableSet_Ico]

theorem stepApprox_apply_dyadic (E : BorelPVM H) (f : ℝ → ℂ) (n : ℕ)
    (x : H) :
    (stepApprox E f n) x =
      Finset.sum (Finset.range (2 * n * 2^n)) (fun k =>
        f (((-(n : ℤ) * (2 : ℤ)^n + (k : ℤ) : ℤ) : ℝ) / (2 : ℝ)^n) •
          (E.proj (Ico (((-(n : ℤ) * (2 : ℤ)^n + (k : ℤ) : ℤ) : ℝ) / (2 : ℝ)^n)
              ((((-(n : ℤ) * (2 : ℤ)^n + (k : ℤ) : ℤ) : ℝ) + 1) / (2 : ℝ)^n))
            measurableSet_Ico).toClm x) :=
  stepApprox_apply_eq E f n x

theorem stepApprox_one_apply (E : BorelPVM H) (n : ℕ) (v : H) :
    (stepApprox E (fun _ => (1 : ℂ)) n) v =
      (E.proj (Ico (-(n : ℝ)) n) measurableSet_Ico).toClm v := by
  rw [stepApprox_apply_eq, proj_window_apply_eq_sum E n v]
  simp only [one_smul]

theorem stepApprox_mul_apply (E : BorelPVM H) (f g : ℝ → ℂ) (n : ℕ)
    (v : H) :
    (stepApprox E f n) ((stepApprox E g n) v) =
      (stepApprox E (fun t => f t * g t) n) v := by
  rw [stepApprox_apply_eq E g n v, map_sum,
    stepApprox_apply_eq E (fun t => f t * g t) n v]
  apply Finset.sum_congr rfl
  intro k hk
  rw [map_smul, stepApprox_apply_eq E f n]
  rw [Finset.sum_eq_single k]
  · rw [(E.proj _ measurableSet_Ico).apply_apply, smul_smul, mul_comm]
  · intro j _ hjk
    rw [proj_apply_proj_eq_zero_of_inter_empty E measurableSet_Ico
      measurableSet_Ico
      (Set.disjoint_iff_inter_eq_empty.mp
        (ProjectionValuedMeasure.ico_dyadic_disjoint n _ _
          (fun hcon => hjk (by exact_mod_cast add_left_cancel hcon)))) v,
      smul_zero]
  · intro hkn
    exact absurd hk hkn

theorem scalarPVMMeasureB_smul_proj_add_proj_compl (E : BorelPVM H)
    (β : ℂ) (w : H) {S : Set ℝ} (hS : MeasurableSet S) :
    scalarPVMMeasureB E
        (β • (E.proj S hS).toClm w + (E.proj Sᶜ hS.compl).toClm w) =
      ENNReal.ofReal (‖β‖ * ‖β‖) • (scalarPVMMeasureB E w).restrict S
        + (scalarPVMMeasureB E w).restrict Sᶜ := by
  refine Measure.ext (fun U hU => ?_)
  rw [Measure.add_apply, Measure.smul_apply, Measure.restrict_apply hU,
    Measure.restrict_apply hU, smul_eq_mul,
    scalarPVMMeasureB_apply E _ U hU,
    scalarPVMMeasureB_apply E w (U ∩ S) (hU.inter hS),
    scalarPVMMeasureB_apply E w (U ∩ Sᶜ) (hU.inter hS.compl)]
  have happly : (E.proj U hU).toClm
      (β • (E.proj S hS).toClm w + (E.proj Sᶜ hS.compl).toClm w)
      = β • (E.proj (U ∩ S) (hU.inter hS)).toClm w
        + (E.proj (U ∩ Sᶜ) (hU.inter hS.compl)).toClm w := by
    rw [map_add, map_smul]
    have h1 : (E.proj U hU).toClm ((E.proj S hS).toClm w)
        = (E.proj (U ∩ S) (hU.inter hS)).toClm w := by
      rw [E.proj_inter U S hU hS]; rfl
    have h2 : (E.proj U hU).toClm ((E.proj Sᶜ hS.compl).toClm w)
        = (E.proj (U ∩ Sᶜ) (hU.inter hS.compl)).toClm w := by
      rw [E.proj_inter U Sᶜ hU hS.compl]; rfl
    rw [h1, h2]
  rw [happly]
  set a := (E.proj (U ∩ S) (hU.inter hS)).toClm w with ha_def
  set b := (E.proj (U ∩ Sᶜ) (hU.inter hS.compl)).toClm w with hb_def
  have horth : @inner ℂ H _ (β • a) b = 0 := by
    rw [inner_smul_left, ha_def, hb_def,
      E.inner_proj_disjoint (hU.inter hS) (hU.inter hS.compl)
        (Set.disjoint_left.mpr (fun t ht ht' => ht'.2 ht.2)) w w,
      mul_zero]
  have hexp := norm_add_sq (𝕜 := ℂ) (β • a) b
  rw [horth, map_zero, mul_zero, add_zero, norm_smul] at hexp
  have hpyth : ‖β • a + b‖ * ‖β • a + b‖
      = ‖β‖ * ‖β‖ * (‖a‖ * ‖a‖) + ‖b‖ * ‖b‖ := by
    have h1 := hexp
    rw [pow_two, pow_two, pow_two] at h1
    linear_combination h1
  rw [← ENNReal.ofReal_mul (mul_nonneg (norm_nonneg β) (norm_nonneg β)),
    ← ENNReal.ofReal_add (by positivity) (mul_self_nonneg _)]
  exact congrArg ENNReal.ofReal hpyth

theorem offDiagIntegralB_id_proj_self (E : BorelPVM H) (w : H) {S : Set ℝ}
    (hS : MeasurableSet S)
    (hint : Integrable (fun t : ℝ => t) (scalarPVMMeasureB E w)) :
    offDiagIntegralB E (fun t => (t : ℂ)) w ((E.proj S hS).toClm w) =
      ((∫ t in S, t ∂(scalarPVMMeasureB E w) : ℝ) : ℂ) := by
  have hintC : Integrable (fun t : ℝ => ((t : ℝ) : ℂ)) (scalarPVMMeasureB E w) :=
    hint.abs.mono' Complex.continuous_ofReal.aestronglyMeasurable
      (Filter.Eventually.of_forall fun t => by
        simp [Complex.norm_real])
  set u := (E.proj S hS).toClm w with hu_def
  have hcompl : (E.proj Sᶜ hS.compl).toClm w = w - u := E.proj_compl hS w
  have hstate : ∀ β : ℂ,
      (∫ t, ((t : ℝ) : ℂ) ∂(scalarPVMMeasureB E (β • u + (w - u))))
        = (‖β‖ * ‖β‖) •
            (∫ t in S, ((t : ℝ) : ℂ) ∂(scalarPVMMeasureB E w))
          + ∫ t in Sᶜ, ((t : ℝ) : ℂ) ∂(scalarPVMMeasureB E w) := by
    intro β
    rw [← hcompl, hu_def,
      scalarPVMMeasureB_smul_proj_add_proj_compl E β w hS,
      integral_add_measure
        ((hintC.restrict (s := S)).smul_measure ENNReal.ofReal_ne_top)
        (hintC.restrict (s := Sᶜ)),
      integral_smul_measure, ENNReal.toReal_ofReal (mul_self_nonneg _)]
  have hn2 : ‖(2 : ℂ)‖ * ‖(2 : ℂ)‖ = (4 : ℝ) := by norm_num
  have hn0 : ‖(0 : ℂ)‖ * ‖(0 : ℂ)‖ = (0 : ℝ) := by norm_num
  have hn3 : ‖(1 - Complex.I)‖ * ‖(1 - Complex.I)‖ = (2 : ℝ) := by
    rw [Complex.norm_mul_self_eq_normSq]
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im]
    norm_num
  have hn4 : ‖(1 + Complex.I)‖ * ‖(1 + Complex.I)‖ = (2 : ℝ) := by
    rw [Complex.norm_mul_self_eq_normSq]
    simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im,
      Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im]
    norm_num
  have hI1 : (∫ t, ((t : ℝ) : ℂ) ∂(scalarPVMMeasureB E (w + u)))
      = (4 : ℝ) • (∫ t in S, ((t : ℝ) : ℂ) ∂(scalarPVMMeasureB E w))
        + ∫ t in Sᶜ, ((t : ℝ) : ℂ) ∂(scalarPVMMeasureB E w) := by
    rw [show w + u = (2 : ℂ) • u + (w - u) from by module, hstate 2, hn2]
  have hI2 : (∫ t, ((t : ℝ) : ℂ) ∂(scalarPVMMeasureB E (w - u)))
      = (0 : ℝ) • (∫ t in S, ((t : ℝ) : ℂ) ∂(scalarPVMMeasureB E w))
        + ∫ t in Sᶜ, ((t : ℝ) : ℂ) ∂(scalarPVMMeasureB E w) := by
    rw [show w - u = (0 : ℂ) • u + (w - u) from by module, hstate 0, hn0]
  have hI3 : (∫ t, ((t : ℝ) : ℂ) ∂(scalarPVMMeasureB E (w - Complex.I • u)))
      = (2 : ℝ) • (∫ t in S, ((t : ℝ) : ℂ) ∂(scalarPVMMeasureB E w))
        + ∫ t in Sᶜ, ((t : ℝ) : ℂ) ∂(scalarPVMMeasureB E w) := by
    rw [show w - Complex.I • u = (1 - Complex.I) • u + (w - u) from by module,
      hstate (1 - Complex.I), hn3]
  have hI4 : (∫ t, ((t : ℝ) : ℂ) ∂(scalarPVMMeasureB E (w + Complex.I • u)))
      = (2 : ℝ) • (∫ t in S, ((t : ℝ) : ℂ) ∂(scalarPVMMeasureB E w))
        + ∫ t in Sᶜ, ((t : ℝ) : ℂ) ∂(scalarPVMMeasureB E w) := by
    rw [show w + Complex.I • u = (1 + Complex.I) • u + (w - u) from by module,
      hstate (1 + Complex.I), hn4]
  simp only [offDiagIntegralB]
  rw [hI1, hI2, hI3, hI4,
    ← integral_complex_ofReal (μ := (scalarPVMMeasureB E w).restrict S)
      (f := fun t : ℝ => t)]
  simp only [Complex.real_smul]
  push_cast
  ring

theorem offDiagComplexMeasureB_self (E : BorelPVM H) (x : H) {S : Set ℝ}
    (hS : MeasurableSet S) :
    offDiagComplexMeasureB E x x S = ((scalarPVMMeasureB E x S).toReal : ℂ) := by
  rw [offDiagComplexMeasureB_apply E x x hS, E.inner_proj_collapse x x hS,
    scalarPVMMeasureB_apply E x S hS,
    ENNReal.toReal_ofReal (mul_self_nonneg _)]
  apply Complex.ext
  · rw [Complex.ofReal_re]
    have h := inner_self_eq_norm_mul_norm (𝕜 := ℂ) ((E.proj S hS).toClm x)
    simpa using h
  · rw [Complex.ofReal_im]
    have h := inner_self_im (𝕜 := ℂ) ((E.proj S hS).toClm x)
    simpa using h

theorem ext {E₁ E₂ : BorelPVM H}
    (h : ∀ (S : Set ℝ) (hS : MeasurableSet S), E₁.proj S hS = E₂.proj S hS) :
    E₁ = E₂ := by
  cases E₁
  cases E₂
  simp only [mk.injEq]
  funext S hS
  exact h S hS

private theorem integral_indicator_const_complex (μ : MeasureTheory.Measure ℝ)
    (c : ℂ) {S : Set ℝ} (hS : MeasurableSet S) :
    ∫ t, S.indicator (fun _ => c) t ∂μ = ((μ S).toReal : ℂ) * c := by
  rw [MeasureTheory.integral_indicator_const c hS, MeasureTheory.measureReal_def]
  change ((μ S).toReal : ℝ) • c = ((μ S).toReal : ℂ) * c
  rw [RCLike.real_smul_eq_coe_mul]
  with_unfolding_all rfl

theorem tendsto_pvmSumB_self_integral_of_continuous (E : BorelPVM H)
    (f : ℝ → ℂ) (C : ℝ)
    (hC : 0 ≤ C) (hf : ∀ t, ‖f t‖ ≤ C) (hfc : Continuous f) (x : H) :
    Filter.Tendsto (fun n => pvmSumB E f n x x) Filter.atTop
      (nhds (∫ t, f t ∂(scalarPVMMeasureB E x))) := by
  set μ := scalarPVMMeasureB E x with hμ_def
  set g : ℕ → ℝ → ℂ := fun n t =>
    Finset.sum (Finset.range (2 * n * 2^n)) (fun k =>
      (Ico (((-(n : ℤ) * (2 : ℤ)^n + (k : ℤ) : ℤ) : ℝ) / (2 : ℝ)^n)
          ((((-(n : ℤ) * (2 : ℤ)^n + (k : ℤ) : ℤ) : ℝ) + 1) / (2 : ℝ)^n)).indicator
        (fun _ => f (((-(n : ℤ) * (2 : ℤ)^n + (k : ℤ) : ℤ) : ℝ) / (2 : ℝ)^n)) t)
    with hg_def
  have hsum_eq : ∀ n, pvmSumB E f n x x = ∫ t, g n t ∂μ := by
    intro n
    simp only [hg_def]
    rw [MeasureTheory.integral_finsetSum _ (fun k _ =>
      (MeasureTheory.integrable_const _).indicator measurableSet_Ico)]
    simp only [pvmSumB]
    apply Finset.sum_congr rfl
    intro k _
    rw [integral_indicator_const_complex μ _ measurableSet_Ico,
      offDiagComplexMeasureB_self E x measurableSet_Ico, ← hμ_def, mul_comm]
  have hsub : ∀ n : ℕ, ∀ k ∈ Finset.range (2 * n * 2^n),
      Ico (((-(n : ℤ) * (2 : ℤ)^n + (k : ℤ) : ℤ) : ℝ) / (2 : ℝ)^n)
          ((((-(n : ℤ) * (2 : ℤ)^n + (k : ℤ) : ℤ) : ℝ) + 1) / (2 : ℝ)^n)
        ⊆ Ico (-(n : ℝ)) n := by
    intro n k hk
    rw [← dyadic_biUnion_eq_Ico n]
    exact fun t' ht' => Set.mem_iUnion₂.mpr ⟨k, hk, ht'⟩
  have heval : ∀ n : ℕ, ∀ j ∈ Finset.range (2 * n * 2^n),
      ∀ t ∈ Ico (((-(n : ℤ) * (2 : ℤ)^n + (j : ℤ) : ℤ) : ℝ) / (2 : ℝ)^n)
          ((((-(n : ℤ) * (2 : ℤ)^n + (j : ℤ) : ℤ) : ℝ) + 1) / (2 : ℝ)^n),
      g n t = f (((-(n : ℤ) * (2 : ℤ)^n + (j : ℤ) : ℤ) : ℝ) / (2 : ℝ)^n) := by
    intro n j hj t ht
    simp only [hg_def]
    rw [Finset.sum_eq_single j]
    · rw [Set.indicator_of_mem ht]
    · intro k _ hkj
      rw [Set.indicator_of_notMem]
      intro htk
      exact Set.disjoint_left.mp
        (ProjectionValuedMeasure.ico_dyadic_disjoint n _ _
          (fun hcon => hkj (by exact_mod_cast add_left_cancel hcon))) htk ht
    · intro hj'
      exact absurd hj hj'
  have hzero : ∀ n : ℕ, ∀ t : ℝ, t ∉ Ico (-(n : ℝ)) n → g n t = 0 := by
    intro n t ht
    simp only [hg_def]
    apply Finset.sum_eq_zero
    intro k hk
    rw [Set.indicator_of_notMem]
    exact fun htk => ht (hsub n k hk htk)
  have hcell : ∀ n : ℕ, ∀ t ∈ Ico (-(n : ℝ)) n,
      ∃ j ∈ Finset.range (2 * n * 2^n),
        t ∈ Ico (((-(n : ℤ) * (2 : ℤ)^n + (j : ℤ) : ℤ) : ℝ) / (2 : ℝ)^n)
          ((((-(n : ℤ) * (2 : ℤ)^n + (j : ℤ) : ℤ) : ℝ) + 1) / (2 : ℝ)^n) := by
    intro n t ht
    have hmem : t ∈ ⋃ k ∈ Finset.range (2 * n * 2^n),
        Ico (((-(n : ℤ) * (2 : ℤ)^n + (k : ℤ) : ℤ) : ℝ) / (2 : ℝ)^n)
          ((((-(n : ℤ) * (2 : ℤ)^n + (k : ℤ) : ℤ) : ℝ) + 1) / (2 : ℝ)^n) := by
      rw [dyadic_biUnion_eq_Ico n]
      exact ht
    obtain ⟨j, hj, htj⟩ := Set.mem_iUnion₂.mp hmem
    exact ⟨j, hj, htj⟩
  have hbound : ∀ n : ℕ, ∀ t : ℝ, ‖g n t‖ ≤ C := by
    intro n t
    by_cases htw : t ∈ Ico (-(n : ℝ)) n
    · obtain ⟨j, hj, htj⟩ := hcell n t htw
      rw [heval n j hj t htj]
      exact hf _
    · rw [hzero n t htw, norm_zero]
      exact hC
  have hlim : ∀ t : ℝ, Filter.Tendsto (fun n => g n t) Filter.atTop
      (nhds (f t)) := by
    intro t
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨δ, hδ0, hδ⟩ := Metric.continuousAt_iff.mp (hfc.continuousAt) ε hε
    obtain ⟨N₁, hN₁⟩ : ∃ N₁ : ℕ, (1 : ℝ) / 2^N₁ < δ := by
      obtain ⟨N₁, hN₁⟩ := exists_pow_lt_of_lt_one hδ0
        (by norm_num : (1 : ℝ) / 2 < 1)
      exact ⟨N₁, by rwa [div_pow, one_pow] at hN₁⟩
    obtain ⟨N₂, hN₂⟩ := exists_nat_gt |t|
    refine ⟨max N₁ N₂, fun n hn => ?_⟩
    have hN₁n : N₁ ≤ n := le_trans (le_max_left _ _) hn
    have hN₂n : N₂ ≤ n := le_trans (le_max_right _ _) hn
    have htw : t ∈ Ico (-(n : ℝ)) n := by
      have habs : |t| < (n : ℝ) :=
        lt_of_lt_of_le hN₂ (by exact_mod_cast hN₂n)
      obtain ⟨h1, h2⟩ := abs_lt.mp habs
      exact ⟨h1.le, h2⟩
    obtain ⟨j, hj, htj⟩ := hcell n t htw
    rw [heval n j hj t htj]
    apply hδ
    obtain ⟨ht1, ht2⟩ := htj
    have h2n : (0 : ℝ) < (2 : ℝ)^n := by positivity
    have hup : t < ((-(n : ℤ) * (2 : ℤ)^n + (j : ℤ) : ℤ) : ℝ) / (2 : ℝ)^n
        + 1 / 2^n := by
      rw [add_div] at ht2
      exact ht2
    have hd : dist (((-(n : ℤ) * (2 : ℤ)^n + (j : ℤ) : ℤ) : ℝ) / (2 : ℝ)^n) t
        < 1 / 2^n := by
      rw [Real.dist_eq]
      rw [abs_lt]
      constructor <;> [linarith; linarith [(by positivity : (0:ℝ) < 1 / 2^n)]]
    have hmono : (1 : ℝ) / 2^n ≤ 1 / 2^N₁ :=
      one_div_le_one_div_of_le (by positivity)
        (pow_le_pow_right₀ one_le_two hN₁n)
    calc dist (((-(n : ℤ) * (2 : ℤ)^n + (j : ℤ) : ℤ) : ℝ) / (2 : ℝ)^n) t
        < 1 / 2^n := hd
      _ ≤ 1 / 2^N₁ := hmono
      _ < δ := hN₁
  have hdct := MeasureTheory.tendsto_integral_of_dominated_convergence
    (F := g) (f := f) (μ := μ) (bound := fun _ => C)
    (fun n => by
      apply Measurable.aestronglyMeasurable
      apply Finset.measurable_sum
      intro k _
      exact measurable_const.indicator measurableSet_Ico)
    (MeasureTheory.integrable_const C)
    (fun n => Filter.Eventually.of_forall (hbound n))
    (Filter.Eventually.of_forall hlim)
  exact hdct.congr (fun n => (hsum_eq n).symm)

theorem tendsto_pvmSumB_self_integral (E : BorelPVM H) (f : ℝ → ℂ) (C : ℝ)
    (hC : 0 ≤ C) (hf : ∀ t, ‖f t‖ ≤ C) (huc : UniformContinuous f) (x : H) :
    Filter.Tendsto (fun n => pvmSumB E f n x x) Filter.atTop
      (nhds (∫ t, f t ∂(scalarPVMMeasureB E x))) :=
  tendsto_pvmSumB_self_integral_of_continuous E f C hC hf huc.continuous x

end BorelPVM

section Probes

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H]

example (E : BorelPVM H) :
    (E.proj (Ico (0:ℝ) 1) measurableSet_Ico).toClm.comp
      (E.proj (Ico (-1:ℝ) 2) measurableSet_Ico).toClm
    = (E.proj (Ico (0:ℝ) 1) measurableSet_Ico).toClm :=
  E.proj_subset _ _ (fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩)

example (E : BorelPVM H) (S T : Set ℝ) (hS : MeasurableSet S)
    (hT : MeasurableSet T) :
    (E.proj S hS).toClm.comp (E.proj T hT).toClm =
      (E.proj T hT).toClm.comp (E.proj S hS).toClm :=
  E.proj_commute hS hT

example (E : BorelPVM H) (n : ℕ) (x : H) :
    ‖(BorelPVM.stepApprox E (fun _ => (1 : ℂ)) n) x‖ ≤ 1 * ‖x‖ :=
  E.norm_stepApprox_le _ 1 zero_le_one (fun _ => by norm_num) n x

example (E : BorelPVM H) (x : H) :
    Finset.sum (Finset.range (2 * 2 * 2^2))
      (fun k => let ik := (-(2 : ℤ) * 2^2 + k : ℤ)
        ‖(E.proj (Ico ((ik : ℝ) / 2^2) ((ik + 1 : ℝ) / 2^2))
            measurableSet_Ico).toClm x‖ *
        ‖(E.proj (Ico ((ik : ℝ) / 2^2) ((ik + 1 : ℝ) / 2^2))
            measurableSet_Ico).toClm x‖)
      ≤ ‖x‖ * ‖x‖ :=
  E.sum_norm_sq_proj_le 2 x

example (E : BorelPVM H) (x : H) :
    Filter.Tendsto
      (fun (n : ℕ) => (E.proj (Ico (-(n : ℝ)) n) measurableSet_Ico).toClm x)
      Filter.atTop (nhds x) :=
  E.tendsto_proj_Ico_to_id x

example (E : BorelPVM H) (x : H) :
    CauchySeq (fun n => (BorelPVM.stepApprox E (fun _ => (1 : ℂ)) n) x) :=
  E.cauchySeq_stepApprox _ 1 zero_le_one (fun _ => norm_one.le)
    uniformContinuous_const x

example (E : BorelPVM H) (x : H) :
    ‖BorelPVM.integralBoundedB E (fun _ => (1 : ℂ)) 1 zero_le_one
        (fun _ => norm_one.le) uniformContinuous_const x‖ ≤ 1 * ‖x‖ :=
  BorelPVM.norm_integralBoundedB_le E _ 1 zero_le_one (fun _ => norm_one.le)
    uniformContinuous_const x

example (E : BorelPVM H) (x : H) :
    Filter.Tendsto
      (fun n => (BorelPVM.stepApprox E (fun _ => (1 : ℂ)) n) x)
      Filter.atTop
      (nhds (BorelPVM.integralBoundedB E (fun _ => (1 : ℂ)) 1 zero_le_one
        (fun _ => norm_one.le) uniformContinuous_const x)) :=
  BorelPVM.integralBoundedB_tendsto E _ 1 zero_le_one (fun _ => norm_one.le)
    uniformContinuous_const x

example (E : BorelPVM H) (x y : H) (n : ℕ) :
    @inner ℂ H _ x ((BorelPVM.stepApprox E (fun _ => (1 : ℂ)) n) y)
      = BorelPVM.pvmSumB E (fun _ => (1 : ℂ)) n x y :=
  BorelPVM.inner_stepApprox_eq_pvmSumB E _ n x y

example (E : BorelPVM H) (x y : H) :
    Filter.Tendsto (fun n => BorelPVM.pvmSumB E (fun _ => (1 : ℂ)) n x y)
      Filter.atTop
      (nhds (@inner ℂ H _ x (BorelPVM.integralBoundedB E (fun _ => (1 : ℂ))
        1 zero_le_one (fun _ => norm_one.le) uniformContinuous_const y))) :=
  BorelPVM.inner_integralBoundedB_eq_lim E _ 1 zero_le_one
    (fun _ => norm_one.le) uniformContinuous_const x y

example (E : BorelPVM H) (v : H) :
    (BorelPVM.stepApprox E (fun _ => (1 : ℂ)) 3) v
      = (E.proj (Ico (-(3 : ℝ)) 3) measurableSet_Ico).toClm v := by
  have h := BorelPVM.stepApprox_one_apply E 3 v
  norm_num at h ⊢
  exact h

example (E : BorelPVM H) (v : H) (n : ℕ) :
    (BorelPVM.stepApprox E (fun t => (t : ℂ)) n)
        ((BorelPVM.stepApprox E (fun t => (t : ℂ)) n) v)
      = (BorelPVM.stepApprox E (fun t => (t : ℂ) * (t : ℂ)) n) v :=
  BorelPVM.stepApprox_mul_apply E _ _ n v

example (E₁ E₂ : BorelPVM H)
    (h : ∀ (S : Set ℝ) (hS : MeasurableSet S), E₁.proj S hS = E₂.proj S hS) :
    E₁ = E₂ :=
  BorelPVM.ext h

example (E : BorelPVM H) (x : H) :
    BorelPVM.offDiagComplexMeasureB E x x univ
      = ((BorelPVM.scalarPVMMeasureB E x univ).toReal : ℂ) :=
  BorelPVM.offDiagComplexMeasureB_self E x MeasurableSet.univ

example (E : BorelPVM H) (x : H) :
    Filter.Tendsto (fun n => BorelPVM.pvmSumB E (fun _ => (1 : ℂ)) n x x)
      Filter.atTop
      (nhds (∫ _, (1 : ℂ) ∂(BorelPVM.scalarPVMMeasureB E x))) :=
  BorelPVM.tendsto_pvmSumB_self_integral E _ 1 zero_le_one
    (fun _ => norm_one.le) uniformContinuous_const x

end Probes

end PhysProof
