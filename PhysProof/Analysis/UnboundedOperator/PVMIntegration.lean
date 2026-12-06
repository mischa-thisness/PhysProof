import PhysProof.Analysis.UnboundedOperator.SpectralMeasure
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Util.AssertNoSorry
import PhysProof.Util.AssertNotAxiom
import PhysProof.Util.AssertPureKernel
import PhysProof.Linter

/-! PVM Integration — PVM-based integration infrastructure -- functional calculus via step approximation for projection-valued measures. -/

noncomputable section

namespace PhysProof

open Filter MeasureTheory Set Function

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

namespace ProjectionValuedMeasure

variable (E : ProjectionValuedMeasure H)

def pvmIntegralMap (E : ProjectionValuedMeasure H)
    (f : ℝ → ℂ) (C : ℝ) (hC : 0 ≤ C)
    (hf : ∀ t, ‖f t‖ ≤ C)
    (hconv : ∀ x, ∃ l, Filter.Tendsto
        (fun n => (stepApprox E f n) x) Filter.atTop (nhds l)) : H →ₗ[ℂ] H where
  toFun x := limUnder Filter.atTop (fun n => (stepApprox E f n) x)
  map_add' x y := by
    obtain ⟨lx, hlx⟩ := hconv x
    obtain ⟨ly, hly⟩ := hconv y
    have hlin : ∀ n, (stepApprox E f n) (x + y) =
        (stepApprox E f n) x + (stepApprox E f n) y :=
      fun n => (stepApprox E f n).map_add x y
    have hconv_sum : Filter.Tendsto
        (fun n => (stepApprox E f n) (x + y)) Filter.atTop (nhds (lx + ly)) := by
      simp_rw [hlin]
      exact hlx.add hly
    rw [hlx.limUnder_eq, hly.limUnder_eq, hconv_sum.limUnder_eq]
  map_smul' c x := by
    obtain ⟨lx, hlx⟩ := hconv x
    have hlin : ∀ n, (stepApprox E f n) (c • x) =
        c • (stepApprox E f n) x :=
      fun n => (stepApprox E f n).map_smul c x
    have hconv_smul : Filter.Tendsto
        (fun n => (stepApprox E f n) (c • x)) Filter.atTop (nhds (c • lx)) := by
      simp_rw [hlin]
      exact hlx.const_smul c
    rw [hconv_smul.limUnder_eq, hlx.limUnder_eq]
    rfl

theorem norm_pvmIntegralMap_le (E : ProjectionValuedMeasure H)
    (f : ℝ → ℂ) (C : ℝ) (hC : 0 ≤ C)
    (hf : ∀ t, ‖f t‖ ≤ C)
    (hconv : ∀ x, ∃ l, Filter.Tendsto
        (fun n => (stepApprox E f n) x) Filter.atTop (nhds l))
    (x : H) :
    ‖(pvmIntegralMap E f C hC hf hconv) x‖ ≤ C * ‖x‖ := by
  obtain ⟨l, hl⟩ := hconv x
  have hlim : (pvmIntegralMap E f C hC hf hconv) x = l := hl.limUnder_eq
  rw [hlim]
  have hbnd : ∀ n, ‖(stepApprox E f n) x‖ ≤ C * ‖x‖ :=
    fun n => norm_stepApprox_le E f C hC hf n x
  have hnorm_tends : Filter.Tendsto (fun n => ‖(stepApprox E f n) x‖)
      Filter.atTop (nhds ‖l‖) := hl.norm
  exact le_of_tendsto' hnorm_tends hbnd

noncomputable def pvmIntegralOp (E : ProjectionValuedMeasure H)
    (f : ℝ → ℂ) (hf_bdd : ∃ (C : ℝ), ∀ (t : ℝ), ‖f t‖ ≤ C)
    (hconv : ∀ x, ∃ l, Filter.Tendsto
        (fun n => (stepApprox E f n) x) Filter.atTop (nhds l)) :
    H →L[ℂ] H :=
  let C := hf_bdd.choose
  let hC := hf_bdd.choose_spec
  let hC_nn : 0 ≤ C := le_trans (norm_nonneg (f 0)) (hC 0)
  (pvmIntegralMap E f C hC_nn hC hconv).mkContinuous C
    (norm_pvmIntegralMap_le E f C hC_nn hC hconv)

theorem norm_pvmIntegralOp_le (E : ProjectionValuedMeasure H)
    (f : ℝ → ℂ) (C : ℝ) (hC : 0 ≤ C) (hf : ∀ t, ‖f t‖ ≤ C)
    (hf_bdd : ∃ (C : ℝ), ∀ (t : ℝ), ‖f t‖ ≤ C)
    (hconv : ∀ x, ∃ l, Filter.Tendsto
        (fun n => (stepApprox E f n) x) Filter.atTop (nhds l))
    (x : H) :
    ‖(pvmIntegralOp E f hf_bdd hconv) x‖ ≤ C * ‖x‖ := by
  simp only [pvmIntegralOp, LinearMap.mkContinuous_apply]
  change ‖(pvmIntegralMap E f C hC hf hconv) x‖ ≤ C * ‖x‖
  exact norm_pvmIntegralMap_le E f C hC hf hconv x

noncomputable def sesquilinearFormOfBounded (E : ProjectionValuedMeasure H)
    (f : ℝ → ℂ) (hf_bdd : ∃ (C : ℝ), ∀ (t : ℝ), ‖f t‖ ≤ C)
    (hconv : ∀ x, ∃ l, Filter.Tendsto
        (fun n => (stepApprox E f n) x) Filter.atTop (nhds l)) :
    H →L⋆[ℂ] H →L[ℂ] ℂ :=
  (innerSL ℂ).comp ((pvmIntegralOp E f hf_bdd hconv).restrictScalars ℂ)

private theorem cauchySeq_of_bounded_dense
    (T : ℕ → H →L[ℂ] H) (C : ℝ) (hC : 0 ≤ C)
    (hbdd : ∀ n, ‖T n‖ ≤ C)
    (D : Set H) (hD : Dense D)
    (hcauchy_D : ∀ d ∈ D, CauchySeq (fun n => T n d))
    (x : H) : CauchySeq (fun n => T n x) := by
  rw [Metric.cauchySeq_iff]; intro ε hε
  have hC1 : (0 : ℝ) < C + 1 := by linarith
  obtain ⟨d, hd_mem, hd_close⟩ : ∃ d ∈ D, ‖x - d‖ < ε / (4 * (C + 1)) := by
    rw [dense_iff_closure_eq] at hD
    have hx_closure : x ∈ closure D := by rw [hD]; trivial
    rw [Metric.mem_closure_iff] at hx_closure
    obtain ⟨d, hd_mem, hd_dist⟩ :=
      hx_closure (ε / (4 * (C + 1))) (div_pos hε (by positivity))
    exact ⟨d, hd_mem, by rwa [dist_eq_norm] at hd_dist⟩
  obtain ⟨K, hK⟩ := (Metric.cauchySeq_iff.mp
    (hcauchy_D d hd_mem)) (ε / 2) (half_pos hε)
  refine ⟨K, fun m hm n hn => ?_⟩
  rw [dist_eq_norm]
  have hTm_bdd : ‖T m (x - d)‖ ≤ C * ‖x - d‖ :=
    ((T m).le_opNorm _).trans (by gcongr; exact hbdd m)
  have hTn_bdd : ‖T n (x - d)‖ ≤ C * ‖x - d‖ :=
    ((T n).le_opNorm _).trans (by gcongr; exact hbdd n)
  have hmn_bdd : ‖T m d - T n d‖ < ε / 2 := by
    rw [← dist_eq_norm]; exact hK m hm n hn
  calc ‖T m x - T n x‖
      = ‖(T m x - T m d) + (T m d - T n d) + (T n d - T n x)‖ := by
        congr 1; abel
    _ ≤ ‖T m x - T m d‖ + ‖T m d - T n d‖ + ‖T n d - T n x‖ := by
        have h1 := norm_add_le (T m x - T m d + (T m d - T n d))
          (T n d - T n x)
        have h2 := norm_add_le (T m x - T m d) (T m d - T n d)
        linarith
    _ ≤ C * ‖x - d‖ + ‖T m d - T n d‖ + C * ‖x - d‖ := by
        gcongr
        · rw [← map_sub]; exact hTm_bdd
        · rw [← map_sub, show d - x = -(x - d) from by abel,
              map_neg, norm_neg]; exact hTn_bdd
    _ = 2 * C * ‖x - d‖ + ‖T m d - T n d‖ := by ring
    _ < 2 * C * (ε / (4 * (C + 1))) + ε / 2 := by nlinarith
    _ ≤ ε := by
        have h4C1 : (0:ℝ) < 4 * (C + 1) := by positivity
        have key : 2 * C * (ε / (4 * (C + 1))) ≤ ε / 2 := by
          rw [show 2 * C * (ε / (4 * (C + 1))) =
              ε * C / (2 * (C + 1)) from by
                field_simp; ring]
          rw [div_le_div_iff₀
            (show (0:ℝ) < 2 * (C + 1) from by positivity) two_pos]
          nlinarith
        linarith

private def coveringFamily : ℕ → Set ℝ :=
  fun k =>
    let half : ℝ := ↑(k / 2 : ℕ)
    if k % 2 = 0
    then Ico half (half + 1)
    else Ico (-half - 1) (-half)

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
  have hne : coveringLeftR i ≠ coveringLeftR j := fun h => hij (coveringLeftR_injective h)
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
    simp only [coveringFamily, Nat.mul_mod_right, ↓reduceIte, Nat.mul_div_cancel_left _ two_pos]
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
    ·
      linarith
    ·
      linarith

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
      ·
        have : (↑a : ℝ) ≤ t := Int.floor_le t
        linarith
      ·
        have : t < (↑a : ℝ) + 1 := Int.lt_floor_add_one t
        linarith

private theorem coveringFamily_partial_sum (E : ProjectionValuedMeasure H) (n : ℕ) (x : H) :
    Finset.sum (Finset.range (2 * n)) (fun k => (E.proj (coveringFamily k)).toClm x) =
    (E.proj (Ico (-(n : ℝ)) n)).toClm x := by
  set g : ℕ → Set ℝ := fun k => if k < 2 * n then coveringFamily k else ∅ with hg_def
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
      · rintro ⟨k, hk_mem⟩; split_ifs at hk_mem with hk; exact ⟨k, hk, hk_mem⟩; simp at hk_mem
      · rintro ⟨k, hk, hk_mem⟩; exact ⟨k, by simp [hk, hk_mem]⟩]
    exact coveringFamily_partial_union n
  have hfin := proj_finite_sum E (2 * n) g hg_disj hg_tail x
  rw [hg_union] at hfin
  rw [← hfin]
  apply Finset.sum_congr rfl
  intro k hk
  rw [Finset.mem_range] at hk
  simp [hg_def, hk]

theorem tendsto_proj_Ico_to_id (E : ProjectionValuedMeasure H) (x : H) :
    Filter.Tendsto (fun (n : ℕ) => (E.proj (Ico (-(n : ℝ)) n)).toClm x)
      Filter.atTop (nhds x) := by
  have htend := E.proj_iUnion_disjoint coveringFamily coveringFamily_disjoint x
  rw [coveringFamily_iUnion_eq, E.proj_univ] at htend
  simp only [OrthogonalProjection.id] at htend
  have hsubseq : (fun (n : ℕ) => (E.proj (Ico (-(n : ℝ)) (n : ℝ))).toClm x) =
      (fun (n : ℕ) => Finset.sum (Finset.range (2 * n))
        (fun k => (E.proj (coveringFamily k)).toClm x)) := by
    ext n; exact (coveringFamily_partial_sum E n x).symm
  rw [hsubseq]
  exact htend.comp (Filter.tendsto_atTop_atTop_of_monotone (fun a b h => by omega)
    (fun b => ⟨b, by omega⟩))

theorem const_one_bdd : ∃ (C : ℝ), ∀ (t : ℝ), ‖(1 : ℂ)‖ ≤ C :=
  ⟨1, fun _ => by simp [norm_one]⟩

theorem stepApprox_one (E : ProjectionValuedMeasure H) (n : ℕ) (x : H) :
    (stepApprox E (fun _ => (1 : ℂ)) n) x = (E.proj (Ico (-(n : ℝ)) n)).toClm x := by
  have hfsum := proj_finite_sum E (2 * n * 2^n) (dyadicFamily n)
    (dyadicFamily_disjoint n) (dyadicFamily_tail n) x
  rw [dyadicFamily_iUnion_eq n] at hfsum
  suffices h : (stepApprox E (fun _ => (1 : ℂ)) n) x =
      Finset.sum (Finset.range (2 * n * 2^n))
        (fun i => (E.proj (dyadicFamily n i)).toClm x) by
    rw [h, hfsum]
  simp only [stepApprox, ContinuousLinearMap.sum_apply, one_smul]
  apply Finset.sum_congr rfl
  intro k hk; rw [Finset.mem_range] at hk
  rw [dyadicFamily_eq n k hk]
  congr 1
  push_cast
  ring_nf

private noncomputable def stepFun (f : ℝ → ℂ) (n : ℕ) (t : ℝ) : ℂ :=
  f (↑⌊t * (2 : ℝ)^n⌋ / (2 : ℝ)^n)

private theorem stepFun_at_left (f : ℝ → ℂ) (n : ℕ) (j : ℤ) :
    stepFun f n ((j : ℝ) / (2 : ℝ)^n) = f ((j : ℝ) / (2 : ℝ)^n) := by
  simp only [stepFun]
  congr 1
  have h2n : (0 : ℝ) < (2 : ℝ)^n := pow_pos two_pos n
  rw [div_mul_cancel₀ (a := (j : ℝ)) (b := (2 : ℝ)^n) (ne_of_gt h2n)]
  simp [Int.floor_intCast]

private theorem stepFun_const_on_interval (f : ℝ → ℂ) (n : ℕ) (j : ℤ) (t : ℝ)
    (ht : t ∈ Ico ((j : ℝ) / (2 : ℝ)^n) (((j : ℤ) + 1 : ℝ) / (2 : ℝ)^n)) :
    stepFun f n t = f ((j : ℝ) / (2 : ℝ)^n) := by
  simp only [stepFun]
  congr 1
  have h2n : (0 : ℝ) < (2 : ℝ)^n := pow_pos two_pos n
  have ht_lo := ht.1; have ht_hi := ht.2
  have : ⌊t * (2 : ℝ)^n⌋ = j := by
    apply Int.floor_eq_iff.mpr
    constructor
    · exact le_of_eq (by push_cast; field_simp) |>.trans
        ((mul_le_mul_of_nonneg_right ht_lo h2n.le).trans le_rfl)
    · calc t * (2 : ℝ) ^ n < ((↑j + 1 : ℝ) / (2 : ℝ) ^ n) * (2 : ℝ) ^ n :=
            mul_lt_mul_of_pos_right ht_hi h2n
        _ = (j : ℝ) + 1 := by field_simp
  rw [this]

private theorem dist_stepFun (f : ℝ → ℂ) (n : ℕ) (t : ℝ) :
    dist (f t) (stepFun f n t) ≤ dist (f t) (f (↑⌊t * (2 : ℝ)^n⌋ / (2 : ℝ)^n)) := by
  simp [stepFun]

private theorem norm_stepFun_le {f : ℝ → ℂ} {C : ℝ} (hf : ∀ t, ‖f t‖ ≤ C) (n : ℕ) (t : ℝ) :
    ‖stepFun f n t‖ ≤ C := by
  simp only [stepFun]; exact hf _

private theorem stepFun_stable (f : ℝ → ℂ) (n m : ℕ) (hnm : n ≤ m) (t : ℝ) :
    stepFun (stepFun f n) m t = stepFun f n t := by
  unfold stepFun
  set t' := (↑⌊t * (2 : ℝ)^m⌋ : ℝ) / (2 : ℝ)^m with ht'_def
  have h2n : (0 : ℝ) < (2 : ℝ)^n := pow_pos two_pos n
  have h2m : (0 : ℝ) < (2 : ℝ)^m := pow_pos two_pos m
  set j := ⌊t * (2 : ℝ)^n⌋ with hj_def
  have hj_le : (j : ℝ) ≤ t * (2 : ℝ)^n := Int.floor_le _
  have hj_lt : t * (2 : ℝ)^n < (j : ℝ) + 1 := Int.lt_floor_add_one _
  have hd : n + (m - n) = m := Nat.add_sub_cancel' hnm
  have hpow_eq : (2 : ℝ)^m = (2 : ℝ)^n * (2 : ℝ)^(m-n) := by rw [← pow_add, hd]
  have hj_le_fl : j * (2 : ℤ)^(m-n) ≤ ⌊t * (2 : ℝ)^m⌋ := by
    rw [Int.le_floor]
    calc ((j * (2 : ℤ)^(m-n) : ℤ) : ℝ)
        = (j : ℝ) * (2 : ℝ)^(m-n) := by push_cast; ring
      _ ≤ t * (2 : ℝ)^n * (2 : ℝ)^(m-n) := by
          nlinarith [pow_pos (show (0:ℝ) < 2 by norm_num) (m-n)]
      _ = t * (2 : ℝ)^m := by rw [mul_assoc, ← pow_add, hd]
  have hfl_lt_j1 : ⌊t * (2 : ℝ)^m⌋ < (j + 1) * (2 : ℤ)^(m-n) := by
    rw [Int.floor_lt]
    calc t * (2 : ℝ)^m
        = t * (2 : ℝ)^n * (2 : ℝ)^(m-n) := by rw [mul_assoc, ← pow_add, hd]
      _ < ((j : ℝ) + 1) * (2 : ℝ)^(m-n) := by
          nlinarith [pow_pos (show (0:ℝ) < 2 by norm_num) (m-n)]
      _ = (((j + 1) * (2 : ℤ)^(m-n) : ℤ) : ℝ) := by push_cast; ring
  have ht_in : t ∈ Ico ((j : ℝ) / (2 : ℝ)^n) (((j : ℤ) + 1 : ℝ) / (2 : ℝ)^n) := by
    refine ⟨(div_le_iff₀ h2n).mpr hj_le, (lt_div_iff₀ h2n).mpr ?_⟩
    push_cast; linarith
  have ht'_in : t' ∈ Ico ((j : ℝ) / (2 : ℝ)^n) (((j : ℤ) + 1 : ℝ) / (2 : ℝ)^n) := by
    refine ⟨?_, ?_⟩
    ·
      rw [div_le_div_iff₀ h2n h2m]
      have hle : (j : ℝ) * (2 : ℝ)^(m-n) ≤ (↑⌊t * (2 : ℝ)^m⌋ : ℝ) := by exact_mod_cast hj_le_fl
      calc (j : ℝ) * (2 : ℝ)^m
          = (j : ℝ) * ((2 : ℝ)^n * (2 : ℝ)^(m-n)) := by rw [← hpow_eq]
        _ = (j : ℝ) * (2 : ℝ)^(m-n) * (2 : ℝ)^n := by ring
        _ ≤ (↑⌊t * (2 : ℝ)^m⌋ : ℝ) * (2 : ℝ)^n :=
            mul_le_mul_of_nonneg_right hle h2n.le
    ·
      rw [div_lt_div_iff₀ h2m h2n]
      have hlt : (↑⌊t * (2 : ℝ)^m⌋ : ℝ) < ((j : ℝ) + 1) * (2 : ℝ)^(m-n) := by
        exact_mod_cast hfl_lt_j1
      calc (↑⌊t * (2 : ℝ)^m⌋ : ℝ) * (2 : ℝ)^n
          < ((j : ℝ) + 1) * (2 : ℝ)^(m-n) * (2 : ℝ)^n :=
            mul_lt_mul_of_pos_right hlt h2n
        _ = ((j : ℝ) + 1) * ((2 : ℝ)^n * (2 : ℝ)^(m-n)) := by ring
        _ = ((j : ℝ) + 1) * (2 : ℝ)^m := by rw [← hpow_eq]
  have hfloor_t' : ⌊t' * (2 : ℝ)^n⌋ = j := by
    apply Int.floor_eq_iff.mpr
    constructor
    ·
      have : (j : ℝ) / (2 : ℝ)^n ≤ t' := ht'_in.1
      linarith [mul_le_mul_of_nonneg_right this h2n.le, div_mul_cancel₀ (j : ℝ) h2n.ne']
    ·
      have : t' < ((j : ℤ) + 1 : ℝ) / (2 : ℝ)^n := ht'_in.2
      calc t' * (2 : ℝ)^n < (((j : ℤ) + 1 : ℝ) / (2 : ℝ)^n) * (2 : ℝ)^n :=
            mul_lt_mul_of_pos_right this h2n
        _ = (j : ℝ) + 1 := by field_simp
  simp only [hfloor_t']

private theorem stepApprox_sub (E : ProjectionValuedMeasure H)
    (f g : ℝ → ℂ) (k : ℕ) :
    stepApprox E f k - stepApprox E g k = stepApprox E (f - g) k := by
  ext x
  simp only [stepApprox, ContinuousLinearMap.sub_apply, ContinuousLinearMap.sum_apply,
    ContinuousLinearMap.smul_apply, Pi.sub_apply, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [← sub_smul]

private theorem stepApprox_stepFun_same_level (E : ProjectionValuedMeasure H)
    (f : ℝ → ℂ) (n : ℕ) :
    stepApprox E (stepFun f n) n = stepApprox E f n := by
  ext x
  simp only [stepApprox, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply]
  apply Finset.sum_congr rfl
  intro k _
  congr 1
  have := stepFun_at_left f n (-(n : ℤ) * (2 : ℤ)^n + (k : ℤ))
  convert this using 2 <;> push_cast <;> ring

private theorem sum_range_pair {α : Type*} [AddCommMonoid α] (f : ℕ → α) (n : ℕ) :
    Finset.sum (Finset.range (2 * n)) f =
    Finset.sum (Finset.range n) (fun j => f (2 * j) + f (2 * j + 1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 * n + 2 from by ring, Finset.sum_range_add, ih]
    simp [Finset.sum_range_succ]

private theorem stepApprox_refine_one_step (E : ProjectionValuedMeasure H)
    (g : ℝ → ℂ) (k N : ℕ) (hNk : N ≤ k)
    (hg_const : ∀ (j : ℤ) (t : ℝ),
      t ∈ Ico ((j : ℝ) / (2 : ℝ)^k) (((j : ℤ) + 1 : ℝ) / (2 : ℝ)^k) →
      g t = g ((j : ℝ) / (2 : ℝ)^k))
    (y : H)
    (hy : y = (E.proj (Ico (-(N : ℝ)) N)).toClm y) :
    (stepApprox E g (k + 1)) y = (stepApprox E g k) y := by
  have h2k : (0 : ℝ) < (2 : ℝ)^k := pow_pos two_pos k
  have h2k1 : (0 : ℝ) < (2 : ℝ)^(k + 1) := pow_pos two_pos (k + 1)
  have h2k_eq : (2 : ℝ)^(k + 1) = 2 * (2 : ℝ)^k := by ring
  have proj_vanish : ∀ (I : Set ℝ), Disjoint I (Ico (-(N : ℝ)) N) →
      (E.proj I).toClm y = 0 := by
    intro I hdisj
    conv_lhs => rw [hy]
    rw [← ContinuousLinearMap.comp_apply, ← E.proj_inter,
        Set.disjoint_iff_inter_eq_empty.mp hdisj, E.proj_empty]
    simp [OrthogonalProjection.zero]
  unfold stepApprox
  simp only [ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply]
  by_cases hk0 : k = 0
  · subst hk0
    have hN0 : N = 0 := Nat.eq_zero_of_le_zero hNk
    subst hN0
    have hico : Ico (-(↑(0 : ℕ) : ℝ)) (↑(0 : ℕ) : ℝ) = ∅ := by
      simp [Set.Ico_eq_empty_iff]
    rw [hico, E.proj_empty] at hy
    simp [OrthogonalProjection.zero] at hy
    subst hy; simp
  have hk_pos : 0 < k := Nat.pos_of_ne_zero hk0
  rw [show 2 * (k + 1) * 2 ^ (k + 1) = 2 * 2^k + (2 * (2 * k * 2^k) + 2 * 2^k) from by ring,
      Finset.sum_range_add, Finset.sum_range_add]
  have hlo : ∀ i ∈ Finset.range (2 * 2 ^ k), (fun (x : ℕ) =>
      g (((-↑(k + 1) * ↑(2 ^ (k + 1)) + ↑x : ℤ) : ℝ) / ↑(2 ^ (k + 1))) •
      (E.proj (Ico (((-↑(k + 1) * ↑(2 ^ (k + 1)) + ↑x : ℤ) : ℝ) / ↑(2 ^ (k + 1)))
              (((-↑(k + 1) * ↑(2 ^ (k + 1)) + ↑x : ℤ) : ℝ) / ↑(2 ^ (k + 1)) +
               1 / ↑(2 ^ (k + 1))))).toClm y) i = 0 := by
    intro i hi; rw [Finset.mem_range] at hi
    show g _ • (E.proj (Ico _ _)).toClm y = 0
    apply smul_eq_zero_of_right; apply proj_vanish
    rw [Set.disjoint_left]; intro t ht ht_N
    simp only [Set.mem_Ico] at ht ht_N
    push_cast at ht
    have hi_le : (i : ℝ) + 1 ≤ 2 * 2 ^ k := by exact_mod_cast hi
    have hN_le_k : (N : ℝ) ≤ k := by exact_mod_cast hNk
    have hub : t < (-↑k : ℝ) := by
      have h1 := ht.2
      rw [show ((-(↑k + 1 : ℝ)) * 2 ^ (k + 1) + ↑i) / 2 ^ (k + 1) + 1 / 2 ^ (k + 1) =
          ((-(↑k + 1 : ℝ)) * 2 ^ (k + 1) + ↑i + 1) / 2 ^ (k + 1) from by ring] at h1
      calc t < ((-(↑k + 1 : ℝ)) * 2 ^ (k + 1) + ↑i + 1) / 2 ^ (k + 1) := h1
        _ ≤ ((-(↑k + 1 : ℝ)) * 2 ^ (k + 1) + 2 * 2 ^ k) / 2 ^ (k + 1) := by
            apply div_le_div_of_nonneg_right (by nlinarith) h2k1.le
        _ = -↑k := by rw [h2k_eq]; field_simp; ring
    linarith [ht_N.1]
  have hhi : ∀ i ∈ Finset.range (2 * 2 ^ k), (fun (x : ℕ) =>
      g (((-↑(k + 1) * ↑(2 ^ (k + 1)) + ↑(2 * 2 ^ k + (2 * (2 * k * 2 ^ k) + x)) : ℤ) : ℝ) /
          ↑(2 ^ (k + 1))) •
      (E.proj (Ico (((-↑(k + 1) * ↑(2 ^ (k + 1)) + ↑(2 * 2 ^ k + (2 * (2 * k * 2 ^ k) + x)) : ℤ) : ℝ) /
                    ↑(2 ^ (k + 1)))
              (((-↑(k + 1) * ↑(2 ^ (k + 1)) + ↑(2 * 2 ^ k + (2 * (2 * k * 2 ^ k) + x)) : ℤ) : ℝ) /
                    ↑(2 ^ (k + 1)) + 1 / ↑(2 ^ (k + 1))))).toClm y) i = 0 := by
    intro i hi; rw [Finset.mem_range] at hi
    show g _ • (E.proj (Ico _ _)).toClm y = 0
    apply smul_eq_zero_of_right; apply proj_vanish
    rw [Set.disjoint_left]; intro t ht ht_N
    simp only [Set.mem_Ico] at ht ht_N
    push_cast at ht
    have hN_le_k : (N : ℝ) ≤ k := by exact_mod_cast hNk
    have hlb : (↑k : ℝ) ≤ t := by
      calc (↑k : ℝ) = (↑k * 2 ^ (k + 1)) / 2 ^ (k + 1) := by field_simp
        _ ≤ ((-(↑k + 1 : ℝ)) * 2 ^ (k + 1) + (2 * 2 ^ k + (2 * (2 * ↑k * 2 ^ k) + ↑i))) /
            2 ^ (k + 1) := by
            apply div_le_div_of_nonneg_right _ h2k1.le
            rw [h2k_eq]; nlinarith
        _ ≤ t := ht.1
    linarith [ht_N.2]
  push_cast at hlo hhi ⊢
  rw [Finset.sum_eq_zero hlo, zero_add, Finset.sum_eq_zero hhi, add_zero]
  rw [show 2 * (2 * k * 2 ^ k) = 2 * (2 * k * 2 ^ k) from rfl,
      sum_range_pair _ (2 * k * 2 ^ k)]
  apply Finset.sum_congr rfl
  intro j hj
  rw [Finset.mem_range] at hj
  push_cast
  set ik_k : ℤ := -(k : ℤ) * (2 : ℤ)^k + (j : ℤ) with hik_k_def
  set val_k : ℝ := (ik_k : ℝ) / (2 : ℝ)^k with hval_k_def
  have hval_even : ((-(↑k + 1 : ℝ)) * 2 ^ (k + 1) + (2 * 2 ^ k + 2 * ↑j)) /
      2 ^ (k + 1) = val_k := by
    rw [hval_k_def, hik_k_def]; push_cast; rw [h2k_eq]; field_simp; ring
  set val_odd : ℝ := ((-(↑k + 1 : ℝ)) * 2 ^ (k + 1) +
      (2 * 2 ^ k + (2 * ↑j + 1))) / 2 ^ (k + 1) with hval_odd_def
  have hval_odd_eq : val_odd = val_k + 1 / (2 : ℝ)^(k+1) := by
    rw [hval_odd_def, hval_k_def, hik_k_def]; push_cast; rw [h2k_eq]; field_simp; ring
  have h2k1_pos : (0 : ℝ) < 2^(k+1) := pow_pos (show (0:ℝ) < 2 by norm_num) (k+1)
  have half_step : (1 : ℝ) / (2 : ℝ)^(k+1) < 1 / (2 : ℝ)^k := by
    rw [div_lt_div_iff₀ h2k1_pos h2k]
    simp only [one_mul, h2k_eq]; linarith
  have hval_odd_in_k : val_odd ∈ Ico ((ik_k : ℝ) / (2 : ℝ)^k)
      (((ik_k : ℤ) + 1 : ℝ) / (2 : ℝ)^k) := by
    rw [hval_odd_eq, hval_k_def]
    constructor
    · linarith [one_div_pos.mpr h2k1_pos]
    ·
      have : ((ik_k : ℝ) + 1) / (2 : ℝ)^k = (ik_k : ℝ) / (2 : ℝ)^k + 1 / (2 : ℝ)^k := by
        field_simp
      linarith
  have hcoeff_odd : g val_odd = g val_k := by
    rw [hg_const ik_k val_odd hval_odd_in_k, hval_k_def]
  have hval_odd_end : val_odd + 1 / (2 : ℝ)^(k+1) = val_k + 1 / (2 : ℝ)^k := by
    rw [hval_odd_eq, h2k_eq]; field_simp; ring
  have hodd_interval : Ico val_odd (val_odd + 1 / (2 : ℝ)^(k+1)) =
      Ico (val_k + 1 / (2 : ℝ)^(k+1)) (val_k + 1 / (2 : ℝ)^k) :=
    congr_arg₂ Ico hval_odd_eq hval_odd_end
  have hmid_le : val_k + 1 / (2 : ℝ)^(k+1) ≤ val_k + 1 / (2 : ℝ)^k :=
    le_of_lt (by linarith [half_step])
  have hdisj_intervals : Disjoint (Ico val_k (val_k + 1 / (2 : ℝ)^(k+1)))
      (Ico (val_k + 1 / (2 : ℝ)^(k+1)) (val_k + 1 / (2 : ℝ)^k)) := by
    apply Set.disjoint_left.mpr
    intro t ht1 ht2; simp only [Set.mem_Ico] at ht1 ht2; linarith [ht1.2, ht2.1]
  have hunion_intervals : Ico val_k (val_k + 1 / (2 : ℝ)^(k+1)) ∪
      Ico (val_k + 1 / (2 : ℝ)^(k+1)) (val_k + 1 / (2 : ℝ)^k) =
      Ico val_k (val_k + 1 / (2 : ℝ)^k) :=
    Set.Ico_union_Ico_eq_Ico (le_add_of_nonneg_right (by positivity)) hmid_le
  have hpvm_split :
      (E.proj (Ico val_k (val_k + 1 / (2 : ℝ)^(k+1)))).toClm y +
      (E.proj (Ico (val_k + 1 / (2 : ℝ)^(k+1)) (val_k + 1 / (2 : ℝ)^k))).toClm y =
      (E.proj (Ico val_k (val_k + 1 / (2 : ℝ)^k))).toClm y := by
    set fam : ℕ → Set ℝ := fun i => match i with
      | 0 => Ico val_k (val_k + 1 / (2 : ℝ)^(k+1))
      | 1 => Ico (val_k + 1 / (2 : ℝ)^(k+1)) (val_k + 1 / (2 : ℝ)^k)
      | _ => ∅
    have hfam_disj : Pairwise (Disjoint on fam) := by
      intro i j hij; simp only [Function.onFun, fam]
      match i, j, hij with
      | 0, 1, _ => exact hdisj_intervals
      | 1, 0, _ => exact hdisj_intervals.symm
      | 0, _+2, _ => exact disjoint_bot_right
      | _+2, 0, _ => exact disjoint_bot_left
      | 1, _+2, _ => exact disjoint_bot_right
      | _+2, 1, _ => exact disjoint_bot_left
      | _+2, _+2, _ => exact disjoint_bot_right
    have hfam_tail : ∀ n, 2 ≤ n → fam n = ∅ := by
      intro n hn; simp only [fam]; match n, hn with | _+2, _ => rfl
    have hfam_union : (⋃ i, fam i) = Ico val_k (val_k + 1 / (2 : ℝ)^k) := by
      ext x; simp only [Set.mem_iUnion, fam]; constructor
      · rintro ⟨i, hi⟩
        match i with
        | 0 => rw [← hunion_intervals]; exact Or.inl hi
        | 1 => rw [← hunion_intervals]; exact Or.inr hi
        | _+2 => exact ((Set.mem_empty_iff_false x).mp hi).elim
      · intro hx; rw [← hunion_intervals] at hx
        rcases hx with hx | hx
        · exact ⟨0, hx⟩
        · exact ⟨1, hx⟩
    rw [← hfam_union, ← proj_finite_sum E 2 fam hfam_disj hfam_tail y]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, fam]
  rw [hval_even, hcoeff_odd]
  rw [← smul_add]
  rw [hodd_interval]
  rw [hpvm_split]
  congr 1
  ·
    simp only [hval_k_def, hik_k_def]; push_cast; ring_nf
  ·
    congr 1 <;> (simp only [hval_k_def, hik_k_def]; push_cast; ring)

private theorem stepApprox_stepFun_eq (E : ProjectionValuedMeasure H)
    (f : ℝ → ℂ) (n m N : ℕ) (hnN : N ≤ n) (hnm : n ≤ m) (y : H)
    (hy : y = (E.proj (Ico (-(N : ℝ)) N)).toClm y) :
    (stepApprox E (stepFun f n) m) y = (stepApprox E f n) y := by
  rw [← stepApprox_stepFun_same_level E f n]
  rcases eq_or_lt_of_le hnm with rfl | hnm_lt
  · rfl
  suffices one_step : ∀ (k : ℕ), n ≤ k →
      (stepApprox E (stepFun f n) (k + 1)) y = (stepApprox E (stepFun f n) k) y by
    have hchain : ∀ d, n + d ≤ m →
        (stepApprox E (stepFun f n) (n + d)) y = (stepApprox E (stepFun f n) n) y := by
      intro d
      induction d with
      | zero => intro _; ring_nf
      | succ d' ih =>
        intro hle
        rw [show n + (d' + 1) = (n + d') + 1 from by omega,
            one_step (n + d') (Nat.le_add_right n d'),
            ih (by omega)]
    have hmn : n + (m - n) = m := Nat.add_sub_cancel' hnm
    rw [← hmn]; exact hchain (m - n) (by omega)
  intro k hkn
  have hg_const : ∀ (j : ℤ) (t : ℝ),
      t ∈ Ico ((j : ℝ) / (2 : ℝ)^k) (((j : ℤ) + 1 : ℝ) / (2 : ℝ)^k) →
      stepFun f n t = stepFun f n ((j : ℝ) / (2 : ℝ)^k) := by
    intro j t ht
    have h2n : (0 : ℝ) < (2 : ℝ)^n := pow_pos two_pos n
    have h2k' : (0 : ℝ) < (2 : ℝ)^k := pow_pos two_pos k
    set j_n := ⌊(j : ℝ) / (2 : ℝ)^(k - n)⌋ with hj_n_def
    have hd : n + (k - n) = k := Nat.add_sub_cancel' hkn
    have hpow : (2 : ℝ)^k = (2 : ℝ)^n * (2 : ℝ)^(k-n) := by
      rw [← pow_add, hd]
    have h2kn : (0 : ℝ) < (2 : ℝ)^(k-n) := pow_pos two_pos (k-n)
    have hjk_in : (j : ℝ) / (2 : ℝ)^k ∈
        Ico ((j_n : ℝ) / (2 : ℝ)^n) (((j_n : ℤ) + 1 : ℝ) / (2 : ℝ)^n) := by
      have hfl_le : (j_n : ℝ) ≤ (j : ℝ) / (2 : ℝ)^(k-n) :=
        Int.floor_le _
      have hfl_lt : (j : ℝ) / (2 : ℝ)^(k-n) < (j_n : ℝ) + 1 :=
        Int.lt_floor_add_one _
      constructor
      ·
        rw [hpow, div_le_div_iff₀ h2n (mul_pos h2n h2kn)]
        calc (j_n : ℝ) * ((2 : ℝ)^n * (2 : ℝ)^(k-n))
            = (j_n : ℝ) * (2 : ℝ)^(k-n) * (2 : ℝ)^n := by ring
          _ ≤ (j : ℝ) / (2 : ℝ)^(k-n) * (2 : ℝ)^(k-n) * (2 : ℝ)^n := by
              nlinarith [h2kn, h2n]
          _ = (j : ℝ) * (2 : ℝ)^n := by
              rw [div_mul_cancel₀ (j : ℝ) (ne_of_gt h2kn)]
      ·
        rw [hpow, div_lt_div_iff₀ (mul_pos h2n h2kn) h2n]
        calc (j : ℝ) * (2 : ℝ)^n
            = (j : ℝ) / (2 : ℝ)^(k-n) * (2 : ℝ)^(k-n) * (2 : ℝ)^n := by
              rw [div_mul_cancel₀ (j : ℝ) (ne_of_gt h2kn)]
          _ < ((j_n : ℝ) + 1) * (2 : ℝ)^(k-n) * (2 : ℝ)^n := by
              nlinarith [h2kn, h2n]
          _ = ((j_n : ℝ) + 1) * ((2 : ℝ)^n * (2 : ℝ)^(k-n)) := by ring
    have hj1_le : ((j : ℤ) + 1 : ℝ) / (2 : ℝ)^k ≤
        ((j_n : ℤ) + 1 : ℝ) / (2 : ℝ)^n := by
      rw [hpow, div_le_div_iff₀ (mul_pos h2n h2kn) h2n]
      have hfl_lt : (j : ℝ) / (2 : ℝ)^(k-n) < (j_n : ℝ) + 1 :=
        Int.lt_floor_add_one _
      have hj_lt_real : (j : ℝ) < ((j_n : ℝ) + 1) * (2 : ℝ)^(k-n) := by
        rwa [div_lt_iff₀ h2kn] at hfl_lt
      have hj1_le_int : (j + 1 : ℤ) ≤ (j_n + 1) * (2 : ℤ)^(k-n) := by
        rw [Int.add_one_le_iff]
        exact_mod_cast hj_lt_real
      calc ((j : ℤ) + 1 : ℝ) * (2 : ℝ)^n
          ≤ ((j_n + 1 : ℤ) * (2 : ℤ)^(k-n) : ℤ) * (2 : ℝ)^n := by
            apply mul_le_mul_of_nonneg_right _ h2n.le
            exact_mod_cast hj1_le_int
        _ = ((j_n : ℝ) + 1) * ((2 : ℝ)^n * (2 : ℝ)^(k-n)) := by
            push_cast; ring
    have ht_in : t ∈ Ico ((j_n : ℝ) / (2 : ℝ)^n)
        (((j_n : ℤ) + 1 : ℝ) / (2 : ℝ)^n) := by
      exact ⟨le_trans hjk_in.1 ht.1, lt_of_lt_of_le ht.2 hj1_le⟩
    rw [stepFun_const_on_interval f n j_n t ht_in,
        stepFun_const_on_interval f n j_n _ hjk_in]
  exact stepApprox_refine_one_step E (stepFun f n) k N (le_trans hnN hkn) hg_const y hy

theorem cauchySeq_stepApprox_fixed (E : ProjectionValuedMeasure H)
    (f : ℝ → ℂ) (C : ℝ) (_hC : 0 ≤ C)
    (_hf : ∀ t, ‖f t‖ ≤ C) (hfc : Continuous f) (N : ℕ) (y : H)
    (hy : y = (E.proj (Ico (-(N : ℝ)) N)).toClm y) :
    CauchySeq (fun k => (stepApprox E f k) y) := by
  by_cases hy0 : y = 0
  · simp [hy0]; exact cauchySeq_const 0
  have huc_raw : UniformContinuousOn f (Icc (-(N : ℝ)) N) :=
    IsCompact.uniformContinuousOn_of_continuous isCompact_Icc hfc.continuousOn
  rw [Metric.uniformContinuousOn_iff] at huc_raw
  rw [Metric.cauchySeq_iff]
  intro ε hε
  have hy_pos : 0 < ‖y‖ + 1 := by positivity
  obtain ⟨δ, hδ_pos, hδ⟩ := huc_raw (ε / (‖y‖ + 1)) (div_pos hε hy_pos)
  obtain ⟨K₀, hK₀⟩ : ∃ K₀ : ℕ, 1 / (2 : ℝ)^K₀ < δ := by
    obtain ⟨K₁, hK₁⟩ := exists_pow_lt_of_lt_one hδ_pos (by norm_num : (1:ℝ)/2 < 1)
    refine ⟨K₁, ?_⟩
    have : (1 / (2 : ℝ))^K₁ = 1 / (2 : ℝ)^K₁ := by
      rw [div_pow, one_pow]
    linarith
  set K := max K₀ N
  refine ⟨K, fun m hm n hn => ?_⟩
  rw [dist_eq_norm]
  have hmN : N ≤ m := le_trans (le_max_right K₀ N) hm
  have hnN : N ≤ n := le_trans (le_max_right K₀ N) hn
  have hnK₀ : K₀ ≤ n := le_trans (le_max_left K₀ N) hn
  rcases le_total n m with hmn | hmn
  swap
  · rw [norm_sub_rev]
    have hmK₀ : K₀ ≤ m := le_trans (le_max_left K₀ N) hm
    have hrefine' := stepApprox_stepFun_eq E f m n N hmN hmn y hy
    rw [show (stepApprox E f n) y - (stepApprox E f m) y =
        (stepApprox E (f - stepFun f m) n) y from by
      rw [← hrefine', ← ContinuousLinearMap.sub_apply, stepApprox_sub]]
    set g' := f - stepFun f m
    have happly' : (stepApprox E g' n) y =
        Finset.sum (Finset.range (2 * n * 2^n)) (fun k =>
          let ik := (-(n : ℤ) * (2 : ℤ)^n + k : ℤ)
          let val := (ik : ℝ) / (2 : ℝ)^n
          g' val • (E.proj (Ico val (val + 1/(2 : ℝ)^n))).toClm y) := by
      simp only [stepApprox, ContinuousLinearMap.sum_apply,
        ContinuousLinearMap.smul_apply]
      congr 1; ext k; push_cast; ring_nf
    rw [happly']
    set S' := Finset.range (2 * n * 2^n)
    set pv' : ℕ → H := fun k =>
      let ik := (-(n : ℤ) * (2 : ℤ)^n + k : ℤ)
      let val := (ik : ℝ) / (2 : ℝ)^n
      (E.proj (Ico val (val + 1/(2 : ℝ)^n))).toClm y
    set coeff' : ℕ → ℂ := fun k =>
      let ik := (-(n : ℤ) * (2 : ℤ)^n + k : ℤ)
      let val := (ik : ℝ) / (2 : ℝ)^n
      g' val
    have hsum_eq' : Finset.sum S' (fun k =>
        let ik := (-(n : ℤ) * (2 : ℤ)^n + k : ℤ)
        let val := (ik : ℝ) / (2 : ℝ)^n
        g' val • (E.proj (Ico val (val + 1/(2 : ℝ)^n))).toClm y) =
      Finset.sum S' (fun k => coeff' k • pv' k) := by rfl
    rw [hsum_eq']
    have hortho' : ∀ i ∈ S', ∀ j ∈ S', i ≠ j →
        @inner ℂ H _ (pv' i) (pv' j) = 0 := by
      intro i _ j _ hij; simp only [pv']
      rw [ico_interval_eq, ico_interval_eq]
      exact E.inner_proj_disjoint _ _ (ico_dyadic_disjoint n _ _ (by omega)) y y
    have hortho_scaled' : ∀ i ∈ S', ∀ j ∈ S', i ≠ j →
        @inner ℂ H _ (coeff' i • pv' i) (coeff' j • pv' j) = 0 := by
      intro i hi j hj hij
      simp only [inner_smul_left, inner_smul_right, hortho' i hi j hj hij, mul_zero]
    have hpyth' := norm_sq_sum_orthogonal S' (fun k => coeff' k • pv' k)
      hortho_scaled'
    have hpyth2' : ‖Finset.sum S' (fun k => coeff' k • pv' k)‖ *
        ‖Finset.sum S' (fun k => coeff' k • pv' k)‖ =
      Finset.sum S' (fun k => ‖coeff' k‖^2 * (‖pv' k‖ * ‖pv' k‖)) := by
      rw [hpyth']; apply Finset.sum_congr rfl; intro k _
      rw [norm_smul, sq]; ring
    have hbessel' : Finset.sum S' (fun k => ‖pv' k‖ * ‖pv' k‖) ≤
        ‖y‖ * ‖y‖ := by
      have h := sum_norm_sq_proj_le E n y
      convert h using 1
      apply Finset.sum_congr rfl; intro k _
      simp only [pv']; rw [ico_interval_eq]
    have hmK₀' : K₀ ≤ m := le_trans (le_max_left K₀ N) hm
    have h12m_lt_delta : 1 / (2 : ℝ)^m < δ :=
      calc 1 / (2 : ℝ)^m ≤ 1 / (2 : ℝ)^K₀ := by
            apply div_le_div_of_nonneg_left (by positivity) (pow_pos two_pos K₀)
            exact_mod_cast Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) hmK₀'
        _ < δ := hK₀
    have hcoeff_small' : ∀ k ∈ S', pv' k ≠ 0 →
        ‖coeff' k‖ < ε / (‖y‖ + 1) := by
      intro k _ hpv_ne
      simp only [coeff', g', Pi.sub_apply, stepFun]
      set ik := (-(n : ℤ) * (2 : ℤ)^n + k : ℤ)
      set val := (ik : ℝ) / (2 : ℝ)^n
      set val2 := ↑⌊val * (2 : ℝ)^m⌋ / (2 : ℝ)^m
      have h2n' : (0 : ℝ) < (2 : ℝ)^n := pow_pos two_pos n
      have h2m' : (0 : ℝ) < (2 : ℝ)^m := pow_pos two_pos m
      have hclose' : dist val val2 < 1 / (2 : ℝ)^m := by
        rw [Real.dist_eq]
        have hfl := Int.floor_le (val * (2 : ℝ)^m)
        have hfl1 := Int.lt_floor_add_one (val * (2 : ℝ)^m)
        rw [abs_lt]; constructor
        · simp only [val2]
          have : ↑⌊val * (2 : ℝ)^m⌋ / (2 : ℝ)^m ≤ val := by
            rwa [div_le_iff₀ h2m']
          linarith [div_pos one_pos h2m']
        · simp only [val2]
          have hlt' : val * (2 : ℝ)^m < ↑⌊val * (2 : ℝ)^m⌋ + 1 := hfl1
          have : val < (↑⌊val * (2 : ℝ)^m⌋ + 1) / (2 : ℝ)^m :=
            (lt_div_iff₀ h2m').mpr hlt'
          have : (↑⌊val * (2 : ℝ)^m⌋ + 1) / (2 : ℝ)^m =
            ↑⌊val * (2 : ℝ)^m⌋ / (2 : ℝ)^m + 1 / (2 : ℝ)^m := by ring
          linarith
      have hval_lo' : -(N : ℝ) ≤ val := by
        by_contra hlt'
        push_neg at hlt'
        have hval_up' : val + 1 / (2 : ℝ)^n ≤ -(N : ℝ) := by
          have : ik < -(N : ℤ) * (2 : ℤ)^n := by
            have : (ik : ℝ) / (2 : ℝ)^n < -(N : ℝ) := hlt'
            have : (ik : ℝ) < -(N : ℝ) * (2 : ℝ)^n := by
              rwa [div_lt_iff₀ h2n'] at this
            exact_mod_cast this
          have : (ik : ℝ) + 1 ≤ -(N : ℝ) * (2 : ℝ)^n := by exact_mod_cast this
          calc val + 1 / (2 : ℝ)^n = ((ik : ℝ) + 1) / (2 : ℝ)^n := by
                simp only [val]; ring
            _ ≤ (-(N : ℝ) * (2 : ℝ)^n) / (2 : ℝ)^n := by
                apply div_le_div_of_nonneg_right this h2n'.le
            _ = -(N : ℝ) := by field_simp
        have hdisj' : Disjoint (Ico val (val + 1 / (2 : ℝ)^n))
            (Ico (-(N : ℝ)) N) := by
          rw [Set.Ico_disjoint_Ico]
          calc min (val + 1 / (2 : ℝ)^n) (N : ℝ)
              ≤ val + 1 / (2 : ℝ)^n := min_le_left _ _
            _ ≤ -(N : ℝ) := hval_up'
            _ ≤ max val (-(N : ℝ)) := le_max_right _ _
        have : (E.proj (Ico val (val + 1 / (2 : ℝ)^n))).toClm y = 0 := by
          conv_lhs => rw [hy]
          rw [← ContinuousLinearMap.comp_apply, ← E.proj_inter,
              Set.disjoint_iff_inter_eq_empty.mp hdisj', E.proj_empty]
          simp [OrthogonalProjection.zero]
        exact hpv_ne (by convert this using 1 <;> push_cast <;> ring_nf)
      have hval_hi' : val < (N : ℝ) := by
        by_contra hge'
        push_neg at hge'
        have hdisj' : Disjoint (Ico val (val + 1 / (2 : ℝ)^n))
            (Ico (-(N : ℝ)) N) := by
          rw [Set.Ico_disjoint_Ico]
          calc min (val + 1 / (2 : ℝ)^n) (N : ℝ)
              ≤ (N : ℝ) := min_le_right _ _
            _ ≤ val := hge'
            _ ≤ max val (-(N : ℝ)) := le_max_left _ _
        have : (E.proj (Ico val (val + 1 / (2 : ℝ)^n))).toClm y = 0 := by
          conv_lhs => rw [hy]
          rw [← ContinuousLinearMap.comp_apply, ← E.proj_inter,
              Set.disjoint_iff_inter_eq_empty.mp hdisj', E.proj_empty]
          simp [OrthogonalProjection.zero]
        exact hpv_ne (by convert this using 1 <;> push_cast <;> ring_nf)
      have hval_icc' : val ∈ Icc (-(N : ℝ)) N := ⟨hval_lo', le_of_lt hval_hi'⟩
      have hval2_lo' : -(N : ℝ) ≤ val2 := by
        simp only [val2]
        rw [le_div_iff₀ h2m']
        have : -(N : ℝ) * (2 : ℝ)^m ≤ val * (2 : ℝ)^m :=
          mul_le_mul_of_nonneg_right hval_lo' h2m'.le
        calc -(N : ℝ) * (2 : ℝ)^m
            = ↑(-(N : ℤ) * (2 : ℤ)^m : ℤ) := by push_cast; ring
          _ ≤ ↑⌊val * (2 : ℝ)^m⌋ := by
              exact_mod_cast Int.le_floor.mpr (by push_cast; linarith)
      have hval2_hi' : val2 ≤ (N : ℝ) := by
        simp only [val2]
        have hfl' : ↑⌊val * (2 : ℝ)^m⌋ / (2 : ℝ)^m ≤ val := by
          rw [div_le_iff₀ h2m']; exact_mod_cast Int.floor_le (val * (2 : ℝ)^m)
        linarith [le_of_lt hval_hi']
      have hval2_icc' : val2 ∈ Icc (-(N : ℝ)) N := ⟨hval2_lo', hval2_hi'⟩
      have hdist_small' : dist val val2 < δ := lt_trans hclose' h12m_lt_delta
      have hfclose' := hδ val hval_icc' val2 hval2_icc' hdist_small'
      rwa [dist_eq_norm] at hfclose'
    have hbound' : Finset.sum S' (fun k => ‖coeff' k‖^2 * (‖pv' k‖ * ‖pv' k‖)) ≤
        (ε / (‖y‖ + 1))^2 * (‖y‖ * ‖y‖) := by
      calc Finset.sum S' (fun k => ‖coeff' k‖^2 * (‖pv' k‖ * ‖pv' k‖))
          ≤ Finset.sum S' (fun k => (ε / (‖y‖ + 1))^2 * (‖pv' k‖ * ‖pv' k‖)) := by
            apply Finset.sum_le_sum; intro k hk
            by_cases hpvk : pv' k = 0
            · simp [hpvk]
            · apply mul_le_mul_of_nonneg_right _ (mul_self_nonneg _)
              rw [sq, sq]
              exact mul_le_mul (le_of_lt (hcoeff_small' k hk hpvk))
                (le_of_lt (hcoeff_small' k hk hpvk)) (norm_nonneg _)
                (le_of_lt (div_pos hε hy_pos))
        _ = (ε / (‖y‖ + 1))^2 * Finset.sum S' (fun k => ‖pv' k‖ * ‖pv' k‖) := by
            rw [← Finset.mul_sum]
        _ ≤ (ε / (‖y‖ + 1))^2 * (‖y‖ * ‖y‖) :=
            mul_le_mul_of_nonneg_left hbessel' (sq_nonneg _)
    have hfinal' : ‖Finset.sum S' (fun k => coeff' k • pv' k)‖ *
        ‖Finset.sum S' (fun k => coeff' k • pv' k)‖ < ε * ε := by
      calc ‖Finset.sum S' (fun k => coeff' k • pv' k)‖ *
          ‖Finset.sum S' (fun k => coeff' k • pv' k)‖
          = Finset.sum S' (fun k => ‖coeff' k‖^2 * (‖pv' k‖ * ‖pv' k‖)) := hpyth2'
        _ ≤ (ε / (‖y‖ + 1))^2 * (‖y‖ * ‖y‖) := hbound'
        _ = (ε * ‖y‖ / (‖y‖ + 1))^2 := by ring
        _ < ε^2 := by
            apply sq_lt_sq'
            · have : 0 < ε * ‖y‖ / (‖y‖ + 1) := by positivity
              linarith
            · rw [div_lt_iff₀ hy_pos]
              nlinarith [norm_nonneg y]
        _ = ε * ε := sq ε
    by_contra h; push_neg at h
    nlinarith [norm_nonneg (Finset.sum S' (fun k => coeff' k • pv' k))]
  have hrefine := stepApprox_stepFun_eq E f n m N hnN hmn y hy
  have hdiff : (stepApprox E f m) y - (stepApprox E f n) y =
      (stepApprox E (f - stepFun f n) m) y := by
    rw [← hrefine, ← ContinuousLinearMap.sub_apply, stepApprox_sub]
  rw [hdiff]
  set g := f - stepFun f n
  have happly : (stepApprox E g m) y =
      Finset.sum (Finset.range (2 * m * 2^m)) (fun k =>
        let ik := (-(m : ℤ) * (2 : ℤ)^m + k : ℤ)
        let val := (ik : ℝ) / (2 : ℝ)^m
        g val • (E.proj (Ico val (val + 1/(2 : ℝ)^m))).toClm y) := by
    simp only [stepApprox, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply]
    congr 1; ext k; push_cast; ring_nf
  rw [happly]
  set S := Finset.range (2 * m * 2^m)
  set pv : ℕ → H := fun k =>
    let ik := (-(m : ℤ) * (2 : ℤ)^m + k : ℤ)
    let val := (ik : ℝ) / (2 : ℝ)^m
    (E.proj (Ico val (val + 1/(2 : ℝ)^m))).toClm y
  set coeff : ℕ → ℂ := fun k =>
    let ik := (-(m : ℤ) * (2 : ℤ)^m + k : ℤ)
    let val := (ik : ℝ) / (2 : ℝ)^m
    g val
  have hsum_eq : Finset.sum S (fun k =>
      let ik := (-(m : ℤ) * (2 : ℤ)^m + k : ℤ)
      let val := (ik : ℝ) / (2 : ℝ)^m
      g val • (E.proj (Ico val (val + 1/(2 : ℝ)^m))).toClm y) =
    Finset.sum S (fun k => coeff k • pv k) := by rfl
  rw [hsum_eq]
  have hortho : ∀ i ∈ S, ∀ j ∈ S, i ≠ j →
      @inner ℂ H _ (pv i) (pv j) = 0 := by
    intro i _ j _ hij
    simp only [pv]
    rw [ico_interval_eq, ico_interval_eq]
    exact E.inner_proj_disjoint _ _ (ico_dyadic_disjoint m _ _ (by omega)) y y
  have hortho_scaled : ∀ i ∈ S, ∀ j ∈ S, i ≠ j →
      @inner ℂ H _ (coeff i • pv i) (coeff j • pv j) = 0 := by
    intro i hi j hj hij
    simp only [inner_smul_left, inner_smul_right, hortho i hi j hj hij, mul_zero]
  have hpyth := norm_sq_sum_orthogonal S (fun k => coeff k • pv k) hortho_scaled
  have hpyth2 : ‖Finset.sum S (fun k => coeff k • pv k)‖ *
      ‖Finset.sum S (fun k => coeff k • pv k)‖ =
    Finset.sum S (fun k => ‖coeff k‖^2 * (‖pv k‖ * ‖pv k‖)) := by
    rw [hpyth]; apply Finset.sum_congr rfl; intro k _
    rw [norm_smul, sq]; ring
  have hbessel : Finset.sum S (fun k => ‖pv k‖ * ‖pv k‖) ≤ ‖y‖ * ‖y‖ := by
    have h := sum_norm_sq_proj_le E m y
    convert h using 1
    apply Finset.sum_congr rfl; intro k _
    simp only [pv]; rw [ico_interval_eq]
  have hcoeff_small : ∀ k ∈ S, pv k ≠ 0 →
      ‖coeff k‖ < ε / (‖y‖ + 1) := by
    intro k _ hpv_ne
    simp only [coeff, g, Pi.sub_apply, stepFun]
    set ik := (-(m : ℤ) * (2 : ℤ)^m + k : ℤ)
    set val := (ik : ℝ) / (2 : ℝ)^m
    set val2 := ↑⌊val * (2 : ℝ)^n⌋ / (2 : ℝ)^n
    have h2n : (0 : ℝ) < (2 : ℝ)^n := pow_pos two_pos n
    have h2m : (0 : ℝ) < (2 : ℝ)^m := pow_pos two_pos m
    have hclose : dist val val2 < 1 / (2 : ℝ)^n := by
      rw [Real.dist_eq]
      have hfl := Int.floor_le (val * (2 : ℝ)^n)
      have hfl1 := Int.lt_floor_add_one (val * (2 : ℝ)^n)
      rw [abs_lt]
      constructor
      ·
        simp only [val2]
        have : ↑⌊val * (2 : ℝ)^n⌋ / (2 : ℝ)^n ≤ val := by
          rwa [div_le_iff₀ h2n]
        linarith [div_pos one_pos h2n]
      ·
        simp only [val2]
        have hlt : val * (2 : ℝ)^n < ↑⌊val * (2 : ℝ) ^ n⌋ + 1 := hfl1
        have : val < (↑⌊val * (2 : ℝ) ^ n⌋ + 1) / (2 : ℝ)^n :=
          (lt_div_iff₀ h2n).mpr hlt
        have : (↑⌊val * (2 : ℝ) ^ n⌋ + 1) / (2 : ℝ)^n =
          ↑⌊val * (2 : ℝ) ^ n⌋ / (2 : ℝ)^n + 1 / (2 : ℝ)^n := by ring
        linarith
    have h12n_lt_delta : 1 / (2 : ℝ)^n < δ :=
      calc 1 / (2 : ℝ)^n ≤ 1 / (2 : ℝ)^K₀ := by
            apply div_le_div_of_nonneg_left (by positivity) (pow_pos two_pos K₀)
            exact_mod_cast Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) hnK₀
        _ < δ := hK₀
    have hval_lo : -(N : ℝ) ≤ val := by
      by_contra hlt
      push_neg at hlt
      have hval_up : val + 1 / (2 : ℝ)^m ≤ -(N : ℝ) := by
        have : ik < -(N : ℤ) * (2 : ℤ)^m := by
          have : (ik : ℝ) / (2 : ℝ)^m < -(N : ℝ) := hlt
          have : (ik : ℝ) < -(N : ℝ) * (2 : ℝ)^m := by
            rwa [div_lt_iff₀ h2m] at this
          exact_mod_cast this
        have : (ik : ℝ) + 1 ≤ -(N : ℝ) * (2 : ℝ)^m := by exact_mod_cast this
        calc val + 1 / (2 : ℝ)^m = ((ik : ℝ) + 1) / (2 : ℝ)^m := by
              simp only [val]; ring
          _ ≤ (-(N : ℝ) * (2 : ℝ)^m) / (2 : ℝ)^m := by
              apply div_le_div_of_nonneg_right this h2m.le
          _ = -(N : ℝ) := by field_simp
      have hdisj : Disjoint (Ico val (val + 1 / (2 : ℝ)^m))
          (Ico (-(N : ℝ)) N) := by
        rw [Set.Ico_disjoint_Ico]
        calc min (val + 1 / (2 : ℝ)^m) (N : ℝ)
            ≤ val + 1 / (2 : ℝ)^m := min_le_left _ _
          _ ≤ -(N : ℝ) := hval_up
          _ ≤ max val (-(N : ℝ)) := le_max_right _ _
      have : (E.proj (Ico val (val + 1 / (2 : ℝ)^m))).toClm y = 0 := by
        conv_lhs => rw [hy]
        rw [← ContinuousLinearMap.comp_apply, ← E.proj_inter,
            Set.disjoint_iff_inter_eq_empty.mp hdisj, E.proj_empty]
        simp [OrthogonalProjection.zero]
      exact hpv_ne (by convert this using 1 <;> push_cast <;> ring_nf)
    have hval_hi : val < (N : ℝ) := by
      by_contra hge
      push_neg at hge
      have hdisj : Disjoint (Ico val (val + 1 / (2 : ℝ)^m))
          (Ico (-(N : ℝ)) N) := by
        rw [Set.Ico_disjoint_Ico]
        calc min (val + 1 / (2 : ℝ)^m) (N : ℝ)
            ≤ (N : ℝ) := min_le_right _ _
          _ ≤ val := hge
          _ ≤ max val (-(N : ℝ)) := le_max_left _ _
      have : (E.proj (Ico val (val + 1 / (2 : ℝ)^m))).toClm y = 0 := by
        conv_lhs => rw [hy]
        rw [← ContinuousLinearMap.comp_apply, ← E.proj_inter,
            Set.disjoint_iff_inter_eq_empty.mp hdisj, E.proj_empty]
        simp [OrthogonalProjection.zero]
      exact hpv_ne (by convert this using 1 <;> push_cast <;> ring_nf)
    have hval_icc : val ∈ Icc (-(N : ℝ)) N := ⟨hval_lo, le_of_lt hval_hi⟩
    have hval2_lo : -(N : ℝ) ≤ val2 := by
      simp only [val2]
      rw [le_div_iff₀ h2n]
      have : -(N : ℝ) * (2 : ℝ)^n ≤ val * (2 : ℝ)^n :=
        mul_le_mul_of_nonneg_right hval_lo h2n.le
      calc -(N : ℝ) * (2 : ℝ)^n
          = ↑(-(N : ℤ) * (2 : ℤ)^n : ℤ) := by push_cast; ring
        _ ≤ ↑⌊val * (2 : ℝ)^n⌋ := by
            exact_mod_cast Int.le_floor.mpr (by push_cast; linarith)
    have hval2_hi : val2 ≤ (N : ℝ) := by
      simp only [val2]
      have hfl : ↑⌊val * (2 : ℝ)^n⌋ / (2 : ℝ)^n ≤ val := by
        rw [div_le_iff₀ h2n]; exact_mod_cast Int.floor_le (val * (2 : ℝ)^n)
      linarith [le_of_lt hval_hi]
    have hval2_icc : val2 ∈ Icc (-(N : ℝ)) N := ⟨hval2_lo, hval2_hi⟩
    have hdist_small : dist val val2 < δ := lt_trans hclose h12n_lt_delta
    have hfclose := hδ val hval_icc val2 hval2_icc hdist_small
    rwa [dist_eq_norm] at hfclose
  have hbound : Finset.sum S (fun k => ‖coeff k‖^2 * (‖pv k‖ * ‖pv k‖)) ≤
      (ε / (‖y‖ + 1))^2 * (‖y‖ * ‖y‖) := by
    calc Finset.sum S (fun k => ‖coeff k‖^2 * (‖pv k‖ * ‖pv k‖))
        ≤ Finset.sum S (fun k => (ε / (‖y‖ + 1))^2 * (‖pv k‖ * ‖pv k‖)) := by
          apply Finset.sum_le_sum
          intro k hk
          by_cases hpvk : pv k = 0
          · simp [hpvk]
          · apply mul_le_mul_of_nonneg_right _ (mul_self_nonneg _)
            rw [sq, sq]
            exact mul_le_mul (le_of_lt (hcoeff_small k hk hpvk))
              (le_of_lt (hcoeff_small k hk hpvk)) (norm_nonneg _)
              (le_of_lt (div_pos hε hy_pos))
      _ = (ε / (‖y‖ + 1))^2 * Finset.sum S (fun k => ‖pv k‖ * ‖pv k‖) := by
          rw [← Finset.mul_sum]
      _ ≤ (ε / (‖y‖ + 1))^2 * (‖y‖ * ‖y‖) :=
          mul_le_mul_of_nonneg_left hbessel (sq_nonneg _)
  have hfinal : ‖Finset.sum S (fun k => coeff k • pv k)‖ *
      ‖Finset.sum S (fun k => coeff k • pv k)‖ < ε * ε := by
    calc ‖Finset.sum S (fun k => coeff k • pv k)‖ *
        ‖Finset.sum S (fun k => coeff k • pv k)‖
        = Finset.sum S (fun k => ‖coeff k‖^2 * (‖pv k‖ * ‖pv k‖)) := hpyth2
      _ ≤ (ε / (‖y‖ + 1))^2 * (‖y‖ * ‖y‖) := hbound
      _ = (ε * ‖y‖ / (‖y‖ + 1))^2 := by ring
      _ < ε^2 := by
          apply sq_lt_sq'
          · have : 0 < ε * ‖y‖ / (‖y‖ + 1) := by positivity
            linarith
          · rw [div_lt_iff₀ hy_pos]
            nlinarith [norm_nonneg y]
      _ = ε * ε := sq ε
  by_contra h; push_neg at h
  nlinarith [norm_nonneg (Finset.sum S (fun k => coeff k • pv k))]

private theorem stepFun_sub (f g : ℝ → ℂ) (n : ℕ) (t : ℝ) :
    stepFun (f - g) n t = stepFun f n t - stepFun g n t := by
  simp [stepFun, Pi.sub_apply]

private theorem weighted_sum_eq_norm_sq
    (E : ProjectionValuedMeasure H)
    (g : ℝ → ℂ) (m : ℕ) (y : H) :
    ‖(stepApprox E g m) y‖ * ‖(stepApprox E g m) y‖ =
    Finset.sum (Finset.range (2 * m * 2^m)) (fun k =>
      let ik := (-(m : ℤ) * (2 : ℤ)^m + k : ℤ)
      let val := (ik : ℝ) / (2 : ℝ)^m
      ‖g val‖^2 *
       (‖(E.proj (Ico val (val + 1/(2 : ℝ)^m))).toClm y‖ *
        ‖(E.proj (Ico val (val + 1/(2 : ℝ)^m))).toClm y‖)) := by
  have happly : (stepApprox E g m) y =
      Finset.sum (Finset.range (2 * m * 2^m)) (fun k =>
        let ik := (-(m : ℤ) * (2 : ℤ)^m + k : ℤ)
        let val := (ik : ℝ) / (2 : ℝ)^m
        g val • (E.proj (Ico val (val + 1/(2 : ℝ)^m))).toClm y) := by
    simp only [stepApprox, ContinuousLinearMap.sum_apply,
      ContinuousLinearMap.smul_apply]
    congr 1; ext k; push_cast; ring_nf
  rw [happly]
  set S := Finset.range (2 * m * 2^m)
  set pv : ℕ → H := fun k =>
    let ik := (-(m : ℤ) * (2 : ℤ)^m + k : ℤ)
    let val := (ik : ℝ) / (2 : ℝ)^m
    (E.proj (Ico val (val + 1/(2 : ℝ)^m))).toClm y
  set coeff : ℕ → ℂ := fun k =>
    let ik := (-(m : ℤ) * (2 : ℤ)^m + k : ℤ)
    let val := (ik : ℝ) / (2 : ℝ)^m
    g val
  have hortho : ∀ i ∈ S, ∀ j ∈ S, i ≠ j →
      @inner ℂ H _ (coeff i • pv i) (coeff j • pv j) = 0 := by
    intro i _ j _ hij
    simp only [inner_smul_left, inner_smul_right, pv]
    rw [ico_interval_eq, ico_interval_eq]
    rw [E.inner_proj_disjoint _ _ (ico_dyadic_disjoint m _ _ (by omega)) y y]
    simp
  have hpyth := norm_sq_sum_orthogonal S (fun k => coeff k • pv k) hortho
  rw [hpyth]
  apply Finset.sum_congr rfl; intro k _
  simp only [norm_smul, coeff, pv]
  ring

private theorem coeff_eq_diff_at_val (f : ℝ → ℂ) (n m : ℕ) (k : ℕ) :
    let ik := (-(m : ℤ) * (2 : ℤ)^m + k : ℤ)
    let val := (ik : ℝ) / (2 : ℝ)^m
    f val - stepFun f n val = (f - stepFun f n) val := by
  simp [Pi.sub_apply]

private theorem weighted_stepFun_sum_eq_norm_sq_diff
    (E : ProjectionValuedMeasure H)
    (f : ℝ → ℂ) (n m N : ℕ)
    (hnN : N ≤ n) (hnm : n ≤ m) (y : H)
    (hy : y = (E.proj (Ico (-(N : ℝ)) N)).toClm y) :
    Finset.sum (Finset.range (2 * m * 2^m)) (fun k =>
      let ik := (-(m : ℤ) * (2 : ℤ)^m + k : ℤ)
      let val := (ik : ℝ) / (2 : ℝ)^m
      ‖f val - stepFun f n val‖^2 *
       (‖(E.proj (Ico val (val + 1/(2 : ℝ)^m))).toClm y‖ *
        ‖(E.proj (Ico val (val + 1/(2 : ℝ)^m))).toClm y‖))
    = ‖(stepApprox E f m) y - (stepApprox E f n) y‖ *
      ‖(stepApprox E f m) y - (stepApprox E f n) y‖ := by
  have hrefine := stepApprox_stepFun_eq E f n m N hnN hnm y hy
  have hdiff : (stepApprox E f m) y - (stepApprox E f n) y =
      (stepApprox E (f - stepFun f n) m) y := by
    rw [← hrefine, ← ContinuousLinearMap.sub_apply, stepApprox_sub]
  rw [hdiff]
  have hbridge : ∀ (k : ℕ),
      (let ik := (-(m : ℤ) * (2 : ℤ)^m + k : ℤ)
       let val := (ik : ℝ) / (2 : ℝ)^m
       ‖f val - stepFun f n val‖^2 *
        (‖(E.proj (Ico val (val + 1/(2 : ℝ)^m))).toClm y‖ *
         ‖(E.proj (Ico val (val + 1/(2 : ℝ)^m))).toClm y‖))
      =
      (let ik := (-(m : ℤ) * (2 : ℤ)^m + k : ℤ)
       let val := (ik : ℝ) / (2 : ℝ)^m
       ‖(f - stepFun f n) val‖^2 *
        (‖(E.proj (Ico val (val + 1/(2 : ℝ)^m))).toClm y‖ *
         ‖(E.proj (Ico val (val + 1/(2 : ℝ)^m))).toClm y‖)) := by
    intro k; simp [Pi.sub_apply]
  simp_rw [hbridge]
  exact (weighted_sum_eq_norm_sq E (f - stepFun f n) m y).symm

section WeightedStepFunRefutation

private def dSeq : ℕ → ℤ
  | 0 => 0
  | k + 1 => 4 * dSeq k + 1

private lemma three_mul_dSeq (k : ℕ) : 3 * dSeq k = 4 ^ k - 1 := by
  induction k with
  | zero => simp [dSeq]
  | succ k ih =>
      calc 3 * dSeq (k + 1) = 4 * (3 * dSeq k) + 3 := by rw [dSeq]; ring
        _ = 4 * (4 ^ k - 1) + 3 := by rw [ih]
        _ = 4 ^ (k + 1) - 1 := by ring

private lemma dSeq_nonneg (k : ℕ) : 0 ≤ dSeq k := by
  induction k with
  | zero => simp [dSeq]
  | succ k ih => rw [dSeq]; linarith

private lemma floor_two_pow_third (k : ℕ) : ⌊(2 : ℝ) ^ (2 * k) / 3⌋ = dSeq k := by
  have h4 : ((2 : ℝ) ^ (2 * k)) = ((4 : ℝ) ^ k) := by
    rw [pow_mul]; norm_num
  have h3 : (3 : ℝ) * (dSeq k : ℝ) = (4 : ℝ) ^ k - 1 := by
    have := three_mul_dSeq k
    have hcast : ((3 * dSeq k : ℤ) : ℝ) = ((4 ^ k - 1 : ℤ) : ℝ) := by
      exact_mod_cast congrArg (fun z : ℤ => (z : ℝ)) this
    push_cast at hcast
    linarith
  rw [Int.floor_eq_iff]
  constructor
  · rw [h4]
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 3)]
    linarith
  · rw [h4]
    rw [div_lt_iff₀ (by norm_num : (0 : ℝ) < 3)]
    linarith

private noncomputable def tv (k : ℕ) : ℝ := (dSeq k : ℝ) / (2 : ℝ) ^ (2 * k)

private lemma two_pow_pos (n : ℕ) : (0 : ℝ) < (2 : ℝ) ^ n := pow_pos two_pos n

private lemma tv_le_third (k : ℕ) : tv k ≤ 1 / 3 := by
  have hfl := floor_two_pow_third k
  have h := Int.floor_le ((2 : ℝ) ^ (2 * k) / 3)
  rw [hfl] at h
  unfold tv
  rw [div_le_iff₀ (two_pow_pos (2 * k))]
  calc (dSeq k : ℝ) ≤ (2 : ℝ) ^ (2 * k) / 3 := h
    _ = 1 / 3 * (2 : ℝ) ^ (2 * k) := by ring

private lemma third_lt_tv_add (k : ℕ) : 1 / 3 < tv k + 1 / (2 : ℝ) ^ (2 * k) := by
  have hfl := floor_two_pow_third k
  have h := Int.lt_floor_add_one ((2 : ℝ) ^ (2 * k) / 3)
  rw [hfl] at h
  have h2k := two_pow_pos (2 * k)
  unfold tv
  have hsum : (dSeq k : ℝ) / (2 : ℝ) ^ (2 * k) + 1 / (2 : ℝ) ^ (2 * k)
      = ((dSeq k : ℝ) + 1) / (2 : ℝ) ^ (2 * k) := by
    field_simp
  rw [hsum, lt_div_iff₀ h2k]
  calc 1 / 3 * (2 : ℝ) ^ (2 * k) = (2 : ℝ) ^ (2 * k) / 3 := by ring
    _ < (dSeq k : ℝ) + 1 := h

private lemma tv_succ (k : ℕ) : tv (k + 1) = tv k + 1 / (2 : ℝ) ^ (2 * (k + 1)) := by
  unfold tv
  rw [show dSeq (k + 1) = 4 * dSeq k + 1 from rfl]
  have h1 : (2 : ℝ) ^ (2 * (k + 1)) = 4 * (2 : ℝ) ^ (2 * k) := by
    rw [show 2 * (k + 1) = 2 * k + 2 by ring, pow_add]; ring
  rw [h1]
  push_cast
  field_simp

private lemma tv_strictMono : StrictMono tv := by
  apply strictMono_nat_of_lt_succ
  intro k
  rw [tv_succ]
  have := two_pow_pos (2 * (k + 1))
  have : (0 : ℝ) < 1 / (2 : ℝ) ^ (2 * (k + 1)) := by positivity
  linarith

private lemma third_mem_cell (k : ℕ) :
    (1 : ℝ) / 3 ∈ Ico (tv k) (tv k + 1 / (2 : ℝ) ^ (2 * k)) :=
  ⟨tv_le_third k, third_lt_tv_add k⟩

private lemma floor_tv_mul (a b : ℕ) (hab : a ≤ b) :
    ⌊tv b * (2 : ℝ) ^ (2 * a)⌋ = dSeq a := by
  have h2a := two_pow_pos (2 * a)
  rw [Int.floor_eq_iff]
  constructor
  ·
    have hmono : tv a ≤ tv b := tv_strictMono.monotone hab
    have h1 : tv a * (2 : ℝ) ^ (2 * a) ≤ tv b * (2 : ℝ) ^ (2 * a) :=
      mul_le_mul_of_nonneg_right hmono h2a.le
    have h2 : tv a * (2 : ℝ) ^ (2 * a) = (dSeq a : ℝ) := by
      unfold tv
      field_simp
    linarith
  ·
    have hub : tv b ≤ 1 / 3 := tv_le_third b
    have hlb := third_lt_tv_add a
    have hchain : tv b < tv a + 1 / (2 : ℝ) ^ (2 * a) := lt_of_le_of_lt hub hlb
    have h1 : tv b * (2 : ℝ) ^ (2 * a)
        < (tv a + 1 / (2 : ℝ) ^ (2 * a)) * (2 : ℝ) ^ (2 * a) :=
      mul_lt_mul_of_pos_right hchain h2a
    have h2 : (tv a + 1 / (2 : ℝ) ^ (2 * a)) * (2 : ℝ) ^ (2 * a)
        = (dSeq a : ℝ) + 1 := by
      unfold tv
      field_simp
    linarith

private def refutationSet : Set ℝ := Set.range (fun i : ℕ => tv (2 * i + 1))

private noncomputable def refutationSymbol : ℝ → ℂ :=
  refutationSet.indicator (fun _ => (1 : ℂ))

private lemma refutationSymbol_odd (i : ℕ) :
    refutationSymbol (tv (2 * i + 1)) = 1 :=
  Set.indicator_of_mem (Set.mem_range_self i) _

private lemma refutationSymbol_even (k : ℕ) :
    refutationSymbol (tv (2 * k)) = 0 := by
  apply Set.indicator_of_notMem
  rintro ⟨i, hi⟩
  have := tv_strictMono.injective hi
  omega

private lemma refutationSymbol_norm_le (t : ℝ) : ‖refutationSymbol t‖ ≤ 1 := by
  unfold refutationSymbol
  by_cases ht : t ∈ refutationSet
  · rw [Set.indicator_of_mem ht]; simp
  · rw [Set.indicator_of_notMem ht]; simp

private lemma refutationSymbol_measurable : Measurable refutationSymbol :=
  measurable_const.indicator
    ((Set.countable_range _).measurableSet)

open Classical in
private noncomputable def diracPVM (θ : ℝ) : ProjectionValuedMeasure ℂ where
  proj S := if θ ∈ S then OrthogonalProjection.id else OrthogonalProjection.zero
  proj_empty := if_neg (Set.notMem_empty θ)
  proj_univ := if_pos (Set.mem_univ θ)
  proj_inter S T := by
    by_cases hS : θ ∈ S <;> by_cases hT : θ ∈ T <;>
      simp [Set.mem_inter_iff, hS, hT, OrthogonalProjection.id,
        OrthogonalProjection.zero, ContinuousLinearMap.comp_zero,
        ContinuousLinearMap.zero_comp]
  proj_iUnion_disjoint f hdisj x := by
    by_cases hU : θ ∈ ⋃ i, f i
    · obtain ⟨i₀, hi₀⟩ := Set.mem_iUnion.mp hU
      rw [if_pos hU]
      have hterm : ∀ i : ℕ,
          ((if θ ∈ f i then OrthogonalProjection.id
            else OrthogonalProjection.zero (H := ℂ)).toClm x)
            = if i = i₀ then x else 0 := by
        intro i
        by_cases hii : i = i₀
        · subst hii
          rw [if_pos hi₀, if_pos rfl]
          rfl
        · have hnot : θ ∉ f i := by
            intro hmem
            exact Set.disjoint_left.mp (hdisj hii) hmem hi₀
          rw [if_neg hnot, if_neg hii]
          rfl
      apply tendsto_atTop_of_eventually_const (i₀ := i₀ + 1)
      intro n hn
      calc (Finset.range n).sum (fun i =>
              (if θ ∈ f i then OrthogonalProjection.id
               else OrthogonalProjection.zero (H := ℂ)).toClm x)
          = (Finset.range n).sum (fun i => if i = i₀ then x else 0) :=
            Finset.sum_congr rfl (fun i _ => hterm i)
        _ = x := by
            rw [Finset.sum_ite_eq' (Finset.range n) i₀ (fun _ => x)]
            rw [if_pos (Finset.mem_range.mpr (by omega))]
    · rw [if_neg hU]
      have hall : ∀ i : ℕ, θ ∉ f i := fun i hmem =>
        hU (Set.mem_iUnion.mpr ⟨i, hmem⟩)
      have : ∀ n, (Finset.range n).sum (fun i =>
          (if θ ∈ f i then OrthogonalProjection.id
           else OrthogonalProjection.zero (H := ℂ)).toClm x) = 0 := by
        intro n
        apply Finset.sum_eq_zero
        intro i _
        rw [if_neg (hall i)]
        rfl
      simp only [this]
      have hz : (OrthogonalProjection.zero (H := ℂ)).toClm x = 0 := rfl
      rw [hz]
      exact tendsto_const_nhds

private lemma diracPVM_proj_mem {θ : ℝ} {S : Set ℝ} (h : θ ∈ S) (x : ℂ) :
    ((diracPVM θ).proj S).toClm x = x := by
  unfold diracPVM
  simp only [if_pos h]
  rfl

private lemma diracPVM_proj_not_mem {θ : ℝ} {S : Set ℝ} (h : θ ∉ S) (x : ℂ) :
    ((diracPVM θ).proj S).toClm x = 0 := by
  unfold diracPVM
  simp only [if_neg h]
  rfl

theorem weighted_stepFun_L2_convergence_refuted
    (h : ∀ (E : ProjectionValuedMeasure ℂ)
      (f : ℝ → ℂ) (C : ℝ), 0 ≤ C →
      (∀ t, ‖f t‖ ≤ C) → Measurable f →
      ∀ (N : ℕ) (y : ℂ), y = (E.proj (Ico (-(N : ℝ)) N)).toClm y →
      ∀ ε > 0, ∃ K : ℕ, ∀ n ≥ K, ∀ m ≥ n, N ≤ n →
      Finset.sum (Finset.range (2 * m * 2^m)) (fun k =>
        let ik := (-(m : ℤ) * (2 : ℤ)^m + k : ℤ)
        let val := (ik : ℝ) / (2 : ℝ)^m
        ‖f val - stepFun f n val‖^2 *
         (‖(E.proj (Ico val (val + 1/(2 : ℝ)^m))).toClm y‖ *
          ‖(E.proj (Ico val (val + 1/(2 : ℝ)^m))).toClm y‖))
        < ε) : False := by
  have hmem13 : (1 : ℝ) / 3 ∈ Ico (-((1 : ℕ) : ℝ)) ((1 : ℕ) : ℝ) := by
    constructor <;> norm_num
  have hy : (1 : ℂ)
      = ((diracPVM (1/3)).proj (Ico (-((1 : ℕ) : ℝ)) ((1 : ℕ) : ℝ))).toClm 1 :=
    (diracPVM_proj_mem hmem13 1).symm
  obtain ⟨K, hK⟩ := h (diracPVM (1/3)) refutationSymbol 1 zero_le_one
    refutationSymbol_norm_le refutationSymbol_measurable 1 1 hy
    (1/2) (by norm_num)
  set i : ℕ := K + 1 with hi_def
  set n : ℕ := 4 * i with hn_def
  set m : ℕ := 4 * i + 2 with hm_def
  have hj : m = 2 * (2 * i + 1) := by omega
  have hna : n = 2 * (2 * i) := by omega
  have hsum := hK n (by omega) m (by omega) (by omega)
  set k₀ : ℕ := m * 2 ^ m + (dSeq (2 * i + 1)).toNat with hk₀_def
  have hd_nonneg := dSeq_nonneg (2 * i + 1)
  have hd_cast : ((dSeq (2 * i + 1)).toNat : ℤ) = dSeq (2 * i + 1) :=
    Int.toNat_of_nonneg hd_nonneg
  have hd_lt : dSeq (2 * i + 1) < 2 ^ m := by
    have h3 := three_mul_dSeq (2 * i + 1)
    have h4 : (4 : ℤ) ^ (2 * i + 1) = 2 ^ m := by
      rw [hj, pow_mul]; norm_num
    nlinarith [pow_pos (by norm_num : (0 : ℤ) < 4) (2 * i + 1)]
  have htn : (dSeq (2 * i + 1)).toNat < 2 ^ m := by
    have h1 : ((dSeq (2 * i + 1)).toNat : ℤ) < (2 : ℤ) ^ m := by
      rw [hd_cast]; exact hd_lt
    exact_mod_cast h1
  have hk₀_range : k₀ ∈ Finset.range (2 * m * 2 ^ m) := by
    rw [Finset.mem_range, hk₀_def]
    have h2 : (2 : ℕ) ^ m ≤ m * 2 ^ m :=
      Nat.le_mul_of_pos_left _ (by omega : 0 < m)
    calc m * 2 ^ m + (dSeq (2 * i + 1)).toNat
        < m * 2 ^ m + 2 ^ m := Nat.add_lt_add_left htn _
      _ ≤ m * 2 ^ m + m * 2 ^ m := Nat.add_le_add_left h2 _
      _ = 2 * m * 2 ^ m := by ring
  set gp : ℕ → ℝ :=
    fun k => (((-(m : ℤ) * (2 : ℤ) ^ m + k : ℤ)) : ℝ) / (2 : ℝ) ^ m with hgp_def
  set term : ℕ → ℝ := fun k =>
    ‖refutationSymbol (gp k) - stepFun refutationSymbol n (gp k)‖ ^ 2 *
     (‖((diracPVM (1/3)).proj (Ico (gp k) (gp k + 1 / (2 : ℝ) ^ m))).toClm 1‖ *
      ‖((diracPVM (1/3)).proj (Ico (gp k) (gp k + 1 / (2 : ℝ) ^ m))).toClm 1‖)
    with hterm_def
  have hsum' : (Finset.range (2 * m * 2 ^ m)).sum term < 1 / 2 := hsum
  have hgp_k₀ : gp k₀ = tv (2 * i + 1) := by
    rw [hgp_def]
    have hik : (-(m : ℤ) * (2 : ℤ) ^ m + (k₀ : ℤ) : ℤ) = dSeq (2 * i + 1) := by
      rw [hk₀_def]
      push_cast [hd_cast]
      ring
    simp only
    rw [hik]
    unfold tv
    rw [hj]
  have hterm_ne : ∀ k ∈ Finset.range (2 * m * 2 ^ m), k ≠ k₀ → term k = 0 := by
    intro k _ hkne
    rw [hterm_def]
    simp only
    have h2m := two_pow_pos m
    have hnot : (1 : ℝ) / 3 ∉ Ico (gp k) (gp k + 1 / (2 : ℝ) ^ m) := by
      intro hmem
      rw [hgp_def] at hmem
      simp only at hmem
      set ik : ℤ := (-(m : ℤ) * (2 : ℤ) ^ m + k : ℤ) with hik_def
      have hfloor : ⌊(2 : ℝ) ^ m / 3⌋ = ik := by
        have hup : (ik : ℝ) ≤ 1 / 3 * (2 : ℝ) ^ m := by
          have h1 := hmem.1
          rw [div_le_iff₀ h2m] at h1
          linarith
        have hdown : 1 / 3 * (2 : ℝ) ^ m < (ik : ℝ) + 1 := by
          have h2 := hmem.2
          have hsum2 : (ik : ℝ) / (2 : ℝ) ^ m + 1 / (2 : ℝ) ^ m
              = ((ik : ℝ) + 1) / (2 : ℝ) ^ m := by
            field_simp
          rw [hsum2, lt_div_iff₀ h2m] at h2
          linarith
        rw [Int.floor_eq_iff]
        constructor
        · calc (ik : ℝ) ≤ 1 / 3 * (2 : ℝ) ^ m := hup
            _ = (2 : ℝ) ^ m / 3 := by ring
        · push_cast
          calc (2 : ℝ) ^ m / 3 = 1 / 3 * (2 : ℝ) ^ m := by ring
            _ < (ik : ℝ) + 1 := hdown
      have hfl2 : ⌊(2 : ℝ) ^ m / 3⌋ = dSeq (2 * i + 1) := by
        rw [hj]
        exact floor_two_pow_third (2 * i + 1)
      have hik_eq : ik = dSeq (2 * i + 1) := by rw [← hfloor, hfl2]
      apply hkne
      have hkz : (k : ℤ) = (k₀ : ℤ) := by
        have : (-(m : ℤ) * (2 : ℤ) ^ m + (k : ℤ) : ℤ) = dSeq (2 * i + 1) := by
          rw [← hik_def]; exact hik_eq
        rw [hk₀_def]
        push_cast [hd_cast]
        linarith [this]
      exact_mod_cast hkz
    rw [diracPVM_proj_not_mem hnot 1]
    simp
  have hterm_k₀ : term k₀ = 1 := by
    rw [hterm_def]
    simp only
    rw [hgp_k₀]
    have hcell : (1 : ℝ) / 3 ∈ Ico (tv (2 * i + 1))
        (tv (2 * i + 1) + 1 / (2 : ℝ) ^ m) := by
      rw [hj]
      exact third_mem_cell (2 * i + 1)
    rw [diracPVM_proj_mem hcell 1]
    have hstep : stepFun refutationSymbol n (tv (2 * i + 1))
        = refutationSymbol (tv (2 * i)) := by
      unfold stepFun
      congr 1
      have hfl : ⌊tv (2 * i + 1) * (2 : ℝ) ^ n⌋ = dSeq (2 * i) := by
        rw [hna]
        exact floor_tv_mul (2 * i) (2 * i + 1) (by omega)
      rw [hfl]
      unfold tv
      rw [hna]
    rw [hstep, refutationSymbol_odd, refutationSymbol_even]
    simp
  have hone : (Finset.range (2 * m * 2 ^ m)).sum term = 1 :=
    (Finset.sum_eq_single k₀ hterm_ne
      (fun habs => absurd hk₀_range habs)).trans hterm_k₀
  rw [hone] at hsum'
  norm_num at hsum'

assert_no_sorry weighted_stepFun_L2_convergence_refuted
assert_pure_kernel weighted_stepFun_L2_convergence_refuted

assert_pure_kernel offDiagIntegral_add_right_of_bounded
assert_pure_kernel offDiagIntegral_add_left_of_bounded
assert_pure_kernel norm_offDiagIntegral_le
assert_pure_kernel offDiagIntegral_I_smul_right
assert_pure_kernel scalarPVMMeasure_hexagon
assert_pure_kernel offDiagIntegral_smul_right_of_bounded
assert_pure_kernel offDiagIntegral_conj_smul_left
assert_pure_kernel norm_offDiagIntegral_le_mul

theorem weighted_stepFun_L2_convergence_general_yields_false
    (h : ∀ (H' : Type) [NormedAddCommGroup H'] [InnerProductSpace ℂ H']
      [CompleteSpace H'] (E : ProjectionValuedMeasure H')
      (f : ℝ → ℂ) (C : ℝ), 0 ≤ C →
      (∀ t, ‖f t‖ ≤ C) → Measurable f →
      ∀ (N : ℕ) (y : H'), y = (E.proj (Ico (-(N : ℝ)) N)).toClm y →
      ∀ ε > 0, ∃ K : ℕ, ∀ n ≥ K, ∀ m ≥ n, N ≤ n →
      Finset.sum (Finset.range (2 * m * 2^m)) (fun k =>
        let ik := (-(m : ℤ) * (2 : ℤ)^m + k : ℤ)
        let val := (ik : ℝ) / (2 : ℝ)^m
        ‖f val - stepFun f n val‖^2 *
         (‖(E.proj (Ico val (val + 1/(2 : ℝ)^m))).toClm y‖ *
          ‖(E.proj (Ico val (val + 1/(2 : ℝ)^m))).toClm y‖))
        < ε) : False :=
  weighted_stepFun_L2_convergence_refuted
    (fun E f C hC hf hf_meas N y hy => h ℂ E f C hC hf hf_meas N y hy)

assert_no_sorry weighted_stepFun_L2_convergence_general_yields_false
assert_pure_kernel weighted_stepFun_L2_convergence_general_yields_false

private lemma dSeq_toNat_lt (k : ℕ) : (dSeq k).toNat < 2 ^ (2 * k) := by
  have hd_cast : ((dSeq k).toNat : ℤ) = dSeq k :=
    Int.toNat_of_nonneg (dSeq_nonneg k)
  have hd_lt : dSeq k < 2 ^ (2 * k) := by
    have h3 := three_mul_dSeq k
    have h4 : (4 : ℤ) ^ k = 2 ^ (2 * k) := by rw [pow_mul]; norm_num
    nlinarith [pow_pos (by norm_num : (0 : ℤ) < 4) k]
  have h1 : ((dSeq k).toNat : ℤ) < (2 : ℤ) ^ (2 * k) := by
    rw [hd_cast]; exact_mod_cast hd_lt
  exact_mod_cast h1

private lemma stepApprox_diracPVM_third (f : ℝ → ℂ) (k : ℕ) (hk : 1 ≤ k) :
    (stepApprox (diracPVM (1 / 3)) f (2 * k)) 1 = f (tv k) := by
  have h2m : (0 : ℝ) < (2 : ℝ) ^ (2 * k) := two_pow_pos (2 * k)
  have hd_cast : ((dSeq k).toNat : ℤ) = dSeq k :=
    Int.toNat_of_nonneg (dSeq_nonneg k)
  have htn := dSeq_toNat_lt k
  set k₀ : ℕ := 2 * k * 2 ^ (2 * k) + (dSeq k).toNat with hk₀
  have hk₀_range : k₀ ∈ Finset.range (2 * (2 * k) * 2 ^ (2 * k)) := by
    rw [Finset.mem_range, hk₀]
    have h2 : (2 : ℕ) ^ (2 * k) ≤ 2 * k * 2 ^ (2 * k) :=
      Nat.le_mul_of_pos_left _ (by omega : 0 < 2 * k)
    calc 2 * k * 2 ^ (2 * k) + (dSeq k).toNat
        < 2 * k * 2 ^ (2 * k) + 2 ^ (2 * k) := Nat.add_lt_add_left htn _
      _ ≤ 2 * k * 2 ^ (2 * k) + 2 * k * 2 ^ (2 * k) := Nat.add_le_add_left h2 _
      _ = 2 * (2 * k) * 2 ^ (2 * k) := by ring
  have hZ : (((2 : ℕ) ^ (2 * k) : ℕ) : ℤ) = (2 : ℤ) ^ (2 * k) := by push_cast; ring
  have hgp_k₀ : ((-((2 * k : ℕ) : ℤ) * (2 : ℤ) ^ (2 * k) + (k₀ : ℤ) : ℤ) : ℝ)
      / (2 : ℝ) ^ (2 * k) = tv k := by
    have hik : (-((2 * k : ℕ) : ℤ) * (2 : ℤ) ^ (2 * k) + (k₀ : ℤ) : ℤ) = dSeq k := by
      rw [hk₀]; push_cast [hd_cast]; ring
    rw [hik, tv]
  have hoff : ∀ j : ℕ, j ≠ k₀ →
      (1 : ℝ) / 3 ∉ Ico
        (((-((2 * k : ℕ) : ℤ) * (2 : ℤ) ^ (2 * k) + (j : ℤ) : ℤ) : ℝ) / (2 : ℝ) ^ (2 * k))
        (((-((2 * k : ℕ) : ℤ) * (2 : ℤ) ^ (2 * k) + (j : ℤ) : ℤ) : ℝ) / (2 : ℝ) ^ (2 * k)
          + 1 / (2 : ℝ) ^ (2 * k)) := by
    intro j hjne hmem
    set ij : ℤ := (-((2 * k : ℕ) : ℤ) * (2 : ℤ) ^ (2 * k) + (j : ℤ) : ℤ) with hij
    have hfloor : ⌊(2 : ℝ) ^ (2 * k) / 3⌋ = ij := by
      have hup : (ij : ℝ) ≤ 1 / 3 * (2 : ℝ) ^ (2 * k) := by
        have h1 := hmem.1
        rw [div_le_iff₀ h2m] at h1
        linarith
      have hdown : 1 / 3 * (2 : ℝ) ^ (2 * k) < (ij : ℝ) + 1 := by
        have h2 := hmem.2
        have hsum2 : (ij : ℝ) / (2 : ℝ) ^ (2 * k) + 1 / (2 : ℝ) ^ (2 * k)
            = ((ij : ℝ) + 1) / (2 : ℝ) ^ (2 * k) := by field_simp
        rw [hsum2, lt_div_iff₀ h2m] at h2
        linarith
      rw [Int.floor_eq_iff]
      refine ⟨?_, ?_⟩
      · calc (ij : ℝ) ≤ 1 / 3 * (2 : ℝ) ^ (2 * k) := hup
          _ = (2 : ℝ) ^ (2 * k) / 3 := by ring
      · push_cast
        calc (2 : ℝ) ^ (2 * k) / 3 = 1 / 3 * (2 : ℝ) ^ (2 * k) := by ring
          _ < (ij : ℝ) + 1 := hdown
    have hij_eq : ij = dSeq k := by
      rw [← hfloor, floor_two_pow_third k]
    apply hjne
    have hjz : (j : ℤ) = (k₀ : ℤ) := by
      have hthis : (-((2 * k : ℕ) : ℤ) * (2 : ℤ) ^ (2 * k) + (j : ℤ)) = dSeq k := by
        rw [← hij]; exact hij_eq
      rw [hk₀]
      push_cast [hd_cast] at hthis ⊢
      linarith
    exact_mod_cast hjz
  have hN : (((2 : ℕ) ^ (2 * k) : ℕ) : ℝ) = (2 : ℝ) ^ (2 * k) := by push_cast; ring
  simp only [stepApprox, ContinuousLinearMap.coe_sum', Finset.sum_apply,
    ContinuousLinearMap.coe_smul', Pi.smul_apply, hZ, hN]
  rw [Finset.sum_eq_single k₀]
  · rw [hgp_k₀, diracPVM_proj_mem (third_mem_cell k) 1, smul_eq_mul, mul_one]
  · intro j _ hjne
    rw [diracPVM_proj_not_mem (hoff j hjne) 1, smul_zero]
  · intro habs; exact absurd hk₀_range habs

private lemma no_limit_at_refutationSymbol
    (h : ∃ l : ℂ, Filter.Tendsto
      (fun n => (stepApprox (diracPVM (1 / 3)) refutationSymbol n) (1 : ℂ))
      Filter.atTop (nhds l)) :
    False := by
  obtain ⟨l, hl⟩ := h
  have hEven : ∀ i : ℕ,
      (stepApprox (diracPVM (1 / 3)) refutationSymbol (2 * (2 * (i + 1)))) 1 = 0 := by
    intro i
    rw [stepApprox_diracPVM_third _ (2 * (i + 1)) (by omega),
      refutationSymbol_even (i + 1)]
  have hOdd : ∀ i : ℕ,
      (stepApprox (diracPVM (1 / 3)) refutationSymbol (2 * (2 * (i + 1) + 1))) 1 = 1 := by
    intro i
    rw [stepApprox_diracPVM_third _ (2 * (i + 1) + 1) (by omega),
      refutationSymbol_odd (i + 1)]
  have hto₁ : Filter.Tendsto (fun i : ℕ => 2 * (2 * (i + 1))) Filter.atTop
      Filter.atTop :=
    Filter.tendsto_atTop_atTop.mpr (fun c => ⟨c, fun a ha => by omega⟩)
  have hto₂ : Filter.Tendsto (fun i : ℕ => 2 * (2 * (i + 1) + 1)) Filter.atTop
      Filter.atTop :=
    Filter.tendsto_atTop_atTop.mpr (fun c => ⟨c, fun a ha => by omega⟩)
  have h0 := hl.comp hto₁
  have h1 := hl.comp hto₂
  rw [show ((fun n => (stepApprox (diracPVM (1 / 3)) refutationSymbol n) 1) ∘
      fun i : ℕ => 2 * (2 * (i + 1))) = fun _ : ℕ => (0 : ℂ) from funext hEven] at h0
  rw [show ((fun n => (stepApprox (diracPVM (1 / 3)) refutationSymbol n) 1) ∘
      fun i : ℕ => 2 * (2 * (i + 1) + 1)) = fun _ : ℕ => (1 : ℂ) from funext hOdd] at h1
  have hl0 : l = 0 := tendsto_nhds_unique h0 tendsto_const_nhds
  have hl1 : l = 1 := tendsto_nhds_unique h1 tendsto_const_nhds
  rw [hl0] at hl1
  exact zero_ne_one hl1

theorem stepApprox_convergence_refuted
    (h : ∀ (E : ProjectionValuedMeasure ℂ) (f : ℝ → ℂ),
      (∃ C : ℝ, ∀ t : ℝ, ‖f t‖ ≤ C) → Measurable f →
      ∀ x : ℂ, ∃ l : ℂ, Filter.Tendsto
        (fun n => (stepApprox E f n) x) Filter.atTop (nhds l)) :
    False :=
  no_limit_at_refutationSymbol
    (h (diracPVM (1 / 3)) refutationSymbol ⟨1, refutationSymbol_norm_le⟩
      refutationSymbol_measurable 1)

open Classical in
private noncomputable def truncationWitness : ℝ → ℂ :=
  fun t => if t ∈ refutationSet then 1 else 2

private lemma truncationWitness_measurable : Measurable truncationWitness := by
  classical
  exact Measurable.ite ((Set.countable_range _).measurableSet)
    measurable_const measurable_const

private lemma truncationWitness_norm_le (t : ℝ) : ‖truncationWitness t‖ ≤ 2 := by
  classical
  rw [truncationWitness]
  split_ifs <;> simp

private lemma tfc_truncationWitness :
    (fun t => if ‖truncationWitness t‖ ≤ (1 : ℝ) then truncationWitness t else 0)
      = refutationSymbol := by
  classical
  funext t
  rw [truncationWitness, refutationSymbol]
  by_cases ht : t ∈ refutationSet
  · rw [Set.indicator_of_mem ht]
    simp [ht]
  · rw [Set.indicator_of_notMem ht]
    have : ¬ ‖(2 : ℂ)‖ ≤ (1 : ℝ) := by norm_num
    simp [ht, this]

theorem stepApprox_convergence_at_truncations_refuted
    (h : ∀ (E : ProjectionValuedMeasure ℂ) (g : ℝ → ℂ) (m : ℕ),
      (∃ C : ℝ, ∀ t : ℝ, ‖g t‖ ≤ C) → Measurable g →
      ∀ x : ℂ, ∃ l : ℂ, Filter.Tendsto
        (fun n => (stepApprox E
          (fun t => if ‖g t‖ ≤ (m : ℝ) then g t else 0) n) x)
        Filter.atTop (nhds l)) :
    False := by
  refine no_limit_at_refutationSymbol ?_
  have hx := h (diracPVM (1 / 3)) truncationWitness 1
    ⟨2, truncationWitness_norm_le⟩ truncationWitness_measurable 1
  simp only [Nat.cast_one] at hx
  rwa [tfc_truncationWitness] at hx

assert_no_sorry stepApprox_convergence_refuted
assert_pure_kernel stepApprox_convergence_refuted
assert_no_sorry stepApprox_convergence_at_truncations_refuted
assert_pure_kernel stepApprox_convergence_at_truncations_refuted

private noncomputable def thirdCell (n : ℕ) : ℤ := ⌊(2 : ℝ) ^ n / 3⌋

private lemma thirdCell_nonneg (n : ℕ) : 0 ≤ thirdCell n := by
  rw [thirdCell]
  exact Int.floor_nonneg.mpr (by positivity)

private lemma thirdCell_lt (n : ℕ) : thirdCell n < 2 ^ n := by
  rw [thirdCell]
  have h2 : (0 : ℝ) < (2 : ℝ) ^ n := two_pow_pos n
  refine Int.floor_lt.mpr ?_
  push_cast
  linarith

private lemma third_mem_thirdCell (n : ℕ) :
    (1 : ℝ) / 3 ∈ Ico ((thirdCell n : ℝ) / (2 : ℝ) ^ n)
      ((thirdCell n : ℝ) / (2 : ℝ) ^ n + 1 / (2 : ℝ) ^ n) := by
  have h2 : (0 : ℝ) < (2 : ℝ) ^ n := two_pow_pos n
  rw [thirdCell]
  constructor
  · have h := Int.floor_le ((2 : ℝ) ^ n / 3)
    rw [div_le_div_iff₀ h2 (by norm_num : (0:ℝ) < 3)]
    linarith
  · have h := Int.lt_floor_add_one ((2 : ℝ) ^ n / 3)
    have hsum : (⌊(2:ℝ)^n/3⌋ : ℝ) / (2:ℝ)^n + 1 / (2:ℝ)^n
        = ((⌊(2:ℝ)^n/3⌋ : ℝ) + 1) / (2:ℝ)^n := by field_simp
    rw [hsum, lt_div_iff₀ h2]
    linarith

private lemma thirdCell_ne_third (n : ℕ) :
    (thirdCell n : ℝ) / (2 : ℝ) ^ n ≠ 1 / 3 := by
  intro heq
  have h2 : (0 : ℝ) < (2 : ℝ) ^ n := two_pow_pos n
  have h3 : (3 : ℝ) * (thirdCell n : ℝ) = (2 : ℝ) ^ n := by
    field_simp at heq
    linarith
  have hz : (3 : ℤ) * thirdCell n = 2 ^ n := by
    have : ((3 * thirdCell n : ℤ) : ℝ) = ((2 ^ n : ℤ) : ℝ) := by push_cast; linarith
    exact_mod_cast this
  set m : ℕ := (thirdCell n).toNat with hm
  have hmc : ((m : ℤ)) = thirdCell n := Int.toNat_of_nonneg (thirdCell_nonneg n)
  have hnat : 3 * m = 2 ^ n := by
    have : ((3 * m : ℕ) : ℤ) = ((2 ^ n : ℕ) : ℤ) := by push_cast [hmc]; exact hz
    exact_mod_cast this
  have hdvd : 3 ∣ 2 ^ n := ⟨m, hnat.symm⟩
  have h32 := (Nat.Prime.dvd_of_dvd_pow Nat.prime_three hdvd)
  exact absurd h32 (by decide)

private lemma stepApprox_diracPVM_cell (f : ℝ → ℂ) (n : ℕ) (hn : 1 ≤ n) :
    (stepApprox (diracPVM (1 / 3)) f n) 1 = f ((thirdCell n : ℝ) / (2 : ℝ) ^ n) := by
  have h2m : (0 : ℝ) < (2 : ℝ) ^ n := two_pow_pos n
  have hFnn := thirdCell_nonneg n
  have hd_cast : (((thirdCell n).toNat : ℕ) : ℤ) = thirdCell n :=
    Int.toNat_of_nonneg hFnn
  have htn : (thirdCell n).toNat < 2 ^ n := by
    have h1 : (((thirdCell n).toNat : ℕ) : ℤ) < (2 : ℤ) ^ n := by
      rw [hd_cast]; exact_mod_cast thirdCell_lt n
    exact_mod_cast h1
  set k₀ : ℕ := n * 2 ^ n + (thirdCell n).toNat with hk₀
  have hk₀_range : k₀ ∈ Finset.range (2 * n * 2 ^ n) := by
    rw [Finset.mem_range, hk₀]
    have h2 : (2 : ℕ) ^ n ≤ n * 2 ^ n := Nat.le_mul_of_pos_left _ (by omega : 0 < n)
    calc n * 2 ^ n + (thirdCell n).toNat
        < n * 2 ^ n + 2 ^ n := Nat.add_lt_add_left htn _
      _ ≤ n * 2 ^ n + n * 2 ^ n := Nat.add_le_add_left h2 _
      _ = 2 * n * 2 ^ n := by ring
  have hZ : (((2 : ℕ) ^ n : ℕ) : ℤ) = (2 : ℤ) ^ n := by push_cast; ring
  have hN : (((2 : ℕ) ^ n : ℕ) : ℝ) = (2 : ℝ) ^ n := by push_cast; ring
  have hgp_k₀ : ((-((n : ℕ) : ℤ) * (2 : ℤ) ^ n + (k₀ : ℤ) : ℤ) : ℝ) / (2 : ℝ) ^ n
      = (thirdCell n : ℝ) / (2 : ℝ) ^ n := by
    have hik : (-((n : ℕ) : ℤ) * (2 : ℤ) ^ n + (k₀ : ℤ) : ℤ) = thirdCell n := by
      rw [hk₀]; push_cast [hd_cast]; ring
    rw [hik]
  have hoff : ∀ j : ℕ, j ≠ k₀ →
      (1 : ℝ) / 3 ∉ Ico
        (((-((n : ℕ) : ℤ) * (2 : ℤ) ^ n + (j : ℤ) : ℤ) : ℝ) / (2 : ℝ) ^ n)
        (((-((n : ℕ) : ℤ) * (2 : ℤ) ^ n + (j : ℤ) : ℤ) : ℝ) / (2 : ℝ) ^ n
          + 1 / (2 : ℝ) ^ n) := by
    intro j hjne hmem
    set ij : ℤ := (-((n : ℕ) : ℤ) * (2 : ℤ) ^ n + (j : ℤ) : ℤ) with hij
    have hfloor : ⌊(2 : ℝ) ^ n / 3⌋ = ij := by
      have hup : (ij : ℝ) ≤ 1 / 3 * (2 : ℝ) ^ n := by
        have h1 := hmem.1
        rw [div_le_iff₀ h2m] at h1
        linarith
      have hdown : 1 / 3 * (2 : ℝ) ^ n < (ij : ℝ) + 1 := by
        have h2 := hmem.2
        have hsum2 : (ij : ℝ) / (2 : ℝ) ^ n + 1 / (2 : ℝ) ^ n
            = ((ij : ℝ) + 1) / (2 : ℝ) ^ n := by field_simp
        rw [hsum2, lt_div_iff₀ h2m] at h2
        linarith
      rw [Int.floor_eq_iff]
      refine ⟨?_, ?_⟩
      · calc (ij : ℝ) ≤ 1 / 3 * (2 : ℝ) ^ n := hup
          _ = (2 : ℝ) ^ n / 3 := by ring
      · push_cast
        calc (2 : ℝ) ^ n / 3 = 1 / 3 * (2 : ℝ) ^ n := by ring
          _ < (ij : ℝ) + 1 := hdown
    apply hjne
    have hjz : (j : ℤ) = (k₀ : ℤ) := by
      have hthis : ij = thirdCell n := by rw [thirdCell, hfloor]
      rw [hij] at hthis
      rw [hk₀]
      push_cast [hd_cast] at hthis ⊢
      linarith
    exact_mod_cast hjz
  simp only [stepApprox, ContinuousLinearMap.coe_sum', Finset.sum_apply,
    ContinuousLinearMap.coe_smul', Pi.smul_apply, hZ, hN]
  rw [Finset.sum_eq_single k₀]
  · rw [hgp_k₀, diracPVM_proj_mem (third_mem_thirdCell n) 1, smul_eq_mul, mul_one]
  · intro j _ hjne
    rw [diracPVM_proj_not_mem (hoff j hjne) 1, smul_zero]
  · intro habs; exact absurd hk₀_range habs

private noncomputable def atomWitness : ℝ → ℂ :=
  ({(1 : ℝ) / 3} : Set ℝ).indicator (fun _ => (1 : ℂ))

private lemma atomWitness_measurable : Measurable atomWitness :=
  measurable_const.indicator (measurableSet_singleton _)

private lemma atomWitness_norm_le (t : ℝ) : ‖atomWitness t‖ ≤ 1 := by
  rw [atomWitness]
  by_cases ht : t ∈ ({(1 : ℝ) / 3} : Set ℝ)
  · rw [Set.indicator_of_mem ht]; simp
  · rw [Set.indicator_of_notMem ht]; simp

private lemma stepApprox_atomWitness_eq_zero (n : ℕ) :
    (stepApprox (diracPVM (1 / 3)) atomWitness n) 1 = 0 := by
  rcases Nat.eq_zero_or_pos n with h | h
  · subst h; simp [stepApprox]
  · rw [stepApprox_diracPVM_cell atomWitness n h, atomWitness,
      Set.indicator_of_notMem]
    intro hmem
    exact thirdCell_ne_third n (by simpa using hmem)

theorem stepApprox_limit_ne_pvm_on_atom :
    Filter.Tendsto
        (fun n => (stepApprox (diracPVM (1 / 3)) atomWitness n) (1 : ℂ))
        Filter.atTop (nhds 0)
      ∧ ((diracPVM (1 / 3)).proj {(1 : ℝ) / 3}).toClm (1 : ℂ) = 1
      ∧ (0 : ℂ) ≠ 1 := by
  refine ⟨?_, ?_, zero_ne_one⟩
  · have : (fun n => (stepApprox (diracPVM (1 / 3)) atomWitness n) (1 : ℂ))
        = fun _ : ℕ => (0 : ℂ) := funext stepApprox_atomWitness_eq_zero
    rw [this]
    exact tendsto_const_nhds
  · exact diracPVM_proj_mem (Set.mem_singleton _) 1

private lemma thirdCell_tendsto :
    Filter.Tendsto (fun n : ℕ => (thirdCell n : ℝ) / (2 : ℝ) ^ n)
      Filter.atTop (nhds (1 / 3)) := by
  have hhalf : Filter.Tendsto (fun n : ℕ => (1 : ℝ) / (2 : ℝ) ^ n)
      Filter.atTop (nhds 0) := by
    have h := tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (1:ℝ)/2 < 1)
    refine h.congr (fun n => ?_)
    rw [div_pow, one_pow]
  have hlow : Filter.Tendsto (fun n : ℕ => 1 / 3 - (1 : ℝ) / (2 : ℝ) ^ n)
      Filter.atTop (nhds (1 / 3)) := by
    simpa using (tendsto_const_nhds (x := (1:ℝ)/3) (f := Filter.atTop (α := ℕ))).sub hhalf
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlow tendsto_const_nhds
    (fun n => ?_) (fun n => (third_mem_thirdCell n).1)
  have h := (third_mem_thirdCell n).2
  linarith

theorem stepApprox_tendsto_atom_of_continuous {f : ℝ → ℂ} (hf : Continuous f) :
    Filter.Tendsto (fun n => (stepApprox (diracPVM (1 / 3)) f n) (1 : ℂ))
      Filter.atTop (nhds (f (1 / 3))) := by
  have hcomp : Filter.Tendsto
      (fun n : ℕ => f ((thirdCell n : ℝ) / (2 : ℝ) ^ n))
      Filter.atTop (nhds (f (1 / 3))) :=
    (hf.tendsto (1 / 3)).comp thirdCell_tendsto
  refine hcomp.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  exact (stepApprox_diracPVM_cell f n hn).symm

assert_no_sorry stepApprox_tendsto_atom_of_continuous
assert_pure_kernel stepApprox_tendsto_atom_of_continuous

assert_no_sorry stepApprox_limit_ne_pvm_on_atom
assert_pure_kernel stepApprox_limit_ne_pvm_on_atom

end WeightedStepFunRefutation

theorem weighted_stepFun_L2_convergence_continuous
    (E : ProjectionValuedMeasure H)
    (f : ℝ → ℂ) (C : ℝ) (hC : 0 ≤ C)
    (hf : ∀ t, ‖f t‖ ≤ C) (hfc : Continuous f)
    (N : ℕ) (y : H)
    (hy : y = (E.proj (Ico (-(N : ℝ)) N)).toClm y) :
    ∀ ε > 0, ∃ K : ℕ, ∀ n ≥ K, ∀ m ≥ n, N ≤ n →
    Finset.sum (Finset.range (2 * m * 2^m)) (fun k =>
      let ik := (-(m : ℤ) * (2 : ℤ)^m + k : ℤ)
      let val := (ik : ℝ) / (2 : ℝ)^m
      ‖f val - stepFun f n val‖^2 *
       (‖(E.proj (Ico val (val + 1/(2 : ℝ)^m))).toClm y‖ *
        ‖(E.proj (Ico val (val + 1/(2 : ℝ)^m))).toClm y‖))
      < ε := by
  let _hC' := hC
  let _hf' := hf
  intro ε hε
  by_cases hy0 : y = 0
  · refine ⟨0, fun n _ m _ _ => ?_⟩
    have hsum_zero :
        Finset.sum (Finset.range (2 * m * 2^m)) (fun k =>
          let ik := (-(m : ℤ) * (2 : ℤ)^m + k : ℤ)
          let val := (ik : ℝ) / (2 : ℝ)^m
          ‖f val - stepFun f n val‖^2 *
           (‖(E.proj (Ico val (val + 1/(2 : ℝ)^m))).toClm y‖ *
            ‖(E.proj (Ico val (val + 1/(2 : ℝ)^m))).toClm y‖)) = 0 := by
      apply Finset.sum_eq_zero
      intro k _
      simp [hy0]
    rw [hsum_zero]
    exact hε
  have huc_raw : UniformContinuousOn f (Icc (-(N : ℝ)) N) :=
    IsCompact.uniformContinuousOn_of_continuous isCompact_Icc hfc.continuousOn
  rw [Metric.uniformContinuousOn_iff] at huc_raw
  have hy_pos : 0 < ‖y‖ + 1 := by positivity
  have hsqrtε_pos : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε
  have hε'_pos : 0 < Real.sqrt ε / (‖y‖ + 1) := div_pos hsqrtε_pos hy_pos
  obtain ⟨δ, hδ_pos, hδ⟩ := huc_raw (Real.sqrt ε / (‖y‖ + 1)) hε'_pos
  obtain ⟨K₀, hK₀⟩ : ∃ K₀ : ℕ, 1 / (2 : ℝ)^K₀ < δ := by
    obtain ⟨K₁, hK₁⟩ := exists_pow_lt_of_lt_one hδ_pos (by norm_num : (1:ℝ)/2 < 1)
    refine ⟨K₁, ?_⟩
    have : (1 / (2 : ℝ))^K₁ = 1 / (2 : ℝ)^K₁ := by rw [div_pow, one_pow]
    linarith
  refine ⟨K₀, fun n hnK₀ m hmn hnN => ?_⟩
  set S := Finset.range (2 * m * 2^m)
  set pv : ℕ → H := fun k =>
    let ik := (-(m : ℤ) * (2 : ℤ)^m + k : ℤ)
    let val := (ik : ℝ) / (2 : ℝ)^m
    (E.proj (Ico val (val + 1/(2 : ℝ)^m))).toClm y
  set coeff : ℕ → ℂ := fun k =>
    let ik := (-(m : ℤ) * (2 : ℤ)^m + k : ℤ)
    let val := (ik : ℝ) / (2 : ℝ)^m
    f val - stepFun f n val
  have hsum_eq :
      Finset.sum (Finset.range (2 * m * 2^m)) (fun k =>
        let ik := (-(m : ℤ) * (2 : ℤ)^m + k : ℤ)
        let val := (ik : ℝ) / (2 : ℝ)^m
        ‖f val - stepFun f n val‖^2 *
         (‖(E.proj (Ico val (val + 1/(2 : ℝ)^m))).toClm y‖ *
          ‖(E.proj (Ico val (val + 1/(2 : ℝ)^m))).toClm y‖)) =
      Finset.sum S (fun k => ‖coeff k‖^2 * (‖pv k‖ * ‖pv k‖)) := by rfl
  rw [hsum_eq]
  have hbessel : Finset.sum S (fun k => ‖pv k‖ * ‖pv k‖) ≤ ‖y‖ * ‖y‖ := by
    have h := sum_norm_sq_proj_le E m y
    convert h using 1
    apply Finset.sum_congr rfl; intro k _
    simp only [pv]; rw [ico_interval_eq]
  have h2n : (0 : ℝ) < (2 : ℝ)^n := pow_pos two_pos n
  have h2m : (0 : ℝ) < (2 : ℝ)^m := pow_pos two_pos m
  have h12n_lt_delta : 1 / (2 : ℝ)^n < δ :=
    calc 1 / (2 : ℝ)^n ≤ 1 / (2 : ℝ)^K₀ := by
          apply div_le_div_of_nonneg_left (by positivity) (pow_pos two_pos K₀)
          exact_mod_cast Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) hnK₀
      _ < δ := hK₀
  have hcoeff_small : ∀ k ∈ S, pv k ≠ 0 →
      ‖coeff k‖ < Real.sqrt ε / (‖y‖ + 1) := by
    intro k _ hpv_ne
    simp only [coeff, stepFun]
    set ik := (-(m : ℤ) * (2 : ℤ)^m + k : ℤ)
    set val := (ik : ℝ) / (2 : ℝ)^m
    set val2 := ↑⌊val * (2 : ℝ)^n⌋ / (2 : ℝ)^n
    have hclose : dist val val2 < 1 / (2 : ℝ)^n := by
      rw [Real.dist_eq]
      have hfl := Int.floor_le (val * (2 : ℝ)^n)
      have hfl1 := Int.lt_floor_add_one (val * (2 : ℝ)^n)
      rw [abs_lt]
      refine ⟨?_, ?_⟩
      · simp only [val2]
        have : ↑⌊val * (2 : ℝ)^n⌋ / (2 : ℝ)^n ≤ val := by
          rwa [div_le_iff₀ h2n]
        linarith [div_pos one_pos h2n]
      · simp only [val2]
        have hlt : val * (2 : ℝ)^n < ↑⌊val * (2 : ℝ) ^ n⌋ + 1 := hfl1
        have : val < (↑⌊val * (2 : ℝ) ^ n⌋ + 1) / (2 : ℝ)^n :=
          (lt_div_iff₀ h2n).mpr hlt
        have : (↑⌊val * (2 : ℝ) ^ n⌋ + 1) / (2 : ℝ)^n =
          ↑⌊val * (2 : ℝ) ^ n⌋ / (2 : ℝ)^n + 1 / (2 : ℝ)^n := by ring
        linarith
    have hval_lo : -(N : ℝ) ≤ val := by
      by_contra hlt
      push_neg at hlt
      have hval_up : val + 1 / (2 : ℝ)^m ≤ -(N : ℝ) := by
        have hik_lt : ik < -(N : ℤ) * (2 : ℤ)^m := by
          have : (ik : ℝ) / (2 : ℝ)^m < -(N : ℝ) := hlt
          have : (ik : ℝ) < -(N : ℝ) * (2 : ℝ)^m := by
            rwa [div_lt_iff₀ h2m] at this
          exact_mod_cast this
        have hik1_le : (ik : ℝ) + 1 ≤ -(N : ℝ) * (2 : ℝ)^m := by
          exact_mod_cast hik_lt
        calc val + 1 / (2 : ℝ)^m = ((ik : ℝ) + 1) / (2 : ℝ)^m := by
              simp only [val]; ring
          _ ≤ (-(N : ℝ) * (2 : ℝ)^m) / (2 : ℝ)^m := by
              apply div_le_div_of_nonneg_right hik1_le h2m.le
          _ = -(N : ℝ) := by field_simp
      have hdisj : Disjoint (Ico val (val + 1 / (2 : ℝ)^m))
          (Ico (-(N : ℝ)) N) := by
        rw [Set.Ico_disjoint_Ico]
        calc min (val + 1 / (2 : ℝ)^m) (N : ℝ)
            ≤ val + 1 / (2 : ℝ)^m := min_le_left _ _
          _ ≤ -(N : ℝ) := hval_up
          _ ≤ max val (-(N : ℝ)) := le_max_right _ _
      have hpvz : (E.proj (Ico val (val + 1 / (2 : ℝ)^m))).toClm y = 0 := by
        conv_lhs => rw [hy]
        rw [← ContinuousLinearMap.comp_apply, ← E.proj_inter,
            Set.disjoint_iff_inter_eq_empty.mp hdisj, E.proj_empty]
        simp [OrthogonalProjection.zero]
      exact hpv_ne (by convert hpvz using 1 <;> push_cast <;> ring_nf)
    have hval_hi : val < (N : ℝ) := by
      by_contra hge
      push_neg at hge
      have hdisj : Disjoint (Ico val (val + 1 / (2 : ℝ)^m))
          (Ico (-(N : ℝ)) N) := by
        rw [Set.Ico_disjoint_Ico]
        calc min (val + 1 / (2 : ℝ)^m) (N : ℝ)
            ≤ (N : ℝ) := min_le_right _ _
          _ ≤ val := hge
          _ ≤ max val (-(N : ℝ)) := le_max_left _ _
      have hpvz : (E.proj (Ico val (val + 1 / (2 : ℝ)^m))).toClm y = 0 := by
        conv_lhs => rw [hy]
        rw [← ContinuousLinearMap.comp_apply, ← E.proj_inter,
            Set.disjoint_iff_inter_eq_empty.mp hdisj, E.proj_empty]
        simp [OrthogonalProjection.zero]
      exact hpv_ne (by convert hpvz using 1 <;> push_cast <;> ring_nf)
    have hval_icc : val ∈ Icc (-(N : ℝ)) N := ⟨hval_lo, le_of_lt hval_hi⟩
    have hval2_lo : -(N : ℝ) ≤ val2 := by
      simp only [val2]
      rw [le_div_iff₀ h2n]
      have : -(N : ℝ) * (2 : ℝ)^n ≤ val * (2 : ℝ)^n :=
        mul_le_mul_of_nonneg_right hval_lo h2n.le
      calc -(N : ℝ) * (2 : ℝ)^n
          = ↑(-(N : ℤ) * (2 : ℤ)^n : ℤ) := by push_cast; ring
        _ ≤ ↑⌊val * (2 : ℝ)^n⌋ := by
            exact_mod_cast Int.le_floor.mpr (by push_cast; linarith)
    have hval2_hi : val2 ≤ (N : ℝ) := by
      simp only [val2]
      have hfl : ↑⌊val * (2 : ℝ)^n⌋ / (2 : ℝ)^n ≤ val := by
        rw [div_le_iff₀ h2n]; exact_mod_cast Int.floor_le (val * (2 : ℝ)^n)
      linarith [le_of_lt hval_hi]
    have hval2_icc : val2 ∈ Icc (-(N : ℝ)) N := ⟨hval2_lo, hval2_hi⟩
    have hdist_small : dist val val2 < δ := lt_trans hclose h12n_lt_delta
    have hfclose := hδ val hval_icc val2 hval2_icc hdist_small
    rwa [dist_eq_norm] at hfclose
  have hbound : Finset.sum S (fun k => ‖coeff k‖^2 * (‖pv k‖ * ‖pv k‖)) ≤
      (Real.sqrt ε / (‖y‖ + 1))^2 * (‖y‖ * ‖y‖) := by
    calc Finset.sum S (fun k => ‖coeff k‖^2 * (‖pv k‖ * ‖pv k‖))
        ≤ Finset.sum S (fun k =>
            (Real.sqrt ε / (‖y‖ + 1))^2 * (‖pv k‖ * ‖pv k‖)) := by
          apply Finset.sum_le_sum
          intro k hk
          by_cases hpvk : pv k = 0
          · simp [hpvk]
          · apply mul_le_mul_of_nonneg_right _ (mul_self_nonneg _)
            rw [sq, sq]
            exact mul_le_mul (le_of_lt (hcoeff_small k hk hpvk))
              (le_of_lt (hcoeff_small k hk hpvk)) (norm_nonneg _)
              (le_of_lt hε'_pos)
      _ = (Real.sqrt ε / (‖y‖ + 1))^2 *
            Finset.sum S (fun k => ‖pv k‖ * ‖pv k‖) := by
          rw [← Finset.mul_sum]
      _ ≤ (Real.sqrt ε / (‖y‖ + 1))^2 * (‖y‖ * ‖y‖) :=
          mul_le_mul_of_nonneg_left hbessel (sq_nonneg _)
  have hsqrt_sq : (Real.sqrt ε)^2 = ε := Real.sq_sqrt (le_of_lt hε)
  have hfinal : (Real.sqrt ε / (‖y‖ + 1))^2 * (‖y‖ * ‖y‖) < ε := by
    have hy_sq_lt : ‖y‖ * ‖y‖ < (‖y‖ + 1) * (‖y‖ + 1) := by
      nlinarith [norm_nonneg y]
    have hyp1_sq_pos : 0 < (‖y‖ + 1) * (‖y‖ + 1) := by positivity
    have hexpand : (Real.sqrt ε / (‖y‖ + 1))^2 * (‖y‖ * ‖y‖) =
        ε * (‖y‖ * ‖y‖) / ((‖y‖ + 1) * (‖y‖ + 1)) := by
      rw [div_pow, hsqrt_sq, sq]; ring
    rw [hexpand, div_lt_iff₀ hyp1_sq_pos]
    nlinarith [hy_sq_lt, le_of_lt hε, norm_nonneg y]
  linarith [hbound, hfinal]

theorem cauchySeq_stepApprox (E : ProjectionValuedMeasure H)
    (f : ℝ → ℂ) (C : ℝ) (hC : 0 ≤ C)
    (hf : ∀ t, ‖f t‖ ≤ C) (hfc : Continuous f) (x : H) :
    CauchySeq (fun n => (stepApprox E f n) x) := by
  rw [Metric.cauchySeq_iff]
  intro ε hε
  have h_proj_tend := tendsto_proj_Ico_to_id E x
  have h_outer : Filter.Tendsto
      (fun n : ℕ => ‖x - (E.proj (Ico (-(n : ℝ)) n)).toClm x‖) Filter.atTop (nhds 0) := by
    have h0 : Filter.Tendsto
        (fun n : ℕ => x - (E.proj (Ico (-(n : ℝ)) n)).toClm x)
        Filter.atTop (nhds 0) := by
      rw [show (0 : H) = x - x from (sub_self x).symm]
      exact Filter.Tendsto.sub tendsto_const_nhds h_proj_tend
    rw [show (0 : ℝ) = ‖(0 : H)‖ from by simp]
    exact h0.norm
  obtain ⟨N₁, hN₁⟩ := (Filter.Tendsto.eventually h_outer
    (Metric.ball_mem_nhds 0 (div_pos hε (mul_pos (by norm_num : (0:ℝ) < 4)
      (show (0:ℝ) < C + 1 from by linarith))))).exists_forall_of_atTop
  set y := (E.proj (Ico (-(N₁ : ℝ)) N₁)).toClm x
  have hy_proj : y = (E.proj (Ico (-(N₁ : ℝ)) N₁)).toClm y := by
    show (E.proj (Ico (-(N₁ : ℝ)) N₁)).toClm x =
      (E.proj (Ico (-(N₁ : ℝ)) N₁)).toClm ((E.proj (Ico (-(N₁ : ℝ)) N₁)).toClm x)
    rw [(E.proj (Ico (-(N₁ : ℝ)) N₁)).apply_apply]
  have hcauchy_y := cauchySeq_stepApprox_fixed E f C hC hf hfc N₁ y hy_proj
  rw [Metric.cauchySeq_iff] at hcauchy_y
  obtain ⟨N₂, hN₂⟩ := hcauchy_y (ε / 2) (half_pos hε)
  refine ⟨max N₁ N₂, fun m hm n hn => ?_⟩
  have hm_N₂ : N₂ ≤ m := le_trans (le_max_right _ _) hm
  have hn_N₂ : N₂ ≤ n := le_trans (le_max_right _ _) hn
  rw [dist_eq_norm]
  have h1 : (stepApprox E f m) x - (stepApprox E f n) x =
      (stepApprox E f m) (x - y) +
      ((stepApprox E f m) y - (stepApprox E f n) y) +
      (stepApprox E f n) (y - x) := by simp [map_sub]
  have hxy_small : ‖x - y‖ < ε / (4 * (C + 1)) := by
    have := hN₁ N₁ (le_refl N₁)
    rwa [Real.dist_0_eq_abs, abs_of_nonneg (norm_nonneg _)] at this
  have hinner : ‖(stepApprox E f m) y - (stepApprox E f n) y‖ < ε / 2 := by
    rw [← dist_eq_norm]; exact hN₂ m hm_N₂ n hn_N₂
  have htri : ‖(stepApprox E f m) x - (stepApprox E f n) x‖ ≤
      ‖(stepApprox E f m) (x - y)‖ +
      ‖(stepApprox E f m) y - (stepApprox E f n) y‖ +
      ‖(stepApprox E f n) (y - x)‖ := by
    rw [h1]
    calc ‖_ + _ + _‖ ≤ ‖_ + _‖ + ‖(stepApprox E f n) (y - x)‖ := norm_add_le _ _
      _ ≤ (‖(stepApprox E f m) (x - y)‖ +
           ‖(stepApprox E f m) y - (stepApprox E f n) y‖) +
          ‖(stepApprox E f n) (y - x)‖ := by gcongr; exact norm_add_le _ _
      _ = _ := by ring
  calc ‖(stepApprox E f m) x - (stepApprox E f n) x‖
      ≤ ‖(stepApprox E f m) (x - y)‖ +
        ‖(stepApprox E f m) y - (stepApprox E f n) y‖ +
        ‖(stepApprox E f n) (y - x)‖ := htri
    _ ≤ C * ‖x - y‖ + ‖(stepApprox E f m) y - (stepApprox E f n) y‖ + C * ‖x - y‖ := by
        gcongr
        · exact norm_stepApprox_le E f C hC hf m _
        · rw [norm_sub_rev]; exact norm_stepApprox_le E f C hC hf n _
    _ = 2 * C * ‖x - y‖ + ‖(stepApprox E f m) y - (stepApprox E f n) y‖ := by ring
    _ < 2 * C * (ε / (4 * (C + 1))) + ε / 2 := by
        have h_xy := hxy_small
        have h_in := hinner
        have hCn : 0 ≤ 2 * C := by linarith
        have := mul_le_mul_of_nonneg_left (le_of_lt h_xy) hCn
        linarith
    _ ≤ ε := by
        have hC1 : 0 < C + 1 := by linarith
        suffices h : 2 * C * (ε / (4 * (C + 1))) ≤ ε / 2 by linarith
        have h2C1 : (0 : ℝ) < 2 * (C + 1) := by positivity
        have key : 2 * C * (ε / (4 * (C + 1))) = ε * C / (2 * (C + 1)) := by
          field_simp; ring
        rw [key]
        rw [div_le_div_iff₀ h2C1 two_pos]
        nlinarith

theorem stepApprox_convergence_continuous (E : ProjectionValuedMeasure H)
    (f : ℝ → ℂ) (hf_bdd : ∃ (C : ℝ), ∀ (t : ℝ), ‖f t‖ ≤ C)
    (hfc : Continuous f) :
    ∀ x, ∃ l, Filter.Tendsto
      (fun n => (stepApprox E f n) x) Filter.atTop (nhds l) := by
  intro x
  apply cauchySeq_tendsto_of_complete
  obtain ⟨C, hC_bound⟩ := hf_bdd
  have hC_nn : 0 ≤ C := le_trans (norm_nonneg (f 0)) (hC_bound 0)
  exact cauchySeq_stepApprox E f C hC_nn hC_bound hfc x

noncomputable def integralBoundedContinuous (E : ProjectionValuedMeasure H)
    (f : ℝ → ℂ) (hf_bdd : ∃ (C : ℝ), ∀ (t : ℝ), ‖f t‖ ≤ C)
    (hfc : Continuous f) :
    H →L[ℂ] H :=
  have hconv := stepApprox_convergence_continuous E f hf_bdd hfc
  InnerProductSpace.continuousLinearMapOfBilin (sesquilinearFormOfBounded E f hf_bdd hconv)

def IndicatorCalculusProperty (E : ProjectionValuedMeasure H)
    (I : ∀ f : ℝ → ℂ, (∃ C : ℝ, ∀ t : ℝ, ‖f t‖ ≤ C) → Measurable f →
      (H →L[ℂ] H)) : Prop :=
  ∀ (S : Set ℝ) (_hS : MeasurableSet S)
    (hb : ∃ C : ℝ, ∀ t : ℝ, ‖(S.indicator (fun _ => (1 : ℂ))) t‖ ≤ C)
    (hm : Measurable (S.indicator (fun _ => (1 : ℂ)))),
    I (S.indicator (fun _ => (1 : ℂ))) hb hm = (E.proj S).toClm

private lemma stepApprox_atomWitness_apply (x : ℂ) (n : ℕ) :
    (stepApprox (diracPVM (1 / 3)) atomWitness n) x = 0 := by
  have hx : x = x • (1 : ℂ) := by rw [smul_eq_mul, mul_one]
  rw [hx, map_smul, stepApprox_atomWitness_eq_zero n, smul_zero]

theorem stepApproxLimit_not_indicatorCalculus
    (I : ∀ f : ℝ → ℂ, (∃ C : ℝ, ∀ t : ℝ, ‖f t‖ ≤ C) → Measurable f → (ℂ →L[ℂ] ℂ))
    (hI : ∀ (f : ℝ → ℂ) (hb : ∃ C : ℝ, ∀ t : ℝ, ‖f t‖ ≤ C) (hm : Measurable f)
        (l : ℂ), Filter.Tendsto (fun n => (stepApprox (diracPVM (1 / 3)) f n) (1 : ℂ))
          Filter.atTop (nhds l) → (I f hb hm) (1 : ℂ) = l) :
    ¬ IndicatorCalculusProperty (diracPVM (1 / 3)) I := by
  intro hcalc
  have hb : ∃ C : ℝ, ∀ t : ℝ,
      ‖(({(1 : ℝ) / 3} : Set ℝ).indicator (fun _ => (1 : ℂ))) t‖ ≤ C :=
    ⟨1, atomWitness_norm_le⟩
  have hm : Measurable (({(1 : ℝ) / 3} : Set ℝ).indicator (fun _ => (1 : ℂ))) :=
    atomWitness_measurable
  have hkey := hcalc {(1 : ℝ) / 3} (measurableSet_singleton _) hb hm
  have hzero : (I (({(1 : ℝ) / 3} : Set ℝ).indicator (fun _ => (1 : ℂ))) hb hm)
      (1 : ℂ) = 0 := by
    refine hI _ hb hm 0 ?_
    show Filter.Tendsto
      (fun n => (stepApprox (diracPVM (1 / 3)) atomWitness n) (1 : ℂ))
      Filter.atTop (nhds 0)
    have hconst : (fun n => (stepApprox (diracPVM (1 / 3)) atomWitness n) (1 : ℂ))
        = fun _ : ℕ => (0 : ℂ) := funext stepApprox_atomWitness_eq_zero
    rw [hconst]
    exact tendsto_const_nhds
  have hone : ((diracPVM (1 / 3)).proj {(1 : ℝ) / 3}).toClm (1 : ℂ) = 1 :=
    diracPVM_proj_mem (Set.mem_singleton _) 1
  have := congrArg (fun T : ℂ →L[ℂ] ℂ => T (1 : ℂ)) hkey
  rw [hzero, hone] at this
  exact zero_ne_one this

noncomputable def stepApproxLimitCandidate (f : ℝ → ℂ)
    (_hb : ∃ C : ℝ, ∀ t : ℝ, ‖f t‖ ≤ C) (_hm : Measurable f) : ℂ →L[ℂ] ℂ :=
  (limUnder Filter.atTop
      (fun n => (stepApprox (diracPVM (1 / 3)) f n) (1 : ℂ))) •
    ContinuousLinearMap.id ℂ ℂ

theorem stepApproxLimitCandidate_spec (f : ℝ → ℂ)
    (hb : ∃ C : ℝ, ∀ t : ℝ, ‖f t‖ ≤ C) (hm : Measurable f) (l : ℂ)
    (hl : Filter.Tendsto (fun n => (stepApprox (diracPVM (1 / 3)) f n) (1 : ℂ))
      Filter.atTop (nhds l)) :
    (stepApproxLimitCandidate f hb hm) (1 : ℂ) = l := by
  unfold stepApproxLimitCandidate
  simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.id_apply,
    smul_eq_mul, mul_one]
  exact hl.limUnder_eq

assert_no_sorry stepApproxLimit_not_indicatorCalculus
assert_no_sorry stepApproxLimitCandidate_spec
assert_pure_kernel ProjectionValuedMeasure.stepApproxLimit_not_indicatorCalculus
assert_pure_kernel ProjectionValuedMeasure.stepApproxLimitCandidate_spec

theorem pvmBorelOpB_isIndicatorCalculus (E : ProjectionValuedMeasure H) :
    IndicatorCalculusProperty E (fun f hb hm => pvmBorelOpB E f hb hm) := by
  intro S hS hb hm
  exact pvmBorelOp_indicator E hS hm hb.choose_spec

assert_no_sorry pvmBorelOpB_isIndicatorCalculus
assert_pure_kernel ProjectionValuedMeasure.pvmBorelOpB_isIndicatorCalculus

theorem pvmBorelOpB_atomWitness_apply :
    (pvmBorelOpB (diracPVM (1 / 3)) atomWitness ⟨1, atomWitness_norm_le⟩
      atomWitness_measurable) (1 : ℂ) = 1 := by
  have h := pvmBorelOpB_isIndicatorCalculus (diracPVM (1 / 3)) {(1 : ℝ) / 3}
    (measurableSet_singleton _) ⟨1, atomWitness_norm_le⟩ atomWitness_measurable
  have hpt := congrArg (fun T : ℂ →L[ℂ] ℂ => T (1 : ℂ)) h
  simp only at hpt
  exact hpt.trans (diracPVM_proj_mem (Set.mem_singleton _) 1)

assert_no_sorry pvmBorelOpB_atomWitness_apply
assert_pure_kernel ProjectionValuedMeasure.pvmBorelOpB_atomWitness_apply

private theorem scalarPVMMeasure_diracPVM (θ : ℝ) (x : ℂ) :
    scalarPVMMeasure (diracPVM θ) x
      = (ENNReal.ofReal (‖x‖ * ‖x‖)) • MeasureTheory.Measure.dirac θ := by
  ext S hS
  rw [MeasureTheory.Measure.smul_apply, smul_eq_mul,
      scalarPVMMeasure_apply _ x S hS, MeasureTheory.Measure.dirac_apply' θ hS]
  by_cases h : θ ∈ S
  · rw [diracPVM_proj_mem h x]
    simp [Set.indicator_of_mem, h]
  · rw [diracPVM_proj_not_mem h x]
    simp [Set.indicator_of_notMem, h]

private theorem integral_scalarPVMMeasure_diracPVM (θ : ℝ) (x : ℂ) (f : ℝ → ℂ)
    (hf : Measurable f) :
    (∫ t, f t ∂(scalarPVMMeasure (diracPVM θ) x)) = ((‖x‖ * ‖x‖ : ℝ) : ℂ) * f θ := by
  rw [scalarPVMMeasure_diracPVM, MeasureTheory.integral_smul_measure,
      MeasureTheory.integral_dirac' f θ hf.stronglyMeasurable,
      ENNReal.toReal_ofReal (mul_self_nonneg _), ← Complex.coe_smul, smul_eq_mul]

private theorem offDiagIntegral_diracPVM (θ : ℝ) (f : ℝ → ℂ) (hf : Measurable f)
    (x y : ℂ) :
    offDiagIntegral (diracPVM θ) f x y = f θ * (@inner ℂ ℂ _ x y) := by
  simp only [offDiagIntegral, integral_scalarPVMMeasure_diracPVM θ _ f hf]
  have hpol : (@inner ℂ ℂ _ x y)
      = ((‖x + y‖ : ℂ) ^ 2 - (‖x - y‖ : ℂ) ^ 2
          + ((‖x - Complex.I • y‖ : ℂ) ^ 2 - (‖x + Complex.I • y‖ : ℂ) ^ 2) * Complex.I) / 4 := by
    rw [inner_eq_sum_norm_sq_div_four x y]
    rfl
  rw [hpol]
  push_cast
  ring

theorem pvmBorelOp_diracPVM (θ : ℝ) (f : ℝ → ℂ) {C : ℝ}
    (hm : Measurable f) (hb : ∀ t, ‖f t‖ ≤ C) :
    pvmBorelOp (diracPVM θ) f hm hb = f θ • ContinuousLinearMap.id ℂ ℂ := by
  refine ContinuousLinearMap.ext (fun y => ?_)
  refine ext_inner_left ℂ (fun x => ?_)
  rw [inner_pvmBorelOp, offDiagIntegral_diracPVM θ f hm x y]
  simp
  ring

assert_no_sorry pvmBorelOp_diracPVM
assert_pure_kernel ProjectionValuedMeasure.pvmBorelOp_diracPVM

theorem integralBoundedContinuous_eq_pvmIntegralOp
    (E : ProjectionValuedMeasure H)
    (f : ℝ → ℂ) (hf_bdd : ∃ (C : ℝ), ∀ (t : ℝ), ‖f t‖ ≤ C)
    (hfc : Continuous f)
    (hconv : ∀ x, ∃ l, Filter.Tendsto
        (fun n => (stepApprox E f n) x) Filter.atTop (nhds l)) :
    integralBoundedContinuous E f hf_bdd hfc = pvmIntegralOp E f hf_bdd hconv := by
  ext x
  apply @ext_inner_right ℂ
  intro y
  change @inner ℂ H _ (InnerProductSpace.continuousLinearMapOfBilin
    (sesquilinearFormOfBounded E f hf_bdd _) x) y = _
  rw [InnerProductSpace.continuousLinearMapOfBilin_apply]
  rfl

theorem integralBoundedContinuous_tendsto_stepApprox
    (E : ProjectionValuedMeasure H)
    (f : ℝ → ℂ) (hf_bdd : ∃ (C : ℝ), ∀ (t : ℝ), ‖f t‖ ≤ C)
    (hfc : Continuous f) (x : H) :
    Filter.Tendsto (fun n => (stepApprox E f n) x)
      Filter.atTop (nhds ((integralBoundedContinuous E f hf_bdd hfc) x)) := by
  set C := hf_bdd.choose
  set hC := hf_bdd.choose_spec
  set hC_nn : (0 : ℝ) ≤ C := le_trans (norm_nonneg (f 0)) (hC 0)
  have hconv : ∀ y, ∃ l, Filter.Tendsto
      (fun n => (stepApprox E f n) y) Filter.atTop (nhds l) :=
    fun y => cauchySeq_tendsto_of_complete
      (cauchySeq_stepApprox E f C hC_nn hC hfc y)
  have h_eq : integralBoundedContinuous E f hf_bdd hfc
      = pvmIntegralOp E f hf_bdd hconv :=
    integralBoundedContinuous_eq_pvmIntegralOp E f hf_bdd hfc hconv
  obtain ⟨l, hl⟩ := hconv x
  have h_pvmIntOp : (pvmIntegralOp E f hf_bdd hconv) x = l := by
    change (pvmIntegralMap E f C hC_nn hC hconv).mkContinuous C
      (norm_pvmIntegralMap_le E f C hC_nn hC hconv) x = l
    simp only [LinearMap.mkContinuous_apply]
    exact hl.limUnder_eq
  rw [h_eq, h_pvmIntOp]
  exact hl

theorem pvmBorelOp_eq_integralBoundedContinuous (E : ProjectionValuedMeasure H)
    (f : ℝ → ℂ) {C : ℝ} (hC : 0 ≤ C) (hb : ∀ t, ‖f t‖ ≤ C)
    (hfc : Continuous f) (hf_bdd : ∃ C : ℝ, ∀ t, ‖f t‖ ≤ C) :
    pvmBorelOp E f hfc.measurable hb = integralBoundedContinuous E f hf_bdd hfc := by
  ext y
  refine ext_inner_left ℂ (fun x => ?_)
  have hmS : ∀ n : ℕ, Measurable (stepSymbol f n) :=
    fun n => simpleSymbol_measurable _ _ _ (fun _ => measurableSet_Ico)
  have hbS : ∀ (n : ℕ) (t : ℝ), ‖stepSymbol f n t‖ ≤ C := fun n => stepSymbol_norm_le hC hb n
  have hstep : ∀ n : ℕ, pvmBorelOp E (stepSymbol f n) (hmS n) (hbS n) = stepApprox E f n := by
    intro n
    rw [pvmBorelOp_congr' E rfl (hmS n) (hbS n)
      (simpleSymbol_measurable _ _ _ (fun _ => measurableSet_Ico))
      (simpleSymbol_norm_le _ _ _)]
    exact pvmBorelOp_stepSymbol E f n
  have hweak := pvmBorelOp_tendsto_weak E hmS hbS hfc.measurable hb
    (stepSymbol_tendsto f hfc) x y
  simp only [hstep] at hweak
  have hstrong : Filter.Tendsto (fun n : ℕ => @inner ℂ H _ x ((stepApprox E f n) y))
      Filter.atTop
      (nhds (@inner ℂ H _ x ((integralBoundedContinuous E f hf_bdd hfc) y))) :=
    tendsto_const_nhds.inner
      (integralBoundedContinuous_tendsto_stepApprox E f hf_bdd hfc y)
  exact tendsto_nhds_unique hweak hstrong

assert_no_sorry pvmBorelOp_eq_integralBoundedContinuous
assert_pure_kernel ProjectionValuedMeasure.pvmBorelOp_eq_integralBoundedContinuous

theorem integralBoundedContinuous_one (E : ProjectionValuedMeasure H) :
    integralBoundedContinuous E (fun _ => (1 : ℂ)) const_one_bdd continuous_const
      = ContinuousLinearMap.id ℂ H := by
  ext x
  have htend1 := integralBoundedContinuous_tendsto_stepApprox E (fun _ => (1 : ℂ))
    const_one_bdd continuous_const x
  have heq : (fun n => (stepApprox E (fun _ => (1 : ℂ)) n) x) =
      (fun (n : ℕ) => (E.proj (Ico (-(n : ℝ)) (n : ℝ))).toClm x) := by
    ext n; exact stepApprox_one E n x
  rw [heq] at htend1
  have htend2 := tendsto_proj_Ico_to_id E x
  simp only [ContinuousLinearMap.id_apply]
  exact tendsto_nhds_unique htend1 htend2

theorem integralBoundedContinuous_re_inner_nonneg
    (E : ProjectionValuedMeasure H) (g : ℝ → ℂ)
    (hb : ∃ (C : ℝ), ∀ (t : ℝ), ‖g t‖ ≤ C) (hgc : Continuous g)
    (hpos : ∀ t, 0 ≤ (g t).re) (x : H) :
    0 ≤ RCLike.re (@inner ℂ H _ x ((integralBoundedContinuous E g hb hgc) x)) := by
  have hterm : ∀ m, 0 ≤ RCLike.re (@inner ℂ H _ x ((stepApprox E g m) x)) := by
    intro m
    have happly : (stepApprox E g m) x =
        Finset.sum (Finset.range (2 * m * 2^m)) (fun k =>
          let ik := (-(m : ℤ) * (2 : ℤ)^m + k : ℤ)
          let val := (ik : ℝ) / (2 : ℝ)^m
          g val • (E.proj (Ico val (val + 1/(2 : ℝ)^m))).toClm x) := by
      simp only [stepApprox, ContinuousLinearMap.sum_apply,
        ContinuousLinearMap.smul_apply]
      congr 1; ext k; push_cast; ring_nf
    rw [happly, inner_sum, map_sum]
    apply Finset.sum_nonneg
    intro k _
    simp only [inner_smul_right]
    rw [E.inner_proj_collapse, RCLike.mul_re, inner_self_im, mul_zero, sub_zero,
        inner_self_eq_norm_mul_norm]
    exact mul_nonneg (by simpa using hpos _) (mul_self_nonneg _)
  have htend_inner : Filter.Tendsto
      (fun m => @inner ℂ H _ x ((stepApprox E g m) x)) Filter.atTop
      (nhds (@inner ℂ H _ x ((integralBoundedContinuous E g hb hgc) x))) :=
    (tendsto_const_nhds (x := x)).inner
      (integralBoundedContinuous_tendsto_stepApprox E g hb hgc x)
  have htend_re : Filter.Tendsto
      (fun m => RCLike.re (@inner ℂ H _ x ((stepApprox E g m) x))) Filter.atTop
      (nhds (RCLike.re
        (@inner ℂ H _ x ((integralBoundedContinuous E g hb hgc) x)))) :=
    (RCLike.continuous_re.tendsto _).comp htend_inner
  exact ge_of_tendsto' htend_re hterm

theorem norm_integralBoundedContinuous_le (E : ProjectionValuedMeasure H)
    (f : ℝ → ℂ) (C : ℝ) (hC : 0 ≤ C) (hf : ∀ t, ‖f t‖ ≤ C)
    (hf_bdd : ∃ (C : ℝ), ∀ (t : ℝ), ‖f t‖ ≤ C) (hfc : Continuous f) :
    ‖integralBoundedContinuous E f hf_bdd hfc‖ ≤ C := by
  apply ContinuousLinearMap.opNorm_le_bound _ hC
  intro x
  have htend :=
    (integralBoundedContinuous_tendsto_stepApprox E f hf_bdd hfc x).norm
  exact le_of_tendsto' htend (fun m => norm_stepApprox_le E f C hC hf m x)

theorem norm_integralBoundedContinuous_apply_le (E : ProjectionValuedMeasure H)
    (f : ℝ → ℂ) (C : ℝ) (hC : 0 ≤ C) (hf : ∀ t, ‖f t‖ ≤ C)
    (hf_bdd : ∃ (C : ℝ), ∀ (t : ℝ), ‖f t‖ ≤ C) (hfc : Continuous f) (x : H) :
    ‖(integralBoundedContinuous E f hf_bdd hfc) x‖ ≤ C * ‖x‖ :=
  le_trans ((integralBoundedContinuous E f hf_bdd hfc).le_opNorm x)
    (mul_le_mul_of_nonneg_right
      (norm_integralBoundedContinuous_le E f C hC hf hf_bdd hfc) (norm_nonneg x))

theorem proj_apply_eq_zero_of_disjoint (E : ProjectionValuedMeasure H)
    {S W : Set ℝ} (hSW : Disjoint S W) {y : H}
    (hy : y = (E.proj W).toClm y) :
    (E.proj S).toClm y = 0 := by
  conv_lhs => rw [hy]
  rw [← ContinuousLinearMap.comp_apply, ← E.proj_inter,
      Set.disjoint_iff_inter_eq_empty.mp hSW, E.proj_empty]
  simp [OrthogonalProjection.zero]

theorem proj_dyadic_cell_window_eq_zero (E : ProjectionValuedMeasure H)
    (N : ℕ) (m : ℕ) (ik : ℤ)
    (hout : (ik : ℝ) / (2 : ℝ) ^ m ∉ Ico (-(N : ℝ)) (N : ℝ)) {y : H}
    (hy : y = (E.proj (Ico (-(N : ℝ)) (N : ℝ))).toClm y) :
    (E.proj (Ico ((ik : ℝ) / (2 : ℝ) ^ m)
      ((ik : ℝ) / (2 : ℝ) ^ m + 1 / (2 : ℝ) ^ m))).toClm y = 0 := by
  have h2m : (0 : ℝ) < (2 : ℝ)^m := pow_pos two_pos m
  have hout' : (ik : ℝ) / (2 : ℝ)^m < -(N : ℝ) ∨ (N : ℝ) ≤ (ik : ℝ) / (2 : ℝ)^m := by
    by_contra hcon
    push_neg at hcon
    exact hout (Set.mem_Ico.mpr ⟨hcon.1, hcon.2⟩)
  refine proj_apply_eq_zero_of_disjoint E ?_ hy
  rcases hout' with hlt | hge
  ·
    have hik : (ik : ℝ) < -(N : ℝ) * (2 : ℝ)^m := by
      rwa [div_lt_iff₀ h2m] at hlt
    have hikz : ik < -(N : ℤ) * (2 : ℤ)^m := by exact_mod_cast hik
    have hik1 : (ik : ℝ) + 1 ≤ -(N : ℝ) * (2 : ℝ)^m := by exact_mod_cast hikz
    have hup : (ik : ℝ) / (2 : ℝ)^m + 1 / (2 : ℝ)^m ≤ -(N : ℝ) := by
      calc (ik : ℝ) / (2 : ℝ)^m + 1 / (2 : ℝ)^m
          = ((ik : ℝ) + 1) / (2 : ℝ)^m := by ring
        _ ≤ (-(N : ℝ) * (2 : ℝ)^m) / (2 : ℝ)^m := by
            apply div_le_div_of_nonneg_right hik1 h2m.le
        _ = -(N : ℝ) := by field_simp
    rw [Set.Ico_disjoint_Ico]
    calc min ((ik : ℝ) / (2 : ℝ)^m + 1 / (2 : ℝ)^m) (N : ℝ)
        ≤ (ik : ℝ) / (2 : ℝ)^m + 1 / (2 : ℝ)^m := min_le_left _ _
      _ ≤ -(N : ℝ) := hup
      _ ≤ max ((ik : ℝ) / (2 : ℝ)^m) (-(N : ℝ)) := le_max_right _ _
  ·
    rw [Set.Ico_disjoint_Ico]
    calc min ((ik : ℝ) / (2 : ℝ)^m + 1 / (2 : ℝ)^m) (N : ℝ)
        ≤ (N : ℝ) := min_le_right _ _
      _ ≤ (ik : ℝ) / (2 : ℝ)^m := hge
      _ ≤ max ((ik : ℝ) / (2 : ℝ)^m) (-(N : ℝ)) := le_max_left _ _

theorem norm_stepApprox_proj_window_le (E : ProjectionValuedMeasure H)
    (g : ℝ → ℂ) (N : ℕ) (Cw : ℝ) (hCw : 0 ≤ Cw)
    (hgw : ∀ t ∈ Ico (-(N : ℝ)) (N : ℝ), ‖g t‖ ≤ Cw)
    (m : ℕ) (y : H) (hy : y = (E.proj (Ico (-(N : ℝ)) (N : ℝ))).toClm y) :
    ‖(stepApprox E g m) y‖ ≤ Cw * ‖y‖ := by
  have happly : (stepApprox E g m) y =
      Finset.sum (Finset.range (2 * m * 2^m)) (fun k =>
        let ik := (-(m : ℤ) * (2 : ℤ)^m + k : ℤ)
        let val := (ik : ℝ) / (2 : ℝ)^m
        g val • (E.proj (Ico val (val + 1/(2 : ℝ)^m))).toClm y) := by
    simp only [stepApprox, ContinuousLinearMap.sum_apply,
      ContinuousLinearMap.smul_apply]
    congr 1; ext k; push_cast; ring_nf
  rw [happly]
  set S := Finset.range (2 * m * 2^m)
  set pv : ℕ → H := fun k =>
    let ik := (-(m : ℤ) * (2 : ℤ)^m + k : ℤ)
    let val := (ik : ℝ) / (2 : ℝ)^m
    (E.proj (Ico val (val + 1/(2 : ℝ)^m))).toClm y
  set w : ℕ → H := fun k =>
    let ik := (-(m : ℤ) * (2 : ℤ)^m + k : ℤ)
    let val := (ik : ℝ) / (2 : ℝ)^m
    g val • pv k
  have hortho_pv : ∀ i ∈ S, ∀ j ∈ S, i ≠ j →
      @inner ℂ H _ (pv i) (pv j) = 0 := by
    intro i _ j _ hij
    simp only [pv]
    rw [ico_interval_eq, ico_interval_eq]
    apply E.inner_proj_disjoint
    apply ico_dyadic_disjoint m
    omega
  have hortho : ∀ i ∈ S, ∀ j ∈ S, i ≠ j →
      @inner ℂ H _ (w i) (w j) = 0 := by
    intro i hi j hj hij
    simp only [w, inner_smul_left, inner_smul_right]
    rw [hortho_pv i hi j hj hij]; ring
  have hpyth := norm_sq_sum_orthogonal S w hortho
  suffices hsq : ‖Finset.sum S w‖ * ‖Finset.sum S w‖ ≤
      Cw * Cw * (‖y‖ * ‖y‖) by
    have h1 := norm_nonneg (Finset.sum S w)
    have h2 := mul_nonneg hCw (norm_nonneg y)
    by_contra h
    push_neg at h
    have hlt : Cw * ‖y‖ < ‖Finset.sum S w‖ := h
    have : Cw * Cw * (‖y‖ * ‖y‖) < ‖Finset.sum S w‖ * ‖Finset.sum S w‖ := by
      nlinarith
    linarith
  rw [hpyth]
  have hbound : ∀ k, ‖w k‖ * ‖w k‖ ≤ Cw * Cw * (‖pv k‖ * ‖pv k‖) := by
    intro k
    by_cases hz : pv k = 0
    · simp [w, hz]
    · have hval_in : ((-(m : ℤ) * (2 : ℤ)^m + k : ℤ) : ℝ) / (2 : ℝ)^m ∈
          Ico (-(N : ℝ)) (N : ℝ) := by
        by_contra hout
        apply hz
        simp only [pv]
        exact proj_dyadic_cell_window_eq_zero E N m _ hout hy
      have hcoeff : ‖g (((-(m : ℤ) * (2 : ℤ)^m + k : ℤ) : ℝ) / (2 : ℝ)^m)‖ ≤ Cw :=
        hgw _ hval_in
      simp only [w, norm_smul]
      set a := ‖g ((↑(-(↑m : ℤ) * (2 : ℤ) ^ m + ↑k) : ℝ) / (2 : ℝ) ^ m)‖
      set b := ‖pv k‖
      have ha : a ≤ Cw := hcoeff
      have hab : 0 ≤ a := norm_nonneg _
      have hb : 0 ≤ b := norm_nonneg _
      have hrw : a * b * (a * b) = a * a * (b * b) := by ring
      rw [hrw]
      exact mul_le_mul (mul_le_mul ha ha hab hCw) le_rfl (mul_self_nonneg _)
        (mul_self_nonneg _)
  have hsum : Finset.sum S (fun i => ‖w i‖ * ‖w i‖) ≤
      Cw * Cw * Finset.sum S (fun i => ‖pv i‖ * ‖pv i‖) := by
    calc Finset.sum S (fun i => ‖w i‖ * ‖w i‖)
        ≤ Finset.sum S (fun i => Cw * Cw * (‖pv i‖ * ‖pv i‖)) :=
          Finset.sum_le_sum (fun k _ => hbound k)
      _ = Cw * Cw * Finset.sum S (fun i => ‖pv i‖ * ‖pv i‖) := by
          rw [← Finset.mul_sum]
  have hbessel : Finset.sum S (fun i => ‖pv i‖ * ‖pv i‖) ≤ ‖y‖ * ‖y‖ := by
    have := sum_norm_sq_proj_le E m y
    convert this using 1
    congr 1; ext k; simp only [pv]
    rw [ico_interval_eq]
  linarith [mul_le_mul_of_nonneg_left hbessel (mul_self_nonneg (a := Cw))]

theorem norm_integralBoundedContinuous_proj_window_le
    (E : ProjectionValuedMeasure H) (g : ℝ → ℂ)
    (hb : ∃ (C : ℝ), ∀ (t : ℝ), ‖g t‖ ≤ C) (hgc : Continuous g)
    (N : ℕ) (Cw : ℝ) (hCw : 0 ≤ Cw)
    (hgw : ∀ t ∈ Ico (-(N : ℝ)) (N : ℝ), ‖g t‖ ≤ Cw)
    (y : H) (hy : y = (E.proj (Ico (-(N : ℝ)) (N : ℝ))).toClm y) :
    ‖(integralBoundedContinuous E g hb hgc) y‖ ≤ Cw * ‖y‖ := by
  have htend := (integralBoundedContinuous_tendsto_stepApprox E g hb hgc y).norm
  exact le_of_tendsto' htend
    (fun m => norm_stepApprox_proj_window_le E g N Cw hCw hgw m y hy)

theorem norm_integralBoundedContinuous_window_clamp_le
    (E : ProjectionValuedMeasure H) (g : ℝ → ℂ)
    (hb : ∃ (C : ℝ), ∀ (t : ℝ), ‖g t‖ ≤ C) (hgc : Continuous g) (N : ℕ)
    (hgw : ∀ t ∈ Ico (-(N : ℝ)) (N : ℝ), ‖g t‖ ≤ (N : ℝ) + 1) (x : H) :
    ‖(integralBoundedContinuous E g hb hgc)
        ((E.proj (Ico (-(N : ℝ)) (N : ℝ))).toClm x)‖
      ≤ ((N : ℝ) + 1) * ‖(E.proj (Ico (-(N : ℝ)) (N : ℝ))).toClm x‖ :=
  norm_integralBoundedContinuous_proj_window_le E g hb hgc N ((N : ℝ) + 1)
    (by positivity) hgw ((E.proj (Ico (-(N : ℝ)) (N : ℝ))).toClm x)
    ((E.proj (Ico (-(N : ℝ)) (N : ℝ))).apply_apply x).symm

theorem mul_bdd {f g : ℝ → ℂ}
    (hf : ∃ (C : ℝ), ∀ (t : ℝ), ‖f t‖ ≤ C)
    (hg : ∃ (C : ℝ), ∀ (t : ℝ), ‖g t‖ ≤ C) :
    ∃ (C : ℝ), ∀ (t : ℝ), ‖(f * g) t‖ ≤ C := by
  obtain ⟨Cf, hCf⟩ := hf
  obtain ⟨Cg, hCg⟩ := hg
  refine ⟨Cf * Cg, fun t => ?_⟩
  simp only [Pi.mul_apply, norm_mul]
  exact mul_le_mul (hCf t) (hCg t) (norm_nonneg _) (le_trans (norm_nonneg _) (hCf t))

theorem add_bdd {f g : ℝ → ℂ}
    (hf : ∃ (C : ℝ), ∀ (t : ℝ), ‖f t‖ ≤ C)
    (hg : ∃ (C : ℝ), ∀ (t : ℝ), ‖g t‖ ≤ C) :
    ∃ (C : ℝ), ∀ (t : ℝ), ‖(f + g) t‖ ≤ C := by
  obtain ⟨Cf, hCf⟩ := hf
  obtain ⟨Cg, hCg⟩ := hg
  exact ⟨Cf + Cg, fun t => by
    simp only [Pi.add_apply]
    exact le_trans (norm_add_le _ _) (add_le_add (hCf t) (hCg t))⟩

theorem smul_bdd (c : ℂ) {f : ℝ → ℂ}
    (hf : ∃ (C : ℝ), ∀ (t : ℝ), ‖f t‖ ≤ C) :
    ∃ (C : ℝ), ∀ (t : ℝ), ‖(c • f) t‖ ≤ C := by
  obtain ⟨Cf, hCf⟩ := hf
  refine ⟨‖c‖ * Cf, fun t => ?_⟩
  simp only [Pi.smul_apply, norm_smul]
  exact mul_le_mul_of_nonneg_left (hCf t) (norm_nonneg c)

theorem neg_bdd {f : ℝ → ℂ}
    (hf : ∃ (C : ℝ), ∀ (t : ℝ), ‖f t‖ ≤ C) :
    ∃ (C : ℝ), ∀ (t : ℝ), ‖(-f) t‖ ≤ C := by
  obtain ⟨Cf, hCf⟩ := hf
  refine ⟨Cf, fun t => ?_⟩
  simp only [Pi.neg_apply, norm_neg]
  exact hCf t

theorem sub_bdd {f g : ℝ → ℂ}
    (hf : ∃ (C : ℝ), ∀ (t : ℝ), ‖f t‖ ≤ C)
    (hg : ∃ (C : ℝ), ∀ (t : ℝ), ‖g t‖ ≤ C) :
    ∃ (C : ℝ), ∀ (t : ℝ), ‖(f - g) t‖ ≤ C := by
  obtain ⟨Cf, hCf⟩ := hf
  obtain ⟨Cg, hCg⟩ := hg
  refine ⟨Cf + Cg, fun t => ?_⟩
  simp only [Pi.sub_apply]
  exact le_trans (norm_sub_le _ _) (add_le_add (hCf t) (hCg t))

private theorem proj_dyadic_comp_eq_zero (E : ProjectionValuedMeasure H)
    (n : ℕ) (k j : ℕ) (hkj : k ≠ j) :
    ∀ (x : H),
    let NN := (2 ^ n : ℕ)
    let ik := (-(n : ℤ) * (2 : ℤ) ^ n + (k : ℤ))
    let ij := (-(n : ℤ) * (2 : ℤ) ^ n + (j : ℤ))
    (E.proj (Ico ((ik : ℝ) / (2 : ℝ) ^ n)
      ((ik : ℝ) / (2 : ℝ) ^ n + 1 / (2 : ℝ) ^ n))).toClm
    ((E.proj (Ico ((ij : ℝ) / (2 : ℝ) ^ n)
      ((ij : ℝ) / (2 : ℝ) ^ n + 1 / (2 : ℝ) ^ n))).toClm x) = 0 := by
  intro x NN ik ij
  rw [ico_interval_eq, ico_interval_eq]
  have hcomp := E.proj_inter
    (Ico ((ik : ℝ) / (2 : ℝ) ^ n) (((ik : ℤ) + 1 : ℝ) / (2 : ℝ) ^ n))
    (Ico ((ij : ℝ) / (2 : ℝ) ^ n) (((ij : ℤ) + 1 : ℝ) / (2 : ℝ) ^ n))
  have hdisj : Disjoint
    (Ico ((ik : ℝ) / (2 : ℝ) ^ n) (((ik : ℤ) + 1 : ℝ) / (2 : ℝ) ^ n))
    (Ico ((ij : ℝ) / (2 : ℝ) ^ n) (((ij : ℤ) + 1 : ℝ) / (2 : ℝ) ^ n)) := by
    apply ico_dyadic_disjoint n
    omega
  rw [Set.disjoint_iff_inter_eq_empty.mp hdisj, E.proj_empty] at hcomp
  rw [← ContinuousLinearMap.comp_apply, ← hcomp]
  simp [OrthogonalProjection.zero]

private theorem stepApprox_comp (E : ProjectionValuedMeasure H)
    (f g : ℝ → ℂ) (n : ℕ) :
    (stepApprox E f n).comp (stepApprox E g n) = stepApprox E (f * g) n := by
  ext x
  simp only [ContinuousLinearMap.comp_apply, stepApprox, ContinuousLinearMap.sum_apply,
    ContinuousLinearMap.smul_apply, Pi.mul_apply]
  set S := Finset.range (2 * n * 2 ^ n)
  simp_rw [map_sum, ContinuousLinearMap.map_smul, Finset.smul_sum, smul_smul]
  push_cast
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j hj
  rw [← Finset.add_sum_erase S _ hj]
  suffices hsum0 : ∀ k ∈ S.erase j, _ = (0 : H) by
    rw [Finset.sum_eq_zero hsum0, add_zero]
    congr 1
    exact (E.proj _).apply_apply x
  intro k hk
  rw [Finset.mem_erase] at hk
  have hdisj : Disjoint
    (Ico ((-↑n * (2 : ℝ) ^ n + ↑k) / (2 : ℝ) ^ n)
     ((-↑n * (2 : ℝ) ^ n + ↑k) / (2 : ℝ) ^ n + 1 / (2 : ℝ) ^ n))
    (Ico ((-↑n * (2 : ℝ) ^ n + ↑j) / (2 : ℝ) ^ n)
     ((-↑n * (2 : ℝ) ^ n + ↑j) / (2 : ℝ) ^ n + 1 / (2 : ℝ) ^ n)) := by
    rw [show (-↑n * (2 : ℝ) ^ n + ↑k) / (2 : ℝ) ^ n + 1 / (2 : ℝ) ^ n =
        ((-↑n * (2 : ℝ) ^ n + ↑k) + 1) / (2 : ℝ) ^ n from by ring,
      show (-↑n * (2 : ℝ) ^ n + ↑j) / (2 : ℝ) ^ n + 1 / (2 : ℝ) ^ n =
        ((-↑n * (2 : ℝ) ^ n + ↑j) + 1) / (2 : ℝ) ^ n from by ring]
    rw [Set.Ico_disjoint_Ico]
    have h2n : (0 : ℝ) < 2 ^ n := pow_pos two_pos n
    by_cases hlt : k < j
    · calc min ((-↑n * (2:ℝ)^n + ↑k + 1) / (2:ℝ)^n) ((-↑n * (2:ℝ)^n + ↑j + 1) / (2:ℝ)^n)
          ≤ (-↑n * (2:ℝ)^n + ↑k + 1) / (2:ℝ)^n := min_le_left _ _
        _ ≤ (-↑n * (2:ℝ)^n + ↑j) / (2:ℝ)^n := by
            apply div_le_div_of_nonneg_right _ h2n.le; linarith [show (↑k : ℝ) + 1 ≤ ↑j from by exact_mod_cast hlt]
        _ ≤ max ((-↑n * (2:ℝ)^n + ↑k) / (2:ℝ)^n) ((-↑n * (2:ℝ)^n + ↑j) / (2:ℝ)^n) :=
            le_max_right _ _
    · have hgt : j < k := Nat.lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hk.1)
      calc min ((-↑n * (2:ℝ)^n + ↑k + 1) / (2:ℝ)^n) ((-↑n * (2:ℝ)^n + ↑j + 1) / (2:ℝ)^n)
          ≤ (-↑n * (2:ℝ)^n + ↑j + 1) / (2:ℝ)^n := min_le_right _ _
        _ ≤ (-↑n * (2:ℝ)^n + ↑k) / (2:ℝ)^n := by
            apply div_le_div_of_nonneg_right _ h2n.le; linarith [show (↑j : ℝ) + 1 ≤ ↑k from by exact_mod_cast hgt]
        _ ≤ max ((-↑n * (2:ℝ)^n + ↑k) / (2:ℝ)^n) ((-↑n * (2:ℝ)^n + ↑j) / (2:ℝ)^n) :=
            le_max_left _ _
  have hcomp := E.proj_inter
    (Ico ((-↑n * (2 : ℝ) ^ n + ↑k) / (2 : ℝ) ^ n)
     ((-↑n * (2 : ℝ) ^ n + ↑k) / (2 : ℝ) ^ n + 1 / (2 : ℝ) ^ n))
    (Ico ((-↑n * (2 : ℝ) ^ n + ↑j) / (2 : ℝ) ^ n)
     ((-↑n * (2 : ℝ) ^ n + ↑j) / (2 : ℝ) ^ n + 1 / (2 : ℝ) ^ n))
  rw [Set.disjoint_iff_inter_eq_empty.mp hdisj, E.proj_empty] at hcomp
  rw [← ContinuousLinearMap.comp_apply, ← hcomp]
  simp [OrthogonalProjection.zero]

private theorem inner_stepApprox_comp_eq (E : ProjectionValuedMeasure H)
    (f g : ℝ → ℂ) (n : ℕ) (x y : H) :
    @inner ℂ H _ ((stepApprox E f n) ((stepApprox E g n) x)) y =
    @inner ℂ H _ ((stepApprox E (f * g) n) x) y := by
  rw [← ContinuousLinearMap.comp_apply, stepApprox_comp]

theorem integralBoundedContinuous_comp (E : ProjectionValuedMeasure H)
    (f g : ℝ → ℂ) (hf : ∃ (C : ℝ), ∀ (t : ℝ), ‖f t‖ ≤ C)
    (hg : ∃ (C : ℝ), ∀ (t : ℝ), ‖g t‖ ≤ C)
    (hfc : Continuous f) (hgc : Continuous g) :
    (integralBoundedContinuous E f hf hfc).comp
        (integralBoundedContinuous E g hg hgc) =
      integralBoundedContinuous E (f * g) (mul_bdd hf hg) (hfc.mul hgc) := by
  ext x
  set b := (integralBoundedContinuous E g hg hgc) x
  set b_n : ℕ → H := fun n => (stepApprox E g n) x
  set a_n : ℕ → H := fun n => (stepApprox E f n) (b_n n)
  have ha_eq : ∀ n, a_n n = (stepApprox E (f * g) n) x := by
    intro n; exact ContinuousLinearMap.ext_iff.mp (stepApprox_comp E f g n) x
  have ha_tends_rhs : Filter.Tendsto a_n Filter.atTop
      (nhds ((integralBoundedContinuous E (f * g) (mul_bdd hf hg)
        (hfc.mul hgc)) x)) := by
    rw [show a_n = fun n => (stepApprox E (f * g) n) x from funext ha_eq]
    exact integralBoundedContinuous_tendsto_stepApprox E (f * g) (mul_bdd hf hg)
      (hfc.mul hgc) x
  have hg_conv := integralBoundedContinuous_tendsto_stepApprox E g hg hgc x
  have hf_bdd := hf
  obtain ⟨Cf, hCf⟩ := hf_bdd
  have hCf_nn : 0 ≤ Cf := le_trans (norm_nonneg (f 0)) (hCf 0)
  have hf_conv := integralBoundedContinuous_tendsto_stepApprox E f hf hfc b
  have ha_tends_lhs : Filter.Tendsto a_n Filter.atTop
      (nhds ((integralBoundedContinuous E f hf hfc) b)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    rw [Metric.tendsto_atTop] at hf_conv
    obtain ⟨N₁, hN₁⟩ := hf_conv (ε / 2) (half_pos hε)
    rw [Metric.tendsto_atTop] at hg_conv
    obtain ⟨N₂, hN₂⟩ := hg_conv (ε / (2 * (Cf + 1)))
      (div_pos hε (by positivity))
    refine ⟨max N₁ N₂, fun n hn => ?_⟩
    have h1 : ‖b_n n - b‖ < ε / (2 * (Cf + 1)) := by
      rw [← dist_eq_norm]
      exact hN₂ n (le_trans (le_max_right _ _) hn)
    calc dist (a_n n) ((integralBoundedContinuous E f hf hfc) b)
        = ‖a_n n - (integralBoundedContinuous E f hf hfc) b‖ :=
          dist_eq_norm _ _
      _ = ‖((stepApprox E f n) (b_n n) -
             (stepApprox E f n) b) +
           ((stepApprox E f n) b -
            (integralBoundedContinuous E f hf hfc) b)‖ := by
          congr 1; abel
      _ ≤ ‖(stepApprox E f n) (b_n n - b)‖ +
          ‖(stepApprox E f n) b -
            (integralBoundedContinuous E f hf hfc) b‖ := by
          rw [map_sub]; exact norm_add_le _ _
      _ ≤ Cf * ‖b_n n - b‖ +
          ‖(stepApprox E f n) b -
            (integralBoundedContinuous E f hf hfc) b‖ :=
          add_le_add
            (norm_stepApprox_le E f Cf hCf_nn hCf n _)
            le_rfl
      _ < ε := by
          have hN₁' : ‖(stepApprox E f n) b -
              (integralBoundedContinuous E f hf hfc) b‖ < ε / 2 := by
            rw [← dist_eq_norm]
            exact hN₁ n (le_trans (le_max_left _ _) hn)
          have hCf_bound : Cf * ‖b_n n - b‖ ≤ ε / 2 := by
            calc Cf * ‖b_n n - b‖
                ≤ Cf * (ε / (2 * (Cf + 1))) :=
                  mul_le_mul_of_nonneg_left (le_of_lt h1) hCf_nn
              _ = ε * Cf / (2 * (Cf + 1)) := by ring
              _ ≤ ε * (Cf + 1) / (2 * (Cf + 1)) := by gcongr; linarith
              _ = ε / 2 := by field_simp
          linarith
  exact tendsto_nhds_unique ha_tends_lhs ha_tends_rhs

theorem conj_bdd {f : ℝ → ℂ}
    (hf : ∃ (C : ℝ), ∀ (t : ℝ), ‖f t‖ ≤ C) :
    ∃ (C : ℝ), ∀ (t : ℝ), ‖starRingEnd ℂ (f t)‖ ≤ C := by
  obtain ⟨C, hC⟩ := hf
  exact ⟨C, fun t => by rw [RCLike.norm_conj]; exact hC t⟩

theorem integralBoundedContinuous_add (E : ProjectionValuedMeasure H)
    (f g : ℝ → ℂ) (hf : ∃ (C : ℝ), ∀ (t : ℝ), ‖f t‖ ≤ C)
    (hg : ∃ (C : ℝ), ∀ (t : ℝ), ‖g t‖ ≤ C)
    (hfc : Continuous f) (hgc : Continuous g) :
    integralBoundedContinuous E (f + g) (add_bdd hf hg) (hfc.add hgc)
      = integralBoundedContinuous E f hf hfc
        + integralBoundedContinuous E g hg hgc := by
  ext x
  simp only [ContinuousLinearMap.add_apply]
  have hfg_conv := integralBoundedContinuous_tendsto_stepApprox E (f + g)
    (add_bdd hf hg) (hfc.add hgc) x
  have hf_conv := integralBoundedContinuous_tendsto_stepApprox E f hf hfc x
  have hg_conv := integralBoundedContinuous_tendsto_stepApprox E g hg hgc x
  have hstep_eq : ∀ n, (stepApprox E (f + g) n) x =
      (stepApprox E f n) x + (stepApprox E g n) x := by
    intro n
    exact ContinuousLinearMap.ext_iff.mp (stepApprox_add E f g n) x
  have hsum_conv : Filter.Tendsto
      (fun n => (stepApprox E f n) x + (stepApprox E g n) x)
      Filter.atTop
      (nhds ((integralBoundedContinuous E f hf hfc) x +
             (integralBoundedContinuous E g hg hgc) x)) :=
    hf_conv.add hg_conv
  have hfg_eq_sum : Filter.Tendsto
      (fun n => (stepApprox E (f + g) n) x)
      Filter.atTop
      (nhds ((integralBoundedContinuous E f hf hfc) x +
             (integralBoundedContinuous E g hg hgc) x)) :=
    hsum_conv.congr (fun n => (hstep_eq n).symm)
  exact tendsto_nhds_unique hfg_conv hfg_eq_sum

theorem integralBoundedContinuous_smul (E : ProjectionValuedMeasure H)
    (c : ℂ) (f : ℝ → ℂ) (hf : ∃ (C : ℝ), ∀ (t : ℝ), ‖f t‖ ≤ C)
    (hfc : Continuous f) :
    integralBoundedContinuous E (c • f) (smul_bdd c hf) (hfc.const_smul c)
      = c • integralBoundedContinuous E f hf hfc := by
  ext x
  simp only [ContinuousLinearMap.smul_apply]
  have hcf_conv := integralBoundedContinuous_tendsto_stepApprox E (c • f)
    (smul_bdd c hf) (hfc.const_smul c) x
  have hf_conv := integralBoundedContinuous_tendsto_stepApprox E f hf hfc x
  have hstep_eq : ∀ n, (stepApprox E (c • f) n) x = c • (stepApprox E f n) x := by
    intro n
    rw [stepApprox_smul E c f n, ContinuousLinearMap.smul_apply]
  have hscaled_conv : Filter.Tendsto
      (fun n => c • (stepApprox E f n) x) Filter.atTop
      (nhds (c • (integralBoundedContinuous E f hf hfc) x)) :=
    hf_conv.const_smul c
  have hcf_eq_scaled : Filter.Tendsto
      (fun n => (stepApprox E (c • f) n) x) Filter.atTop
      (nhds (c • (integralBoundedContinuous E f hf hfc) x)) :=
    hscaled_conv.congr (fun n => (hstep_eq n).symm)
  exact tendsto_nhds_unique hcf_conv hcf_eq_scaled

theorem integralBoundedContinuous_neg (E : ProjectionValuedMeasure H)
    (f : ℝ → ℂ) (hf : ∃ (C : ℝ), ∀ (t : ℝ), ‖f t‖ ≤ C)
    (hfc : Continuous f) :
    integralBoundedContinuous E (-f) (neg_bdd hf) hfc.neg
      = - integralBoundedContinuous E f hf hfc := by
  ext x
  simp only [ContinuousLinearMap.neg_apply]
  have hnf_conv := integralBoundedContinuous_tendsto_stepApprox E (-f)
    (neg_bdd hf) hfc.neg x
  have hf_conv := integralBoundedContinuous_tendsto_stepApprox E f hf hfc x
  have hstep_eq : ∀ n, (stepApprox E (-f) n) x = - (stepApprox E f n) x := by
    intro n
    rw [stepApprox_neg E f n, ContinuousLinearMap.neg_apply]
  have hneg_conv : Filter.Tendsto
      (fun n => - (stepApprox E f n) x) Filter.atTop
      (nhds (- (integralBoundedContinuous E f hf hfc) x)) :=
    hf_conv.neg
  have hnf_eq_neg : Filter.Tendsto
      (fun n => (stepApprox E (-f) n) x) Filter.atTop
      (nhds (- (integralBoundedContinuous E f hf hfc) x)) :=
    hneg_conv.congr (fun n => (hstep_eq n).symm)
  exact tendsto_nhds_unique hnf_conv hnf_eq_neg

theorem integralBoundedContinuous_sub (E : ProjectionValuedMeasure H)
    (f g : ℝ → ℂ) (hf : ∃ (C : ℝ), ∀ (t : ℝ), ‖f t‖ ≤ C)
    (hg : ∃ (C : ℝ), ∀ (t : ℝ), ‖g t‖ ≤ C)
    (hfc : Continuous f) (hgc : Continuous g) :
    integralBoundedContinuous E (f - g) (sub_bdd hf hg) (hfc.sub hgc)
      = integralBoundedContinuous E f hf hfc - integralBoundedContinuous E g hg hgc := by
  ext x
  simp only [ContinuousLinearMap.sub_apply]
  have hfg_conv := integralBoundedContinuous_tendsto_stepApprox E (f - g)
    (sub_bdd hf hg) (hfc.sub hgc) x
  have hf_conv := integralBoundedContinuous_tendsto_stepApprox E f hf hfc x
  have hg_conv := integralBoundedContinuous_tendsto_stepApprox E g hg hgc x
  have hstep_eq : ∀ n, (stepApprox E (f - g) n) x =
      (stepApprox E f n) x - (stepApprox E g n) x := by
    intro n
    rw [stepApprox_sub' E f g n, ContinuousLinearMap.sub_apply]
  have hsub_conv : Filter.Tendsto
      (fun n => (stepApprox E f n) x - (stepApprox E g n) x) Filter.atTop
      (nhds ((integralBoundedContinuous E f hf hfc) x
             - (integralBoundedContinuous E g hg hgc) x)) :=
    hf_conv.sub hg_conv
  have hfg_eq_sub : Filter.Tendsto
      (fun n => (stepApprox E (f - g) n) x) Filter.atTop
      (nhds ((integralBoundedContinuous E f hf hfc) x
             - (integralBoundedContinuous E g hg hgc) x)) :=
    hsub_conv.congr (fun n => (hstep_eq n).symm)
  exact tendsto_nhds_unique hfg_conv hfg_eq_sub

theorem integralBoundedContinuous_zero (E : ProjectionValuedMeasure H) :
    integralBoundedContinuous E (fun _ => (0 : ℂ)) ⟨0, fun _ => by simp⟩
        continuous_const
      = 0 := by
  ext x
  have htend := integralBoundedContinuous_tendsto_stepApprox E
    (fun _ => (0 : ℂ)) ⟨0, fun _ => by simp⟩ continuous_const x
  have heq : (fun n => (stepApprox E (fun _ => (0 : ℂ)) n) x)
           = (fun _ : ℕ => (0 : H)) := by
    funext n
    rw [stepApprox_zero]
    rfl
  rw [heq] at htend
  simp only [ContinuousLinearMap.zero_apply]
  exact tendsto_nhds_unique htend tendsto_const_nhds

private theorem inner_stepApprox_adjoint (E : ProjectionValuedMeasure H)
    (f : ℝ → ℂ) (n : ℕ) (x y : H) :
    @inner ℂ H _ ((stepApprox E f n) x) y =
    @inner ℂ H _ x ((stepApprox E (fun t => starRingEnd ℂ (f t)) n) y) := by
  simp only [stepApprox, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply]
  rw [sum_inner]
  rw [inner_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [inner_smul_left]
  rw [inner_smul_right]
  congr 1
  exact (E.proj _).self_adjoint x y

theorem integralBoundedContinuous_adjoint
    (E : ProjectionValuedMeasure H)
    (f : ℝ → ℂ) (hf : ∃ (C : ℝ), ∀ (t : ℝ), ‖f t‖ ≤ C)
    (hfc : Continuous f) (x y : H) :
    @inner ℂ H _ (integralBoundedContinuous E f hf hfc x) y =
    @inner ℂ H _ x
      (integralBoundedContinuous E (fun t => starRingEnd ℂ (f t))
        (conj_bdd hf) (continuous_star.comp hfc) y) := by
  have hfc_conj : Continuous (fun t => starRingEnd ℂ (f t)) :=
    continuous_star.comp hfc
  have hf_conv := integralBoundedContinuous_tendsto_stepApprox E f hf hfc x
  have hfbar_conv := integralBoundedContinuous_tendsto_stepApprox E
    (fun t => starRingEnd ℂ (f t)) (conj_bdd hf) hfc_conj y
  have hLHS : Filter.Tendsto
      (fun n => @inner ℂ H _ ((stepApprox E f n) x) y)
      Filter.atTop
      (nhds (@inner ℂ H _ (integralBoundedContinuous E f hf hfc x) y)) :=
    Filter.Tendsto.inner hf_conv tendsto_const_nhds
  have hRHS : Filter.Tendsto
      (fun n => @inner ℂ H _ x
        ((stepApprox E (fun t => starRingEnd ℂ (f t)) n) y))
      Filter.atTop
      (nhds (@inner ℂ H _ x
        (integralBoundedContinuous E (fun t => starRingEnd ℂ (f t))
          (conj_bdd hf) hfc_conj y))) :=
    tendsto_const_nhds.inner hfbar_conv
  have hstep_eq : ∀ n,
      @inner ℂ H _ ((stepApprox E f n) x) y =
      @inner ℂ H _ x
        ((stepApprox E (fun t => starRingEnd ℂ (f t)) n) y) :=
    fun n => inner_stepApprox_adjoint E f n x y
  have hRHS' : Filter.Tendsto
      (fun n => @inner ℂ H _ ((stepApprox E f n) x) y)
      Filter.atTop
      (nhds (@inner ℂ H _ x
        (integralBoundedContinuous E (fun t => starRingEnd ℂ (f t))
          (conj_bdd hf) hfc_conj y))) :=
    hRHS.congr (fun n => (hstep_eq n).symm)
  exact tendsto_nhds_unique hLHS hRHS'

def truncFun (f : ℝ → ℂ) (n : ℕ) : ℝ → ℂ :=
  fun t => if ‖f t‖ ≤ (n : ℝ) then f t else 0

theorem truncFun_bdd (f : ℝ → ℂ) (n : ℕ) :
    ∃ (C : ℝ), ∀ (t : ℝ), ‖truncFun f n t‖ ≤ C := by
  exact ⟨n, fun t => by
    unfold truncFun
    split_ifs with h
    · exact h
    · simp⟩

theorem truncFun_measurable (f : ℝ → ℂ) (n : ℕ) (hf : Measurable f) :
    Measurable (truncFun f n) := by
  show Measurable (fun t => if ‖f t‖ ≤ (n : ℝ) then f t else 0)
  exact Measurable.ite (measurableSet_preimage (Measurable.norm hf) measurableSet_Iic) hf measurable_const

def indicatorBdd (f : ℝ → ℂ) (n : ℕ) : ℝ → ℂ :=
  fun t => if ‖f t‖ ≤ (n : ℝ) then 1 else 0

theorem indicatorBdd_bdd (f : ℝ → ℂ) (n : ℕ) :
    ∃ (C : ℝ), ∀ (t : ℝ), ‖indicatorBdd f n t‖ ≤ C := by
  exact ⟨1, fun t => by
    unfold indicatorBdd
    split_ifs
    · simp
    · simp⟩

theorem indicatorBdd_measurable (f : ℝ → ℂ) (n : ℕ) (hf : Measurable f) :
    Measurable (indicatorBdd f n) := by
  show Measurable (fun t => if ‖f t‖ ≤ (n : ℝ) then (1 : ℂ) else 0)
  exact Measurable.ite (measurableSet_preimage (Measurable.norm hf) measurableSet_Iic) measurable_const measurable_const

private theorem truncFun_mul_indicatorBdd_bdd (f : ℝ → ℂ) (N : ℕ) (n : ℕ) (t : ℝ) :
    ‖(truncFun f n * indicatorBdd f N) t‖ ≤ (N : ℝ) := by
  simp only [Pi.mul_apply, truncFun, indicatorBdd]
  split_ifs with h1 h2
  ·
    simp only [mul_one]; exact h2
  ·
    simp
  ·
    simp
  ·
    simp

private theorem truncFun_mul_indicatorBdd_bdd' (f : ℝ → ℂ) (N : ℕ) (n : ℕ) :
    ∃ (C : ℝ), ∀ (t : ℝ), ‖(truncFun f n * indicatorBdd f N) t‖ ≤ C :=
  ⟨N, fun t => truncFun_mul_indicatorBdd_bdd f N n t⟩

private theorem stepApprox_indicatorBdd_eq_one (E : ProjectionValuedMeasure H)
    (f : ℝ → ℂ) (m : ℕ) (N : ℕ)
    (hN : ∀ k ∈ Finset.range (2 * m * 2 ^ m),
      let ik := (-(m : ℤ) * (2 : ℤ) ^ m + k : ℤ)
      let val := (ik : ℝ) / (2 : ℝ) ^ m
      ‖f val‖ ≤ (N : ℝ)) :
    stepApprox E (indicatorBdd f N) m = stepApprox E (fun _ => (1 : ℂ)) m := by
  ext x
  simp only [stepApprox, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply]
  apply Finset.sum_congr rfl
  intro k hk
  have hval : ‖f ((↑(-(↑m : ℤ) * (2 : ℤ) ^ m + ↑k) : ℝ) / (2 : ℝ) ^ m)‖ ≤ (N : ℝ) := by
    have := hN k hk; exact this
  show indicatorBdd f N _ • _ = 1 • _
  congr 1
  simp only [indicatorBdd]
  rw [if_pos]
  convert hval using 2
  push_cast
  ring

private theorem exists_stepApprox_indicatorBdd_eq_one (E : ProjectionValuedMeasure H)
    (f : ℝ → ℂ) (m : ℕ) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
    stepApprox E (indicatorBdd f N) m = stepApprox E (fun _ => (1 : ℂ)) m := by
  by_cases hS : (Finset.range (2 * m * 2^m)).Nonempty
  ·
    set g : ℕ → ℕ := fun k =>
      let ik := (-(m : ℤ) * (2 : ℤ)^m + (k : ℤ))
      let val := (ik : ℝ) / (2 : ℝ)^m
      ⌈‖f val‖⌉₊
    set vals := (Finset.range (2 * m * 2^m)).image g
    have hvals_ne : vals.Nonempty := Finset.Nonempty.image hS g
    refine ⟨vals.sup' hvals_ne id, fun N hN => ?_⟩
    apply stepApprox_indicatorBdd_eq_one
    intro k hk
    simp only
    have hk_mem : g k ∈ vals := Finset.mem_image_of_mem g hk
    show ‖f _‖ ≤ (N : ℝ)
    have h1 : ‖f _‖ ≤ ↑(g k) := Nat.le_ceil _
    have h2 : g k ≤ vals.sup' hvals_ne id := Finset.le_sup' id hk_mem
    have h3 : vals.sup' hvals_ne id ≤ N := hN
    calc ‖f _‖ ≤ ↑(g k) := h1
      _ ≤ ↑(vals.sup' hvals_ne id) := Nat.cast_le.mpr h2
      _ ≤ ↑N := Nat.cast_le.mpr h3
  ·
    have hzero : 2 * m * 2 ^ m = 0 := by
      by_contra h
      exact hS (Finset.nonempty_range_iff.mpr h)
    refine ⟨0, fun N _ => ?_⟩
    ext x
    simp only [stepApprox, hzero, Finset.range_zero, Finset.sum_empty]

namespace IndicatorBddRefutation

open Filter Set

open Classical in
noncomputable def dpvm (θ : ℝ) : ProjectionValuedMeasure ℂ where
  proj S := if θ ∈ S then OrthogonalProjection.id else OrthogonalProjection.zero
  proj_empty := if_neg (Set.notMem_empty θ)
  proj_univ := if_pos (Set.mem_univ θ)
  proj_inter S T := by
    by_cases hS : θ ∈ S <;> by_cases hT : θ ∈ T <;>
      simp [Set.mem_inter_iff, hS, hT, OrthogonalProjection.id,
        OrthogonalProjection.zero, ContinuousLinearMap.comp_zero,
        ContinuousLinearMap.zero_comp]
  proj_iUnion_disjoint g hdisj x := by
    by_cases hU : θ ∈ ⋃ i, g i
    · obtain ⟨i₀, hi₀⟩ := Set.mem_iUnion.mp hU
      rw [if_pos hU]
      have hterm : ∀ i : ℕ,
          ((if θ ∈ g i then OrthogonalProjection.id
            else OrthogonalProjection.zero (H := ℂ)).toClm x)
            = if i = i₀ then x else 0 := by
        intro i
        by_cases hii : i = i₀
        · subst hii; rw [if_pos hi₀, if_pos rfl]; rfl
        · have hnot : θ ∉ g i := fun hmem =>
            Set.disjoint_left.mp (hdisj hii) hmem hi₀
          rw [if_neg hnot, if_neg hii]; rfl
      apply tendsto_atTop_of_eventually_const (i₀ := i₀ + 1)
      intro m hm
      calc (Finset.range m).sum (fun i =>
              (if θ ∈ g i then OrthogonalProjection.id
               else OrthogonalProjection.zero (H := ℂ)).toClm x)
          = (Finset.range m).sum (fun i => if i = i₀ then x else 0) :=
            Finset.sum_congr rfl (fun i _ => hterm i)
        _ = x := by
            rw [Finset.sum_ite_eq' (Finset.range m) i₀ (fun _ => x)]
            rw [if_pos (Finset.mem_range.mpr (by omega))]
    · rw [if_neg hU]
      have hall : ∀ i : ℕ, θ ∉ g i := fun i hmem =>
        hU (Set.mem_iUnion.mpr ⟨i, hmem⟩)
      have hz : ∀ m, (Finset.range m).sum (fun i =>
          (if θ ∈ g i then OrthogonalProjection.id
           else OrthogonalProjection.zero (H := ℂ)).toClm x) = 0 := by
        intro m
        refine Finset.sum_eq_zero (fun i _ => ?_)
        rw [if_neg (hall i)]; rfl
      simp only [hz]
      have hzz : (OrthogonalProjection.zero (H := ℂ)).toClm x = 0 := rfl
      rw [hzz]
      exact tendsto_const_nhds

lemma dpvm_id_of_mem {θ : ℝ} {S : Set ℝ} (h : θ ∈ S) (x : ℂ) :
    ((dpvm θ).proj S).toClm x = x := by
  unfold dpvm; simp only [if_pos h]; rfl

lemma dpvm_zero_of_notMem {θ : ℝ} {S : Set ℝ} (h : θ ∉ S) (x : ℂ) :
    ((dpvm θ).proj S).toClm x = 0 := by
  unfold dpvm; simp only [if_neg h]; rfl

def bad : ℝ → ℂ := fun t => (((|t - 1 / 3|)⁻¹ : ℝ) : ℂ)

lemma bad_meas : Measurable bad := by unfold bad; fun_prop

lemma bad_at_third : bad (1 / 3) = 0 := by unfold bad; norm_num

lemma norm_bad (t : ℝ) : ‖bad t‖ = (|t - 1 / 3|)⁻¹ := by
  unfold bad
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]

lemma borel_reading_gives_id (N : ℕ) (x : ℂ) :
    ((dpvm (1 / 3)).proj {t : ℝ | ‖bad t‖ ≤ (N : ℝ)}).toClm x = x := by
  refine dpvm_id_of_mem ?_ x
  show ‖bad (1 / 3)‖ ≤ (N : ℝ)
  rw [bad_at_third]
  simpa using (Nat.cast_nonneg N : (0:ℝ) ≤ (N:ℝ))

lemma not_dyadic (n : ℕ) (m : ℤ) : ((m : ℝ) / ((2 ^ n : ℕ) : ℝ)) ≠ 1 / 3 := by
  intro h
  have hpos : (0 : ℝ) < ((2 ^ n : ℕ) : ℝ) := by positivity
  have h3 : (m : ℝ) * 3 = ((2 ^ n : ℕ) : ℝ) := by field_simp at h; linarith
  have h4 : (m * 3 : ℤ) = ((2 ^ n : ℕ) : ℤ) := by exact_mod_cast h3
  have hdvd : ((3 : ℕ) : ℤ) ∣ ((2 ^ n : ℕ) : ℤ) := ⟨m, by push_cast at h4 ⊢; linarith⟩
  have hn3 : (3 : ℕ) ∣ 2 ^ n := by exact_mod_cast hdvd
  have h32 : (3 : ℕ) ∣ 2 := Nat.Prime.dvd_of_dvd_pow Nat.prime_three hn3
  norm_num at h32

lemma step_collapses (N n : ℕ) (hn : (N : ℝ) ≤ 2 ^ n) :
    stepApprox (dpvm (1 / 3)) (indicatorBdd bad N) n = 0 := by
  rw [stepApprox]
  refine Finset.sum_eq_zero (fun k _ => ?_)
  set v : ℝ := (((-(n : ℤ) * (2 ^ n : ℕ) + (k : ℤ)) : ℤ) : ℝ) / ((2 ^ n : ℕ) : ℝ) with hv
  by_cases hmem : (1 / 3 : ℝ) ∈ Ico v (v + 1 / ((2 ^ n : ℕ) : ℝ))
  · obtain ⟨h1, h2⟩ := hmem
    have h2n : (0 : ℝ) < ((2 ^ n : ℕ) : ℝ) := by positivity
    have h2n' : ((2 ^ n : ℕ) : ℝ) = (2 : ℝ) ^ n := by push_cast; ring
    have hne : v ≠ 1 / 3 := not_dyadic n _
    have hlt : v < 1 / 3 := lt_of_le_of_ne h1 hne
    have hdpos : (0 : ℝ) < |v - 1 / 3| := by
      rw [abs_pos]; intro hz; exact hne (by linarith)
    have hdlt : |v - 1 / 3| < 1 / ((2 ^ n : ℕ) : ℝ) := by
      rw [abs_of_neg (by linarith : v - 1 / 3 < 0)]; linarith
    have hprod : (N : ℝ) * |v - 1 / 3| < 1 := by
      have hs1 : (N : ℝ) * |v - 1 / 3| ≤ ((2 ^ n : ℕ) : ℝ) * |v - 1 / 3| := by
        refine mul_le_mul_of_nonneg_right ?_ (le_of_lt hdpos)
        rw [h2n']; exact hn
      have hs2 : ((2 ^ n : ℕ) : ℝ) * |v - 1 / 3|
          < ((2 ^ n : ℕ) : ℝ) * (1 / ((2 ^ n : ℕ) : ℝ)) :=
        mul_lt_mul_of_pos_left hdlt h2n
      have hone : ((2 ^ n : ℕ) : ℝ) * (1 / ((2 ^ n : ℕ) : ℝ)) = 1 := by field_simp
      linarith
    have hinv : (N : ℝ) < (|v - 1 / 3|)⁻¹ :=
      lt_of_mul_lt_mul_right
        (by rw [inv_mul_cancel₀ (ne_of_gt hdpos)]; exact hprod) (le_of_lt hdpos)
    have hcoef : indicatorBdd bad N v = 0 := by
      unfold indicatorBdd
      rw [if_neg]
      rw [norm_bad]
      exact not_le.mpr hinv
    show indicatorBdd bad N v • _ = 0
    rw [hcoef, zero_smul]
  · show indicatorBdd bad N v • ((dpvm (1/3)).proj _).toClm = 0
    have hz : ((dpvm (1/3)).proj (Ico v (v + 1 / ((2 ^ n : ℕ) : ℝ)))).toClm
        = (0 : ℂ →L[ℂ] ℂ) :=
      ContinuousLinearMap.ext (fun y => dpvm_zero_of_notMem hmem y)
    rw [hz, smul_zero]

lemma step_tendsto (N : ℕ) (y : ℂ) :
    Tendsto (fun n => (stepApprox (dpvm (1 / 3)) (indicatorBdd bad N) n) y)
      atTop (nhds 0) := by
  have hbig : ∀ n : ℕ, N ≤ n → (N : ℝ) ≤ 2 ^ n := by
    intro n hnn
    calc (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hnn
      _ ≤ 2 ^ n := by exact_mod_cast Nat.le_of_lt Nat.lt_two_pow_self
  refine tendsto_atTop_of_eventually_const (i₀ := N) (fun n hnn => ?_)
  rw [step_collapses N n (hbig n hnn)]
  rfl

lemma control_const_one :
    (stepApprox (dpvm (1 / 3)) (fun _ => (1 : ℂ)) 1) (1 : ℂ) = (1 : ℂ) := by
  rw [stepApprox]
  norm_num [Finset.sum_range_succ, dpvm, Set.mem_Ico,
    OrthogonalProjection.zero, OrthogonalProjection.id]

lemma control_bad_nonzero :
    (stepApprox (dpvm (1 / 3)) (indicatorBdd bad 12) 2) (1 : ℂ) = (1 : ℂ) := by
  rw [stepApprox]
  norm_num [Finset.sum_range_succ, dpvm, Set.mem_Ico, indicatorBdd, norm_bad,
    OrthogonalProjection.zero, OrthogonalProjection.id]

theorem dyadic_reading_refuted
    (Ib : ProjectionValuedMeasure ℂ → (ℝ → ℂ) → (ℂ →L[ℂ] ℂ))
    (hIb : ∀ (E : ProjectionValuedMeasure ℂ) (f : ℝ → ℂ) (l : ℂ),
      Tendsto (fun n => (stepApprox E f n) (1 : ℂ)) atTop (nhds l) → (Ib E f) 1 = l)
    (h : ∀ (E : ProjectionValuedMeasure ℂ) (f : ℝ → ℂ), Measurable f →
      Tendsto (fun N : ℕ => (Ib E (indicatorBdd f N)) 1) atTop (nhds 1)) : False := by
  have key : ∀ N : ℕ, (Ib (dpvm (1 / 3)) (indicatorBdd bad N)) 1 = 0 :=
    fun N => hIb _ _ 0 (step_tendsto N 1)
  have hax := h (dpvm (1 / 3)) bad bad_meas
  simp only [key] at hax
  exact one_ne_zero (tendsto_nhds_unique hax tendsto_const_nhds)

noncomputable def IbW (E : ProjectionValuedMeasure ℂ) (f : ℝ → ℂ) : ℂ →L[ℂ] ℂ :=
  (limUnder atTop (fun n => (stepApprox E f n) (1 : ℂ))) • ContinuousLinearMap.id ℂ ℂ

lemma IbW_spec (E : ProjectionValuedMeasure ℂ) (f : ℝ → ℂ) (l : ℂ)
    (hl : Tendsto (fun n => (stepApprox E f n) (1 : ℂ)) atTop (nhds l)) :
    (IbW E f) 1 = l := by
  unfold IbW; simp [hl.limUnder_eq]

end IndicatorBddRefutation

assert_no_sorry IndicatorBddRefutation.dyadic_reading_refuted
assert_no_sorry IndicatorBddRefutation.IbW_spec
assert_no_sorry IndicatorBddRefutation.control_const_one
assert_no_sorry IndicatorBddRefutation.control_bad_nonzero
assert_no_sorry IndicatorBddRefutation.borel_reading_gives_id

assert_pure_kernel IndicatorBddRefutation.dyadic_reading_refuted
assert_pure_kernel IndicatorBddRefutation.IbW_spec
assert_pure_kernel IndicatorBddRefutation.step_tendsto

private def bddSet (f : ℝ → ℂ) (N : ℕ) : Set ℝ := {t : ℝ | ‖f t‖ ≤ (N : ℝ)}

private theorem bddSet_measurable {f : ℝ → ℂ} (hf : Measurable f) (N : ℕ) :
    MeasurableSet (bddSet f N) :=
  measurableSet_le (hf.norm) measurable_const

private theorem indicatorBdd_eq_indicator (f : ℝ → ℂ) (N : ℕ) :
    indicatorBdd f N = fun t => (bddSet f N).indicator (fun _ => (1 : ℂ)) t := by
  funext t
  by_cases h : ‖f t‖ ≤ (N : ℝ)
  · simp [indicatorBdd, bddSet, h, Set.indicator_of_mem]
  · simp [indicatorBdd, bddSet, h, Set.indicator_of_notMem]

private theorem bddSet_monotone (f : ℝ → ℂ) : Monotone (bddSet f) := by
  intro N M hNM t ht
  have hcast : (N : ℝ) ≤ (M : ℝ) := Nat.cast_le.mpr hNM
  exact le_trans ht hcast

private theorem bddSet_iUnion (f : ℝ → ℂ) : (⋃ N : ℕ, bddSet f N) = Set.univ := by
  ext t
  simp only [Set.mem_iUnion, Set.mem_univ, iff_true, bddSet, Set.mem_setOf_eq]
  obtain ⟨N, hN⟩ := exists_nat_ge ‖f t‖
  exact ⟨N, hN⟩

theorem pvmBorelOp_indicatorBdd_tendsto (E : ProjectionValuedMeasure H)
    (f : ℝ → ℂ) (hf : Measurable f) (x : H)
    (hm : ∀ N : ℕ, Measurable (fun t => (bddSet f N).indicator (fun _ => (1 : ℂ)) t))
    (hb : ∀ N : ℕ, ∀ t : ℝ, ‖(bddSet f N).indicator (fun _ => (1 : ℂ)) t‖ ≤ 1) :
    Filter.Tendsto (fun N : ℕ =>
      (pvmBorelOp E (fun t => (bddSet f N).indicator (fun _ => (1 : ℂ)) t)
        (hm N) (hb N)) x) Filter.atTop (nhds x) := by
  have hstep : ∀ N : ℕ,
      (pvmBorelOp E (fun t => (bddSet f N).indicator (fun _ => (1 : ℂ)) t) (hm N) (hb N)) x
        = (E.proj (bddSet f N)).toClm x := by
    intro N
    rw [pvmBorelOp_indicator E (bddSet_measurable hf N) (hm N) (hb N)]
  simp only [hstep]
  have hlim := tendsto_proj_iUnion_of_monotone E (bddSet_monotone f) x
  rw [bddSet_iUnion, E.proj_univ] at hlim
  simpa [OrthogonalProjection.id] using hlim

assert_no_sorry pvmBorelOp_indicatorBdd_tendsto
assert_pure_kernel ProjectionValuedMeasure.pvmBorelOp_indicatorBdd_tendsto

private theorem bddSet_indicator_measurable {f : ℝ → ℂ} (hf : Measurable f) (N : ℕ) :
    Measurable (fun t => (bddSet f N).indicator (fun _ => (1 : ℂ)) t) :=
  measurable_const.indicator (bddSet_measurable hf N)

private theorem bddSet_indicator_norm_le (f : ℝ → ℂ) (N : ℕ) (t : ℝ) :
    ‖(bddSet f N).indicator (fun _ => (1 : ℂ)) t‖ ≤ 1 := by
  by_cases h : t ∈ bddSet f N <;> simp [Set.indicator_of_mem, Set.indicator_of_notMem, h]

theorem pvmBorelOp_indicatorBdd_tendsto_axiom_form (E : ProjectionValuedMeasure H)
    (f : ℝ → ℂ) (hf : Measurable f) (x : H)
    (hm : ∀ N : ℕ, Measurable (indicatorBdd f N))
    (hb : ∀ (N : ℕ) (t : ℝ), ‖indicatorBdd f N t‖ ≤ 1) :
    Filter.Tendsto (fun N : ℕ => (pvmBorelOp E (indicatorBdd f N) (hm N) (hb N)) x)
      Filter.atTop (nhds x) := by
  have heq : ∀ N : ℕ, pvmBorelOp E (indicatorBdd f N) (hm N) (hb N)
      = pvmBorelOp E (fun t => (bddSet f N).indicator (fun _ => (1 : ℂ)) t)
          (bddSet_indicator_measurable hf N) (bddSet_indicator_norm_le f N) :=
    fun N => pvmBorelOp_congr E (indicatorBdd_eq_indicator f N) _ _ _ _
  simp only [heq]
  exact pvmBorelOp_indicatorBdd_tendsto E f hf x
    (bddSet_indicator_measurable hf) (bddSet_indicator_norm_le f)

assert_no_sorry pvmBorelOp_indicatorBdd_tendsto_axiom_form
assert_pure_kernel ProjectionValuedMeasure.pvmBorelOp_indicatorBdd_tendsto_axiom_form

private theorem conj_truncFun_mul_eq (f : ℝ → ℂ) (n m : ℕ) (hnm : n ≤ m)
    (t : ℝ) :
    starRingEnd ℂ (truncFun f n t) * truncFun f m t =
    starRingEnd ℂ (truncFun f n t) * truncFun f n t := by
  simp only [truncFun]
  split_ifs with h1 h2
  ·
    rfl
  ·
    exact absurd (h1.trans (Nat.cast_le.mpr hnm)) h2
  ·
    simp [map_zero]
  ·
    simp [map_zero]

end ProjectionValuedMeasure

structure ProjectionValuedMeasure4 (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] where
  proj : Set (Fin 4 → ℝ) → OrthogonalProjection H
  proj_empty : proj ∅ = OrthogonalProjection.zero
  proj_univ : proj Set.univ = OrthogonalProjection.id
  proj_inter : ∀ (S T : Set (Fin 4 → ℝ)),
    (proj (S ∩ T)).toClm = (proj S).toClm.comp (proj T).toClm
  proj_iUnion_disjoint : ∀ (f : ℕ → Set (Fin 4 → ℝ)), Pairwise (Disjoint on f) →
    ∀ (x : H), Filter.Tendsto
      (fun n => Finset.sum (Finset.range n) (fun i => (proj (f i)).toClm x))
      Filter.atTop (nhds ((proj (⋃ i, f i)).toClm x))

noncomputable def ProjectionValuedMeasure4.marginalPVM
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (E4 : ProjectionValuedMeasure4 H) (μ : Fin 4) :
    ProjectionValuedMeasure H where
  proj S := E4.proj ((fun p => p μ) ⁻¹' S)
  proj_empty := by rw [Set.preimage_empty, E4.proj_empty]
  proj_univ := by rw [Set.preimage_univ, E4.proj_univ]
  proj_inter S T := by rw [Set.preimage_inter, E4.proj_inter]
  proj_iUnion_disjoint f hf x := by
    have hdisj : Pairwise
        (Disjoint on fun i => (fun p : Fin 4 → ℝ => p μ) ⁻¹' f i) :=
      fun i j hij => (hf hij).preimage _
    have h := E4.proj_iUnion_disjoint _ hdisj x
    rwa [← Set.preimage_iUnion] at h

open Classical in
noncomputable def diracPVM4 (p₀ : Fin 4 → ℝ) : ProjectionValuedMeasure4 H where
  proj S := if p₀ ∈ S then OrthogonalProjection.id else OrthogonalProjection.zero
  proj_empty := by simp
  proj_univ := by simp
  proj_inter S T := by
    have hz : (OrthogonalProjection.zero (H := H)).toClm = 0 := rfl
    have hi : (OrthogonalProjection.id (H := H)).toClm = ContinuousLinearMap.id ℂ H := rfl
    by_cases hS : p₀ ∈ S <;> by_cases hT : p₀ ∈ T <;>
      simp [hS, hT, hz, hi]
  proj_iUnion_disjoint f hf x := by
    have hz : (OrthogonalProjection.zero (H := H)).toClm = 0 := rfl
    have hi : (OrthogonalProjection.id (H := H)).toClm = ContinuousLinearMap.id ℂ H := rfl
    by_cases h : p₀ ∈ ⋃ i, f i
    ·
      obtain ⟨i₀, hi₀⟩ := Set.mem_iUnion.mp h
      have hnot : ∀ j, j ≠ i₀ → p₀ ∉ f j := fun j hj hmem =>
        Set.disjoint_left.mp (hf hj) hmem hi₀
      simp only [h, if_true, hi, ContinuousLinearMap.id_apply]
      refine tendsto_atTop_of_eventually_const (i₀ := i₀ + 1) (fun n hn => ?_)
      rw [Finset.sum_eq_single i₀]
      · simp [hi₀, hi]
      · intro j _ hj
        simp [hnot j hj, hz]
      · intro hi₀n
        exact absurd (Finset.mem_range.mpr (by omega)) hi₀n
    ·
      have hnot : ∀ j, p₀ ∉ f j := fun j hmem => h (Set.mem_iUnion.mpr ⟨j, hmem⟩)
      simp only [h, if_false, hz, ContinuousLinearMap.zero_apply, hnot,
        Finset.sum_const_zero]
      exact tendsto_const_nhds

theorem projectionValuedMeasure4_nonempty : Nonempty (ProjectionValuedMeasure4 H) :=
  ⟨diracPVM4 (fun _ => 0)⟩

assert_no_sorry projectionValuedMeasure4_nonempty
assert_pure_kernel projectionValuedMeasure4_nonempty

end PhysProof

namespace PhysProof
assert_no_sorry ProjectionValuedMeasure.tendsto_proj_Ico_to_id
assert_no_sorry ProjectionValuedMeasure.stepApprox_one
assert_no_sorry ProjectionValuedMeasure.const_one_bdd
assert_no_sorry ProjectionValuedMeasure.coveringFamily_disjoint
assert_no_sorry ProjectionValuedMeasure.coveringFamily_iUnion_eq
assert_no_sorry ProjectionValuedMeasure.coveringFamily_partial_sum
assert_no_sorry ProjectionValuedMeasure.cauchySeq_stepApprox
assert_no_sorry ProjectionValuedMeasure.stepApprox_stepFun_same_level
assert_no_sorry ProjectionValuedMeasure.stepApprox_refine_one_step
assert_no_sorry ProjectionValuedMeasure.norm_pvmIntegralMap_le
assert_no_sorry ProjectionValuedMeasure.cauchySeq_stepApprox_fixed
assert_no_sorry ProjectionValuedMeasure.stepApprox_stepFun_eq
assert_no_sorry ProjectionValuedMeasure.smul_bdd
assert_no_sorry ProjectionValuedMeasure.neg_bdd
assert_no_sorry ProjectionValuedMeasure.sub_bdd
assert_no_sorry ProjectionValuedMeasure.integralBoundedContinuous_smul
assert_no_sorry ProjectionValuedMeasure.integralBoundedContinuous_neg
assert_no_sorry ProjectionValuedMeasure.integralBoundedContinuous_sub
assert_no_sorry ProjectionValuedMeasure.norm_pvmIntegralOp_le
assert_pure_kernel ProjectionValuedMeasure.norm_pvmIntegralOp_le
assert_pure_kernel ProjectionValuedMeasure.pvmIntegralOp
assert_pure_kernel ProjectionValuedMeasure.norm_pvmIntegralMap_le
assert_pure_kernel ProjectionValuedMeasure.integralBoundedContinuous

end PhysProof
