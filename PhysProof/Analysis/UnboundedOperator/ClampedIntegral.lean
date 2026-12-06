import PhysProof.Analysis.UnboundedOperator.PVMIntegration
import PhysProof.Util.AssertPureKernel
import Mathlib.Util.AssertNoSorry

/-! Clamp-based unbounded calculus (ClampedIntegral) — Builds an unbounded functional calculus for the identity symbol entirely on the axiom-free continuous route. -/

noncomputable section

namespace PhysProof

open Filter MeasureTheory Set Function

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

namespace ProjectionValuedMeasure

def clampId (N : ℕ) : ℝ → ℂ :=
  fun t => ((max (-(N : ℝ)) (min (N : ℝ) t) : ℝ) : ℂ)

theorem clampId_continuous (N : ℕ) : Continuous (clampId N) := by
  unfold clampId
  exact Complex.continuous_ofReal.comp
    (continuous_const.max (continuous_const.min continuous_id))

theorem norm_clampId_le (N : ℕ) (t : ℝ) : ‖clampId N t‖ ≤ (N : ℝ) := by
  unfold clampId
  rw [Complex.norm_real, Real.norm_eq_abs, abs_le]
  exact ⟨le_max_left _ _,
    max_le (neg_le_self (Nat.cast_nonneg N)) (min_le_left _ _)⟩

theorem clampId_bdd (N : ℕ) : ∃ (C : ℝ), ∀ (t : ℝ), ‖clampId N t‖ ≤ C :=
  ⟨(N : ℝ), norm_clampId_le N⟩

theorem norm_clampId_le_abs (N : ℕ) (t : ℝ) : ‖clampId N t‖ ≤ |t| := by
  unfold clampId
  rw [Complex.norm_real, Real.norm_eq_abs, abs_le]
  constructor
  · rcases le_or_gt 0 t with ht | ht
    · exact le_trans (neg_nonpos.mpr (abs_nonneg t))
        (le_trans (le_min (Nat.cast_nonneg N) ht) (le_max_right _ _))
    · have habs : -|t| = t := by rw [abs_of_neg ht, neg_neg]
      rw [habs]
      exact le_trans (le_min (le_trans ht.le (Nat.cast_nonneg N)) le_rfl)
        (le_max_right _ _)
  · exact max_le (le_trans (neg_nonpos.mpr (Nat.cast_nonneg N)) (abs_nonneg t))
      (le_trans (min_le_right _ _) (le_abs_self t))

theorem clampId_of_abs_le (N : ℕ) {t : ℝ} (ht : |t| ≤ (N : ℝ)) :
    clampId N t = (t : ℂ) := by
  obtain ⟨h1, h2⟩ := abs_le.mp ht
  unfold clampId
  rw [min_eq_right h2, max_eq_right h1]

theorem norm_sub_clampId_le_abs (N : ℕ) (t : ℝ) :
    ‖(t : ℂ) - clampId N t‖ ≤ |t| := by
  unfold clampId
  rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_le]
  rcases le_or_gt 0 t with ht | ht
  · have hcl : max (-(N : ℝ)) (min (N : ℝ) t) = min (N : ℝ) t :=
      max_eq_right (le_min (neg_le_self (Nat.cast_nonneg N))
        (le_trans (neg_nonpos.mpr (Nat.cast_nonneg N)) ht))
    rw [hcl, abs_of_nonneg ht]
    have h1 : min (N : ℝ) t ≤ t := min_le_right _ _
    have h2 : (0 : ℝ) ≤ min (N : ℝ) t := le_min (Nat.cast_nonneg N) ht
    constructor <;> linarith
  · have hmin : min (N : ℝ) t = t :=
      min_eq_right (le_trans ht.le (Nat.cast_nonneg N))
    rw [hmin, abs_of_neg ht]
    have h1 : t ≤ max (-(N : ℝ)) t := le_max_right _ _
    have h2 : max (-(N : ℝ)) t ≤ 0 :=
      max_le (neg_nonpos.mpr (Nat.cast_nonneg N)) ht.le
    constructor <;> linarith

private theorem clamp_core_facts (n m : ℕ) (hnm : n ≤ m) (t : ℝ) :
    0 ≤ max (-(n : ℝ)) (min (n : ℝ) t) * max (-(m : ℝ)) (min (m : ℝ) t) ∧
      max (-(n : ℝ)) (min (n : ℝ) t) * max (-(n : ℝ)) (min (n : ℝ) t) ≤
        max (-(n : ℝ)) (min (n : ℝ) t) * max (-(m : ℝ)) (min (m : ℝ) t) := by
  rcases le_or_gt 0 t with ht | ht
  ·
    have hn : max (-(n : ℝ)) (min (n : ℝ) t) = min (n : ℝ) t :=
      max_eq_right (le_min (neg_le_self (Nat.cast_nonneg n))
        (le_trans (neg_nonpos.mpr (Nat.cast_nonneg n)) ht))
    have hm : max (-(m : ℝ)) (min (m : ℝ) t) = min (m : ℝ) t :=
      max_eq_right (le_min (neg_le_self (Nat.cast_nonneg m))
        (le_trans (neg_nonpos.mpr (Nat.cast_nonneg m)) ht))
    rw [hn, hm]
    have h0n : 0 ≤ min (n : ℝ) t := le_min (Nat.cast_nonneg n) ht
    have h0m : 0 ≤ min (m : ℝ) t := le_min (Nat.cast_nonneg m) ht
    have hmono : min (n : ℝ) t ≤ min (m : ℝ) t :=
      min_le_min (Nat.cast_le.mpr hnm) le_rfl
    exact ⟨mul_nonneg h0n h0m, mul_le_mul_of_nonneg_left hmono h0n⟩
  ·
    have hn : min (n : ℝ) t = t := min_eq_right (le_trans ht.le (Nat.cast_nonneg n))
    have hm : min (m : ℝ) t = t := min_eq_right (le_trans ht.le (Nat.cast_nonneg m))
    rw [hn, hm]
    have h0n : max (-(n : ℝ)) t ≤ 0 :=
      max_le (neg_nonpos.mpr (Nat.cast_nonneg n)) ht.le
    have h0m : max (-(m : ℝ)) t ≤ 0 :=
      max_le (neg_nonpos.mpr (Nat.cast_nonneg m)) ht.le
    have hmono : max (-(m : ℝ)) t ≤ max (-(n : ℝ)) t :=
      max_le_max (neg_le_neg (Nat.cast_le.mpr hnm)) le_rfl
    exact ⟨by nlinarith, by nlinarith⟩

theorem clampId_conj_mul_re_nonneg (n m : ℕ) (hnm : n ≤ m) (t : ℝ) :
    0 ≤ (starRingEnd ℂ (clampId n t) * clampId m t).re := by
  simp only [clampId, Complex.conj_ofReal, ← Complex.ofReal_mul,
    Complex.ofReal_re]
  exact (clamp_core_facts n m hnm t).1

theorem clampId_normSq_le_conj_mul_re (n m : ℕ) (hnm : n ≤ m) (t : ℝ) :
    (clampId n t).re ^ 2 + (clampId n t).im ^ 2 ≤
      (starRingEnd ℂ (clampId n t) * clampId m t).re := by
  simp only [clampId, Complex.conj_ofReal, ← Complex.ofReal_mul,
    Complex.ofReal_re, Complex.ofReal_im]
  have h := (clamp_core_facts n m hnm t).2
  nlinarith [h]

theorem clampId_conj_mul_sub_re_nonneg (n m : ℕ) (hnm : n ≤ m) (t : ℝ) :
    0 ≤ (((fun s => starRingEnd ℂ (clampId n s)) *
      (clampId m - clampId n)) t).re := by
  simp only [Pi.mul_apply, Pi.sub_apply, clampId, Complex.conj_ofReal,
    ← Complex.ofReal_sub, ← Complex.ofReal_mul, Complex.ofReal_re]
  have h := clamp_core_facts n m hnm t
  nlinarith [h.1, h.2]

noncomputable def clampIntegral (E : ProjectionValuedMeasure H) (N : ℕ) :
    H →L[ℂ] H :=
  integralBoundedContinuous E (clampId N) (clampId_bdd N) (clampId_continuous N)

theorem norm_sq_le_re_inner_clampIntegral (E : ProjectionValuedMeasure H)
    {n m : ℕ} (hnm : n ≤ m) (x : H) :
    ‖clampIntegral E n x‖ ^ 2 ≤
      RCLike.re (@inner ℂ H _ (clampIntegral E n x) (clampIntegral E m x)) := by
  simp only [clampIntegral]
  have hsub_pt : (integralBoundedContinuous E (clampId m) (clampId_bdd m)
        (clampId_continuous m)) x
      - (integralBoundedContinuous E (clampId n) (clampId_bdd n)
        (clampId_continuous n)) x
      = (integralBoundedContinuous E (clampId m - clampId n)
          (sub_bdd (clampId_bdd m) (clampId_bdd n))
          ((clampId_continuous m).sub (clampId_continuous n))) x := by
    rw [integralBoundedContinuous_sub E (clampId m) (clampId n) (clampId_bdd m)
      (clampId_bdd n) (clampId_continuous m) (clampId_continuous n)]
    simp only [ContinuousLinearMap.sub_apply]
  have hadj := integralBoundedContinuous_adjoint E (clampId n) (clampId_bdd n)
    (clampId_continuous n) x
    ((integralBoundedContinuous E (clampId m - clampId n)
      (sub_bdd (clampId_bdd m) (clampId_bdd n))
      ((clampId_continuous m).sub (clampId_continuous n))) x)
  have hcomp_pt :
      (integralBoundedContinuous E (fun t => starRingEnd ℂ (clampId n t))
        (conj_bdd (clampId_bdd n)) (continuous_star.comp (clampId_continuous n)))
        ((integralBoundedContinuous E (clampId m - clampId n)
          (sub_bdd (clampId_bdd m) (clampId_bdd n))
          ((clampId_continuous m).sub (clampId_continuous n))) x)
      = (integralBoundedContinuous E
          ((fun t => starRingEnd ℂ (clampId n t)) * (clampId m - clampId n))
          (mul_bdd (conj_bdd (clampId_bdd n))
            (sub_bdd (clampId_bdd m) (clampId_bdd n)))
          ((continuous_star.comp (clampId_continuous n)).mul
            ((clampId_continuous m).sub (clampId_continuous n)))) x :=
    ContinuousLinearMap.ext_iff.mp
      (integralBoundedContinuous_comp E (fun t => starRingEnd ℂ (clampId n t))
        (clampId m - clampId n) (conj_bdd (clampId_bdd n))
        (sub_bdd (clampId_bdd m) (clampId_bdd n))
        (continuous_star.comp (clampId_continuous n))
        ((clampId_continuous m).sub (clampId_continuous n))) x
  have hpos := integralBoundedContinuous_re_inner_nonneg E
    ((fun t => starRingEnd ℂ (clampId n t)) * (clampId m - clampId n))
    (mul_bdd (conj_bdd (clampId_bdd n)) (sub_bdd (clampId_bdd m) (clampId_bdd n)))
    ((continuous_star.comp (clampId_continuous n)).mul
      ((clampId_continuous m).sub (clampId_continuous n)))
    (clampId_conj_mul_sub_re_nonneg n m hnm) x
  have hkey : @inner ℂ H _
        ((integralBoundedContinuous E (clampId n) (clampId_bdd n)
          (clampId_continuous n)) x)
        ((integralBoundedContinuous E (clampId m) (clampId_bdd m)
          (clampId_continuous m)) x)
      - @inner ℂ H _
        ((integralBoundedContinuous E (clampId n) (clampId_bdd n)
          (clampId_continuous n)) x)
        ((integralBoundedContinuous E (clampId n) (clampId_bdd n)
          (clampId_continuous n)) x)
      = @inner ℂ H _ x ((integralBoundedContinuous E
          ((fun t => starRingEnd ℂ (clampId n t)) * (clampId m - clampId n))
          (mul_bdd (conj_bdd (clampId_bdd n))
            (sub_bdd (clampId_bdd m) (clampId_bdd n)))
          ((continuous_star.comp (clampId_continuous n)).mul
            ((clampId_continuous m).sub (clampId_continuous n)))) x) := by
    rw [← inner_sub_right, hsub_pt, hadj, hcomp_pt]
  have hself : RCLike.re (@inner ℂ H _
      ((integralBoundedContinuous E (clampId n) (clampId_bdd n)
        (clampId_continuous n)) x)
      ((integralBoundedContinuous E (clampId n) (clampId_bdd n)
        (clampId_continuous n)) x))
      = ‖(integralBoundedContinuous E (clampId n) (clampId_bdd n)
        (clampId_continuous n)) x‖ ^ 2 :=
    inner_self_eq_norm_sq (𝕜 := ℂ) _
  have hre := congrArg RCLike.re hkey
  rw [map_sub] at hre
  linarith [hpos, hre, hself]

theorem norm_clampIntegral_mono (E : ProjectionValuedMeasure H)
    {n m : ℕ} (hnm : n ≤ m) (x : H) :
    ‖clampIntegral E n x‖ ≤ ‖clampIntegral E m x‖ := by
  have h := norm_sq_le_re_inner_clampIntegral E hnm x
  have hcs : RCLike.re (@inner ℂ H _ (clampIntegral E n x) (clampIntegral E m x))
      ≤ ‖clampIntegral E n x‖ * ‖clampIntegral E m x‖ :=
    re_inner_le_norm (𝕜 := ℂ) _ _
  rcases eq_or_lt_of_le (norm_nonneg (clampIntegral E n x)) with h0 | h0
  · rw [← h0]
    exact norm_nonneg _
  · have h2 : ‖clampIntegral E n x‖ * ‖clampIntegral E n x‖
        ≤ ‖clampIntegral E n x‖ * ‖clampIntegral E m x‖ := by
      calc ‖clampIntegral E n x‖ * ‖clampIntegral E n x‖
          = ‖clampIntegral E n x‖ ^ 2 := (pow_two _).symm
        _ ≤ RCLike.re (@inner ℂ H _ (clampIntegral E n x)
              (clampIntegral E m x)) := h
        _ ≤ ‖clampIntegral E n x‖ * ‖clampIntegral E m x‖ := hcs
    exact le_of_mul_le_mul_left h2 h0

theorem cauchySeq_clampIntegrals (E : ProjectionValuedMeasure H) (x : H)
    (hx : BddAbove (Set.range (fun N : ℕ => ‖clampIntegral E N x‖))) :
    CauchySeq (fun N : ℕ => clampIntegral E N x) := by
  set T := fun N : ℕ => clampIntegral E N x with hT
  set a := fun N : ℕ => ‖T N‖ ^ 2 with ha
  have ha_mono : Monotone a := fun n m hnm =>
    pow_le_pow_left₀ (norm_nonneg _) (norm_clampIntegral_mono E hnm x) 2
  have ha_bdd : BddAbove (Set.range a) := by
    obtain ⟨B, hB⟩ := hx
    refine ⟨B ^ 2, ?_⟩
    rintro r ⟨n, rfl⟩
    exact pow_le_pow_left₀ (norm_nonneg _) (hB ⟨n, rfl⟩) 2
  have hdiff_le : ∀ n m : ℕ, n ≤ m → ‖T m - T n‖ ^ 2 ≤ a m - a n := by
    intro n m hnm
    have hexp := norm_sub_sq (𝕜 := ℂ) (x := T m) (y := T n)
    have hre : ‖T n‖ ^ 2 ≤ RCLike.re (@inner ℂ H _ (T m) (T n)) := by
      rw [inner_re_symm]
      exact norm_sq_le_re_inner_clampIntegral E hnm x
    simp only [ha]
    linarith [hexp, hre]
  have hL := tendsto_atTop_ciSup ha_mono ha_bdd
  have ha_cauchy : CauchySeq a := hL.cauchySeq
  rw [Metric.cauchySeq_iff]
  intro ε hε
  rw [Metric.cauchySeq_iff] at ha_cauchy
  obtain ⟨N, hN⟩ := ha_cauchy (ε ^ 2) (sq_pos_of_pos hε)
  refine ⟨N, fun m hm n hn => ?_⟩
  rw [dist_eq_norm]
  rcases le_total n m with hnm | hmn
  · have hd := hdiff_le n m hnm
    have hab := hN m hm n hn
    rw [Real.dist_eq] at hab
    have hge : 0 ≤ a m - a n := by linarith [ha_mono hnm]
    have hsq_lt : ‖T m - T n‖ ^ 2 < ε ^ 2 := by
      rw [abs_of_nonneg hge] at hab
      linarith
    exact lt_of_pow_lt_pow_left₀ 2 hε.le hsq_lt
  · rw [norm_sub_rev]
    have hd := hdiff_le m n hmn
    have hab := hN n hn m hm
    rw [Real.dist_eq] at hab
    have hge : 0 ≤ a n - a m := by linarith [ha_mono hmn]
    have hsq_lt : ‖T n - T m‖ ^ 2 < ε ^ 2 := by
      rw [abs_of_nonneg hge] at hab
      linarith
    exact lt_of_pow_lt_pow_left₀ 2 hε.le hsq_lt

noncomputable def clampDomain (E : ProjectionValuedMeasure H) : Submodule ℂ H where
  carrier := {x : H | BddAbove (Set.range (fun N : ℕ => ‖clampIntegral E N x‖))}
  add_mem' := by
    intro x y hx hy
    simp only [Set.mem_setOf_eq] at *
    obtain ⟨Bx, hBx⟩ := hx
    obtain ⟨By, hBy⟩ := hy
    refine ⟨Bx + By, ?_⟩
    rintro r ⟨n, rfl⟩
    calc ‖clampIntegral E n (x + y)‖
        = ‖clampIntegral E n x + clampIntegral E n y‖ := by rw [map_add]
      _ ≤ ‖clampIntegral E n x‖ + ‖clampIntegral E n y‖ := norm_add_le _ _
      _ ≤ Bx + By := add_le_add (hBx ⟨n, rfl⟩) (hBy ⟨n, rfl⟩)
  zero_mem' := by
    simp only [Set.mem_setOf_eq]
    refine ⟨0, ?_⟩
    rintro r ⟨n, rfl⟩
    simp [map_zero]
  smul_mem' := by
    intro c x hx
    simp only [Set.mem_setOf_eq] at *
    obtain ⟨B, hB⟩ := hx
    refine ⟨‖c‖ * B, ?_⟩
    rintro r ⟨n, rfl⟩
    simp only [map_smul, norm_smul]
    exact mul_le_mul_of_nonneg_left (hB ⟨n, rfl⟩) (norm_nonneg c)

theorem proj_window_mem_clampDomain (E : ProjectionValuedMeasure H)
    (N : ℕ) (x : H) :
    (E.proj (Ico (-(N : ℝ)) (N : ℝ))).toClm x ∈ clampDomain E := by
  refine ⟨((N : ℝ) + 1) * ‖(E.proj (Ico (-(N : ℝ)) (N : ℝ))).toClm x‖, ?_⟩
  rintro r ⟨n, rfl⟩
  have hwin : ∀ t ∈ Ico (-(N : ℝ)) (N : ℝ), ‖clampId n t‖ ≤ (N : ℝ) + 1 := by
    intro t ht
    obtain ⟨h1, h2⟩ := mem_Ico.mp ht
    have habs : |t| ≤ (N : ℝ) := abs_le.mpr ⟨h1, h2.le⟩
    calc ‖clampId n t‖ ≤ |t| := norm_clampId_le_abs n t
      _ ≤ (N : ℝ) := habs
      _ ≤ (N : ℝ) + 1 := by linarith
  exact norm_integralBoundedContinuous_window_clamp_le E (clampId n)
    (clampId_bdd n) (clampId_continuous n) N hwin x

theorem clampDomain_dense (E : ProjectionValuedMeasure H) :
    Dense ((clampDomain E : Submodule ℂ H) : Set H) := by
  rw [dense_iff_closure_eq]
  ext x
  simp only [Set.mem_univ, iff_true]
  rw [Metric.mem_closure_iff]
  intro ε hε
  have htend := tendsto_proj_Ico_to_id E x
  rw [Metric.tendsto_atTop] at htend
  obtain ⟨N₀, hN₀⟩ := htend ε hε
  exact ⟨(E.proj (Ico (-(N₀ : ℝ)) (N₀ : ℝ))).toClm x,
    proj_window_mem_clampDomain E N₀ x,
    by rw [dist_comm]; exact hN₀ N₀ le_rfl⟩

noncomputable def clampLinearMap (E : ProjectionValuedMeasure H) :
    (clampDomain E) →ₗ[ℂ] H where
  toFun x := limUnder Filter.atTop (fun N : ℕ => clampIntegral E N (x : H))
  map_add' x y := by
    have hx_cauchy := cauchySeq_clampIntegrals E (x : H) x.property
    have hy_cauchy := cauchySeq_clampIntegrals E (y : H) y.property
    have hxy_cauchy := cauchySeq_clampIntegrals E (↑(x + y) : H) (x + y).property
    obtain ⟨lx, hlx⟩ := cauchySeq_tendsto_of_complete hx_cauchy
    obtain ⟨ly, hly⟩ := cauchySeq_tendsto_of_complete hy_cauchy
    obtain ⟨lxy, hlxy⟩ := cauchySeq_tendsto_of_complete hxy_cauchy
    have hlin : ∀ N : ℕ, clampIntegral E N (↑(x + y) : H)
        = clampIntegral E N (x : H) + clampIntegral E N (y : H) := by
      intro N
      show clampIntegral E N ((x : H) + (y : H)) = _
      rw [map_add]
    have hconv_sum : Filter.Tendsto
        (fun N : ℕ => clampIntegral E N (↑(x + y) : H))
        Filter.atTop (nhds (lx + ly)) := by
      simp_rw [hlin]
      exact hlx.add hly
    have hlxy_eq : lxy = lx + ly := tendsto_nhds_unique hlxy hconv_sum
    rw [hlx.limUnder_eq, hly.limUnder_eq, hlxy.limUnder_eq, hlxy_eq]
  map_smul' c x := by
    have hx_cauchy := cauchySeq_clampIntegrals E (x : H) x.property
    have hcx_cauchy := cauchySeq_clampIntegrals E (↑(c • x) : H) (c • x).property
    obtain ⟨lx, hlx⟩ := cauchySeq_tendsto_of_complete hx_cauchy
    obtain ⟨lcx, hlcx⟩ := cauchySeq_tendsto_of_complete hcx_cauchy
    have hlin : ∀ N : ℕ, clampIntegral E N (↑(c • x) : H)
        = c • clampIntegral E N (x : H) := by
      intro N
      show clampIntegral E N (c • (x : H)) = _
      rw [map_smul]
    have hconv_smul : Filter.Tendsto
        (fun N : ℕ => clampIntegral E N (↑(c • x) : H))
        Filter.atTop (nhds (c • lx)) := by
      simp_rw [hlin]
      exact hlx.const_smul c
    have hlcx_eq : lcx = c • lx := tendsto_nhds_unique hlcx hconv_smul
    rw [hlx.limUnder_eq, hlcx.limUnder_eq, hlcx_eq]
    rfl

noncomputable def clampedIntegralUnbounded (E : ProjectionValuedMeasure H) :
    UnboundedOperator H where
  domain := clampDomain E
  domain_dense := clampDomain_dense E
  toFun := clampLinearMap E

theorem mem_clampDomain_iff (E : ProjectionValuedMeasure H) (x : H) :
    x ∈ (clampedIntegralUnbounded E).domain ↔
      BddAbove (Set.range (fun N : ℕ => ‖clampIntegral E N x‖)) :=
  Iff.rfl

theorem clampedIntegralUnbounded_apply_eq_of_tendsto
    (E : ProjectionValuedMeasure H) (x : H)
    (hx : x ∈ (clampedIntegralUnbounded E).domain) {l : H}
    (hl : Filter.Tendsto (fun N : ℕ => clampIntegral E N x)
      Filter.atTop (nhds l)) :
    (clampedIntegralUnbounded E).toFun ⟨x, hx⟩ = l :=
  hl.limUnder_eq

example (E : ProjectionValuedMeasure H) : (0 : H) ∈ clampDomain E :=
  (clampDomain E).zero_mem

example (E : ProjectionValuedMeasure H) (x : H)
    (h : BddAbove (Set.range (fun N : ℕ => ‖clampIntegral E N x‖))) :
    x ∈ (clampedIntegralUnbounded E).domain :=
  (mem_clampDomain_iff E x).mpr h

example (E : ProjectionValuedMeasure H) :
    (clampedIntegralUnbounded E).toFun
      ⟨0, (clampedIntegralUnbounded E).domain.zero_mem⟩ = 0 :=
  clampedIntegralUnbounded_apply_eq_of_tendsto E 0 _
    (by simpa [map_zero] using
      (tendsto_const_nhds :
        Filter.Tendsto (fun _ : ℕ => (0 : H)) Filter.atTop (nhds 0)))

example : clampId 2 (1 : ℝ) = (1 : ℂ) := by
  have h := clampId_of_abs_le 2 (t := 1) (by norm_num)
  simpa using h

example (t : ℝ) : clampId 0 t = 0 := by
  have h := norm_clampId_le 0 t
  simpa [norm_le_zero_iff] using h

end ProjectionValuedMeasure

open ProjectionValuedMeasure in
def PVMRepresentsC (T : UnboundedOperator H)
    (pvm : ProjectionValuedMeasure H) : Prop :=
  (T.domain : Set H) = ((clampedIntegralUnbounded pvm).domain : Set H) ∧
  ∀ (x : H) (hxT : x ∈ T.domain)
    (hxE : x ∈ (clampedIntegralUnbounded pvm).domain) (y : H),
    @inner ℂ H _ (T.toFun ⟨x, hxT⟩) y
      = @inner ℂ H _ ((clampedIntegralUnbounded pvm).toFun ⟨x, hxE⟩) y

open ProjectionValuedMeasure in
structure SpectralMeasure (T : UnboundedOperator H) (hsa : T.IsSelfAdjoint) where
  pvm : ProjectionValuedMeasure H
  represents : PVMRepresentsC T pvm

def HasMassGap (T : UnboundedOperator H) (hsa : T.IsSelfAdjoint)
    (E : SpectralMeasure T hsa) (Δ : ℝ) : Prop :=
  0 < Δ ∧
  (∀ (S : Set ℝ), S ⊆ Set.Ioo 0 Δ → E.pvm.proj S = OrthogonalProjection.zero) ∧
  (E.pvm.proj (Set.Ici Δ) ≠ OrthogonalProjection.zero)

open ProjectionValuedMeasure in
structure JointSpectralMeasure (P : Fin 4 → UnboundedOperator H)
    (hsa : ∀ μ, (P μ).IsSelfAdjoint) where
  pvm : ProjectionValuedMeasure4 H
  represents : ∀ μ : Fin 4, PVMRepresentsC (P μ) (pvm.marginalPVM μ)

open ProjectionValuedMeasure in
def SpectralMeasure.RepresentsC (T : UnboundedOperator H)
    (hsa : T.IsSelfAdjoint) (E : SpectralMeasure T hsa) : Prop :=
  PVMRepresentsC T E.pvm

theorem SpectralMeasure.representsC_of_mk {T : UnboundedOperator H}
    {hsa : T.IsSelfAdjoint} (E : SpectralMeasure T hsa) :
    SpectralMeasure.RepresentsC T hsa E :=
  E.represents

open ProjectionValuedMeasure in
theorem clampedIntegralUnbounded_eq_of_representsC
    (T : UnboundedOperator H) (E₁ E₂ : ProjectionValuedMeasure H)
    (hE₁ : PVMRepresentsC T E₁) (hE₂ : PVMRepresentsC T E₂)
    (x : H) (hxT : x ∈ T.domain)
    (hxE₁ : x ∈ (clampedIntegralUnbounded E₁).domain)
    (hxE₂ : x ∈ (clampedIntegralUnbounded E₂).domain) :
    (clampedIntegralUnbounded E₁).toFun ⟨x, hxE₁⟩
      = (clampedIntegralUnbounded E₂).toFun ⟨x, hxE₂⟩ := by
  apply @ext_inner_right ℂ
  intro y
  rw [← hE₁.2 x hxT hxE₁ y, ← hE₂.2 x hxT hxE₂ y]

open ProjectionValuedMeasure in
theorem clampedIntegralUnbounded_domain_eq_of_representsC
    (T : UnboundedOperator H) (E₁ E₂ : ProjectionValuedMeasure H)
    (hE₁ : PVMRepresentsC T E₁) (hE₂ : PVMRepresentsC T E₂) :
    ((clampedIntegralUnbounded E₁).domain : Set H)
      = ((clampedIntegralUnbounded E₂).domain : Set H) := by
  rw [← hE₁.1, ← hE₂.1]

assert_pure_kernel clampedIntegralUnbounded_eq_of_representsC
assert_pure_kernel clampedIntegralUnbounded_domain_eq_of_representsC

end PhysProof

namespace PhysProof
assert_no_sorry ProjectionValuedMeasure.clampId_continuous
assert_no_sorry ProjectionValuedMeasure.norm_clampId_le
assert_no_sorry ProjectionValuedMeasure.clampId_bdd
assert_no_sorry ProjectionValuedMeasure.norm_clampId_le_abs
assert_no_sorry ProjectionValuedMeasure.clampId_of_abs_le
assert_no_sorry ProjectionValuedMeasure.norm_sub_clampId_le_abs
assert_no_sorry SpectralMeasure.RepresentsC
assert_no_sorry ProjectionValuedMeasure.clampId_conj_mul_re_nonneg
assert_no_sorry ProjectionValuedMeasure.clampId_normSq_le_conj_mul_re
assert_no_sorry ProjectionValuedMeasure.clampId_conj_mul_sub_re_nonneg
assert_no_sorry ProjectionValuedMeasure.clampIntegral
assert_no_sorry ProjectionValuedMeasure.norm_sq_le_re_inner_clampIntegral
assert_no_sorry ProjectionValuedMeasure.norm_clampIntegral_mono
assert_no_sorry ProjectionValuedMeasure.cauchySeq_clampIntegrals
assert_no_sorry ProjectionValuedMeasure.clampDomain
assert_no_sorry ProjectionValuedMeasure.proj_window_mem_clampDomain
assert_no_sorry ProjectionValuedMeasure.clampDomain_dense
assert_no_sorry ProjectionValuedMeasure.clampLinearMap
assert_no_sorry ProjectionValuedMeasure.clampedIntegralUnbounded
assert_no_sorry ProjectionValuedMeasure.mem_clampDomain_iff
assert_no_sorry ProjectionValuedMeasure.clampedIntegralUnbounded_apply_eq_of_tendsto
end PhysProof
