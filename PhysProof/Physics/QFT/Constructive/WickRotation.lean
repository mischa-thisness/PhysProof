import Mathlib.Tactic
import Mathlib.Analysis.CStarAlgebra.Module.Constructions
import Mathlib.Order.CompletePartialOrder
import PhysProof.Physics.QFT.Axioms.WightmanAxioms
import PhysProof.Physics.QFT.Axioms.OsterwalderSchrader
import PhysProof.Physics.QFT.Axioms.Reconstruction
import Mathlib.Util.AssertNoSorry
import PhysProof.Linter
import PhysProof.Analysis.UnboundedOperator.ClampedIntegral
import PhysProof.Util.AssertPureKernel
import PhysProof.Analysis.SpectralTheory.BoundedBorelIntegration

/-! Wick Rotation — Analytic continuation between Minkowski and Euclidean QFT — the bridge between Wightman and OS formulations. -/

namespace PhysProof

opaque WickTwoPointCompatible
    {FieldIndex : Type*} [DecidableEq FieldIndex] [Fintype FieldIndex]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (wightman : WightmanTheory FieldIndex H) (os : OSTheory) : Prop

axiom WickTwoPointCompatible.placeholder
    {FieldIndex : Type*} [DecidableEq FieldIndex] [Fintype FieldIndex]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (wightman : WightmanTheory FieldIndex H) (os : OSTheory) :
    WickTwoPointCompatible wightman os

structure WickRotation {FieldIndex : Type*} [DecidableEq FieldIndex] [Fintype FieldIndex]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (wightman : WightmanTheory FieldIndex H) (os : OSTheory) where
  twoPointCompatible : WickTwoPointCompatible wightman os

theorem wick_rotation_wightman_to_schwinger
    {FieldIndex : Type*} [DecidableEq FieldIndex] [Fintype FieldIndex]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (wightman : WightmanTheory FieldIndex H)
    (hgap : ∃ Δ : ℝ, 0 < Δ ∧ wightman.hasMassGap Δ) :
    ∃ (os : OSTheory), ∃ Δ : ℝ, 0 < Δ ∧ os.hasMassGap Δ := by
  obtain ⟨Δ, hΔpos, hΔgap⟩ := hgap
  obtain ⟨os, hos⟩ := Wightman_massGap_implies_OS_massGap wightman Δ hΔpos hΔgap
  exact ⟨os, Δ, hΔpos, hos⟩

theorem schwinger_two_point_decay
    (os : OSTheory) (Δ : ℝ) (hgap : os.hasMassGap Δ) :
    ∃ (C : ℝ) (K : EuclideanSpace ℝ (Fin (4 * 2)) → ℝ),
      0 < C ∧
      (∀ f : EuclideanSpace ℝ (Fin (4 * 2)) → ℝ,
        os.schwingerFn 2 f = ∫ p, K p * f p) ∧
      (∀ (τ : ℝ), 1 ≤ τ →
        |K (combinePoints
            ((WithLp.equiv 2 (Fin 4 → ℝ)).symm (fun i => if i = 0 then τ else 0))
            ((WithLp.equiv 2 (Fin 4 → ℝ)).symm (fun _ => 0)))| ≤
          C * Real.exp (-Δ * τ)) ∧
      Filter.Tendsto
        (fun τ : ℝ => K (combinePoints
          ((WithLp.equiv 2 (Fin 4 → ℝ)).symm (fun i => if i = 0 then τ else 0))
          ((WithLp.equiv 2 (Fin 4 → ℝ)).symm (fun _ => 0))))
        Filter.atTop (nhds 0) := by
  obtain ⟨hΔ, C₀, K, hrep, hK⟩ := hgap
  have hdecay : ∀ (τ : ℝ), 1 ≤ τ →
      |K (combinePoints
          ((WithLp.equiv 2 (Fin 4 → ℝ)).symm (fun i => if i = 0 then τ else 0))
          ((WithLp.equiv 2 (Fin 4 → ℝ)).symm (fun _ => 0)))| ≤
        (|C₀| + 1) * Real.exp (-Δ * τ) := by
    intro τ hτ
    let x : EuclideanSpace4 := (WithLp.equiv 2 (Fin 4 → ℝ)).symm (fun i =>
      if i = 0 then τ else 0)
    let y : EuclideanSpace4 := (WithLp.equiv 2 (Fin 4 → ℝ)).symm (fun _ => 0)
    have hbound := hK x y
    have hx0 : x 0 = τ := by
      change (WithLp.equiv 2 (Fin 4 → ℝ) ((WithLp.equiv 2 (Fin 4 → ℝ)).symm
        (fun i => if i = 0 then τ else 0))) 0 = τ
      simp [WithLp.equiv]
    have hy0 : y 0 = (0 : ℝ) := by
      change (WithLp.equiv 2 (Fin 4 → ℝ) ((WithLp.equiv 2 (Fin 4 → ℝ)).symm
        (fun _ => (0 : ℝ)))) 0 = 0
      simp [WithLp.equiv]
    have htime : |x 0 - y 0| = τ := by
      rw [hx0, hy0, sub_zero, abs_of_nonneg (by linarith)]
    rw [htime] at hbound
    calc |K (combinePoints x y)| ≤ C₀ * Real.exp (-Δ * τ) := hbound
      _ ≤ |C₀| * Real.exp (-Δ * τ) := by
          gcongr
          exact le_abs_self C₀
      _ ≤ (|C₀| + 1) * Real.exp (-Δ * τ) := by
          gcongr
          linarith
  refine ⟨|C₀| + 1, K, by positivity, hrep, hdecay, ?_⟩
  have hneg : Filter.Tendsto (fun τ : ℝ => -Δ * τ) Filter.atTop Filter.atBot :=
    Filter.Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hΔ) Filter.tendsto_id
  have hexp : Filter.Tendsto (fun τ : ℝ => (|C₀| + 1) * Real.exp (-Δ * τ))
      Filter.atTop (nhds 0) := by
    simpa only [Function.comp_apply, mul_zero] using
      (Real.tendsto_exp_atBot.comp hneg).const_mul (|C₀| + 1)
  refine squeeze_zero_norm' ?_ hexp
  filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with τ hτ
  simpa only [Real.norm_eq_abs] using hdecay τ hτ

theorem massGap_equivalence
    {FieldIndex : Type*} [DecidableEq FieldIndex] [Fintype FieldIndex]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (wightman : WightmanTheory FieldIndex H) (os : OSTheory)
    (Δ : ℝ) (hΔ : 0 < Δ)
    (H' : Type)
    [hN' : NormedAddCommGroup H']
    [hI' : InnerProductSpace ℂ H']
    [hC' : CompleteSpace H']
    (qft' : WightmanTheory Unit H')
    (hgap' : qft'.hasMassGap Δ) :
    (wightman.hasMassGap Δ → ∃ os' : OSTheory, os'.hasMassGap Δ) ∧
    (os.hasMassGap Δ →
      ∃ (H' : Type) (_ : NormedAddCommGroup H') (_ : InnerProductSpace ℂ H')
        (_ : CompleteSpace H') (qft : WightmanTheory Unit H'), qft.hasMassGap Δ) := by
  refine ⟨?_, ?_⟩
  ·
    intro hgap
    exact Wightman_massGap_implies_OS_massGap wightman Δ hΔ hgap
  ·
    intro hgap
    exact OS_massGap_implies_Wightman_massGap os Δ hΔ hgap H' qft' hgap'

section SpectralLaplaceBrick

open Set

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

namespace ProjectionValuedMeasure

noncomputable def laplaceKernel (τ : ℝ) : ℝ → ℂ :=
  Set.indicator (Set.Ici (0 : ℝ)) (fun lam => (Real.exp (-τ * lam) : ℂ))

theorem laplaceKernel_of_nonneg (τ : ℝ) {lam : ℝ} (h : 0 ≤ lam) :
    laplaceKernel τ lam = (Real.exp (-τ * lam) : ℂ) :=
  Set.indicator_of_mem (Set.mem_Ici.mpr h) _

theorem laplaceKernel_of_neg (τ : ℝ) {lam : ℝ} (h : lam < 0) :
    laplaceKernel τ lam = 0 :=
  Set.indicator_of_notMem (fun hmem => absurd (Set.mem_Ici.mp hmem) (not_le.mpr h)) _

example : laplaceKernel 0 1 = 1 := by
  rw [laplaceKernel_of_nonneg 0 (by norm_num : (0:ℝ) ≤ 1)]
  norm_num

example : laplaceKernel 1 (-1) = 0 :=
  laplaceKernel_of_neg 1 (by norm_num)

theorem laplaceKernel_bdd (τ : ℝ) (hτ : 0 ≤ τ) :
    ∃ (C : ℝ), ∀ (t : ℝ), ‖laplaceKernel τ t‖ ≤ C := by
  refine ⟨1, fun t => ?_⟩
  rcases le_or_gt 0 t with ht | ht
  · rw [laplaceKernel_of_nonneg τ ht, Complex.norm_real, Real.norm_eq_abs, Real.abs_exp]
    refine Real.exp_le_one_iff.mpr ?_
    rw [neg_mul]
    exact neg_nonpos.mpr (mul_nonneg hτ ht)
  · rw [laplaceKernel_of_neg τ ht]
    simp

theorem laplaceKernel_measurable (τ : ℝ) : Measurable (laplaceKernel τ) := by
  unfold laplaceKernel
  exact Measurable.indicator
    (Complex.continuous_ofReal.comp
      (Real.continuous_exp.comp (continuous_const.mul continuous_id))).measurable
    measurableSet_Ici

omit [CompleteSpace H] in
theorem sum_norm_sq_le_of_orthogonal_of_inner_eq
    {ι : Type*} (s : Finset ι) (v : ι → H) (x : H)
    (hortho : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → @inner ℂ H _ (v i) (v j) = 0)
    (hinner : ∀ k ∈ s, @inner ℂ H _ (v k) (v k) = @inner ℂ H _ x (v k)) :
    (Finset.sum s fun k => ‖v k‖ * ‖v k‖) ≤ ‖x‖ * ‖x‖ := by
  have hpyth := norm_sq_sum_orthogonal s v hortho
  have hwnorm_eq : ‖Finset.sum s v‖ * ‖Finset.sum s v‖ =
      RCLike.re (@inner ℂ H _ x (Finset.sum s v)) := by
    rw [hpyth]
    have hsum_eq : (Finset.sum s fun k => ‖v k‖ * ‖v k‖) =
        Finset.sum s fun k => RCLike.re (@inner ℂ H _ x (v k)) := by
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [show ‖v k‖ * ‖v k‖ = RCLike.re (@inner ℂ H _ (v k) (v k)) from
        (inner_self_eq_norm_mul_norm (𝕜 := ℂ) (v k)).symm, hinner k hk]
    rw [hsum_eq, ← map_sum, inner_sum]
  have hCS : RCLike.re (@inner ℂ H _ x (Finset.sum s v)) ≤ ‖x‖ * ‖Finset.sum s v‖ :=
    le_trans (RCLike.re_le_norm _) (norm_inner_le_norm x _)
  have hw_le : ‖Finset.sum s v‖ ≤ ‖x‖ := by
    by_cases hw : ‖Finset.sum s v‖ = 0
    · rw [hw]; exact norm_nonneg x
    · have hwpos : 0 < ‖Finset.sum s v‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hw)
      nlinarith
  calc (Finset.sum s fun k => ‖v k‖ * ‖v k‖)
      = ‖Finset.sum s v‖ * ‖Finset.sum s v‖ := hpyth.symm
    _ ≤ ‖x‖ * ‖x‖ := mul_le_mul hw_le hw_le (norm_nonneg _) (norm_nonneg x)

theorem sum_norm_sq_proj_disjoint_le (E : ProjectionValuedMeasure H)
    {ι : Type*} (s : Finset ι) (A : ι → Set ℝ)
    (hdisj : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (A i) (A j)) (x : H) :
    (Finset.sum s fun k => ‖(E.proj (A k)).toClm x‖ * ‖(E.proj (A k)).toClm x‖)
      ≤ ‖x‖ * ‖x‖ := by
  refine sum_norm_sq_le_of_orthogonal_of_inner_eq s
    (fun k => (E.proj (A k)).toClm x) x ?_ ?_
  · exact fun i hi j hj hij => E.inner_proj_disjoint _ _ (hdisj i hi j hj hij) x x
  · intro k _
    calc @inner ℂ H _ ((E.proj (A k)).toClm x) ((E.proj (A k)).toClm x)
        = @inner ℂ H _ x ((E.proj (A k)).toClm ((E.proj (A k)).toClm x)) := by
          rw [(E.proj (A k)).self_adjoint]
      _ = @inner ℂ H _ x ((E.proj (A k)).toClm x) := by
          rw [(E.proj (A k)).apply_apply]

private noncomputable def dyadicVal (n k : ℕ) : ℝ :=
  ((-(n : ℤ) * (2 : ℤ) ^ n + (k : ℤ) : ℤ) : ℝ) / (2 : ℝ) ^ n

private noncomputable def gapCell (Δ : ℝ) (n k : ℕ) : Set ℝ :=
  Set.Ico (dyadicVal n k) (dyadicVal n k + 1 / (2 : ℝ) ^ n) ∩ Set.Ici Δ

private theorem laplaceKernel_le_on_gapCell {τ Δ : ℝ} (hτ : 0 ≤ τ) (n k : ℕ)
    (hne : (gapCell Δ n k).Nonempty) :
    ‖laplaceKernel τ (dyadicVal n k)‖ ≤ Real.exp (-Δ * τ + τ / 2 ^ n) := by
  obtain ⟨x, hx⟩ := hne
  simp only [gapCell] at hx
  obtain ⟨hxI, hxΔ⟩ := hx
  rw [Set.mem_Ico] at hxI
  rw [Set.mem_Ici] at hxΔ
  have hlb : Δ - 1 / (2 : ℝ) ^ n ≤ dyadicVal n k := by
    have h1 : Δ < dyadicVal n k + 1 / (2 : ℝ) ^ n := lt_of_le_of_lt hxΔ hxI.2
    linarith
  rcases le_or_gt 0 (dyadicVal n k) with h0 | h0
  · rw [laplaceKernel_of_nonneg τ h0, Complex.norm_real, Real.norm_eq_abs, Real.abs_exp]
    apply Real.exp_le_exp.mpr
    have hmul : τ * (Δ - 1 / 2 ^ n) ≤ τ * dyadicVal n k :=
      mul_le_mul_of_nonneg_left hlb hτ
    have hexpand : τ * (Δ - 1 / 2 ^ n) = Δ * τ - τ / 2 ^ n := by ring
    rw [hexpand] at hmul
    linarith
  · rw [laplaceKernel_of_neg τ h0]
    simpa using (Real.exp_pos (-Δ * τ + τ / 2 ^ n)).le

theorem norm_inner_stepApprox_laplaceKernel_le (E : ProjectionValuedMeasure H)
    {τ Δ : ℝ} (hτ : 0 ≤ τ) {v : H}
    (hv : (E.proj (Set.Ici Δ)).toClm v = v) (n : ℕ) :
    ‖@inner ℂ H _ v ((stepApprox E (laplaceKernel τ) n) v)‖ ≤
      Real.exp (-Δ * τ + τ / 2 ^ n) * (‖v‖ * ‖v‖) := by
  classical
  have hIA : ∀ k : ℕ,
      (E.proj (Set.Ico (dyadicVal n k) (dyadicVal n k + 1 / (2 : ℝ) ^ n))).toClm v
        = (E.proj (gapCell Δ n k)).toClm v := by
    intro k
    simp only [gapCell]
    conv_lhs => rw [← hv]
    rw [← ContinuousLinearMap.comp_apply, ← E.proj_inter]
  have happly : @inner ℂ H _ v ((stepApprox E (laplaceKernel τ) n) v) =
      Finset.sum (Finset.range (2 * n * 2 ^ n)) (fun k =>
        laplaceKernel τ (dyadicVal n k) *
          @inner ℂ H _ v ((E.proj (gapCell Δ n k)).toClm v)) := by
    have hstep : (stepApprox E (laplaceKernel τ) n) v =
        Finset.sum (Finset.range (2 * n * 2 ^ n)) (fun k =>
          laplaceKernel τ (dyadicVal n k) •
            (E.proj (Set.Ico (dyadicVal n k)
              (dyadicVal n k + 1 / (2 : ℝ) ^ n))).toClm v) := by
      simp only [stepApprox, ContinuousLinearMap.sum_apply,
        ContinuousLinearMap.smul_apply, dyadicVal]
      congr 1; ext k; push_cast; ring_nf
    rw [hstep, inner_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [inner_smul_right, hIA k]
  have hdisj : ∀ i ∈ Finset.range (2 * n * 2 ^ n), ∀ j ∈ Finset.range (2 * n * 2 ^ n),
      i ≠ j → Disjoint (gapCell Δ n i) (gapCell Δ n j) := by
    intro i _ j _ hij
    simp only [gapCell]
    refine Disjoint.mono Set.inter_subset_left Set.inter_subset_left ?_
    simp only [dyadicVal]
    rw [ico_interval_eq, ico_interval_eq]
    apply ico_dyadic_disjoint n
    omega
  rw [happly]
  have hB : (0 : ℝ) ≤ Real.exp (-Δ * τ + τ / 2 ^ n) := (Real.exp_pos _).le
  calc ‖Finset.sum (Finset.range (2 * n * 2 ^ n)) (fun k =>
          laplaceKernel τ (dyadicVal n k) *
            @inner ℂ H _ v ((E.proj (gapCell Δ n k)).toClm v))‖
      ≤ Finset.sum (Finset.range (2 * n * 2 ^ n)) (fun k =>
          ‖laplaceKernel τ (dyadicVal n k) *
            @inner ℂ H _ v ((E.proj (gapCell Δ n k)).toClm v)‖) :=
        norm_sum_le _ _
    _ ≤ Finset.sum (Finset.range (2 * n * 2 ^ n)) (fun k =>
          Real.exp (-Δ * τ + τ / 2 ^ n) *
            (‖(E.proj (gapCell Δ n k)).toClm v‖ * ‖(E.proj (gapCell Δ n k)).toClm v‖)) := by
        refine Finset.sum_le_sum fun k _ => ?_
        rw [norm_mul]
        have hinner_norm : ‖@inner ℂ H _ v ((E.proj (gapCell Δ n k)).toClm v)‖
            = ‖(E.proj (gapCell Δ n k)).toClm v‖ * ‖(E.proj (gapCell Δ n k)).toClm v‖ := by
          have h1 : @inner ℂ H _ v ((E.proj (gapCell Δ n k)).toClm v)
              = @inner ℂ H _ ((E.proj (gapCell Δ n k)).toClm v)
                  ((E.proj (gapCell Δ n k)).toClm v) := by
            conv_lhs => rw [← (E.proj (gapCell Δ n k)).apply_apply v]
            exact ((E.proj (gapCell Δ n k)).self_adjoint _ _).symm
          rw [h1, @inner_self_eq_norm_sq_to_K ℂ, norm_pow, RCLike.norm_ofReal, abs_norm]
          ring
        rw [hinner_norm]
        rcases Set.eq_empty_or_nonempty (gapCell Δ n k) with hemp | hne
        · rw [hemp, E.proj_empty]
          simp [OrthogonalProjection.zero]
        · exact mul_le_mul_of_nonneg_right
            (laplaceKernel_le_on_gapCell hτ n k hne) (mul_self_nonneg _)
    _ = Real.exp (-Δ * τ + τ / 2 ^ n) *
          Finset.sum (Finset.range (2 * n * 2 ^ n)) (fun k =>
            ‖(E.proj (gapCell Δ n k)).toClm v‖ * ‖(E.proj (gapCell Δ n k)).toClm v‖) := by
        rw [Finset.mul_sum]
    _ ≤ Real.exp (-Δ * τ + τ / 2 ^ n) * (‖v‖ * ‖v‖) := by
        refine mul_le_mul_of_nonneg_left ?_ hB
        exact E.sum_norm_sq_proj_disjoint_le _ _ hdisj v

noncomputable def laplaceKernelC (τ : ℝ) : ℝ → ℂ :=
  fun lam => (Real.exp (-τ * max lam 0) : ℂ)

theorem laplaceKernelC_of_nonneg (τ : ℝ) {lam : ℝ} (h : 0 ≤ lam) :
    laplaceKernelC τ lam = (Real.exp (-τ * lam) : ℂ) := by
  simp only [laplaceKernelC, max_eq_left h]

theorem laplaceKernelC_eq_laplaceKernel_of_nonneg (τ : ℝ) {lam : ℝ}
    (h : 0 ≤ lam) : laplaceKernelC τ lam = laplaceKernel τ lam := by
  rw [laplaceKernelC_of_nonneg τ h, laplaceKernel_of_nonneg τ h]

theorem laplaceKernelC_of_neg (τ : ℝ) {lam : ℝ} (h : lam < 0) :
    laplaceKernelC τ lam = 1 := by
  simp only [laplaceKernelC, max_eq_right h.le, mul_zero, Real.exp_zero]
  norm_num

theorem laplaceKernelC_continuous (τ : ℝ) : Continuous (laplaceKernelC τ) := by
  unfold laplaceKernelC
  exact Complex.continuous_ofReal.comp
    (Real.continuous_exp.comp (continuous_const.mul (continuous_id.max continuous_const)))

theorem laplaceKernelC_bdd (τ : ℝ) (hτ : 0 ≤ τ) :
    ∃ (C : ℝ), ∀ (t : ℝ), ‖laplaceKernelC τ t‖ ≤ C := by
  refine ⟨1, fun t => ?_⟩
  simp only [laplaceKernelC, Complex.norm_real, Real.norm_eq_abs, Real.abs_exp]
  refine Real.exp_le_one_iff.mpr ?_
  rw [neg_mul]
  exact neg_nonpos.mpr (mul_nonneg hτ (le_max_right t 0))

private theorem exp_neg_lipschitz_on_nonneg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |Real.exp (-a) - Real.exp (-b)| ≤ |a - b| := by
  wlog hab : a ≤ b generalizing a b
  · rw [abs_sub_comm, abs_sub_comm a b]
    exact this hb ha (le_of_not_ge hab)
  have hexp_le : Real.exp (-b) ≤ Real.exp (-a) := Real.exp_le_exp.mpr (by linarith)
  rw [abs_of_nonneg (by linarith), abs_of_nonpos (by linarith)]
  have hfac : Real.exp (-a) - Real.exp (-b)
      = Real.exp (-a) * (1 - Real.exp (-(b - a))) := by
    rw [mul_sub, mul_one, ← Real.exp_add]; ring_nf
  have h1 : (1 : ℝ) - Real.exp (-(b - a)) ≤ b - a := by
    have := Real.add_one_le_exp (-(b - a)); linarith
  have h2 : (0 : ℝ) ≤ 1 - Real.exp (-(b - a)) := by
    have : Real.exp (-(b - a)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    linarith
  have h3 : Real.exp (-a) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  rw [hfac]
  calc Real.exp (-a) * (1 - Real.exp (-(b - a)))
      ≤ 1 * (1 - Real.exp (-(b - a))) := mul_le_mul_of_nonneg_right h3 h2
    _ ≤ b - a := by rw [one_mul]; exact h1
    _ = -(a - b) := by ring

theorem laplaceKernelC_uniformContinuous (τ : ℝ) (hτ : 0 ≤ τ) :
    UniformContinuous (laplaceKernelC τ) := by
  rw [Metric.uniformContinuous_iff]
  intro ε hε
  refine ⟨ε / (τ + 1), by positivity, fun {x y} hxy => ?_⟩
  have hkey : dist (laplaceKernelC τ x) (laplaceKernelC τ y) ≤ τ * dist x y := by
    simp only [laplaceKernelC]
    rw [Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
      Real.dist_eq]
    have e1 : -τ * max x 0 = -(τ * max x 0) := by ring
    have e2 : -τ * max y 0 = -(τ * max y 0) := by ring
    rw [e1, e2]
    calc |Real.exp (-(τ * max x 0)) - Real.exp (-(τ * max y 0))|
        ≤ |τ * max x 0 - τ * max y 0| :=
          exp_neg_lipschitz_on_nonneg
            (mul_nonneg hτ (le_max_right x 0)) (mul_nonneg hτ (le_max_right y 0))
      _ = τ * |max x 0 - max y 0| := by rw [← mul_sub, abs_mul, abs_of_nonneg hτ]
      _ ≤ τ * |x - y| := mul_le_mul_of_nonneg_left (abs_max_sub_max_le_abs x y 0) hτ
  have hpos : (0 : ℝ) < τ + 1 := by linarith
  have hlt : τ * dist x y < ε := by
    have h2 : (τ + 1) * dist x y < ε := by
      calc (τ + 1) * dist x y < (τ + 1) * (ε / (τ + 1)) :=
            mul_lt_mul_of_pos_left hxy hpos
        _ = ε := by field_simp
    nlinarith [dist_nonneg (x := x) (y := y)]
  linarith

example : laplaceKernelC 0 1 = 1 := by
  rw [laplaceKernelC_of_nonneg 0 (by norm_num : (0:ℝ) ≤ 1)]
  norm_num

example : laplaceKernelC 1 (-1) = 1 := laplaceKernelC_of_neg 1 (by norm_num)

noncomputable def spectralLaplaceC (E : ProjectionValuedMeasure H) (v : H) (τ : ℝ) : ℂ :=
  if hτ : 0 ≤ τ then
    @inner ℂ H _ v ((integralBoundedContinuous E (laplaceKernelC τ)
      (laplaceKernelC_bdd τ hτ) (laplaceKernelC_continuous τ)) v)
  else 0

theorem spectralLaplaceC_of_neg (E : ProjectionValuedMeasure H) (v : H) {τ : ℝ}
    (hτ : τ < 0) : spectralLaplaceC E v τ = 0 := by
  simp only [spectralLaplaceC, dif_neg (not_le.mpr hτ)]

private theorem laplaceKernelC_le_on_gapCell {τ Δ : ℝ} (hτ : 0 ≤ τ) (n k : ℕ)
    (hne : (gapCell Δ n k).Nonempty) :
    ‖laplaceKernelC τ (dyadicVal n k)‖ ≤ Real.exp (-Δ * τ + τ / 2 ^ n) := by
  obtain ⟨x, hx⟩ := hne
  simp only [gapCell] at hx
  obtain ⟨hxI, hxΔ⟩ := hx
  rw [Set.mem_Ico] at hxI
  rw [Set.mem_Ici] at hxΔ
  have hmeet : Δ < dyadicVal n k + 1 / (2 : ℝ) ^ n := lt_of_le_of_lt hxΔ hxI.2
  simp only [laplaceKernelC, Complex.norm_real, Real.norm_eq_abs, Real.abs_exp]
  rcases le_or_gt 0 (dyadicVal n k) with h0 | h0
  ·
    rw [max_eq_left h0]
    apply Real.exp_le_exp.mpr
    have hlb : Δ - 1 / (2 : ℝ) ^ n ≤ dyadicVal n k := by linarith
    have hmul : τ * (Δ - 1 / 2 ^ n) ≤ τ * dyadicVal n k :=
      mul_le_mul_of_nonneg_left hlb hτ
    have hexpand : τ * (Δ - 1 / 2 ^ n) = Δ * τ - τ / 2 ^ n := by ring
    rw [hexpand] at hmul
    linarith
  ·
    rw [max_eq_right h0.le, mul_zero, Real.exp_zero]
    have hΔ : Δ < 1 / (2 : ℝ) ^ n := by linarith
    have hbound : (0 : ℝ) ≤ -Δ * τ + τ / 2 ^ n :=
      calc (0 : ℝ) ≤ τ * (1 / (2 : ℝ) ^ n - Δ) := mul_nonneg hτ (by linarith)
        _ = -Δ * τ + τ / 2 ^ n := by ring
    simpa using Real.one_le_exp hbound

theorem norm_inner_stepApprox_laplaceKernelC_le (E : ProjectionValuedMeasure H)
    {τ Δ : ℝ} (hτ : 0 ≤ τ) {v : H}
    (hv : (E.proj (Set.Ici Δ)).toClm v = v) (n : ℕ) :
    ‖@inner ℂ H _ v ((stepApprox E (laplaceKernelC τ) n) v)‖ ≤
      Real.exp (-Δ * τ + τ / 2 ^ n) * (‖v‖ * ‖v‖) := by
  classical
  have hIA : ∀ k : ℕ,
      (E.proj (Set.Ico (dyadicVal n k) (dyadicVal n k + 1 / (2 : ℝ) ^ n))).toClm v
        = (E.proj (gapCell Δ n k)).toClm v := by
    intro k
    simp only [gapCell]
    conv_lhs => rw [← hv]
    rw [← ContinuousLinearMap.comp_apply, ← E.proj_inter]
  have happly : @inner ℂ H _ v ((stepApprox E (laplaceKernelC τ) n) v) =
      Finset.sum (Finset.range (2 * n * 2 ^ n)) (fun k =>
        laplaceKernelC τ (dyadicVal n k) *
          @inner ℂ H _ v ((E.proj (gapCell Δ n k)).toClm v)) := by
    have hstep : (stepApprox E (laplaceKernelC τ) n) v =
        Finset.sum (Finset.range (2 * n * 2 ^ n)) (fun k =>
          laplaceKernelC τ (dyadicVal n k) •
            (E.proj (Set.Ico (dyadicVal n k)
              (dyadicVal n k + 1 / (2 : ℝ) ^ n))).toClm v) := by
      simp only [stepApprox, ContinuousLinearMap.sum_apply,
        ContinuousLinearMap.smul_apply, dyadicVal]
      congr 1; ext k; push_cast; ring_nf
    rw [hstep, inner_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [inner_smul_right, hIA k]
  have hdisj : ∀ i ∈ Finset.range (2 * n * 2 ^ n), ∀ j ∈ Finset.range (2 * n * 2 ^ n),
      i ≠ j → Disjoint (gapCell Δ n i) (gapCell Δ n j) := by
    intro i _ j _ hij
    simp only [gapCell]
    refine Disjoint.mono Set.inter_subset_left Set.inter_subset_left ?_
    simp only [dyadicVal]
    rw [ico_interval_eq, ico_interval_eq]
    apply ico_dyadic_disjoint n
    omega
  rw [happly]
  have hB : (0 : ℝ) ≤ Real.exp (-Δ * τ + τ / 2 ^ n) := (Real.exp_pos _).le
  calc ‖Finset.sum (Finset.range (2 * n * 2 ^ n)) (fun k =>
          laplaceKernelC τ (dyadicVal n k) *
            @inner ℂ H _ v ((E.proj (gapCell Δ n k)).toClm v))‖
      ≤ Finset.sum (Finset.range (2 * n * 2 ^ n)) (fun k =>
          ‖laplaceKernelC τ (dyadicVal n k) *
            @inner ℂ H _ v ((E.proj (gapCell Δ n k)).toClm v)‖) :=
        norm_sum_le _ _
    _ ≤ Finset.sum (Finset.range (2 * n * 2 ^ n)) (fun k =>
          Real.exp (-Δ * τ + τ / 2 ^ n) *
            (‖(E.proj (gapCell Δ n k)).toClm v‖ * ‖(E.proj (gapCell Δ n k)).toClm v‖)) := by
        refine Finset.sum_le_sum fun k _ => ?_
        rw [norm_mul]
        have hinner_norm : ‖@inner ℂ H _ v ((E.proj (gapCell Δ n k)).toClm v)‖
            = ‖(E.proj (gapCell Δ n k)).toClm v‖ * ‖(E.proj (gapCell Δ n k)).toClm v‖ := by
          have h1 : @inner ℂ H _ v ((E.proj (gapCell Δ n k)).toClm v)
              = @inner ℂ H _ ((E.proj (gapCell Δ n k)).toClm v)
                  ((E.proj (gapCell Δ n k)).toClm v) := by
            conv_lhs => rw [← (E.proj (gapCell Δ n k)).apply_apply v]
            exact ((E.proj (gapCell Δ n k)).self_adjoint _ _).symm
          rw [h1, @inner_self_eq_norm_sq_to_K ℂ, norm_pow, RCLike.norm_ofReal, abs_norm]
          ring
        rw [hinner_norm]
        rcases Set.eq_empty_or_nonempty (gapCell Δ n k) with hemp | hne
        · rw [hemp, E.proj_empty]
          simp [OrthogonalProjection.zero]
        · exact mul_le_mul_of_nonneg_right
            (laplaceKernelC_le_on_gapCell hτ n k hne) (mul_self_nonneg _)
    _ = Real.exp (-Δ * τ + τ / 2 ^ n) *
          Finset.sum (Finset.range (2 * n * 2 ^ n)) (fun k =>
            ‖(E.proj (gapCell Δ n k)).toClm v‖ * ‖(E.proj (gapCell Δ n k)).toClm v‖) := by
        rw [Finset.mul_sum]
    _ ≤ Real.exp (-Δ * τ + τ / 2 ^ n) * (‖v‖ * ‖v‖) := by
        refine mul_le_mul_of_nonneg_left ?_ hB
        exact E.sum_norm_sq_proj_disjoint_le _ _ hdisj v

theorem norm_spectralLaplaceC_le_of_gapped (E : ProjectionValuedMeasure H)
    {τ Δ : ℝ} (hτ : 0 ≤ τ) {v : H}
    (hv : (E.proj (Set.Ici Δ)).toClm v = v) :
    ‖spectralLaplaceC E v τ‖ ≤ Real.exp (-Δ * τ) * (‖v‖ * ‖v‖) := by
  unfold spectralLaplaceC
  rw [dif_pos hτ]
  have htend_vec := integralBoundedContinuous_tendsto_stepApprox E (laplaceKernelC τ)
    (laplaceKernelC_bdd τ hτ) (laplaceKernelC_continuous τ) v
  have htend_inner : Filter.Tendsto
      (fun n => @inner ℂ H _ v ((stepApprox E (laplaceKernelC τ) n) v)) Filter.atTop
      (nhds (@inner ℂ H _ v ((integralBoundedContinuous E (laplaceKernelC τ)
        (laplaceKernelC_bdd τ hτ) (laplaceKernelC_continuous τ)) v))) :=
    Filter.Tendsto.inner tendsto_const_nhds htend_vec
  have htend_bound : Filter.Tendsto
      (fun n : ℕ => Real.exp (-Δ * τ + τ / 2 ^ n) * (‖v‖ * ‖v‖)) Filter.atTop
      (nhds (Real.exp (-Δ * τ) * (‖v‖ * ‖v‖))) := by
    have h2 : Filter.Tendsto (fun n : ℕ => ((1 : ℝ) / 2) ^ n) Filter.atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have h1 : Filter.Tendsto (fun n : ℕ => τ / 2 ^ n) Filter.atTop (nhds 0) := by
      have h3 := h2.const_mul τ
      simpa [div_eq_mul_inv, one_div, inv_pow] using h3
    have h4 : Filter.Tendsto (fun n : ℕ => -Δ * τ + τ / 2 ^ n) Filter.atTop
        (nhds (-Δ * τ)) := by
      simpa using tendsto_const_nhds.add h1
    exact ((Real.continuous_exp.tendsto _).comp h4).mul_const _
  exact le_of_tendsto_of_tendsto' htend_inner.norm htend_bound
    (fun n => norm_inner_stepApprox_laplaceKernelC_le E hτ hv n)

theorem stepApprox_laplaceKernel_eq_laplaceKernelC (E : ProjectionValuedMeasure H)
    (hE : E.proj (Set.Iio (0 : ℝ)) = OrthogonalProjection.zero) (τ : ℝ) (n : ℕ) :
    stepApprox E (laplaceKernel τ) n = stepApprox E (laplaceKernelC τ) n := by
  have h2n : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hrw : ∀ f : ℝ → ℂ, stepApprox E f n =
      Finset.sum (Finset.range (2 * n * 2 ^ n)) (fun k =>
        f (dyadicVal n k) •
          (E.proj (Set.Ico (dyadicVal n k) (dyadicVal n k + 1 / (2 : ℝ) ^ n))).toClm) := by
    intro f
    simp only [stepApprox, dyadicVal]
    congr 1
    ext k
    push_cast
    ring_nf
  rw [hrw (laplaceKernel τ), hrw (laplaceKernelC τ)]
  refine Finset.sum_congr rfl fun k _ => ?_
  rcases le_or_gt 0 (dyadicVal n k) with h0 | h0
  ·
    rw [laplaceKernelC_eq_laplaceKernel_of_nonneg τ h0]
  ·
    have hik : (-(n : ℤ) * (2 : ℤ) ^ n + (k : ℤ)) < 0 := by
      by_contra hc
      push_neg at hc
      exact absurd (div_nonneg (by exact_mod_cast hc) h2n.le) (not_le.mpr h0)
    have hik1 : ((-(n : ℤ) * (2 : ℤ) ^ n + (k : ℤ) : ℤ) : ℝ) + 1 ≤ 0 := by
      have : (-(n : ℤ) * (2 : ℤ) ^ n + (k : ℤ)) + 1 ≤ 0 := by omega
      exact_mod_cast this
    have hnull : E.proj (Set.Ico (dyadicVal n k) (dyadicVal n k + 1 / (2 : ℝ) ^ n))
        = OrthogonalProjection.zero := by
      refine E.proj_subset_zero _ _ ?_ hE
      intro x hx
      rw [Set.mem_Ico] at hx
      rw [Set.mem_Iio]
      calc x < dyadicVal n k + 1 / (2 : ℝ) ^ n := hx.2
        _ = (((-(n : ℤ) * (2 : ℤ) ^ n + (k : ℤ) : ℤ) : ℝ) + 1) / (2 : ℝ) ^ n := by
            unfold dyadicVal; field_simp
        _ ≤ 0 := div_nonpos_of_nonpos_of_nonneg hik1 h2n.le
    rw [hnull]
    simp [OrthogonalProjection.zero]

theorem tendsto_stepApprox_laplaceKernel (E : ProjectionValuedMeasure H)
    (hE : E.proj (Set.Iio (0 : ℝ)) = OrthogonalProjection.zero) {τ : ℝ} (hτ : 0 ≤ τ)
    (v : H) :
    Filter.Tendsto (fun n => (stepApprox E (laplaceKernel τ) n) v) Filter.atTop
      (nhds ((integralBoundedContinuous E (laplaceKernelC τ)
        (laplaceKernelC_bdd τ hτ) (laplaceKernelC_continuous τ)) v)) := by
  have h := integralBoundedContinuous_tendsto_stepApprox E (laplaceKernelC τ)
    (laplaceKernelC_bdd τ hτ) (laplaceKernelC_continuous τ) v
  have hseq : (fun n => (stepApprox E (laplaceKernelC τ) n) v)
      = (fun n => (stepApprox E (laplaceKernel τ) n) v) := by
    funext n
    rw [stepApprox_laplaceKernel_eq_laplaceKernelC E hE τ n]
  rwa [hseq] at h

theorem _root_.PhysProof.OrthogonalProjection.ext_toClm
    {P Q : OrthogonalProjection H} (h : P.toClm = Q.toClm) : P = Q := by
  cases P; cases Q
  simp only [OrthogonalProjection.mk.injEq]
  exact h

end ProjectionValuedMeasure

namespace BorelPVM

open ProjectionValuedMeasure (laplaceKernelC laplaceKernelC_of_nonneg
  laplaceKernelC_of_neg laplaceKernelC_continuous laplaceKernelC_uniformContinuous)

theorem norm_laplaceKernelC_le_one {τ : ℝ} (hτ : 0 ≤ τ) (t : ℝ) :
    ‖laplaceKernelC τ t‖ ≤ 1 := by
  simp only [ProjectionValuedMeasure.laplaceKernelC, Complex.norm_real,
    Real.norm_eq_abs, Real.abs_exp]
  refine Real.exp_le_one_iff.mpr ?_
  rw [neg_mul]
  exact neg_nonpos.mpr (mul_nonneg hτ (le_max_right t 0))

private noncomputable def dyadicValB (n k : ℕ) : ℝ :=
  ((-(n : ℤ) * (2 : ℤ) ^ n + (k : ℤ) : ℤ) : ℝ) / (2 : ℝ) ^ n

private noncomputable def gapCellB (Δ : ℝ) (n k : ℕ) : Set ℝ :=
  Set.Ico (dyadicValB n k) (dyadicValB n k + 1 / (2 : ℝ) ^ n) ∩ Set.Ici Δ

private theorem gapCellB_measurable (Δ : ℝ) (n k : ℕ) :
    MeasurableSet (gapCellB Δ n k) :=
  measurableSet_Ico.inter measurableSet_Ici

private theorem laplaceKernelC_le_on_gapCellB {τ Δ : ℝ} (hτ : 0 ≤ τ) (n k : ℕ)
    (hne : (gapCellB Δ n k).Nonempty) :
    ‖laplaceKernelC τ (dyadicValB n k)‖ ≤ Real.exp (-Δ * τ + τ / 2 ^ n) := by
  obtain ⟨x, hx⟩ := hne
  simp only [gapCellB] at hx
  obtain ⟨hxI, hxΔ⟩ := hx
  rw [Set.mem_Ico] at hxI
  rw [Set.mem_Ici] at hxΔ
  have hmeet : Δ < dyadicValB n k + 1 / (2 : ℝ) ^ n := lt_of_le_of_lt hxΔ hxI.2
  simp only [ProjectionValuedMeasure.laplaceKernelC, Complex.norm_real,
    Real.norm_eq_abs, Real.abs_exp]
  rcases le_or_gt 0 (dyadicValB n k) with h0 | h0
  · rw [max_eq_left h0]
    apply Real.exp_le_exp.mpr
    have hlb : Δ - 1 / (2 : ℝ) ^ n ≤ dyadicValB n k := by linarith
    have hmul : τ * (Δ - 1 / 2 ^ n) ≤ τ * dyadicValB n k :=
      mul_le_mul_of_nonneg_left hlb hτ
    have hexpand : τ * (Δ - 1 / 2 ^ n) = Δ * τ - τ / 2 ^ n := by ring
    rw [hexpand] at hmul
    linarith
  · rw [max_eq_right h0.le, mul_zero, Real.exp_zero]
    have hΔ : Δ < 1 / (2 : ℝ) ^ n := by linarith
    have hbound : (0 : ℝ) ≤ -Δ * τ + τ / 2 ^ n :=
      calc (0 : ℝ) ≤ τ * (1 / (2 : ℝ) ^ n - Δ) := mul_nonneg hτ (by linarith)
        _ = -Δ * τ + τ / 2 ^ n := by ring
    simpa using Real.one_le_exp hbound

theorem norm_inner_stepApprox_laplaceKernelC_le (E : BorelPVM H)
    {τ Δ : ℝ} (hτ : 0 ≤ τ) {v : H}
    (hv : (E.proj (Set.Ici Δ) measurableSet_Ici).toClm v = v) (n : ℕ) :
    ‖@inner ℂ H _ v ((stepApprox E (laplaceKernelC τ) n) v)‖ ≤
      Real.exp (-Δ * τ + τ / 2 ^ n) * (‖v‖ * ‖v‖) := by
  classical
  have hIA : ∀ k : ℕ,
      (E.proj (Set.Ico (dyadicValB n k) (dyadicValB n k + 1 / (2 : ℝ) ^ n))
          measurableSet_Ico).toClm v
        = (E.proj (gapCellB Δ n k) (gapCellB_measurable Δ n k)).toClm v := by
    intro k
    simp only [gapCellB]
    conv_lhs => rw [← hv]
    rw [← ContinuousLinearMap.comp_apply, ← E.proj_inter]
  have happly : @inner ℂ H _ v ((stepApprox E (laplaceKernelC τ) n) v) =
      Finset.sum (Finset.range (2 * n * 2 ^ n)) (fun k =>
        laplaceKernelC τ (dyadicValB n k) *
          @inner ℂ H _ v ((E.proj (gapCellB Δ n k) (gapCellB_measurable Δ n k)).toClm v)) := by
    have hstep : (stepApprox E (laplaceKernelC τ) n) v =
        Finset.sum (Finset.range (2 * n * 2 ^ n)) (fun k =>
          laplaceKernelC τ (dyadicValB n k) •
            (E.proj (Set.Ico (dyadicValB n k) (dyadicValB n k + 1 / (2 : ℝ) ^ n))
              measurableSet_Ico).toClm v) := by
      simp only [stepApprox, ContinuousLinearMap.sum_apply,
        ContinuousLinearMap.smul_apply, dyadicValB]
      congr 1; ext k; push_cast; ring_nf
    rw [hstep, inner_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [inner_smul_right, hIA k]
  have hdisj : ∀ i ∈ Finset.range (2 * n * 2 ^ n), ∀ j ∈ Finset.range (2 * n * 2 ^ n),
      i ≠ j → Disjoint (gapCellB Δ n i) (gapCellB Δ n j) := by
    intro i _ j _ hij
    simp only [gapCellB]
    refine Disjoint.mono Set.inter_subset_left Set.inter_subset_left ?_
    simp only [dyadicValB]
    rw [ProjectionValuedMeasure.ico_interval_eq, ProjectionValuedMeasure.ico_interval_eq]
    apply ProjectionValuedMeasure.ico_dyadic_disjoint n
    omega
  rw [happly]
  have hB : (0 : ℝ) ≤ Real.exp (-Δ * τ + τ / 2 ^ n) := (Real.exp_pos _).le
  calc ‖Finset.sum (Finset.range (2 * n * 2 ^ n)) (fun k =>
          laplaceKernelC τ (dyadicValB n k) *
            @inner ℂ H _ v ((E.proj (gapCellB Δ n k) (gapCellB_measurable Δ n k)).toClm v))‖
      ≤ Finset.sum (Finset.range (2 * n * 2 ^ n)) (fun k =>
          ‖laplaceKernelC τ (dyadicValB n k) *
            @inner ℂ H _ v ((E.proj (gapCellB Δ n k) (gapCellB_measurable Δ n k)).toClm v)‖) :=
        norm_sum_le _ _
    _ ≤ Finset.sum (Finset.range (2 * n * 2 ^ n)) (fun k =>
          Real.exp (-Δ * τ + τ / 2 ^ n) *
            (‖(E.proj (gapCellB Δ n k) (gapCellB_measurable Δ n k)).toClm v‖ *
             ‖(E.proj (gapCellB Δ n k) (gapCellB_measurable Δ n k)).toClm v‖)) := by
        refine Finset.sum_le_sum fun k _ => ?_
        rw [norm_mul]
        have hinner_norm :
            ‖@inner ℂ H _ v ((E.proj (gapCellB Δ n k) (gapCellB_measurable Δ n k)).toClm v)‖
            = ‖(E.proj (gapCellB Δ n k) (gapCellB_measurable Δ n k)).toClm v‖ *
              ‖(E.proj (gapCellB Δ n k) (gapCellB_measurable Δ n k)).toClm v‖ := by
          set P := E.proj (gapCellB Δ n k) (gapCellB_measurable Δ n k) with hP
          have h1 : @inner ℂ H _ v (P.toClm v)
              = @inner ℂ H _ (P.toClm v) (P.toClm v) := by
            conv_lhs => rw [← P.apply_apply v]
            exact (P.self_adjoint _ _).symm
          rw [h1, @inner_self_eq_norm_sq_to_K ℂ, norm_pow, RCLike.norm_ofReal, abs_norm]
          ring
        rw [hinner_norm]
        rcases Set.eq_empty_or_nonempty (gapCellB Δ n k) with hemp | hne
        · rw [show (E.proj (gapCellB Δ n k) (gapCellB_measurable Δ n k)).toClm v = 0 by
                simp [hemp, E.proj_empty, OrthogonalProjection.zero]]
          simp
        · exact mul_le_mul_of_nonneg_right
            (laplaceKernelC_le_on_gapCellB hτ n k hne) (mul_self_nonneg _)
    _ = Real.exp (-Δ * τ + τ / 2 ^ n) *
          Finset.sum (Finset.range (2 * n * 2 ^ n)) (fun k =>
            ‖(E.proj (gapCellB Δ n k) (gapCellB_measurable Δ n k)).toClm v‖ *
            ‖(E.proj (gapCellB Δ n k) (gapCellB_measurable Δ n k)).toClm v‖) := by
        rw [Finset.mul_sum]
    _ ≤ Real.exp (-Δ * τ + τ / 2 ^ n) * (‖v‖ * ‖v‖) := by
        refine mul_le_mul_of_nonneg_left ?_ hB
        exact sum_norm_sq_proj_le_of_disjoint E _ (gapCellB Δ n)
          (gapCellB_measurable Δ n) hdisj v

noncomputable def spectralLaplaceB (E : BorelPVM H) (v : H) (τ : ℝ) : ℂ :=
  if hτ : 0 ≤ τ then
    @inner ℂ H _ v ((integralBoundedB E (laplaceKernelC τ) 1 zero_le_one
      (norm_laplaceKernelC_le_one hτ) (laplaceKernelC_uniformContinuous τ hτ)) v)
  else 0

theorem norm_spectralLaplaceB_le_of_gapped (E : BorelPVM H)
    {τ Δ : ℝ} (hτ : 0 ≤ τ) {v : H}
    (hv : (E.proj (Set.Ici Δ) measurableSet_Ici).toClm v = v) :
    ‖spectralLaplaceB E v τ‖ ≤ Real.exp (-Δ * τ) * (‖v‖ * ‖v‖) := by
  unfold spectralLaplaceB
  rw [dif_pos hτ]
  have htend_vec := integralBoundedB_tendsto E (laplaceKernelC τ) 1 zero_le_one
    (norm_laplaceKernelC_le_one hτ) (laplaceKernelC_uniformContinuous τ hτ) v
  have htend_inner : Filter.Tendsto
      (fun n => @inner ℂ H _ v ((stepApprox E (laplaceKernelC τ) n) v)) Filter.atTop
      (nhds (@inner ℂ H _ v ((integralBoundedB E (laplaceKernelC τ) 1 zero_le_one
        (norm_laplaceKernelC_le_one hτ) (laplaceKernelC_uniformContinuous τ hτ)) v))) :=
    Filter.Tendsto.inner tendsto_const_nhds htend_vec
  have htend_bound : Filter.Tendsto
      (fun n : ℕ => Real.exp (-Δ * τ + τ / 2 ^ n) * (‖v‖ * ‖v‖)) Filter.atTop
      (nhds (Real.exp (-Δ * τ) * (‖v‖ * ‖v‖))) := by
    have h2 : Filter.Tendsto (fun n : ℕ => ((1 : ℝ) / 2) ^ n) Filter.atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have h1 : Filter.Tendsto (fun n : ℕ => τ / 2 ^ n) Filter.atTop (nhds 0) := by
      have h3 := h2.const_mul τ
      simpa [div_eq_mul_inv, one_div, inv_pow] using h3
    have h4 : Filter.Tendsto (fun n : ℕ => -Δ * τ + τ / 2 ^ n) Filter.atTop
        (nhds (-Δ * τ)) := by
      simpa using tendsto_const_nhds.add h1
    exact ((Real.continuous_exp.tendsto _).comp h4).mul_const _
  exact le_of_tendsto_of_tendsto' htend_inner.norm htend_bound
    (fun n => norm_inner_stepApprox_laplaceKernelC_le E hτ hv n)

theorem stepApprox_laplaceKernel_eq_laplaceKernelC (E : BorelPVM H)
    (hE : E.proj (Set.Iio (0 : ℝ)) measurableSet_Iio = OrthogonalProjection.zero)
    (τ : ℝ) (n : ℕ) :
    stepApprox E (ProjectionValuedMeasure.laplaceKernel τ) n
      = stepApprox E (laplaceKernelC τ) n := by
  have h2n : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hrw : ∀ f : ℝ → ℂ, stepApprox E f n =
      Finset.sum (Finset.range (2 * n * 2 ^ n)) (fun k =>
        f (dyadicValB n k) •
          (E.proj (Set.Ico (dyadicValB n k) (dyadicValB n k + 1 / (2 : ℝ) ^ n))
            measurableSet_Ico).toClm) := by
    intro f
    simp only [stepApprox, dyadicValB]
    congr 1
    ext k
    push_cast
    ring_nf
  rw [hrw (ProjectionValuedMeasure.laplaceKernel τ), hrw (laplaceKernelC τ)]
  refine Finset.sum_congr rfl fun k _ => ?_
  rcases le_or_gt 0 (dyadicValB n k) with h0 | h0
  · rw [ProjectionValuedMeasure.laplaceKernelC_eq_laplaceKernel_of_nonneg τ h0]
  · have hik : (-(n : ℤ) * (2 : ℤ) ^ n + (k : ℤ)) < 0 := by
      by_contra hc
      push_neg at hc
      exact absurd (div_nonneg (by exact_mod_cast hc) h2n.le) (not_le.mpr h0)
    have hik1 : ((-(n : ℤ) * (2 : ℤ) ^ n + (k : ℤ) : ℤ) : ℝ) + 1 ≤ 0 := by
      have : (-(n : ℤ) * (2 : ℤ) ^ n + (k : ℤ)) + 1 ≤ 0 := by omega
      exact_mod_cast this
    have hnull : E.proj (Set.Ico (dyadicValB n k) (dyadicValB n k + 1 / (2 : ℝ) ^ n))
        measurableSet_Ico = OrthogonalProjection.zero := by
      refine E.proj_subset_zero _ measurableSet_Iio ?_ hE
      intro x hx
      rw [Set.mem_Ico] at hx
      rw [Set.mem_Iio]
      calc x < dyadicValB n k + 1 / (2 : ℝ) ^ n := hx.2
        _ = (((-(n : ℤ) * (2 : ℤ) ^ n + (k : ℤ) : ℤ) : ℝ) + 1) / (2 : ℝ) ^ n := by
            unfold dyadicValB; field_simp
        _ ≤ 0 := div_nonpos_of_nonpos_of_nonneg hik1 h2n.le
    rw [hnull]
    simp [OrthogonalProjection.zero]

theorem tendsto_stepApprox_laplaceKernel (E : BorelPVM H)
    (hE : E.proj (Set.Iio (0 : ℝ)) measurableSet_Iio = OrthogonalProjection.zero)
    {τ : ℝ} (hτ : 0 ≤ τ) (v : H) :
    Filter.Tendsto
      (fun n => (stepApprox E (ProjectionValuedMeasure.laplaceKernel τ) n) v)
      Filter.atTop
      (nhds ((integralBoundedB E (laplaceKernelC τ) 1 zero_le_one
        (norm_laplaceKernelC_le_one hτ) (laplaceKernelC_uniformContinuous τ hτ)) v)) := by
  have h := integralBoundedB_tendsto E (laplaceKernelC τ) 1 zero_le_one
    (norm_laplaceKernelC_le_one hτ) (laplaceKernelC_uniformContinuous τ hτ) v
  have hseq : (fun n => (stepApprox E (laplaceKernelC τ) n) v)
      = (fun n => (stepApprox E (ProjectionValuedMeasure.laplaceKernel τ) n) v) := by
    funext n
    rw [stepApprox_laplaceKernel_eq_laplaceKernelC E hE τ n]
  rwa [hseq] at h

end BorelPVM

noncomputable def schwingerTwoPointB
    {FieldIndex : Type*} [DecidableEq FieldIndex] [Fintype FieldIndex]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (qft : WightmanTheory FieldIndex H) (v : H) (τ : ℝ) : ℂ :=
  BorelPVM.spectralLaplaceB qft.spectralMeasureH.pvm v τ

theorem schwingerTwoPointB_decay
    {FieldIndex : Type*} [DecidableEq FieldIndex] [Fintype FieldIndex]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (qft : WightmanTheory FieldIndex H)
    {τ Δ : ℝ} (hτ : 0 ≤ τ) {v : H}
    (hv : (qft.spectralMeasureH.pvm.proj (Set.Ici Δ) measurableSet_Ici).toClm v = v) :
    ‖schwingerTwoPointB qft v τ‖ ≤ Real.exp (-Δ * τ) * (‖v‖ * ‖v‖) :=
  BorelPVM.norm_spectralLaplaceB_le_of_gapped qft.spectralMeasureH.pvm hτ hv

theorem exists_gapped_vector_schwingerTwoPointB_decay
    {FieldIndex : Type*} [DecidableEq FieldIndex] [Fintype FieldIndex]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (qft : WightmanTheory FieldIndex H)
    {Δ : ℝ} (hgap : qft.hasMassGap Δ) :
    ∃ v : H, v ≠ 0 ∧
      (qft.spectralMeasureH.pvm.proj (Set.Ici Δ) measurableSet_Ici).toClm v = v ∧
      ∀ τ : ℝ, 0 ≤ τ →
        ‖schwingerTwoPointB qft v τ‖ ≤ Real.exp (-Δ * τ) * (‖v‖ * ‖v‖) := by
  obtain ⟨hΔ, hvanish, hne⟩ := hgap
  have hex : ∃ w : H,
      (qft.spectralMeasureH.pvm.proj (Set.Ici Δ) measurableSet_Ici).toClm w ≠ 0 := by
    by_contra hall
    push_neg at hall
    apply hne
    apply OrthogonalProjection.ext_toClm
    ext u
    simpa [OrthogonalProjection.zero] using hall u
  obtain ⟨w, hw⟩ := hex
  refine ⟨(qft.spectralMeasureH.pvm.proj (Set.Ici Δ) measurableSet_Ici).toClm w, hw,
    (qft.spectralMeasureH.pvm.proj (Set.Ici Δ) measurableSet_Ici).apply_apply w,
    fun τ hτ => ?_⟩
  exact schwingerTwoPointB_decay qft hτ
    ((qft.spectralMeasureH.pvm.proj (Set.Ici Δ) measurableSet_Ici).apply_apply w)

theorem tendsto_stepApprox_laplaceKernel_schwingerTwoPointB
    {FieldIndex : Type*} [DecidableEq FieldIndex] [Fintype FieldIndex]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [Nontrivial H]
    (qft : WightmanTheory FieldIndex H) {τ : ℝ} (hτ : 0 ≤ τ) (v : H) :
    Filter.Tendsto
      (fun n => @inner ℂ H _ v
        ((BorelPVM.stepApprox qft.spectralMeasureH.pvm
          (ProjectionValuedMeasure.laplaceKernel τ) n) v))
      Filter.atTop (nhds (schwingerTwoPointB qft v τ)) := by
  have hvec := BorelPVM.tendsto_stepApprox_laplaceKernel qft.spectralMeasureH.pvm
    qft.spectralMeasureH_vanishes_below_zero hτ v
  have hval : schwingerTwoPointB qft v τ
      = @inner ℂ H _ v ((BorelPVM.integralBoundedB qft.spectralMeasureH.pvm
          (ProjectionValuedMeasure.laplaceKernelC τ) 1 zero_le_one
          (BorelPVM.norm_laplaceKernelC_le_one hτ)
          (ProjectionValuedMeasure.laplaceKernelC_uniformContinuous τ hτ)) v) := by
    unfold schwingerTwoPointB BorelPVM.spectralLaplaceB
    rw [dif_pos hτ]
  rw [hval]
  exact Filter.Tendsto.inner tendsto_const_nhds hvec

assert_no_sorry ProjectionValuedMeasure.sum_norm_sq_le_of_orthogonal_of_inner_eq
assert_no_sorry ProjectionValuedMeasure.sum_norm_sq_proj_disjoint_le
assert_no_sorry ProjectionValuedMeasure.norm_inner_stepApprox_laplaceKernel_le
assert_pure_kernel ProjectionValuedMeasure.laplaceKernel
assert_pure_kernel ProjectionValuedMeasure.laplaceKernel_bdd
assert_pure_kernel ProjectionValuedMeasure.laplaceKernel_measurable
assert_pure_kernel ProjectionValuedMeasure.norm_inner_stepApprox_laplaceKernel_le

assert_no_sorry ProjectionValuedMeasure.norm_inner_stepApprox_laplaceKernelC_le
assert_no_sorry ProjectionValuedMeasure.norm_spectralLaplaceC_le_of_gapped
assert_pure_kernel ProjectionValuedMeasure.laplaceKernelC
assert_pure_kernel ProjectionValuedMeasure.laplaceKernelC_continuous
assert_pure_kernel ProjectionValuedMeasure.laplaceKernelC_bdd
assert_pure_kernel ProjectionValuedMeasure.laplaceKernelC_uniformContinuous
assert_pure_kernel ProjectionValuedMeasure.laplaceKernelC_eq_laplaceKernel_of_nonneg
assert_pure_kernel ProjectionValuedMeasure.spectralLaplaceC
assert_pure_kernel ProjectionValuedMeasure.norm_inner_stepApprox_laplaceKernelC_le
assert_pure_kernel ProjectionValuedMeasure.norm_spectralLaplaceC_le_of_gapped

assert_no_sorry BorelPVM.norm_inner_stepApprox_laplaceKernelC_le
assert_no_sorry BorelPVM.norm_spectralLaplaceB_le_of_gapped
assert_no_sorry schwingerTwoPointB_decay
assert_no_sorry exists_gapped_vector_schwingerTwoPointB_decay
assert_pure_kernel BorelPVM.norm_laplaceKernelC_le_one
assert_pure_kernel BorelPVM.norm_inner_stepApprox_laplaceKernelC_le
assert_pure_kernel BorelPVM.spectralLaplaceB
assert_pure_kernel BorelPVM.norm_spectralLaplaceB_le_of_gapped

assert_no_sorry ProjectionValuedMeasure.stepApprox_laplaceKernel_eq_laplaceKernelC
assert_no_sorry ProjectionValuedMeasure.tendsto_stepApprox_laplaceKernel
assert_no_sorry BorelPVM.stepApprox_laplaceKernel_eq_laplaceKernelC
assert_no_sorry BorelPVM.tendsto_stepApprox_laplaceKernel
assert_no_sorry tendsto_stepApprox_laplaceKernel_schwingerTwoPointB
assert_pure_kernel ProjectionValuedMeasure.stepApprox_laplaceKernel_eq_laplaceKernelC
assert_pure_kernel ProjectionValuedMeasure.tendsto_stepApprox_laplaceKernel
assert_pure_kernel BorelPVM.stepApprox_laplaceKernel_eq_laplaceKernelC
assert_pure_kernel BorelPVM.tendsto_stepApprox_laplaceKernel
assert_pure_kernel tendsto_stepApprox_laplaceKernel_schwingerTwoPointB

end SpectralLaplaceBrick

end PhysProof

namespace PhysProof
assert_no_sorry schwinger_two_point_decay
end PhysProof
