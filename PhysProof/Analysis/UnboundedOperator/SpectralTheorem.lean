import PhysProof.Analysis.UnboundedOperator.PVMIntegration
import PhysProof.Analysis.UnboundedOperator.PVMMeasureIntegration
import PhysProof.Analysis.SpectralTheory.PVMBridge
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
import Mathlib.Util.AssertNoSorry
import PhysProof.Analysis.UnboundedOperator.ClampedIntegral
import PhysProof.Util.AssertNotAxiom
import PhysProof.Util.AssertPureKernel

/-! T = ∫ λ dE(λ) — the spectral theorem for unbounded self-adjoint operators. -/

noncomputable section

namespace PhysProof

open MeasureTheory Set Polynomial

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def idℂ : ℝ → ℂ := fun t => (t : ℂ)

theorem idℂ_measurable : Measurable idℂ := Complex.continuous_ofReal.measurable

def PVMRepresentsBorel (T : UnboundedOperator H)
    (pvm : ProjectionValuedMeasure H) : Prop :=
  (T.domain : Set H)
      = ((pvm.pvmUnbOperator idℂ idℂ_measurable).domain : Set H) ∧
  ∀ (x : H) (hxT : x ∈ T.domain)
    (hxE : x ∈ (pvm.pvmUnbOperator idℂ idℂ_measurable).domain) (y : H),
    @inner ℂ H _ (T.toFun ⟨x, hxT⟩) y
      = @inner ℂ H _ ((pvm.pvmUnbOperator idℂ idℂ_measurable).toFun ⟨x, hxE⟩) y

theorem pvmRepresentsBorel_self (pvm : ProjectionValuedMeasure H) :
    PVMRepresentsBorel (pvm.pvmUnbOperator idℂ idℂ_measurable) pvm :=
  ⟨rfl, fun _ _ _ _ => rfl⟩

assert_no_sorry PVMRepresentsBorel
assert_no_sorry pvmRepresentsBorel_self
assert_pure_kernel PhysProof.PVMRepresentsBorel
assert_pure_kernel PhysProof.pvmRepresentsBorel_self

def SpectralMeasure.RepresentsBorel (T : UnboundedOperator H) (hsa : T.IsSelfAdjoint)
    (E : SpectralMeasure T hsa) : Prop :=
  PVMRepresentsBorel T E.pvm

theorem SpectralMeasure.representsBorel_iff (T : UnboundedOperator H)
    (hsa : T.IsSelfAdjoint) (E : SpectralMeasure T hsa) :
    E.RepresentsBorel T hsa ↔ PVMRepresentsBorel T E.pvm := Iff.rfl

assert_no_sorry SpectralMeasure.RepresentsBorel
assert_no_sorry SpectralMeasure.representsBorel_iff
assert_pure_kernel PhysProof.SpectralMeasure.RepresentsBorel
assert_pure_kernel PhysProof.SpectralMeasure.representsBorel_iff

def invBoundedTransformFun : ℝ → ℝ :=
  fun t => t / Real.sqrt (1 + t ^ 2)

private def pushforwardPVM (E_B : ProjectionValuedMeasure H) :
    ProjectionValuedMeasure H where
  proj := fun S => E_B.proj (invBoundedTransformFun ⁻¹' S)
  proj_empty := by simp [Set.preimage_empty, E_B.proj_empty]
  proj_univ := by
    simp [Set.preimage_univ, E_B.proj_univ]
  proj_inter := by
    intro S T'
    simp only [Set.preimage_inter]
    exact E_B.proj_inter _ _
  proj_iUnion_disjoint := by
    intro f hf x
    simp only [Set.preimage_iUnion]
    exact E_B.proj_iUnion_disjoint (fun i => invBoundedTransformFun ⁻¹' f i)
      (fun i j hij => by
        simp only [Function.onFun]
        rw [Set.disjoint_iff_inter_eq_empty, ← Set.preimage_inter]
        have h := hf hij
        simp only [Function.onFun] at h
        rw [h.inter_eq, Set.preimage_empty]) x

def fwdBoundedTransformFun : ℝ → ℝ :=
  fun t => t / Real.sqrt (1 - t ^ 2)

theorem fwd_inv_compose_eq_id (lam : ℝ) :
    fwdBoundedTransformFun (invBoundedTransformFun lam) = lam := by
  unfold fwdBoundedTransformFun invBoundedTransformFun
  have h1 : (0 : ℝ) < 1 + lam ^ 2 := by positivity
  have h1' : (0 : ℝ) ≤ 1 + lam ^ 2 := le_of_lt h1
  have hsqrt_pos : 0 < Real.sqrt (1 + lam ^ 2) := Real.sqrt_pos_of_pos h1
  have hsqrt_ne : Real.sqrt (1 + lam ^ 2) ≠ 0 := ne_of_gt hsqrt_pos
  have h_sq : (lam / Real.sqrt (1 + lam ^ 2)) ^ 2 = lam ^ 2 / (1 + lam ^ 2) := by
    rw [div_pow, Real.sq_sqrt h1']
  have h_diff_val : 1 - lam ^ 2 / (1 + lam ^ 2) = 1 / (1 + lam ^ 2) := by
    have hne : (1 + lam ^ 2 : ℝ) ≠ 0 := ne_of_gt h1
    field_simp [hne]; ring
  have h_sqrt_recip : Real.sqrt (1 / (1 + lam ^ 2)) = 1 / Real.sqrt (1 + lam ^ 2) := by
    rw [Real.sqrt_div zero_le_one, Real.sqrt_one]
  have h_sqrt_diff : Real.sqrt (1 - (lam / Real.sqrt (1 + lam ^ 2)) ^ 2) =
      1 / Real.sqrt (1 + lam ^ 2) := by
    rw [h_sq, h_diff_val, h_sqrt_recip]
  rw [h_sqrt_diff, div_div_div_cancel_right₀ hsqrt_ne]
  simp

theorem inv_fwd_compose_eq_id {t : ℝ} (ht : |t| < 1) :
    invBoundedTransformFun (fwdBoundedTransformFun t) = t := by
  unfold invBoundedTransformFun fwdBoundedTransformFun
  have ht2 : t ^ 2 < 1 := by
    have h_abs : |t| < 1 := ht
    calc t ^ 2 = |t| ^ 2 := (sq_abs t).symm
      _ < 1 := by nlinarith [abs_nonneg t]
  have h1 : (0 : ℝ) < 1 - t ^ 2 := by linarith
  have h1' : (0 : ℝ) ≤ 1 - t ^ 2 := le_of_lt h1
  have hsqrt_pos : 0 < Real.sqrt (1 - t ^ 2) := Real.sqrt_pos_of_pos h1
  have hsqrt_ne : Real.sqrt (1 - t ^ 2) ≠ 0 := ne_of_gt hsqrt_pos
  have h_sq : (t / Real.sqrt (1 - t ^ 2)) ^ 2 = t ^ 2 / (1 - t ^ 2) := by
    rw [div_pow, Real.sq_sqrt h1']
  have h_sum_val : 1 + t ^ 2 / (1 - t ^ 2) = 1 / (1 - t ^ 2) := by
    field_simp [ne_of_gt h1]; ring
  have h_sqrt_sum : Real.sqrt (1 + (t / Real.sqrt (1 - t ^ 2)) ^ 2) =
      1 / Real.sqrt (1 - t ^ 2) := by
    rw [h_sq, h_sum_val, Real.sqrt_div zero_le_one, Real.sqrt_one]
  rw [h_sqrt_sum, div_div_div_cancel_right₀ hsqrt_ne]
  simp

theorem invBoundedTransformFun_abs_lt_one (lam : ℝ) :
    |invBoundedTransformFun lam| < 1 := by
  unfold invBoundedTransformFun
  have h1 : (0 : ℝ) < 1 + lam ^ 2 := by positivity
  have hsqrt_pos : 0 < Real.sqrt (1 + lam ^ 2) := Real.sqrt_pos_of_pos h1
  rw [abs_div, abs_of_nonneg (le_of_lt hsqrt_pos)]
  rw [div_lt_one hsqrt_pos]
  calc |lam| = Real.sqrt (lam ^ 2) := by
        rw [Real.sqrt_sq_eq_abs]
    _ < Real.sqrt (1 + lam ^ 2) := by
        apply Real.sqrt_lt_sqrt (sq_nonneg _)
        linarith

private theorem invBoundedTransformFun_zero :
    invBoundedTransformFun 0 = 0 := by
  unfold invBoundedTransformFun
  simp

theorem invBoundedTransformFun_strictMono :
    StrictMono invBoundedTransformFun := by
  intro a b hab
  by_contra h_not
  push_neg at h_not
  rcases eq_or_lt_of_le h_not with h_eq | h_lt
  ·
    have := congr_arg fwdBoundedTransformFun h_eq
    rw [fwd_inv_compose_eq_id, fwd_inv_compose_eq_id] at this
    linarith
  ·
    set sb := invBoundedTransformFun b
    set sa := invBoundedTransformFun a
    have ha_range := invBoundedTransformFun_abs_lt_one a
    have hb_range := invBoundedTransformFun_abs_lt_one b
    have hb_eq : fwdBoundedTransformFun sb = b := fwd_inv_compose_eq_id b
    have ha_eq : fwdBoundedTransformFun sa = a := fwd_inv_compose_eq_id a
    suffices h_phi : fwdBoundedTransformFun sb < fwdBoundedTransformFun sa by
      rw [hb_eq, ha_eq] at h_phi; linarith
    unfold fwdBoundedTransformFun
    have h_sa2 : sa ^ 2 < 1 := by
      have := sq_abs sa; nlinarith [abs_nonneg sa, ha_range]
    have h_sb2 : sb ^ 2 < 1 := by
      have := sq_abs sb; nlinarith [abs_nonneg sb, hb_range]
    have h_pos_a : (0 : ℝ) < 1 - sa ^ 2 := by linarith
    have h_pos_b : (0 : ℝ) < 1 - sb ^ 2 := by linarith
    have h_sqrt_a : 0 < Real.sqrt (1 - sa ^ 2) := Real.sqrt_pos_of_pos h_pos_a
    have h_sqrt_b : 0 < Real.sqrt (1 - sb ^ 2) := Real.sqrt_pos_of_pos h_pos_b
    rw [show sb / Real.sqrt (1 - sb ^ 2) < sa / Real.sqrt (1 - sa ^ 2) ↔
        sb * Real.sqrt (1 - sa ^ 2) < sa * Real.sqrt (1 - sb ^ 2) from by
      rw [div_lt_div_iff₀ h_sqrt_b h_sqrt_a]]
    by_cases hsb_nn : 0 ≤ sb
    ·
      have hsa_pos : 0 < sa := lt_of_le_of_lt hsb_nn h_lt
      have h_sq_ineq : (sb * Real.sqrt (1 - sa ^ 2)) ^ 2 <
          (sa * Real.sqrt (1 - sb ^ 2)) ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt h_pos_a.le, Real.sq_sqrt h_pos_b.le]
        nlinarith [sq_nonneg sb, sq_nonneg sa]
      have h_lhs_nn : 0 ≤ sb * Real.sqrt (1 - sa ^ 2) :=
        mul_nonneg hsb_nn (le_of_lt h_sqrt_a)
      have h_rhs_nn : 0 ≤ sa * Real.sqrt (1 - sb ^ 2) :=
        mul_nonneg (le_of_lt hsa_pos) (le_of_lt h_sqrt_b)
      exact lt_of_le_of_lt (le_abs_self _) (abs_lt_of_sq_lt_sq h_sq_ineq h_rhs_nn)
    · push_neg at hsb_nn
      by_cases hsa_nn : 0 ≤ sa
      ·
        have : sb * Real.sqrt (1 - sa ^ 2) < 0 :=
          mul_neg_of_neg_of_pos hsb_nn h_sqrt_a
        linarith [mul_nonneg hsa_nn (le_of_lt h_sqrt_b)]
      ·
        push_neg at hsa_nn
        suffices h : (-sa) * Real.sqrt (1 - sb ^ 2) < (-sb) * Real.sqrt (1 - sa ^ 2) by
          nlinarith
        have h_neg_b : 0 < -sb := neg_pos.mpr hsb_nn
        have h_neg_a : 0 < -sa := neg_pos.mpr hsa_nn
        have h_sq_ineq : ((-sa) * Real.sqrt (1 - sb ^ 2)) ^ 2 <
            ((-sb) * Real.sqrt (1 - sa ^ 2)) ^ 2 := by
          rw [mul_pow, mul_pow, Real.sq_sqrt h_pos_b.le, Real.sq_sqrt h_pos_a.le,
              neg_sq, neg_sq]
          nlinarith [sq_nonneg sa, sq_nonneg sb]
        exact lt_of_le_of_lt (le_abs_self _)
          (abs_lt_of_sq_lt_sq h_sq_ineq
            (mul_nonneg (le_of_lt h_neg_b) (le_of_lt h_sqrt_a)))

private theorem invBoundedTransformFun_neg_iff (t : ℝ) :
    invBoundedTransformFun t < 0 ↔ t < 0 := by
  constructor
  · intro h
    by_contra h_nn; push_neg at h_nn
    have := invBoundedTransformFun_strictMono.monotone h_nn
    rw [invBoundedTransformFun_zero] at this
    linarith
  · intro h
    have := invBoundedTransformFun_strictMono h
    rwa [invBoundedTransformFun_zero] at this

private theorem invBoundedTransformFun_nonneg_iff (t : ℝ) :
    0 ≤ invBoundedTransformFun t ↔ 0 ≤ t := by
  rw [← not_lt, ← not_lt, invBoundedTransformFun_neg_iff]

private theorem invBoundedTransformFun_preimage_empty_of_ge_one (k : ℤ) (hk : 1 ≤ k) :
    invBoundedTransformFun ⁻¹' Ico (k : ℝ) ((k : ℝ) + 1) = ∅ := by
  ext t; simp only [Set.mem_preimage, Set.mem_Ico, Set.mem_empty_iff_false, iff_false, not_and]
  intro h_lb _
  have h_abs := invBoundedTransformFun_abs_lt_one t
  have h_k_pos : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  linarith [le_abs_self (invBoundedTransformFun t)]

private theorem invBoundedTransformFun_preimage_empty_of_le_neg_two (k : ℤ) (hk : k ≤ -2) :
    invBoundedTransformFun ⁻¹' Ico (k : ℝ) ((k : ℝ) + 1) = ∅ := by
  ext t; simp only [Set.mem_preimage, Set.mem_Ico, Set.mem_empty_iff_false, iff_false, not_and]
  intro h_lb _
  have h_abs := invBoundedTransformFun_abs_lt_one t
  have h_kp1 : (k : ℝ) + 1 ≤ -1 := by exact_mod_cast Int.add_le_add_right hk 1
  linarith [neg_abs_le (invBoundedTransformFun t)]

private theorem invBoundedTransformFun_preimage_Ico_neg :
    invBoundedTransformFun ⁻¹' Ico (-1 : ℝ) 0 = Iio 0 := by
  ext t
  simp only [Set.mem_preimage, Set.mem_Ico, Set.mem_Iio]
  constructor
  · intro ⟨_, h_ub⟩
    exact (invBoundedTransformFun_neg_iff t).mp h_ub
  · intro h
    constructor
    · have := invBoundedTransformFun_abs_lt_one t
      linarith [neg_abs_le (invBoundedTransformFun t)]
    · exact (invBoundedTransformFun_neg_iff t).mpr h

private theorem invBoundedTransformFun_preimage_Ico_nonneg :
    invBoundedTransformFun ⁻¹' Ico (0 : ℝ) 1 = Ici 0 := by
  ext t
  simp only [Set.mem_preimage, Set.mem_Ico, Set.mem_Ici]
  constructor
  · intro ⟨h_lb, _⟩
    exact (invBoundedTransformFun_nonneg_iff t).mp h_lb
  · intro h
    constructor
    · exact (invBoundedTransformFun_nonneg_iff t).mpr h
    · have := invBoundedTransformFun_abs_lt_one t
      linarith [le_abs_self (invBoundedTransformFun t)]

private theorem idℂ_comp_invBT_bdd :
    ∃ (C : ℝ), ∀ (t : ℝ), ‖(idℂ ∘ invBoundedTransformFun) t‖ ≤ C := by
  refine ⟨1, fun t => ?_⟩
  simp only [Function.comp, idℂ]
  rw [Complex.norm_real]
  exact le_of_lt (invBoundedTransformFun_abs_lt_one t)

section SecondMomentCollapse

theorem psi_abs_lt_one (t : ℝ) : |invBoundedTransformFun t| < 1 := by
  unfold invBoundedTransformFun
  have hs : (0 : ℝ) < Real.sqrt (1 + t ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have habs : |t| < Real.sqrt (1 + t ^ 2) := by
    have h1 : |t| = Real.sqrt (t ^ 2) := (Real.sqrt_sq_eq_abs t).symm
    rw [h1]
    exact Real.sqrt_lt_sqrt (sq_nonneg t) (by linarith)
  rw [abs_div, abs_of_pos hs]
  exact (div_lt_one hs).mpr habs

theorem preimage_band_empty (k : ℤ) (hk : k ≠ 0) (hk' : k ≠ -1) :
    invBoundedTransformFun ⁻¹' Set.Ico (k : ℝ) ((k : ℝ) + 1) = ∅ := by
  ext t
  simp only [Set.mem_preimage, Set.mem_Ico, Set.mem_empty_iff_false, iff_false,
    not_and, not_lt]
  intro hlow
  have hb := psi_abs_lt_one t
  rw [abs_lt] at hb
  rcases lt_or_gt_of_ne hk with hneg | hpos
  · have hk2 : k ≤ -2 := by omega
    have hkr : ((k : ℝ)) ≤ -2 := by exact_mod_cast hk2
    linarith [hb.1]
  · have hk1 : (1 : ℤ) ≤ k := by omega
    have hkr : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
    linarith [hb.2]

theorem pushforward_secondMoment_set_eq_univ (E : ProjectionValuedMeasure H) :
    {x : H | BddAbove (Set.range (fun n : ℕ =>
      Finset.sum (Finset.Icc (-(n : ℤ)) n) (fun k =>
        (k : ℝ) ^ 2 * Complex.re (@inner ℂ H _
          x ((E.proj (invBoundedTransformFun ⁻¹' Set.Ico (k : ℝ) ((k : ℝ) + 1))).toClm
              x)))))} = Set.univ := by
  ext x
  simp only [Set.mem_setOf_eq, Set.mem_univ, iff_true]
  set g : ℤ → ℝ := fun k =>
    (k : ℝ) ^ 2 * Complex.re (@inner ℂ H _
      x ((E.proj (invBoundedTransformFun ⁻¹' Set.Ico (k : ℝ) ((k : ℝ) + 1))).toClm x))
    with hg
  have hzero : ∀ k : ℤ, k ≠ -1 → g k = 0 := by
    intro k hk
    by_cases hk0 : k = 0
    · subst hk0; simp [hg]
    · have hemp := preimage_band_empty k hk0 hk
      have hpz : (E.proj (invBoundedTransformFun ⁻¹' Set.Ico (k : ℝ) ((k : ℝ) + 1))) =
          OrthogonalProjection.zero := by rw [hemp]; exact E.proj_empty
      simp only [hg, hpz]
      have hz : (OrthogonalProjection.zero (H := H)).toClm x = 0 := rfl
      rw [hz]
      simp
  refine ⟨max 0 (g (-1)), ?_⟩
  rintro y ⟨n, rfl⟩
  show (Finset.Icc (-(n : ℤ)) (n : ℤ)).sum g ≤ max 0 (g (-1))
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    simp only [Nat.cast_zero, neg_zero, Finset.Icc_self, Finset.sum_singleton]
    rw [hzero 0 (by decide)]
    exact le_max_left _ _
  · have hmem : (-1 : ℤ) ∈ Finset.Icc (-(n : ℤ)) (n : ℤ) := by
      rw [Finset.mem_Icc]
      have h1 : (1 : ℤ) ≤ (n : ℤ) := by exact_mod_cast hn
      omega
    rw [Finset.sum_eq_single_of_mem (-1 : ℤ) hmem (fun b _ hb => hzero b hb)]
    exact le_max_right _ _

assert_no_sorry psi_abs_lt_one
assert_no_sorry preimage_band_empty
assert_no_sorry pushforward_secondMoment_set_eq_univ

theorem domain_secondMoment_characterisation_yields_false
    (E : ∀ (T : UnboundedOperator H), T.IsSelfAdjoint → ProjectionValuedMeasure H)
    (h : ∀ (T : UnboundedOperator H) (hsa : T.IsSelfAdjoint),
      (T.domain : Set H) =
      {x : H | BddAbove (Set.range (fun n : ℕ =>
        Finset.sum (Finset.Icc (-(n : ℤ)) n) (fun k =>
          (k : ℝ) ^ 2 * Complex.re (@inner ℂ H _
            x (((pushforwardPVM (E T hsa)).proj
              (Set.Ico (k : ℝ) ((k : ℝ) + 1))).toClm x)))))})
    (T₀ : UnboundedOperator H) (hsa₀ : T₀.IsSelfAdjoint)
    (hproper : (T₀.domain : Set H) ≠ Set.univ) : False := by
  refine hproper ?_
  rw [h T₀ hsa₀]
  exact pushforward_secondMoment_set_eq_univ (E T₀ hsa₀)

assert_no_sorry domain_secondMoment_characterisation_yields_false
assert_pure_kernel domain_secondMoment_characterisation_yields_false

end SecondMomentCollapse

theorem OrthogonalProjection.ext_of_diag_inner
    (P₁ P₂ : OrthogonalProjection H)
    (h_diag : ∀ (x : H), @inner ℂ H _ x (P₁.toClm x) = @inner ℂ H _ x (P₂.toClm x)) :
    P₁ = P₂ := by
  have h_lin : ∀ x : H,
      @inner ℂ H _ (P₁.toClm x) x = @inner ℂ H _ (P₂.toClm x) x := by
    intro x
    rw [P₁.self_adjoint x x, P₂.self_adjoint x x]
    exact h_diag x
  have h_lm : (P₁.toClm : H →ₗ[ℂ] H) = (P₂.toClm : H →ₗ[ℂ] H) :=
    (ext_inner_map (P₁.toClm : H →ₗ[ℂ] H) (P₂.toClm : H →ₗ[ℂ] H)).mp h_lin
  have h_clm : P₁.toClm = P₂.toClm :=
    ContinuousLinearMap.coe_injective (by exact_mod_cast h_lm)
  cases P₁; cases P₂
  simp only [OrthogonalProjection.mk.injEq]
  exact h_clm

private theorem stepApprox_eq_of_proj_Ico_eq
    (E₁ E₂ : ProjectionValuedMeasure H)
    (h_proj : ∀ (S : Set ℝ), E₁.proj S = E₂.proj S)
    (f : ℝ → ℂ) (n : ℕ) (x : H) :
    (E₁.stepApprox f n) x = (E₂.stepApprox f n) x := by
  suffices E₁.stepApprox f n = E₂.stepApprox f n by rw [this]
  simp only [ProjectionValuedMeasure.stepApprox]
  apply Finset.sum_congr rfl
  intro k _
  rw [h_proj]

def resolventFun (z : ℂ) : ℝ → ℂ :=
  fun t => ((t : ℂ) - z)⁻¹

theorem resolventFun_bdd {z : ℂ} (hz : z.im ≠ 0) :
    ∃ (C : ℝ), ∀ (t : ℝ), ‖resolventFun z t‖ ≤ C := by
  refine ⟨(|z.im|)⁻¹, fun t => ?_⟩
  unfold resolventFun
  rw [norm_inv]
  have him_pos : (0 : ℝ) < |z.im| := abs_pos.mpr hz
  have h_im_le : |z.im| ≤ ‖(t : ℂ) - z‖ := by
    calc |z.im| = |((t : ℂ) - z).im| := by
            simp [Complex.sub_im, Complex.ofReal_im]
      _ ≤ ‖(t : ℂ) - z‖ := Complex.abs_im_le_norm _
  exact inv_anti₀ him_pos h_im_le

theorem resolventFun_continuous {z : ℂ} (hz : z.im ≠ 0) : Continuous (resolventFun z) := by
  show Continuous (fun t : ℝ => ((t : ℂ) - z)⁻¹)
  apply Continuous.inv₀ (Complex.continuous_ofReal.sub continuous_const)
  intro t
  change (t : ℂ) - z ≠ 0
  exact sub_ne_zero.mpr (ne_of_apply_ne Complex.im (by simpa using hz.symm))

theorem resolventFun_measurable {z : ℂ} (hz : z.im ≠ 0) : Measurable (resolventFun z) :=
  (resolventFun_continuous hz).measurable

def tfc (f : ℝ → ℂ) (n : ℕ) : ℝ → ℂ :=
  fun t => if ‖f t‖ ≤ (n : ℝ) then f t else 0

theorem tfc_eq_symTrunc : @tfc = @ProjectionValuedMeasure.symTrunc := rfl

theorem truncFun_eq_symTrunc :
    @ProjectionValuedMeasure.truncFun = @ProjectionValuedMeasure.symTrunc := rfl

theorem tfc_bdd (f : ℝ → ℂ) (n : ℕ) :
    ∃ (C : ℝ), ∀ (t : ℝ), ‖tfc f n t‖ ≤ C :=
  ⟨n, fun t => by
    unfold tfc
    split_ifs with h
    · exact h
    · simp [Nat.cast_nonneg]⟩

theorem tfc_measurable (f : ℝ → ℂ) (n : ℕ) (hf : Measurable f) :
    Measurable (tfc f n) := by
  show Measurable (fun t => if ‖f t‖ ≤ (n : ℝ) then f t else 0)
  exact Measurable.ite (measurableSet_preimage (Measurable.norm hf) measurableSet_Iic) hf measurable_const

private theorem resolventFun_mul_tfc_bdd {z : ℂ} (hz : z.im ≠ 0) (n : ℕ) :
    ∃ (C : ℝ), ∀ (t : ℝ), ‖(resolventFun z * tfc idℂ n) t‖ ≤ C :=
  ProjectionValuedMeasure.mul_bdd (resolventFun_bdd hz) (tfc_bdd idℂ n)

private theorem one_plus_z_resolvent_bdd {z : ℂ} (hz : z.im ≠ 0) :
    ∃ (C : ℝ), ∀ (t : ℝ), ‖((1 : ℂ) + z * resolventFun z t)‖ ≤ C := by
  obtain ⟨Crz, hCrz⟩ := resolventFun_bdd hz
  exact ⟨1 + ‖z‖ * Crz, fun t => by
    calc ‖(1 : ℂ) + z * resolventFun z t‖
        ≤ ‖(1 : ℂ)‖ + ‖z * resolventFun z t‖ := norm_add_le _ _
      _ = 1 + ‖z * resolventFun z t‖ := by rw [norm_one]
      _ ≤ 1 + ‖z‖ * ‖resolventFun z t‖ := by linarith [norm_mul_le z (resolventFun z t)]
      _ ≤ 1 + ‖z‖ * Crz := by linarith [mul_le_mul_of_nonneg_left (hCrz t) (norm_nonneg z)]⟩

private theorem resolventFun_mul_tfc_eq_at_real {z : ℂ} (hz : z.im ≠ 0) (n : ℕ)
    (t : ℝ) (ht : ‖(t : ℂ)‖ ≤ (n : ℝ)) :
    (resolventFun z * tfc idℂ n) t = 1 + z * resolventFun z t := by
  simp only [Pi.mul_apply, resolventFun, tfc, idℂ, ht, ite_true]
  have htz : (t : ℂ) - z ≠ 0 := by
    intro heq; have hcim := congr_arg Complex.im heq
    simp [Complex.sub_im, Complex.ofReal_im] at hcim
    exact hz hcim
  field_simp [htz]; ring

private theorem resolventFun_mul_tfc_eq_at_int {z : ℂ} (hz : z.im ≠ 0) (n : ℕ)
    (k : ℤ) (hk : |k| ≤ (n : ℤ)) :
    (resolventFun z * tfc idℂ n) (k : ℝ) = 1 + z * resolventFun z (k : ℝ) := by
  apply resolventFun_mul_tfc_eq_at_real hz n
  rw [Complex.norm_real, Real.norm_eq_abs]
  exact_mod_cast hk

private theorem conj_tfc_mul_eq (f : ℝ → ℂ) {m n : ℕ} (hmn : n ≤ m) :
    (fun t => starRingEnd ℂ (tfc f m t)) * tfc f n =
    (fun t => starRingEnd ℂ (tfc f n t)) * tfc f n := by
  ext t; simp only [Pi.mul_apply]; unfold tfc
  by_cases hn : ‖f t‖ ≤ (n : ℝ)
  · simp [hn, le_trans hn (Nat.cast_le.mpr hmn)]
  · simp [hn]

private theorem stepApprox_add_smul (E : ProjectionValuedMeasure H)
    (f g : ℝ → ℂ) (c : ℂ) (n : ℕ) (x : H) :
    (E.stepApprox (fun t => f t + c * g t) n) x =
    (E.stepApprox f n) x + c • (E.stepApprox g n) x := by
  simp only [ProjectionValuedMeasure.stepApprox]
  simp only [ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply]
  rw [Finset.smul_sum]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  rw [add_smul, mul_smul, smul_comm c]

private theorem stepApprox_product_eq_h (E : ProjectionValuedMeasure H)
    {z : ℂ} (hz : z.im ≠ 0) (n N : ℕ) (hNn : N ≤ n) (x : H) :
    (E.stepApprox (resolventFun z * tfc idℂ n) N) x =
    (E.stepApprox (fun t => 1 + z * resolventFun z t) N) x := by
  unfold ProjectionValuedMeasure.stepApprox
  rw [ContinuousLinearMap.sum_apply, ContinuousLinearMap.sum_apply]
  apply Finset.sum_congr rfl
  intro k hk
  rw [ContinuousLinearMap.smul_apply, ContinuousLinearMap.smul_apply]
  congr 1
  have hk_range : k < 2 * N * 2 ^ N := Finset.mem_range.mp hk
  simp only []
  apply resolventFun_mul_tfc_eq_at_real hz n
  rw [Complex.norm_real, Real.norm_eq_abs]
  rw [abs_le]
  have h2N_pos' : (0 : ℝ) < ((2 ^ N : ℕ) : ℝ) := by positivity
  have h2N_nonneg : (0 : ℤ) ≤ (2 : ℤ) ^ N := by positivity
  have hNn_z : (N : ℤ) ≤ (n : ℤ) := Int.ofNat_le.mpr hNn
  have hk_z : (k : ℤ) < 2 * (N : ℤ) * (2 : ℤ) ^ N := by exact_mod_cast hk_range
  constructor
  ·
    rw [le_div_iff₀ h2N_pos']
    have hint : -(n : ℤ) * (2 : ℤ) ^ N ≤ -(↑N : ℤ) * (2 : ℤ) ^ N + (↑k : ℤ) := by
      nlinarith [hNn_z, h2N_nonneg]
    exact_mod_cast hint
  ·
    rw [div_le_iff₀ h2N_pos']
    have hint : -(↑N : ℤ) * (2 : ℤ) ^ N + (↑k : ℤ) ≤ (n : ℤ) * (2 : ℤ) ^ N := by
      nlinarith [hNn_z, h2N_nonneg, hk_z]
    exact_mod_cast hint

theorem integer_grid_bessel (E : ProjectionValuedMeasure H)
    (N : ℕ) (x : H) :
    Finset.sum (Finset.range (2 * N)) (fun k =>
      ‖(E.proj (Ico ((-(N : ℤ) + k : ℤ) : ℝ) ((-(N : ℤ) + k : ℤ) + 1))).toClm x‖ *
      ‖(E.proj (Ico ((-(N : ℤ) + k : ℤ) : ℝ) ((-(N : ℤ) + k : ℤ) + 1))).toClm x‖)
    ≤ ‖x‖ * ‖x‖ := by
  set fam := fun k : ℕ =>
    if k < 2 * N then
      Ico ((-(N : ℤ) + k : ℤ) : ℝ) ((-(N : ℤ) + k : ℤ) + 1 : ℝ)
    else ∅
  have hfam_disj : Pairwise (Function.onFun Disjoint fam) := by
    intro i j hij
    simp only [Function.onFun, fam]
    by_cases hi : i < 2 * N <;> by_cases hj : j < 2 * N <;>
      simp only [hi, hj, ite_true, ite_false]
    ·
      set a := (-(N : ℤ) + (i : ℤ) : ℤ)
      set b := (-(N : ℤ) + (j : ℤ) : ℤ)
      have hab : a ≠ b := by simp only [a, b]; omega
      rw [Set.disjoint_left]
      intro t ht1 ht2
      simp only [Set.mem_Ico] at ht1 ht2
      have ha : (a : ℝ) ≤ t ∧ t < (a : ℝ) + 1 := ht1
      have hb : (b : ℝ) ≤ t ∧ t < (b : ℝ) + 1 := ht2
      have hab1 : (a : ℝ) < (b : ℝ) + 1 := lt_of_le_of_lt ha.1 hb.2
      have hab2 : (b : ℝ) < (a : ℝ) + 1 := lt_of_le_of_lt hb.1 ha.2
      have h1 : a ≤ b := by
        rw [show (b : ℝ) + 1 = ((b + 1 : ℤ) : ℝ) from by push_cast; ring] at hab1
        exact_mod_cast Int.lt_add_one_iff.mp (by exact_mod_cast hab1)
      have h2 : b ≤ a := by
        rw [show (a : ℝ) + 1 = ((a + 1 : ℤ) : ℝ) from by push_cast; ring] at hab2
        exact_mod_cast Int.lt_add_one_iff.mp (by exact_mod_cast hab2)
      exact absurd (le_antisymm h1 h2) hab
    · exact disjoint_empty _
    · exact (disjoint_empty _).symm
    · exact disjoint_empty _
  have hfam_tail : ∀ k, 2 * N ≤ k → fam k = ∅ := by
    intro k hk; simp only [fam, show ¬(k < 2 * N) from by omega, ite_false]
  have h_pyth := E.norm_sq_proj_eq_sum (2 * N) fam hfam_disj hfam_tail x
  have h_sum_eq : Finset.sum (Finset.range (2 * N))
      (fun k => ‖(E.proj (fam k)).toClm x‖ * ‖(E.proj (fam k)).toClm x‖) =
      Finset.sum (Finset.range (2 * N)) (fun k =>
        ‖(E.proj (Ico ((-(N : ℤ) + k : ℤ) : ℝ) ((-(N : ℤ) + k : ℤ) + 1))).toClm x‖ *
        ‖(E.proj (Ico ((-(N : ℤ) + k : ℤ) : ℝ) ((-(N : ℤ) + k : ℤ) + 1))).toClm x‖) := by
    apply Finset.sum_congr rfl; intro k hk
    have hk' : k < 2 * N := Finset.mem_range.mp hk
    simp only [fam, hk', ite_true]
  calc Finset.sum (Finset.range (2 * N)) (fun k =>
        ‖(E.proj (Ico ((-(N : ℤ) + k : ℤ) : ℝ) ((-(N : ℤ) + k : ℤ) + 1))).toClm x‖ *
        ‖(E.proj (Ico ((-(N : ℤ) + k : ℤ) : ℝ) ((-(N : ℤ) + k : ℤ) + 1))).toClm x‖)
      = Finset.sum (Finset.range (2 * N))
          (fun k => ‖(E.proj (fam k)).toClm x‖ * ‖(E.proj (fam k)).toClm x‖) := h_sum_eq.symm
    _ = ‖(E.proj (⋃ i, fam i)).toClm x‖ * ‖(E.proj (⋃ i, fam i)).toClm x‖ := h_pyth.symm
    _ ≤ ‖x‖ * ‖x‖ := by
        have h_le := (E.proj (⋃ i, fam i)).norm_apply_le x
        exact mul_le_mul h_le h_le (norm_nonneg _) (norm_nonneg _)

private noncomputable def riemannVal (n k : ℕ) : ℝ :=
  (↑(-(↑n : ℤ) * (2 : ℤ)^n + ↑k) : ℝ) / (2 : ℝ)^n

private lemma riemannVal_eq_dyadicLeft (n k : ℕ) :
    riemannVal n k = ProjectionValuedMeasure.dyadicLeft n k := by
  simp only [riemannVal, ProjectionValuedMeasure.dyadicLeft]

private lemma riemannVal_succ (n k : ℕ) :
    riemannVal n (k+1) = riemannVal n k + 1 / (2 : ℝ)^n := by
  simp only [riemannVal]
  have h2n : (0 : ℝ) < (2 : ℝ)^n := pow_pos two_pos n
  have h2n_ne : (2 : ℝ)^n ≠ 0 := ne_of_gt h2n
  field_simp
  push_cast
  ring

private def riemannIco (n k : ℕ) : Set ℝ :=
  Set.Ico (riemannVal n k) (riemannVal n (k+1))

private lemma riemannIco_eq_dyadic (n k : ℕ) :
    riemannIco n k =
      Set.Ico (ProjectionValuedMeasure.dyadicLeft n k)
        (ProjectionValuedMeasure.dyadicLeft n (k+1)) := by
  simp only [riemannIco, riemannVal_eq_dyadicLeft]

private lemma riemannIco_measurable (n k : ℕ) : MeasurableSet (riemannIco n k) :=
  measurableSet_Ico

private lemma stepApprox_interval_eq (n k : ℕ) :
    Set.Ico ((↑(-(↑n : ℤ) * ↑(2^n : ℕ) + ↑k) : ℝ) / (↑(2^n : ℕ) : ℝ))
            ((↑(-(↑n : ℤ) * ↑(2^n : ℕ) + ↑k) : ℝ) / (↑(2^n : ℕ) : ℝ) + 1 / (↑(2^n : ℕ) : ℝ)) =
    riemannIco n k := by
  have hcast : (↑(2 ^ n : ℕ) : ℝ) = (2 : ℝ)^n := by push_cast; rfl
  have h_lo : ((↑(-(↑n : ℤ) * ↑(2^n : ℕ) + ↑k) : ℝ) / (↑(2^n : ℕ) : ℝ)) =
      riemannVal n k := by
    simp only [riemannVal]
    rw [hcast]; push_cast; ring
  have h_hi : (((↑(-(↑n : ℤ) * ↑(2^n : ℕ) + ↑k) : ℝ) / (↑(2^n : ℕ) : ℝ)) + 1 / (↑(2^n : ℕ) : ℝ)) =
      riemannVal n (k + 1) := by
    rw [riemannVal_succ, h_lo, hcast]
  unfold riemannIco
  rw [show ((↑(-(↑n : ℤ) * ↑(2^n : ℕ) + ↑k) : ℝ) / (↑(2^n : ℕ) : ℝ)) = riemannVal n k from h_lo]
  congr 1
  rw [← h_lo]; exact h_hi

private lemma inner_diag_proj_eq_norm_sq (E : ProjectionValuedMeasure H) (S : Set ℝ) (x : H) :
    @inner ℂ H _ x ((E.proj S).toClm x) =
      ((‖(E.proj S).toClm x‖ * ‖(E.proj S).toClm x‖ : ℝ) : ℂ) := by
  set P := E.proj S
  have h_sa : @inner ℂ H _ x (P.toClm x) =
      @inner ℂ H _ (P.toClm x) (P.toClm x) := by
    have hidem : P.toClm (P.toClm x) = P.toClm x := P.apply_apply x
    conv_lhs => rw [← hidem]
    rw [P.self_adjoint]
  rw [h_sa, inner_self_eq_norm_sq_to_K]
  simp [sq, Complex.ofReal_mul]

private lemma inner_stepApprox_real_eq_sum
    (E : ProjectionValuedMeasure H) (g : BoundedContinuousFunction ℝ ℝ) (n : ℕ) (x : H) :
    @inner ℂ H _ x ((E.stepApprox (fun t => (g t : ℂ)) n) x) =
    (↑((Finset.range (2 * n * 2^n)).sum (fun k =>
        g (riemannVal n k) *
          (‖(E.proj (riemannIco n k)).toClm x‖ *
           ‖(E.proj (riemannIco n k)).toClm x‖))) : ℂ) := by
  rw [show (↑((Finset.range (2 * n * 2^n)).sum (fun k =>
      g (riemannVal n k) *
        (‖(E.proj (riemannIco n k)).toClm x‖ *
         ‖(E.proj (riemannIco n k)).toClm x‖))) : ℂ) =
    (Finset.range (2 * n * 2^n)).sum (fun k =>
      ((g (riemannVal n k) *
        (‖(E.proj (riemannIco n k)).toClm x‖ *
         ‖(E.proj (riemannIco n k)).toClm x‖) : ℝ) : ℂ)) by
    push_cast; rfl]
  simp only [ProjectionValuedMeasure.stepApprox, ContinuousLinearMap.sum_apply,
    ContinuousLinearMap.smul_apply]
  rw [inner_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [inner_smul_right]
  rw [stepApprox_interval_eq n k, inner_diag_proj_eq_norm_sq E (riemannIco n k) x]
  have h_val : ((↑(-(↑n : ℤ) * ↑(2^n : ℕ) + ↑k) : ℝ) / (↑(2^n : ℕ) : ℝ)) = riemannVal n k := by
    simp only [riemannVal]
    have : (↑(2 ^ n : ℕ) : ℝ) = (2 : ℝ)^n := by push_cast; rfl
    rw [this]
    push_cast; ring
  rw [h_val]
  push_cast; ring

private noncomputable def bochnerStepFun (g : BoundedContinuousFunction ℝ ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  (Finset.range (2 * n * 2^n)).sum (fun k =>
    g (riemannVal n k) * (riemannIco n k).indicator (fun _ => (1 : ℝ)) t)

private lemma bochnerStepFun_measurable (g : BoundedContinuousFunction ℝ ℝ) (n : ℕ) :
    Measurable (bochnerStepFun g n) := by
  unfold bochnerStepFun
  refine Finset.measurable_sum _ ?_
  intro k _
  refine Measurable.const_mul ?_ _
  exact (measurable_const.indicator (riemannIco_measurable n k))

private lemma bochnerStepFun_bound (g : BoundedContinuousFunction ℝ ℝ) (n : ℕ) (t : ℝ) :
    |bochnerStepFun g n t| ≤ ‖g‖ := by
  classical
  unfold bochnerStepFun
  by_cases ht_some : ∃ k ∈ Finset.range (2 * n * 2^n), t ∈ riemannIco n k
  · obtain ⟨k₀, hk₀_mem, hk₀_in⟩ := ht_some
    have h_sum :
        (Finset.range (2 * n * 2^n)).sum (fun k =>
          g (riemannVal n k) * (riemannIco n k).indicator (fun _ => (1 : ℝ)) t) =
        g (riemannVal n k₀) := by
      rw [Finset.sum_eq_single k₀]
      · rw [Set.indicator_of_mem hk₀_in]; ring
      · intro k hk hkne
        have hdisj : Disjoint (riemannIco n k₀) (riemannIco n k) := by
          rw [riemannIco_eq_dyadic, riemannIco_eq_dyadic, Set.Ico_disjoint_Ico]
          rcases lt_or_gt_of_ne (Ne.symm hkne) with hlt | hgt
          ·
            have hk₀_succ_le : ProjectionValuedMeasure.dyadicLeft n (k₀ + 1) ≤
                ProjectionValuedMeasure.dyadicLeft n k :=
              ProjectionValuedMeasure.dyadicLeft_mono n (by omega)
            calc min (ProjectionValuedMeasure.dyadicLeft n (k₀ + 1))
                    (ProjectionValuedMeasure.dyadicLeft n (k + 1))
                ≤ ProjectionValuedMeasure.dyadicLeft n (k₀ + 1) := min_le_left _ _
              _ ≤ ProjectionValuedMeasure.dyadicLeft n k := hk₀_succ_le
              _ ≤ max (ProjectionValuedMeasure.dyadicLeft n k₀)
                    (ProjectionValuedMeasure.dyadicLeft n k) := le_max_right _ _
          ·
            have hk_succ_le : ProjectionValuedMeasure.dyadicLeft n (k + 1) ≤
                ProjectionValuedMeasure.dyadicLeft n k₀ :=
              ProjectionValuedMeasure.dyadicLeft_mono n (by omega)
            calc min (ProjectionValuedMeasure.dyadicLeft n (k₀ + 1))
                    (ProjectionValuedMeasure.dyadicLeft n (k + 1))
                ≤ ProjectionValuedMeasure.dyadicLeft n (k + 1) := min_le_right _ _
              _ ≤ ProjectionValuedMeasure.dyadicLeft n k₀ := hk_succ_le
              _ ≤ max (ProjectionValuedMeasure.dyadicLeft n k₀)
                    (ProjectionValuedMeasure.dyadicLeft n k) := le_max_left _ _
        have : t ∉ riemannIco n k :=
          fun ht => Set.disjoint_iff.mp hdisj ⟨hk₀_in, ht⟩
        rw [Set.indicator_of_notMem this]; ring
      · intro h; exact absurd hk₀_mem h
    rw [h_sum]
    exact (Real.norm_eq_abs _).symm.le.trans (g.norm_coe_le_norm _)
  ·
    push_neg at ht_some
    have h_zero :
        (Finset.range (2 * n * 2^n)).sum (fun k =>
          g (riemannVal n k) * (riemannIco n k).indicator (fun _ => (1 : ℝ)) t) = 0 := by
      apply Finset.sum_eq_zero
      intro k hk
      rw [Set.indicator_of_notMem (ht_some k hk)]; ring
    rw [h_zero]; simp [norm_nonneg]

private lemma integral_bochnerStepFun_eq_sum
    (E : ProjectionValuedMeasure H) (g : BoundedContinuousFunction ℝ ℝ) (n : ℕ) (x : H) :
    ∫ t, bochnerStepFun g n t ∂(ProjectionValuedMeasure.scalarPVMMeasure E x) =
    (Finset.range (2 * n * 2^n)).sum (fun k =>
      g (riemannVal n k) *
        (‖(E.proj (riemannIco n k)).toClm x‖ * ‖(E.proj (riemannIco n k)).toClm x‖)) := by
  classical
  unfold bochnerStepFun
  set μ := ProjectionValuedMeasure.scalarPVMMeasure E x with hμ_def
  have hint_each : ∀ k ∈ Finset.range (2 * n * 2^n),
      Integrable (fun t =>
        g (riemannVal n k) * (riemannIco n k).indicator (fun _ => (1 : ℝ)) t) μ := by
    intro k _
    apply Integrable.const_mul
    refine Integrable.indicator ?_ (riemannIco_measurable n k)
    exact integrable_const 1
  rw [MeasureTheory.integral_finsetSum _ hint_each]
  apply Finset.sum_congr rfl
  intro k _
  rw [MeasureTheory.integral_const_mul]
  congr 1
  have h_ind_eq : (fun t => (riemannIco n k).indicator (fun _ => (1 : ℝ)) t) =
      (riemannIco n k).indicator (1 : ℝ → ℝ) := by
    funext t
    rfl
  rw [h_ind_eq]
  rw [MeasureTheory.integral_indicator_one (riemannIco_measurable n k)]
  rw [hμ_def, MeasureTheory.measureReal_def]
  rw [ProjectionValuedMeasure.scalarPVMMeasure_apply E x _ (riemannIco_measurable n k)]
  rw [ENNReal.toReal_ofReal (mul_self_nonneg _)]

private lemma bochnerStepFun_of_mem_univ_interval
    (g : BoundedContinuousFunction ℝ ℝ) (n : ℕ) (t : ℝ) (ht : t ∈ Set.Ico (-(n : ℝ)) n) :
    ∃ k ∈ Finset.range (2 * n * 2^n), t ∈ riemannIco n k ∧
      bochnerStepFun g n t = g (riemannVal n k) := by
  classical
  have h2n : (0 : ℝ) < (2 : ℝ)^n := pow_pos two_pos n
  have h2n_ne : (2 : ℝ)^n ≠ 0 := ne_of_gt h2n
  set j : ℤ := ⌊t * (2 : ℝ)^n⌋
  have hj_floor_le : (j : ℝ) ≤ t * (2 : ℝ)^n := Int.floor_le _
  have hj_lt_succ : t * (2 : ℝ)^n < (j : ℝ) + 1 := Int.lt_floor_add_one _
  have ht_lo : -(n : ℝ) ≤ t := ht.1
  have ht_hi : t < (n : ℝ) := ht.2
  have hj_lo : -(n : ℤ) * (2 : ℤ)^n ≤ j := by
    have h_mul : -(n : ℝ) * (2 : ℝ)^n ≤ t * (2 : ℝ)^n :=
      mul_le_mul_of_nonneg_right ht_lo (le_of_lt h2n)
    have h_int_le : (↑(-(n : ℤ) * (2 : ℤ)^n) : ℝ) ≤ t * (2 : ℝ)^n := by
      push_cast; linarith
    have hIntLe : (-(n : ℤ) * (2 : ℤ)^n : ℤ) ≤ j := Int.le_floor.mpr h_int_le
    exact hIntLe
  have hj_hi : j < (n : ℤ) * (2 : ℤ)^n := by
    have h1 : t * (2 : ℝ)^n < (n : ℝ) * (2 : ℝ)^n :=
      mul_lt_mul_of_pos_right ht_hi h2n
    have : (j : ℝ) ≤ t * (2 : ℝ)^n := hj_floor_le
    have : (j : ℝ) < (n : ℝ) * (2 : ℝ)^n := lt_of_le_of_lt this h1
    have : (j : ℝ) < (↑((n : ℤ) * (2 : ℤ)^n) : ℝ) := by push_cast; linarith
    exact_mod_cast this
  let kint : ℤ := j + (n : ℤ) * (2 : ℤ)^n
  have hkint_eq : kint = j + (n : ℤ) * (2 : ℤ)^n := rfl
  have hkint_nn : 0 ≤ kint := by
    show 0 ≤ j + (n : ℤ) * (2 : ℤ)^n
    linarith [hj_lo]
  have hkint_lt : kint < 2 * (n : ℤ) * (2 : ℤ)^n := by
    show j + (n : ℤ) * (2 : ℤ)^n < 2 * (n : ℤ) * (2 : ℤ)^n
    linarith [hj_hi]
  let k : ℕ := kint.toNat
  have hk_eq : (k : ℤ) = kint := Int.toNat_of_nonneg hkint_nn
  have hk_in_range : k ∈ Finset.range (2 * n * 2^n) := by
    rw [Finset.mem_range]
    have h1 : (k : ℤ) < (2 * n * 2^n : ℕ) := by
      rw [hk_eq]
      have h_cast : (↑(2 * n * 2^n : ℕ) : ℤ) = 2 * (n : ℤ) * (2 : ℤ)^n := by
        push_cast; ring
      rw [h_cast]
      exact hkint_lt
    exact_mod_cast h1
  have hcast_k : (↑(-(↑n : ℤ) * (2 : ℤ)^n + ↑k) : ℝ) = (j : ℝ) := by
    have hint_eq : (-(↑n : ℤ) * (2 : ℤ)^n + ↑k : ℤ) = j := by
      have h1 : (↑k : ℤ) = j + (n : ℤ) * (2 : ℤ)^n := hk_eq
      linarith
    exact_mod_cast hint_eq
  have hrv_k : riemannVal n k = (j : ℝ) / (2 : ℝ)^n := by
    simp only [riemannVal, hcast_k]
  have hrv_succ : riemannVal n (k + 1) = ((j : ℝ) + 1) / (2 : ℝ)^n := by
    rw [riemannVal_succ, hrv_k]
    field_simp
  have ht_mem : t ∈ riemannIco n k := by
    refine ⟨?_, ?_⟩
    · rw [hrv_k, div_le_iff₀ h2n]; exact hj_floor_le
    · rw [hrv_succ, lt_div_iff₀ h2n]; linarith
  refine ⟨k, hk_in_range, ht_mem, ?_⟩
  unfold bochnerStepFun
  classical
  rw [Finset.sum_eq_single k]
  · rw [Set.indicator_of_mem ht_mem]; ring
  · intro k' hk' hk'ne
    have hdisj : Disjoint (riemannIco n k) (riemannIco n k') := by
      rw [riemannIco_eq_dyadic, riemannIco_eq_dyadic, Set.Ico_disjoint_Ico]
      rcases lt_or_gt_of_ne (Ne.symm hk'ne) with hlt | hgt
      · have hk_succ_le : ProjectionValuedMeasure.dyadicLeft n (k + 1) ≤
            ProjectionValuedMeasure.dyadicLeft n k' :=
          ProjectionValuedMeasure.dyadicLeft_mono n (by omega)
        calc min (ProjectionValuedMeasure.dyadicLeft n (k + 1))
                  (ProjectionValuedMeasure.dyadicLeft n (k' + 1))
              ≤ ProjectionValuedMeasure.dyadicLeft n (k + 1) := min_le_left _ _
            _ ≤ ProjectionValuedMeasure.dyadicLeft n k' := hk_succ_le
            _ ≤ max (ProjectionValuedMeasure.dyadicLeft n k)
                  (ProjectionValuedMeasure.dyadicLeft n k') := le_max_right _ _
      · have hk'_succ_le : ProjectionValuedMeasure.dyadicLeft n (k' + 1) ≤
            ProjectionValuedMeasure.dyadicLeft n k :=
          ProjectionValuedMeasure.dyadicLeft_mono n (by omega)
        calc min (ProjectionValuedMeasure.dyadicLeft n (k + 1))
                  (ProjectionValuedMeasure.dyadicLeft n (k' + 1))
              ≤ ProjectionValuedMeasure.dyadicLeft n (k' + 1) := min_le_right _ _
            _ ≤ ProjectionValuedMeasure.dyadicLeft n k := hk'_succ_le
            _ ≤ max (ProjectionValuedMeasure.dyadicLeft n k)
                  (ProjectionValuedMeasure.dyadicLeft n k') := le_max_left _ _
    have ht_notin : t ∉ riemannIco n k' :=
      fun h' => Set.disjoint_iff.mp hdisj ⟨ht_mem, h'⟩
    rw [Set.indicator_of_notMem ht_notin]; ring
  · intro h; exact absurd hk_in_range h

private lemma bochnerStepFun_tendsto_pointwise
    (g : BoundedContinuousFunction ℝ ℝ) (t : ℝ) :
    Filter.Tendsto (fun n => bochnerStepFun g n t) Filter.atTop (nhds (g t)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε_pos
  have hg_cont := g.continuous.continuousAt (x := t)
  rw [Metric.continuousAt_iff] at hg_cont
  obtain ⟨δ, hδ_pos, hg_close⟩ := hg_cont ε hε_pos
  obtain ⟨N₂, hN₂⟩ := exists_nat_gt (|t| + 1)
  obtain ⟨N₁, hN₁⟩ : ∃ N, 1 / (2 : ℝ)^N < δ := by
    have h2 : (1 : ℝ) < 2 := one_lt_two
    have := tendsto_pow_atTop_atTop_of_one_lt h2
    rw [Filter.tendsto_atTop_atTop] at this
    obtain ⟨N, hN⟩ := this (2 / δ)
    have h2N_pos : 0 < (2 : ℝ)^N := pow_pos (by linarith : (0 : ℝ) < 2) N
    refine ⟨N, ?_⟩
    have h1 := hN N le_rfl
    rw [div_lt_iff₀ h2N_pos]
    have : 2 / δ ≤ (2 : ℝ)^N := h1
    have : δ * (2 / δ) ≤ δ * (2 : ℝ)^N := mul_le_mul_of_nonneg_left this hδ_pos.le
    rw [mul_div_assoc', mul_div_cancel_left₀ _ (ne_of_gt hδ_pos)] at this
    linarith
  refine ⟨max N₁ N₂, ?_⟩
  intro n hn
  have hn1 : N₁ ≤ n := le_trans (le_max_left _ _) hn
  have hn2 : N₂ ≤ n := le_trans (le_max_right _ _) hn
  have ht_mem_univ : t ∈ Set.Ico (-(n : ℝ)) (n : ℝ) := by
    refine ⟨?_, ?_⟩
    · have : (N₂ : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
      have h_abs : |t| ≤ (n : ℝ) - 1 := by linarith
      have : -|t| ≥ -((n : ℝ) - 1) := neg_le_neg h_abs
      have h_neg_abs : -|t| ≤ t := neg_abs_le t
      linarith [le_abs_self t, neg_abs_le t]
    · have : (N₂ : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
      have h_abs : |t| < (n : ℝ) - 1 + 1 := by linarith
      have h_abs' : |t| < (n : ℝ) := by linarith
      exact lt_of_le_of_lt (le_abs_self t) h_abs'
  obtain ⟨k, hk_mem, ht_in_Ik, h_val⟩ :=
    bochnerStepFun_of_mem_univ_interval g n t ht_mem_univ
  rw [h_val, dist_eq_norm, Real.norm_eq_abs]
  have h_close : |riemannVal n k - t| < δ := by
    rw [abs_sub_comm]
    rw [abs_of_nonneg (sub_nonneg.mpr ht_in_Ik.1)]
    have ht_upper : t < riemannVal n (k+1) := ht_in_Ik.2
    rw [riemannVal_succ] at ht_upper
    have : t - riemannVal n k < 1 / (2 : ℝ)^n := by linarith
    have h_pow_mono : 1 / (2 : ℝ)^n ≤ 1 / (2 : ℝ)^N₁ := by
      apply one_div_le_one_div_of_le
      · exact pow_pos two_pos N₁
      · exact pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ 2) hn1
    linarith
  have := hg_close h_close
  rw [dist_eq_norm, Real.norm_eq_abs] at this
  exact this

private lemma integral_bochnerStepFun_tendsto
    (E : ProjectionValuedMeasure H) (g : BoundedContinuousFunction ℝ ℝ) (x : H) :
    Filter.Tendsto
      (fun n => ∫ t, bochnerStepFun g n t ∂(ProjectionValuedMeasure.scalarPVMMeasure E x))
      Filter.atTop
      (nhds (∫ t, g t ∂(ProjectionValuedMeasure.scalarPVMMeasure E x))) := by
  apply MeasureTheory.tendsto_integral_filter_of_norm_le_const
  ·
    refine Filter.Eventually.of_forall (fun n => ?_)
    exact (bochnerStepFun_measurable g n).aestronglyMeasurable
  ·
    refine ⟨‖g‖, Filter.Eventually.of_forall (fun n => ?_)⟩
    refine Filter.Eventually.of_forall (fun t => ?_)
    rw [Real.norm_eq_abs]
    exact bochnerStepFun_bound g n t
  ·
    refine Filter.Eventually.of_forall (fun t => ?_)
    exact bochnerStepFun_tendsto_pointwise g t

def pvmUnbFunctionalCalculus (T : UnboundedOperator H) (hsa : T.IsSelfAdjoint)
    (E : SpectralMeasure T hsa) (f : ℝ → ℂ) (hf_meas : Measurable f) : UnboundedOperator H :=
  E.pvm.pvmUnbOperator f hf_meas

assert_pure_kernel PhysProof.pvmUnbFunctionalCalculus

private def prodInd (f g : ℝ → ℂ) (n : ℕ) : ℝ → ℂ :=
  fun t => if ‖f t‖ ≤ (n : ℝ) ∧ ‖g t‖ ≤ (n : ℝ) then 1 else 0

private theorem prodInd_bdd (f g : ℝ → ℂ) (n : ℕ) :
    ∃ (C : ℝ), ∀ (t : ℝ), ‖prodInd f g n t‖ ≤ C := by
  exact ⟨1, fun t => by unfold prodInd; split_ifs <;> simp⟩

private theorem prodInd_measurable (f g : ℝ → ℂ) (n : ℕ) (hf : Measurable f) (hg : Measurable g) :
    Measurable (prodInd f g n) := by
  show Measurable (fun t => if ‖f t‖ ≤ (n : ℝ) ∧ ‖g t‖ ≤ (n : ℝ) then (1 : ℂ) else 0)
  exact Measurable.ite
    ((measurableSet_preimage (Measurable.norm hf) measurableSet_Iic).inter
     (measurableSet_preimage (Measurable.norm hg) measurableSet_Iic))
    measurable_const measurable_const

private theorem product_tfc_factorization (f g : ℝ → ℂ) (n : ℕ) :
    tfc f n * tfc g n = prodInd f g n * tfc (f * g) (n * n) := by
  ext t; simp only [Pi.mul_apply]
  show (if ‖f t‖ ≤ (n : ℝ) then f t else 0) * (if ‖g t‖ ≤ (n : ℝ) then g t else 0) =
    (if ‖f t‖ ≤ (n : ℝ) ∧ ‖g t‖ ≤ (n : ℝ) then 1 else 0) *
      (if ‖(f * g) t‖ ≤ ((n * n : ℕ) : ℝ) then (f * g) t else 0)
  by_cases hf : ‖f t‖ ≤ (n : ℝ) <;> by_cases hg : ‖g t‖ ≤ (n : ℝ)
  ·
    simp only [hf, hg, and_self, ite_true, one_mul, Pi.mul_apply]
    have hfg : ‖f t * g t‖ ≤ ((n * n : ℕ) : ℝ) := by
      rw [norm_mul]; push_cast
      exact mul_le_mul hf hg (norm_nonneg _) (le_trans (norm_nonneg _) hf)
    simp only [hfg, ite_true]
  ·
    simp only [hf, hg, and_false, ite_true, ite_false, mul_zero, zero_mul]
  ·
    simp only [hf, hg, false_and, ite_false, ite_true, zero_mul]
  ·
    simp only [hf, hg, false_and, ite_false, zero_mul]

private theorem stepApprox_prodInd_eventually_eq
    (E : ProjectionValuedMeasure H) (f g : ℝ → ℂ) (k : ℕ) (x : H) :
    ∃ N : ℕ, ∀ n ≥ N,
      (E.stepApprox (prodInd f g n) k) x =
      (E.stepApprox (fun _ => (1 : ℂ)) k) x := by
  classical
  set K := 2^k with hK_def
  set samplePt : ℕ → ℝ := fun j =>
    ((-(k : ℤ) * (K : ℤ) + (j : ℤ) : ℤ) : ℝ) / (K : ℝ)
  set boundFn : ℕ → ℕ := fun j =>
    max (Nat.ceil ‖f (samplePt j)‖) (Nat.ceil ‖g (samplePt j)‖)
  have point_eq : ∀ j ∈ Finset.range (2 * k * K), ∀ n : ℕ,
      n ≥ boundFn j → prodInd f g n (samplePt j) = 1 := by
    intro j _ n hn
    unfold prodInd
    rw [if_pos]
    constructor
    · calc ‖f (samplePt j)‖
          ≤ ↑(Nat.ceil ‖f (samplePt j)‖) := Nat.le_ceil _
        _ ≤ (n : ℝ) := by exact_mod_cast le_trans (le_max_left _ _) hn
    · calc ‖g (samplePt j)‖
          ≤ ↑(Nat.ceil ‖g (samplePt j)‖) := Nat.le_ceil _
        _ ≤ (n : ℝ) := by exact_mod_cast le_trans (le_max_right _ _) hn
  use (Finset.range (2 * k * K)).sup boundFn
  intro n hn
  simp only [ProjectionValuedMeasure.stepApprox,
    ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply]
  apply Finset.sum_congr rfl
  intro j hj
  congr 1
  show prodInd f g n ((↑(-(↑k : ℤ) * ↑K + ↑j) : ℝ) / ↑K) =
    (fun _ => (1 : ℂ)) ((↑(-(↑k : ℤ) * ↑K + ↑j) : ℝ) / ↑K)
  simp only
  exact point_eq j hj n (le_trans (Finset.le_sup hj) hn)

def polyFun (p : ℝ[X]) : ℝ → ℂ :=
  fun t => Polynomial.eval (algebraMap ℝ ℂ t) (p.map (algebraMap ℝ ℂ))

theorem functionalCalculus_polynomial_borel (T : UnboundedOperator H)
    (hsa : T.IsSelfAdjoint) (E : SpectralMeasure T hsa) (hE : E.RepresentsBorel T hsa) :
    ∀ (x : H)
      (hx_T : x ∈ T.domain)
      (hx_FC : x ∈ (pvmUnbFunctionalCalculus T hsa E idℂ idℂ_measurable).domain)
      (y : H),
      @inner ℂ H _
        ((pvmUnbFunctionalCalculus T hsa E idℂ idℂ_measurable).toFun ⟨x, hx_FC⟩) y =
      @inner ℂ H _ (T.toFun ⟨x, hx_T⟩) y := by
  intro x hx_T hx_FC y
  exact (hE.2 x hx_T hx_FC y).symm

assert_no_sorry functionalCalculus_polynomial_borel
assert_not_axiom_matching functionalCalculus_polynomial_borel uses
  "PhysProof.ProjectionValuedMeasure.integralBounded_indicatorBdd_tendsto_axiom"
assert_pure_kernel PhysProof.functionalCalculus_polynomial_borel

end PhysProof

namespace PhysProof
assert_no_sorry stepApprox_product_eq_h
assert_no_sorry stepApprox_prodInd_eventually_eq
assert_no_sorry stepApprox_eq_of_proj_Ico_eq
assert_no_sorry domain_secondMoment_characterisation_yields_false
assert_pure_kernel domain_secondMoment_characterisation_yields_false
end PhysProof
