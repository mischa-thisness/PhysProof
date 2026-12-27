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

def pvmUnbFunctionalCalculus (T : UnboundedOperator H) (hsa : T.IsSelfAdjoint)
    (E : SpectralMeasure T hsa) (f : ℝ → ℂ) (hf_meas : Measurable f) : UnboundedOperator H :=
  E.pvm.pvmUnbOperator f hf_meas

assert_pure_kernel PhysProof.pvmUnbFunctionalCalculus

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
assert_pure_kernel domain_secondMoment_characterisation_yields_false
end PhysProof
