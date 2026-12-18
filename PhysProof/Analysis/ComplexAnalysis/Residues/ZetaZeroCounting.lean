import PhysProof.Analysis.ComplexAnalysis.Residues.ArgumentPrinciple
import Mathlib.NumberTheory.Harmonic.ZetaAsymp
import Mathlib.NumberTheory.LSeries.ZetaZeros
import PhysProof.Util.AssertPureKernel

/-! Zeta Zero Counting — Establishes that for a closed axis-parallel rectangle `R = Rectangle z w` (`z.re ≤ w.re`, `z.im ≤ w.im`) whose border `RectangleBorder z w` contains neither a zero of Mathlib's `riemannZeta`. -/

noncomputable section

namespace PhysProof.ZetaZeroCounting

open _root_.Complex Filter Topology
open _root_.Set
open PhysProof.ComplexAnalysis.RectangleResidues

theorem meromorphicOn_riemannZeta : MeromorphicOn riemannZeta univ := by
  intro s _
  rcases eq_or_ne s 1 with rfl | hs
  · have h1 : AnalyticAt ℂ (fun s : ℂ => s - 1) 1 := analyticAt_id.sub analyticAt_const
    have hm : MeromorphicAt (fun s : ℂ => (s - 1)⁻¹ * riemannZeta₁ s) 1 :=
      h1.meromorphicAt.inv.mul
        (differentiable_riemannZeta₁.analyticAt 1).meromorphicAt
    refine hm.congr ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact (riemannZeta_eq_inv_sub_mul hs).symm
  · exact (analyticOn_riemannZeta s hs).meromorphicAt

theorem meromorphicOrderAt_riemannZeta_one :
    meromorphicOrderAt riemannZeta 1 = ((-1 : ℤ) : WithTop ℤ) := by
  rw [meromorphicOrderAt_eq_int_iff (meromorphicOn_riemannZeta 1 trivial)]
  refine ⟨riemannZeta₁, differentiable_riemannZeta₁.analyticAt 1, by simp, ?_⟩
  filter_upwards [self_mem_nhdsWithin] with s hs
  rw [riemannZeta_eq_inv_sub_mul hs, zpow_neg_one, smul_eq_mul]

theorem meromorphicOrderAt_riemannZeta_of_ne_one {p : ℂ} (hp : p ≠ 1) :
    meromorphicOrderAt riemannZeta p = ((analyticOrderNatAt riemannZeta p : ℤ) : WithTop ℤ) := by
  have han : AnalyticAt ℂ riemannZeta p := analyticOn_riemannZeta p hp
  have hne : meromorphicOrderAt riemannZeta p ≠ ⊤ :=
    meromorphicOn_riemannZeta.meromorphicOrderAt_ne_top_of_isPreconnected isPreconnected_univ
      (mem_univ 1) (mem_univ p)
      (by rw [meromorphicOrderAt_riemannZeta_one]; exact WithTop.coe_ne_top)
  rw [han.meromorphicOrderAt_eq] at hne ⊢
  have htop : analyticOrderAt riemannZeta p ≠ ⊤ := by
    intro h; rw [h] at hne; exact hne rfl
  rw [← Nat.cast_analyticOrderNatAt htop]
  simp

theorem not_analyticAt_riemannZeta_one : ¬ AnalyticAt ℂ riemannZeta 1 := by
  intro h
  have h1 := meromorphicOrderAt_riemannZeta_one
  rw [h.meromorphicOrderAt_eq] at h1
  cases hn : analyticOrderAt riemannZeta 1 with
  | top => rw [hn] at h1; exact WithTop.top_ne_coe h1
  | coe n =>
    rw [hn, ENat.map_natCast] at h1
    have := WithTop.coe_injective h1
    omega

open scoped Classical in
theorem rectangleIntegral'_logDeriv_riemannZeta {z w : ℂ}
    (hzw_re : z.re ≤ w.re) (hzw_im : z.im ≤ w.im)
    (hone : (1 : ℂ) ∉ RectangleBorder z w)
    (hzero : ∀ p ∈ RectangleBorder z w, riemannZeta p ≠ 0) :
    RectangleIntegral' (logDeriv riemannZeta) z w =
      (∑ p ∈ ((isCompact_rectangle z w).inter_riemannZetaZeros_finite).toFinset,
          (analyticOrderNatAt riemannZeta p : ℂ)) -
        if (1 : ℂ) ∈ Rectangle z w then 1 else 0 := by
  set R := Rectangle z w
  have hZ := (isCompact_rectangle z w).inter_riemannZetaZeros_finite
  have hborder : ∀ p ∈ RectangleBorder z w, meromorphicOrderAt riemannZeta p = 0 := by
    intro p hp
    have hp1 : p ≠ 1 := by rintro rfl; exact hone hp
    exact (analyticOn_riemannZeta p hp1).meromorphicNFAt.meromorphicOrderAt_eq_zero_iff.2
      (hzero p hp)
  rw [rectangleIntegral'_logDeriv_eq_finsum_order hzw_re hzw_im
    (fun p _ => meromorphicOn_riemannZeta p trivial) hborder]
  have hpt : ∀ p : ℂ, ((meromorphicOrderAt riemannZeta p).untop₀ : ℂ) =
      (analyticOrderNatAt riemannZeta p : ℂ) + -(if p = 1 then 1 else 0) := by
    intro p
    rcases eq_or_ne p 1 with rfl | hp
    · rw [meromorphicOrderAt_riemannZeta_one, WithTop.untop₀_coe,
        analyticOrderNatAt_of_not_analyticAt not_analyticAt_riemannZeta_one]
      simp
    · rw [meromorphicOrderAt_riemannZeta_of_ne_one hp, WithTop.untop₀_coe]
      simp [hp]
  have hsupp : ∀ p, (analyticOrderNatAt riemannZeta p : ℂ) ≠ 0 → riemannZeta p = 0 := by
    intro p hp
    have h1 : analyticOrderNatAt riemannZeta p ≠ 0 := by exact_mod_cast hp
    have h2 : analyticOrderAt riemannZeta p ≠ 0 := fun h => h1 (by simp [analyticOrderNatAt, h])
    exact (analyticOrderAt_ne_zero.1 h2).2
  have hA : (R ∩ Function.support fun p => (analyticOrderNatAt riemannZeta p : ℂ)).Finite :=
    hZ.subset fun p hp => ⟨hp.1, hsupp p hp.2⟩
  have hB : (R ∩ Function.support fun p : ℂ => -(if p = 1 then (1 : ℂ) else 0)).Finite :=
    (Set.finite_singleton (1 : ℂ)).subset fun p hp => by
      by_contra h
      exact hp.2 (by simp [show p ≠ 1 from h])
  rw [finsum_mem_congr rfl (fun p _ => hpt p), finsum_mem_add_distrib' hA hB, sub_eq_add_neg]
  congr 1
  · refine finsum_mem_eq_sum_of_subset _ ?_ ?_
    · rintro p ⟨hp, hne⟩
      exact hZ.mem_toFinset.2 ⟨hp, hsupp p hne⟩
    · intro p hp
      exact (hZ.mem_toFinset.1 hp).1
  · by_cases h1 : (1 : ℂ) ∈ R
    · rw [ite_eq_left h1]
      rw [finsum_mem_eq_sum_of_subset (t := {1}) _ ?_ (by simpa using h1)]
      · simp
      · rintro p ⟨_, hne⟩
        by_contra h
        exact hne (by simp [show p ≠ 1 by simpa using h])
    · rw [ite_eq_right h1, neg_zero]
      refine finsum_mem_eq_zero_of_forall_eq_zero fun p hp => ?_
      have : p ≠ 1 := by rintro rfl; exact h1 hp
      simp [this]

open scoped Classical in
theorem rectangleIntegral'_logDeriv_riemannZeta_eq_intCast {z w : ℂ}
    (hzw_re : z.re ≤ w.re) (hzw_im : z.im ≤ w.im)
    (hone : (1 : ℂ) ∉ RectangleBorder z w)
    (hzero : ∀ p ∈ RectangleBorder z w, riemannZeta p ≠ 0) :
    RectangleIntegral' (logDeriv riemannZeta) z w =
      ((((∑ p ∈ ((isCompact_rectangle z w).inter_riemannZetaZeros_finite).toFinset,
          analyticOrderNatAt riemannZeta p : ℕ) : ℤ) -
        if (1 : ℂ) ∈ Rectangle z w then 1 else 0 : ℤ) : ℂ) := by
  rw [rectangleIntegral'_logDeriv_riemannZeta hzw_re hzw_im hone hzero]
  split_ifs <;> push_cast <;> rfl

theorem rectangleIntegral'_logDeriv_riemannZeta_of_one_notMem {z w : ℂ}
    (hzw_re : z.re ≤ w.re) (hzw_im : z.im ≤ w.im)
    (h1 : (1 : ℂ) ∉ Rectangle z w)
    (hzero : ∀ p ∈ RectangleBorder z w, riemannZeta p ≠ 0) :
    RectangleIntegral' (logDeriv riemannZeta) z w =
      ((∑ p ∈ ((isCompact_rectangle z w).inter_riemannZetaZeros_finite).toFinset,
          analyticOrderNatAt riemannZeta p : ℕ) : ℂ) := by
  classical
  rw [rectangleIntegral'_logDeriv_riemannZeta hzw_re hzw_im
    (fun h => h1 (rectangleBorder_subset_rectangle z w h)) hzero]
  simp [h1]

section Controls

open scoped Classical in
theorem rectangleIntegral'_logDeriv_riemannZeta_of_one_lt_re {z w : ℂ}
    (hz : 1 < z.re) (hw : 1 < w.re) :
    RectangleIntegral' (logDeriv riemannZeta) z w = 0 ∧
      ((∑ p ∈ ((isCompact_rectangle z w).inter_riemannZetaZeros_finite).toFinset,
          (analyticOrderNatAt riemannZeta p : ℂ)) -
        if (1 : ℂ) ∈ Rectangle z w then 1 else 0) = 0 := by
  have hR : ∀ p ∈ Rectangle z w, 1 < p.re := by
    intro p hp
    have := hp.1
    rw [Set.mem_preimage, Set.mem_uIcc] at this
    rcases this with h | h <;> linarith [h.1]
  have hU : Rectangle z w ⊆ {s : ℂ | 1 < s.re} := hR
  refine ⟨?_, ?_⟩
  ·
    have hholo : HolomorphicOn (logDeriv riemannZeta) {s : ℂ | 1 < s.re} := by
      intro s hs
      have hs1 : s ≠ 1 := by rintro rfl; simp at hs
      have han : AnalyticAt ℂ riemannZeta s := analyticOn_riemannZeta s hs1
      have hd : DifferentiableAt ℂ (fun t => deriv riemannZeta t / riemannZeta t) s :=
        han.deriv.differentiableAt.div han.differentiableAt
          (riemannZeta_ne_zero_of_one_lt_re hs)
      exact hd.differentiableWithinAt
    rw [RectangleIntegral', hholo.vanishesOnRectangle hU, smul_zero]
  · have h1 : (1 : ℂ) ∉ Rectangle z w := fun h => by simpa using hR 1 h
    have hZ := (isCompact_rectangle z w).inter_riemannZetaZeros_finite
    rw [Finset.sum_eq_zero fun p hp => absurd (hZ.mem_toFinset.1 hp).2
      (riemannZeta_ne_zero_of_one_lt_re (hR p (hZ.mem_toFinset.1 hp).1))]
    simp [h1]

example : RectangleIntegral' (logDeriv riemannZeta) 2 (3 + I) = 0 :=
  (rectangleIntegral'_logDeriv_riemannZeta_of_one_lt_re (by norm_num) (by norm_num)).1

theorem rectangleIntegral'_logDeriv_riemannZeta_square_one :
    ∀ᶠ δ : ℝ in 𝓝[>] 0,
      (∀ p ∈ Rectangle (-(δ : ℂ) - δ * I + 1) ((δ : ℂ) + δ * I + 1), riemannZeta p ≠ 0) ∧
      RectangleIntegral' (logDeriv riemannZeta) (-(δ : ℂ) - δ * I + 1) ((δ : ℂ) + δ * I + 1) =
        -1 := by
  classical
  obtain ⟨c, hc, hsq⟩ :=
    (Complex.nhds_hasBasis_square 1).eventually_iff.1 riemannZeta_eventually_ne_zero_nhds_one
  filter_upwards [Ioc_mem_nhdsGT hc] with δ ⟨hδ, hδc⟩
  have hsub : Square 1 δ ⊆ Square 1 c := square_subset_square hδ hδc
  have hnz : ∀ p ∈ Rectangle (-(δ : ℂ) - δ * I + 1) ((δ : ℂ) + δ * I + 1), riemannZeta p ≠ 0 :=
    fun p hp => hsq (hsub hp)
  refine ⟨hnz, ?_⟩
  have hnhds : Rectangle (-(δ : ℂ) - δ * I + 1) ((δ : ℂ) + δ * I + 1) ∈ 𝓝 (1 : ℂ) :=
    square_mem_nhds 1 hδ.ne'
  rw [rectangleIntegral'_logDeriv_riemannZeta (by simp; linarith) (by simp; linarith)
    (not_mem_rectangleBorder_of_rectangle_mem_nhds hnhds)
    (fun p hp => hnz p (rectangleBorder_subset_rectangle _ _ hp))]
  have hZ := (isCompact_rectangle (-(δ : ℂ) - δ * I + 1)
    ((δ : ℂ) + δ * I + 1)).inter_riemannZetaZeros_finite
  rw [Finset.sum_eq_zero fun p hp => absurd (hZ.mem_toFinset.1 hp).2
    (hnz p (hZ.mem_toFinset.1 hp).1)]
  simp [mem_of_mem_nhds hnhds]

theorem not_forall_rectangleIntegral'_logDeriv_riemannZeta_eq_zeros :
    ¬ ∀ z w : ℂ, z.re ≤ w.re → z.im ≤ w.im → (1 : ℂ) ∉ RectangleBorder z w →
      (∀ p ∈ RectangleBorder z w, riemannZeta p ≠ 0) →
      RectangleIntegral' (logDeriv riemannZeta) z w =
        ∑ p ∈ ((isCompact_rectangle z w).inter_riemannZetaZeros_finite).toFinset,
          (analyticOrderNatAt riemannZeta p : ℂ) := by
  intro h
  obtain ⟨δ, ⟨hnz, hint⟩, hδ⟩ :=
    (rectangleIntegral'_logDeriv_riemannZeta_square_one.and self_mem_nhdsWithin).exists
  have hδ : (0 : ℝ) < δ := hδ
  have hnhds : Rectangle (-(δ : ℂ) - δ * I + 1) ((δ : ℂ) + δ * I + 1) ∈ 𝓝 (1 : ℂ) :=
    square_mem_nhds 1 hδ.ne'
  have := h _ _ (by simp; linarith) (by simp; linarith)
    (not_mem_rectangleBorder_of_rectangle_mem_nhds hnhds)
    (fun p hp => hnz p (rectangleBorder_subset_rectangle _ _ hp))
  have hZ := (isCompact_rectangle (-(δ : ℂ) - δ * I + 1)
    ((δ : ℂ) + δ * I + 1)).inter_riemannZetaZeros_finite
  rw [hint, Finset.sum_eq_zero fun p hp => absurd (hZ.mem_toFinset.1 hp).2
    (hnz p (hZ.mem_toFinset.1 hp).1)] at this
  norm_num at this

theorem riemannZeta_ne_zero_on_border_with_pole :
    (∀ p ∈ RectangleBorder 1 (2 + I), riemannZeta p ≠ 0) ∧
      (1 : ℂ) ∈ RectangleBorder 1 (2 + I) ∧ meromorphicOrderAt riemannZeta 1 ≠ 0 := by
  refine ⟨fun p hp => ?_, left_mem_rectangleBorder 1 (2 + I), ?_⟩
  · have h := (rectangleBorder_subset_rectangle _ _ hp).1
    rw [Set.mem_preimage, Set.mem_uIcc] at h
    apply riemannZeta_ne_zero_of_one_le_re
    rcases h with h | h
    · simpa using h.1
    · norm_num at h; linarith [h.1, h.2]
  · rw [meromorphicOrderAt_riemannZeta_one]
    exact_mod_cast (by norm_num : (-1 : ℤ) ≠ 0)

end Controls

assert_pure_kernel meromorphicOn_riemannZeta
assert_pure_kernel meromorphicOrderAt_riemannZeta_one
assert_pure_kernel meromorphicOrderAt_riemannZeta_of_ne_one
assert_pure_kernel not_analyticAt_riemannZeta_one
assert_pure_kernel rectangleIntegral'_logDeriv_riemannZeta
assert_pure_kernel rectangleIntegral'_logDeriv_riemannZeta_eq_intCast
assert_pure_kernel rectangleIntegral'_logDeriv_riemannZeta_of_one_notMem
assert_pure_kernel rectangleIntegral'_logDeriv_riemannZeta_of_one_lt_re
assert_pure_kernel rectangleIntegral'_logDeriv_riemannZeta_square_one
assert_pure_kernel not_forall_rectangleIntegral'_logDeriv_riemannZeta_eq_zeros
assert_pure_kernel riemannZeta_ne_zero_on_border_with_pole

end PhysProof.ZetaZeroCounting
