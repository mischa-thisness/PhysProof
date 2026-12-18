import PhysProof.Analysis.ComplexAnalysis.Residues.ResidueCalcOnRectangles
import Mathlib.Analysis.Meromorphic.Divisor
import Mathlib.Analysis.SpecialFunctions.NonIntegrable
import PhysProof.Util.AssertPureKernel

/-! The argument principle on rectangles — Establishes that for `f: ℂ → ℂ` meromorphic on a closed axis-parallel rectangle `R = Rectangle z w` (`z.re ≤ w.re`, `z.im ≤ w.im`). -/

noncomputable section

namespace PhysProof.ComplexAnalysis.RectangleResidues

open _root_.Complex Filter Topology
open _root_.Set

variable {f : ℂ → ℂ} {p z w : ℂ}

lemma logDeriv_eventuallyEq_zero_of_meromorphicOrderAt_eq_top
    (h : meromorphicOrderAt f p = ⊤) : logDeriv f =ᶠ[𝓝[≠] p] 0 := by
  have h0 : f =ᶠ[𝓝[≠] p] (fun _ => (0 : ℂ)) := meromorphicOrderAt_eq_top_iff.1 h
  have := logDeriv_congr_nhdsNE h0
  rwa [logDeriv_const] at this

theorem meromorphicOrderAt_logDeriv_eq_top (h : meromorphicOrderAt f p = ⊤) :
    meromorphicOrderAt (logDeriv f) p = ⊤ :=
  meromorphicOrderAt_eq_top_iff.2 (logDeriv_eventuallyEq_zero_of_meromorphicOrderAt_eq_top h)

theorem neg_one_le_meromorphicOrderAt_logDeriv (hf : MeromorphicAt f p) :
    ((-1 : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt (logDeriv f) p := by
  by_cases h0 : meromorphicOrderAt f p = 0
  · exact le_trans (by exact_mod_cast (by norm_num : (-1 : ℤ) ≤ 0))
      (meromorphicOrderAt_logDeriv_nonneg hf h0)
  by_cases htop : meromorphicOrderAt f p = ⊤
  · rw [meromorphicOrderAt_logDeriv_eq_top htop]; exact le_top
  · rw [meromorphicOrderAt_logDeriv_eq_neg_one h0 htop]; rfl

theorem hasSimplePolesOn_logDeriv {U : Set ℂ} (hf : MeromorphicOn f U) :
    HasSimplePolesOn (logDeriv f) U :=
  fun p hp => neg_one_le_meromorphicOrderAt_logDeriv (hf p hp)

theorem meromorphicOrderAt_logDeriv_neg_iff (hf : MeromorphicAt f p) :
    meromorphicOrderAt (logDeriv f) p < 0 ↔
      meromorphicOrderAt f p ≠ 0 ∧ meromorphicOrderAt f p ≠ ⊤ := by
  constructor
  · intro hneg
    refine ⟨fun h0 => ?_, fun htop => ?_⟩
    · exact absurd (meromorphicOrderAt_logDeriv_nonneg hf h0) (not_le.2 hneg)
    · rw [meromorphicOrderAt_logDeriv_eq_top htop] at hneg
      exact absurd hneg (not_lt.2 le_top)
  · rintro ⟨h0, htop⟩
    rw [meromorphicOrderAt_logDeriv_eq_neg_one h0 htop]
    exact WithTop.coe_lt_coe.2 (by norm_num : (-1 : ℤ) < 0)

theorem poles_logDeriv_eq {U : Set ℂ} (hf : MeromorphicOn f U)
    (htop : ∀ p ∈ U, meromorphicOrderAt f p ≠ ⊤) :
    U ∩ {p | meromorphicOrderAt (logDeriv f) p < 0} = U ∩ {p | meromorphicOrderAt f p ≠ 0} := by
  ext p
  simp only [mem_inter_iff, mem_ofPred_eq]
  constructor
  · rintro ⟨hp, hneg⟩
    exact ⟨hp, ((meromorphicOrderAt_logDeriv_neg_iff (hf p hp)).1 hneg).1⟩
  · rintro ⟨hp, h0⟩
    exact ⟨hp, (meromorphicOrderAt_logDeriv_neg_iff (hf p hp)).2 ⟨h0, htop p hp⟩⟩

theorem residue_logDeriv_eq_order (hf : MeromorphicAt f p) :
    residue (logDeriv f) p = ((meromorphicOrderAt f p).untop₀ : ℂ) := by
  by_cases htop : meromorphicOrderAt f p = ⊤
  · rw [htop, WithTop.untop₀_top, Int.cast_zero]
    apply residue_eq_of_tendsto
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [logDeriv_eventuallyEq_zero_of_meromorphicOrderAt_eq_top htop] with s hs
    simp [hs]
  · lift meromorphicOrderAt f p to ℤ using htop with n hn
    rw [WithTop.untop₀_coe]
    obtain ⟨g, hg, hgp, hfg⟩ := (meromorphicOrderAt_eq_int_iff hf).1 hn.symm
    apply residue_eq_of_tendsto
    have hcont : ContinuousAt (fun s => (n : ℂ) + (s - p) * (deriv g s / g s)) p := by
      have h1 : ContinuousAt (deriv g) p := hg.deriv.continuousAt
      have h2 : ContinuousAt g p := hg.continuousAt
      exact continuousAt_const.add
        ((continuousAt_id.sub continuousAt_const).mul (h1.div h2 hgp))
    have ht : Tendsto (fun s => (n : ℂ) + (s - p) * (deriv g s / g s)) (𝓝[≠] p) (𝓝 (n : ℂ)) := by
      have := hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := {p}ᶜ))
      simpa using this
    refine ht.congr' ?_
    have hlog : logDeriv f =ᶠ[𝓝[≠] p] logDeriv (fun s => (s - p) ^ n • g s) :=
      logDeriv_congr_nhdsNE hfg
    have hne : ∀ᶠ s in 𝓝[≠] p, g s ≠ 0 :=
      (hg.continuousAt.eventually_ne hgp).filter_mono nhdsWithin_le_nhds
    have han : ∀ᶠ s in 𝓝[≠] p, AnalyticAt ℂ g s :=
      hg.eventually_analyticAt.filter_mono nhdsWithin_le_nhds
    filter_upwards [hlog, hne, han, self_mem_nhdsWithin] with s hs hgs hans hsp
    have hsp' : s - p ≠ 0 := sub_ne_zero.2 hsp
    rw [hs]
    simp only [smul_eq_mul]
    rw [logDeriv_fun_mul (f := fun s => (s - p) ^ n) (g := g) s (zpow_ne_zero n hsp') hgs
      ((differentiableAt_id.sub_const p).zpow (Or.inl hsp')) hans.differentiableAt,
      logDeriv_fun_zpow (f := fun s => s - p) (by fun_prop) n]
    simp only [logDeriv_apply, deriv_sub_const, deriv_id'']
    field_simp

lemma left_mem_rectangleBorder (z w : ℂ) : z ∈ RectangleBorder z w :=
  Or.inl (Or.inl (Or.inl ⟨left_mem_uIcc, rfl⟩))

lemma isPreconnected_rectangle (z w : ℂ) : IsPreconnected (Rectangle z w) := by
  rw [Complex.rectangle_eq_convexHull]
  exact (convex_convexHull ℝ _).isPreconnected

lemma isCompact_rectangle (z w : ℂ) : IsCompact (Rectangle z w) :=
  isCompact_uIcc.reProdIm isCompact_uIcc

theorem meromorphicOrderAt_ne_top_of_rectangleBorder
    (hf : MeromorphicOn f (Rectangle z w))
    (hborder : ∀ p ∈ RectangleBorder z w, meromorphicOrderAt f p = 0) :
    ∀ p ∈ Rectangle z w, meromorphicOrderAt f p ≠ ⊤ := fun p hp =>
  hf.meromorphicOrderAt_ne_top_of_isPreconnected (isPreconnected_rectangle z w)
    (left_mem_rect z w) hp
    (by rw [hborder z (left_mem_rectangleBorder z w)]; exact WithTop.zero_ne_top)

theorem finite_rectangle_inter_meromorphicOrderAt_ne_zero
    (hf : MeromorphicOn f (Rectangle z w))
    (htop : ∀ p ∈ Rectangle z w, meromorphicOrderAt f p ≠ ⊤) :
    (Rectangle z w ∩ {p | meromorphicOrderAt f p ≠ 0}).Finite := by
  refine ((MeromorphicOn.divisor f (Rectangle z w)).finiteSupport
    (isCompact_rectangle z w)).subset ?_
  rintro p ⟨hp, h0⟩
  rw [Function.mem_support, MeromorphicOn.divisor_apply hf hp]
  intro h
  rcases WithTop.untop₀_eq_zero.1 h with h' | h'
  · exact h0 h'
  · exact htop p hp h'

private lemma tsum_subtype_eq_finset_sum {s : Set ℂ} {t : Finset ℂ} (h : s = ↑t) (g : ℂ → ℂ) :
    ∑' p : s, g p = ∑ p ∈ t, g p := by
  subst h
  exact Finset.tsum_subtype t g

theorem rectangleIntegral'_logDeriv_eq_sum_order
    (hzw_re : z.re ≤ w.re) (hzw_im : z.im ≤ w.im)
    (hf : MeromorphicOn f (Rectangle z w))
    (hborder : ∀ p ∈ RectangleBorder z w, meromorphicOrderAt f p = 0)
    (hfin : (Rectangle z w ∩ {p | meromorphicOrderAt f p ≠ 0}).Finite) :
    RectangleIntegral' (logDeriv f) z w =
      ∑ p ∈ hfin.toFinset, ((meromorphicOrderAt f p).untop₀ : ℂ) := by
  have htop := meromorphicOrderAt_ne_top_of_rectangleBorder hf hborder
  have hpoles := poles_logDeriv_eq hf htop
  have hfin' : (Rectangle z w ∩ {p | meromorphicOrderAt (logDeriv f) p < 0}).Finite :=
    hpoles ▸ hfin
  have hbd : Disjoint (RectangleBorder z w) {p | meromorphicOrderAt (logDeriv f) p < 0} := by
    rw [Set.disjoint_left]
    intro p hp hneg
    exact ((meromorphicOrderAt_logDeriv_neg_iff
      (hf p (rectangleBorder_subset_rectangle z w hp))).1 hneg).1 (hborder p hp)
  rw [RectangleIntegral'_eq_sumResiduesIn hzw_re hzw_im hf.logDeriv hbd hfin'
    (hasSimplePolesOn_logDeriv hf), hpoles, sumResiduesIn,
    tsum_subtype_eq_finset_sum hfin.coe_toFinset.symm]
  refine Finset.sum_congr rfl fun p hp => ?_
  exact residue_logDeriv_eq_order (hf p (hfin.mem_toFinset.1 hp).1)

theorem rectangleIntegral'_logDeriv_eq_finsum_order
    (hzw_re : z.re ≤ w.re) (hzw_im : z.im ≤ w.im)
    (hf : MeromorphicOn f (Rectangle z w))
    (hborder : ∀ p ∈ RectangleBorder z w, meromorphicOrderAt f p = 0) :
    RectangleIntegral' (logDeriv f) z w =
      ∑ᶠ p ∈ Rectangle z w, ((meromorphicOrderAt f p).untop₀ : ℂ) := by
  have hfin := finite_rectangle_inter_meromorphicOrderAt_ne_zero hf
    (meromorphicOrderAt_ne_top_of_rectangleBorder hf hborder)
  rw [rectangleIntegral'_logDeriv_eq_sum_order hzw_re hzw_im hf hborder hfin]
  symm
  apply finsum_mem_eq_sum_of_inter_support_eq
  rw [hfin.coe_toFinset]
  ext p
  simp only [mem_inter_iff, mem_ofPred_eq, Function.mem_support]
  constructor
  · rintro ⟨hp, hne⟩
    refine ⟨⟨hp, fun h0 => hne ?_⟩, hne⟩
    simp [h0]
  · rintro ⟨⟨hp, _⟩, hne⟩
    exact ⟨hp, hne⟩

theorem rectangleIntegral'_logDeriv_eq_intCast
    (hzw_re : z.re ≤ w.re) (hzw_im : z.im ≤ w.im)
    (hf : MeromorphicOn f (Rectangle z w))
    (hborder : ∀ p ∈ RectangleBorder z w, meromorphicOrderAt f p = 0)
    (hfin : (Rectangle z w ∩ {p | meromorphicOrderAt f p ≠ 0}).Finite) :
    RectangleIntegral' (logDeriv f) z w =
      ((∑ p ∈ hfin.toFinset, (meromorphicOrderAt f p).untop₀ : ℤ) : ℂ) := by
  rw [rectangleIntegral'_logDeriv_eq_sum_order hzw_re hzw_im hf hborder hfin]
  push_cast
  rfl

theorem rectangleIntegral'_logDeriv_eq_zeros_sub_poles
    (hzw_re : z.re ≤ w.re) (hzw_im : z.im ≤ w.im)
    (hf : MeromorphicOn f (Rectangle z w))
    (hborder : ∀ p ∈ RectangleBorder z w, meromorphicOrderAt f p = 0)
    (hfin : (Rectangle z w ∩ {p | meromorphicOrderAt f p ≠ 0}).Finite) :
    RectangleIntegral' (logDeriv f) z w =
      (∑ p ∈ hfin.toFinset with 0 < meromorphicOrderAt f p,
          ((meromorphicOrderAt f p).untop₀ : ℂ)) -
        ∑ p ∈ hfin.toFinset with meromorphicOrderAt f p < 0,
          (-(meromorphicOrderAt f p).untop₀ : ℂ) := by
  rw [rectangleIntegral'_logDeriv_eq_sum_order hzw_re hzw_im hf hborder hfin,
    ← Finset.sum_filter_add_sum_filter_not hfin.toFinset (fun p => 0 < meromorphicOrderAt f p),
    Finset.sum_neg_distrib, sub_neg_eq_add]
  congr 1
  refine Finset.sum_congr ?_ (fun _ _ => rfl)
  ext p
  simp only [Finset.mem_filter, Set.Finite.mem_toFinset, mem_inter_iff, mem_ofPred_eq, not_lt]
  constructor
  · rintro ⟨⟨hp, h0⟩, hle⟩
    exact ⟨⟨hp, h0⟩, lt_of_le_of_ne hle h0⟩
  · rintro ⟨⟨hp, h0⟩, hlt⟩
    exact ⟨⟨hp, h0⟩, hlt.le⟩

theorem rectangleIntegral'_logDeriv_eq_finsum_analyticOrderNatAt
    (hzw_re : z.re ≤ w.re) (hzw_im : z.im ≤ w.im)
    (hf : AnalyticOnNhd ℂ f (Rectangle z w))
    (hborder : ∀ p ∈ RectangleBorder z w, f p ≠ 0) :
    RectangleIntegral' (logDeriv f) z w =
      ∑ᶠ p ∈ Rectangle z w, (analyticOrderNatAt f p : ℂ) := by
  have hborder' : ∀ p ∈ RectangleBorder z w, meromorphicOrderAt f p = 0 := fun p hp =>
    (hf p (rectangleBorder_subset_rectangle z w hp)).meromorphicNFAt.meromorphicOrderAt_eq_zero_iff.2
      (hborder p hp)
  rw [rectangleIntegral'_logDeriv_eq_finsum_order hzw_re hzw_im hf.meromorphicOn hborder']
  refine finsum_mem_congr rfl fun p hp => ?_
  rw [(hf p hp).meromorphicOrderAt_eq, analyticOrderNatAt]
  cases analyticOrderAt f p with
  | top => simp
  | coe m => simp

theorem cauchyIntegralFormula_rectangle
    (hzw_re : z.re ≤ w.re) (hzw_im : z.im ≤ w.im)
    (hf : HolomorphicOn f (Rectangle z w)) (hp : Rectangle z w ∈ 𝓝 p) :
    RectangleIntegral' (fun s => f s / (s - p)) z w = f p := by
  apply ResidueTheoremOnRectangleWithSimplePole' hzw_re hzw_im hp
  · exact (hf.mono sdiff_subset).div (by fun_prop) (fun s hs => sub_ne_zero.2 hs.2)
  · have hdiff : DifferentiableAt ℂ f p := hf.differentiableAt hp
    have hcont : ContinuousAt (dslope f p) p := continuousAt_dslope_same.2 hdiff
    have hbig : dslope f p =O[𝓝[≠] p] (1 : ℂ → ℂ) :=
      (hcont.norm.isBoundedUnder_le.isBigO_one ℂ).mono nhdsWithin_le_nhds
    refine hbig.congr' ?_ EventuallyEq.rfl
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hsp : s - p ≠ 0 := sub_ne_zero.2 hs
    rw [dslope_of_ne _ hs, slope_def_field]
    simp only [Pi.sub_apply]
    field_simp

section Controls

private lemma finsum_mem_eq_of_eq_zero_off {s : Set ℂ} {g : ℂ → ℂ} {a : ℂ} (ha : a ∈ s)
    (h : ∀ p ∈ s, p ≠ a → g p = 0) : ∑ᶠ p ∈ s, g p = g a := by
  rw [finsum_mem_eq_sum_of_inter_support_eq g (t := {a}), Finset.sum_singleton]
  ext p
  simp only [mem_inter_iff, Finset.coe_singleton, mem_singleton_iff, Function.mem_support]
  constructor
  · rintro ⟨hp, hne⟩
    exact ⟨by_contra fun hpa => hne (h p hp hpa), hne⟩
  · rintro ⟨rfl, hne⟩
    exact ⟨ha, hne⟩

private lemma square_mem_nhds_zero : Rectangle (-1 - I) (1 + I) ∈ 𝓝 (0 : ℂ) := by
  rw [rectangle_mem_nhds_iff, mem_reProdIm]
  simp only [sub_re, neg_re, one_re, I_re, sub_zero, add_re, add_zero, sub_im, neg_im, one_im,
    I_im, add_im, zero_add, zero_re, zero_im]
  rw [uIoo_of_le (by norm_num), uIoo_of_le (by norm_num)]
  norm_num

private lemma zero_mem_square : (0 : ℂ) ∈ Rectangle (-1 - I) (1 + I) :=
  mem_of_mem_nhds square_mem_nhds_zero

private lemma ne_zero_of_mem_squareBorder {p : ℂ} (hp : p ∈ RectangleBorder (-1 - I) (1 + I)) :
    p ≠ 0 := by
  rintro rfl
  simp [RectangleBorder, mem_reProdIm] at hp

private lemma meromorphicOrderAt_sq_zero : meromorphicOrderAt (fun s : ℂ => s ^ 2) 0 = ((2 : ℤ) : WithTop ℤ) := by
  have h := meromorphicOrderAt_pow_id_sub_const (x := (0 : ℂ)) (n := 2)
  have he : ((· - (0 : ℂ)) ^ 2 : ℂ → ℂ) = fun s => s ^ 2 := by funext s; simp
  rw [he] at h; exact_mod_cast h

private lemma meromorphicOrderAt_inv_zero : meromorphicOrderAt (fun s : ℂ => s⁻¹) 0 = ((-1 : ℤ) : WithTop ℤ) := by
  have h := meromorphicOrderAt_zpow_id_sub_const (x := (0 : ℂ)) (n := -1)
  have he : ((· - (0 : ℂ)) ^ (-1 : ℤ) : ℂ → ℂ) = fun s => s⁻¹ := by funext s; simp
  rw [he] at h; exact_mod_cast h

theorem rectangleIntegral'_logDeriv_sq_square :
    RectangleIntegral' (logDeriv (fun s : ℂ => s ^ 2)) (-1 - I) (1 + I) = 2 := by
  have hord : ∀ p : ℂ, p ≠ 0 → meromorphicOrderAt (fun s : ℂ => s ^ 2) p = 0 := fun p hp =>
    (by fun_prop : AnalyticAt ℂ (fun s : ℂ => s ^ 2) p).meromorphicNFAt.meromorphicOrderAt_eq_zero_iff.2
      (pow_ne_zero 2 hp)
  rw [rectangleIntegral'_logDeriv_eq_finsum_order (by simp) (by simp)
    (fun p _ => by fun_prop) (fun p hp => hord p (ne_zero_of_mem_squareBorder hp)),
    finsum_mem_eq_of_eq_zero_off zero_mem_square (fun p _ hp => by simp [hord p hp]),
    meromorphicOrderAt_sq_zero, WithTop.untop₀_coe]
  norm_num

theorem rectangleIntegral'_logDeriv_sq_square_direct :
    RectangleIntegral' (logDeriv (fun s : ℂ => s ^ 2)) (-1 - I) (1 + I) = 2 := by
  have h : logDeriv (fun s : ℂ => s ^ 2) = fun s => (2 : ℂ) / (s - 0) := by
    funext s; simp [logDeriv_pow]
  rw [h]
  exact ResidueTheoremInRectangle (by simp) (by simp) square_mem_nhds_zero

theorem rectangleIntegral'_logDeriv_sq_square_ne_one :
    RectangleIntegral' (logDeriv (fun s : ℂ => s ^ 2)) (-1 - I) (1 + I) ≠ 1 := by
  rw [rectangleIntegral'_logDeriv_sq_square]; norm_num

theorem rectangleIntegral'_logDeriv_inv_square :
    RectangleIntegral' (logDeriv (fun s : ℂ => s⁻¹)) (-1 - I) (1 + I) = -1 := by
  have hord : ∀ p : ℂ, p ≠ 0 → meromorphicOrderAt (fun s : ℂ => s⁻¹) p = 0 := fun p hp =>
    ((analyticAt_inv hp).meromorphicNFAt.meromorphicOrderAt_eq_zero_iff.2 (inv_ne_zero hp))
  rw [rectangleIntegral'_logDeriv_eq_finsum_order (f := fun s : ℂ => s⁻¹) (by simp) (by simp)
    (fun p _ => (MeromorphicAt.id p).inv) (fun p hp => hord p (ne_zero_of_mem_squareBorder hp)),
    finsum_mem_eq_of_eq_zero_off zero_mem_square (fun p _ hp => by simp [hord p hp]),
    meromorphicOrderAt_inv_zero, WithTop.untop₀_coe]
  norm_num

theorem rectangleIntegral'_logDeriv_inv_square_ne_one :
    RectangleIntegral' (logDeriv (fun s : ℂ => s⁻¹)) (-1 - I) (1 + I) ≠ 1 := by
  rw [rectangleIntegral'_logDeriv_inv_square]; norm_num

theorem not_hasSimplePolesOn_inv_sq : ¬ HasSimplePolesOn (fun s : ℂ => (s ^ 2)⁻¹) {0} := by
  intro h
  have h0 := h 0 rfl
  have hinv : meromorphicOrderAt (fun s : ℂ => (s ^ 2)⁻¹) 0 = ((-2 : ℤ) : WithTop ℤ) := by
    have h' := meromorphicOrderAt_zpow_id_sub_const (x := (0 : ℂ)) (n := -2)
    have he : ((· - (0 : ℂ)) ^ (-2 : ℤ) : ℂ → ℂ) = fun s => (s ^ 2)⁻¹ := by funext s; simp
    rw [he] at h'; exact_mod_cast h'
  rw [hinv] at h0
  exact absurd (WithTop.coe_le_coe.1 h0) (by norm_num)

theorem residue_logDeriv_inv_sq :
    HasSimplePolesOn (logDeriv (fun s : ℂ => (s ^ 2)⁻¹)) univ ∧
      residue (logDeriv (fun s : ℂ => (s ^ 2)⁻¹)) 0 = -2 := by
  have hm : MeromorphicOn (fun s : ℂ => (s ^ 2)⁻¹) univ := fun p _ => ((MeromorphicAt.id p).pow 2).inv
  refine ⟨hasSimplePolesOn_logDeriv hm, ?_⟩
  have h' := meromorphicOrderAt_zpow_id_sub_const (x := (0 : ℂ)) (n := -2)
  have he : ((· - (0 : ℂ)) ^ (-2 : ℤ) : ℂ → ℂ) = fun s => (s ^ 2)⁻¹ := by funext s; simp
  rw [he] at h'
  rw [residue_logDeriv_eq_order (hm 0 trivial), h', WithTop.untop₀_coe]
  norm_num

theorem cauchyIntegralFormula_rectangle_exp :
    RectangleIntegral' (fun s => Complex.exp s / (s - 0)) (-1 - I) (1 + I) = 1 := by
  rw [cauchyIntegralFormula_rectangle (by simp) (by simp)
    (fun s _ => differentiableAt_exp.differentiableWithinAt) square_mem_nhds_zero, Complex.exp_zero]

theorem not_border_order_zero_corner :
    ¬ ∀ p ∈ RectangleBorder 0 (1 + I), meromorphicOrderAt (fun s : ℂ => s) p = 0 := by
  intro h
  have h0 := h 0 (left_mem_rectangleBorder 0 (1 + I))
  have h1 : meromorphicOrderAt (fun s : ℂ => s) 0 = 1 := by
    simpa using meromorphicOrderAt_id_sub_const (x := (0 : ℂ))
  rw [h1] at h0
  exact one_ne_zero h0

private lemma not_intervalIntegrable_bottom_corner :
    ¬ IntervalIntegrable (fun x : ℝ => (1 : ℂ) / ((x : ℂ) + (((0 : ℂ).im : ℝ) : ℂ) * I))
      MeasureTheory.volume 0 1 := by
  refine not_intervalIntegrable_of_sub_inv_isBigO_punctured (c := 0) ?_ (by norm_num) (by simp)
  refine Asymptotics.isBigO_of_le _ (fun x => ?_)
  simp

private lemma not_intervalIntegrable_left_corner :
    ¬ IntervalIntegrable (fun y : ℝ => (1 : ℂ) / ((((0 : ℂ).re : ℝ) : ℂ) + (y : ℂ) * I))
      MeasureTheory.volume 0 1 := by
  refine not_intervalIntegrable_of_sub_inv_isBigO_punctured (c := 0) ?_ (by norm_num) (by simp)
  refine Asymptotics.isBigO_of_le _ (fun x => ?_)
  simp

theorem rectangleIntegral'_logDeriv_id_corner :
    RectangleIntegral' (logDeriv (fun s : ℂ => s)) 0 (1 + I) = 1 / 4 := by
  have hlog : logDeriv (fun s : ℂ => s) = fun s => 1 / s := funext logDeriv_id'
  rw [hlog]
  have hbot : HIntegral (fun s : ℂ => 1 / s) (0 : ℂ).re (1 + I).re (0 : ℂ).im = 0 := by
    unfold HIntegral
    apply intervalIntegral.integral_undef
    simpa using not_intervalIntegrable_bottom_corner
  have hleft : VIntegral (fun s : ℂ => 1 / s) (0 : ℂ).re (0 : ℂ).im (1 + I).im = 0 := by
    unfold VIntegral
    rw [intervalIntegral.integral_undef, smul_zero]
    simpa using not_intervalIntegrable_left_corner
  rw [RectangleIntegral', RectangleIntegral, hbot, hleft]
  simp only [HIntegral, VIntegral, smul_eq_mul]
  rw [integral_const_div_self_add_im (by simp : (1 + I).im ≠ 0),
    integral_const_div_re_add_self (by simp : (1 + I).re ≠ 0)]
  simp [Real.arctan_one]
  field_simp
  ring_nf
  simp [I_sq]

theorem finsum_order_id_corner :
    ∑ᶠ p ∈ Rectangle 0 (1 + I), ((meromorphicOrderAt (fun s : ℂ => s) p).untop₀ : ℂ) = 1 := by
  have h1 : meromorphicOrderAt (fun s : ℂ => s) 0 = ((1 : ℤ) : WithTop ℤ) := by
    simpa using meromorphicOrderAt_id_sub_const (x := (0 : ℂ))
  have hord : ∀ p : ℂ, p ≠ 0 → meromorphicOrderAt (fun s : ℂ => s) p = 0 := fun p hp =>
    analyticAt_id.meromorphicNFAt.meromorphicOrderAt_eq_zero_iff.2 hp
  rw [finsum_mem_eq_of_eq_zero_off (left_mem_rect 0 (1 + I)) (fun p _ hp => by simp [hord p hp]),
    h1, WithTop.untop₀_coe]
  norm_num

theorem not_argumentPrinciple_without_border_hypothesis :
    (0 : ℂ).re ≤ (1 + I).re ∧ (0 : ℂ).im ≤ (1 + I).im ∧
      MeromorphicOn (fun s : ℂ => s) (Rectangle 0 (1 + I)) ∧
      ¬ (RectangleIntegral' (logDeriv (fun s : ℂ => s)) 0 (1 + I) =
        ∑ᶠ p ∈ Rectangle 0 (1 + I), ((meromorphicOrderAt (fun s : ℂ => s) p).untop₀ : ℂ)) := by
  refine ⟨by simp, by simp, fun p _ => MeromorphicAt.id p, ?_⟩
  rw [rectangleIntegral'_logDeriv_id_corner, finsum_order_id_corner]
  norm_num

theorem not_forall_argumentPrinciple_without_border_hypothesis :
    ¬ ∀ (f : ℂ → ℂ) (z w : ℂ), z.re ≤ w.re → z.im ≤ w.im → MeromorphicOn f (Rectangle z w) →
      RectangleIntegral' (logDeriv f) z w =
        ∑ᶠ p ∈ Rectangle z w, ((meromorphicOrderAt f p).untop₀ : ℂ) := by
  intro h
  obtain ⟨h1, h2, h3, h4⟩ := not_argumentPrinciple_without_border_hypothesis
  exact h4 (h _ _ _ h1 h2 h3)

end Controls

assert_pure_kernel logDeriv_eventuallyEq_zero_of_meromorphicOrderAt_eq_top
assert_pure_kernel meromorphicOrderAt_logDeriv_eq_top
assert_pure_kernel neg_one_le_meromorphicOrderAt_logDeriv
assert_pure_kernel hasSimplePolesOn_logDeriv
assert_pure_kernel meromorphicOrderAt_logDeriv_neg_iff
assert_pure_kernel poles_logDeriv_eq
assert_pure_kernel residue_logDeriv_eq_order
assert_pure_kernel left_mem_rectangleBorder
assert_pure_kernel isPreconnected_rectangle
assert_pure_kernel isCompact_rectangle
assert_pure_kernel meromorphicOrderAt_ne_top_of_rectangleBorder
assert_pure_kernel finite_rectangle_inter_meromorphicOrderAt_ne_zero
assert_pure_kernel rectangleIntegral'_logDeriv_eq_sum_order
assert_pure_kernel rectangleIntegral'_logDeriv_eq_finsum_order
assert_pure_kernel rectangleIntegral'_logDeriv_eq_intCast
assert_pure_kernel rectangleIntegral'_logDeriv_eq_zeros_sub_poles
assert_pure_kernel rectangleIntegral'_logDeriv_eq_finsum_analyticOrderNatAt
assert_pure_kernel cauchyIntegralFormula_rectangle
assert_pure_kernel rectangleIntegral'_logDeriv_sq_square
assert_pure_kernel rectangleIntegral'_logDeriv_sq_square_direct
assert_pure_kernel rectangleIntegral'_logDeriv_sq_square_ne_one
assert_pure_kernel rectangleIntegral'_logDeriv_inv_square
assert_pure_kernel rectangleIntegral'_logDeriv_inv_square_ne_one
assert_pure_kernel not_hasSimplePolesOn_inv_sq
assert_pure_kernel residue_logDeriv_inv_sq
assert_pure_kernel cauchyIntegralFormula_rectangle_exp
assert_pure_kernel not_border_order_zero_corner
assert_pure_kernel rectangleIntegral'_logDeriv_id_corner
assert_pure_kernel finsum_order_id_corner
assert_pure_kernel not_argumentPrinciple_without_border_hypothesis
assert_pure_kernel not_forall_argumentPrinciple_without_border_hypothesis

end PhysProof.ComplexAnalysis.RectangleResidues
