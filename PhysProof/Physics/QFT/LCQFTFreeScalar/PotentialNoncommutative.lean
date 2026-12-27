import PhysProof.Physics.QFT.LCQFTFreeScalar.KleinGordonFunctor

/-! The free field with mass and curvature coupling on a conformally flat 1+1D region has a noncommutative Weyl algebra whenever the region is nonempty: a smooth nonnegative source in a small enough diamond is never in the range of the wave operator on test functions. -/

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ContDiff
open scoped PhysProof.LCQFT.FreeScalar.GreenHyperbolicSystem

namespace PhysProof.LCQFT.FreeScalar

theorem GreenHyperbolicSystem.noncommutative_of_notMem_range {M : GlobHypSpacetime.{0}}
    (G : GreenHyperbolicSystem M) {f : G.TestFn} (hf : f ∉ LinearMap.range G.PTest) :
    ∃ a b : G.weylCStar, ¬ Commute a b := by
  have hne : G.phaseMk f ≠ 0 := by
    intro h
    rw [GreenHyperbolicSystem.phaseMk, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at h
    exact hf h
  have hex : ∃ y, G.symplecticSpace.form (G.phaseMk f) y ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hne (G.symplecticSpace.nondegenerate (G.phaseMk f) hall)
  obtain ⟨y, hy⟩ := hex
  obtain ⟨a, b, hab⟩ := WeylCStar.noncommutative_of_form_ne_zero
    (V := G.symplecticSpace.toPresymplecticSpace) hy
  exact ⟨a, b, fun h => hab h.eq⟩

namespace Minkowski2

theorem box2_const (c : ℝ) : box2 (fun _ : ℝ × ℝ => c) = 0 := by
  have ht : dTime (fun _ : ℝ × ℝ => c) = 0 := by
    ext p
    simp [dTime]
  have hs : dSpace (fun _ : ℝ × ℝ => c) = 0 := by
    ext p
    simp [dSpace]
  ext p
  simp only [box2, ht, hs, dTime_zero, dSpace_zero, Pi.zero_apply, sub_zero]

theorem integral_box2_eq_zero {φ : ℝ × ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hc : HasCompactSupport φ) : ∫ p : ℝ × ℝ, box2 φ p = 0 := by
  have h := integral_mul_box2 hφ hc (contDiff_const (c := (1 : ℝ)))
  rw [box2_const] at h
  simpa using h.symm

theorem E_ret_box2_apply {φ : ℝ × ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hc : HasCompactSupport φ) (p : ℝ × ℝ) : E_ret (box2 φ) p = φ p := by
  let G := regionGreenSystem fullPlane
  let F : regionTestSubmodule fullPlane := mkTest fullPlane φ hφ hc (subset_univ _)
  have hP : (show regionTestSubmodule fullPlane from G.PTest F).val = box2 φ := by
    ext x
    have h1 := congrArg (fun u => G.eval u ⟨x, mem_univ x⟩) (G.toSmooth_PTest F)
    refine Eq.trans h1 ?_
    change box2 (extendZero fullPlane (fun y => φ y.val)) x = box2 φ x
    have h2 : extendZero fullPlane (fun y => φ y.val) = φ := by
      ext z
      exact extendZero_val fullPlane (fun y => φ y.val) ⟨z, mem_univ z⟩
    rw [h2]
  have h := congrArg (fun u => G.eval u ⟨p, mem_univ p⟩) (G.E_ret_PTest F)
  change E_ret (show regionTestSubmodule fullPlane from G.PTest F).val p = φ p at h
  rwa [hP] at h

theorem abs_E_ret_le {g : ℝ × ℝ → ℝ} (hg : Integrable g volume) (p : ℝ × ℝ) :
    |E_ret g p| ≤ 1 / 2 * ∫ q : ℝ × ℝ, |g q| := by
  rw [E_ret, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  refine (abs_integral_le_integral_abs (μ := volume.restrict _)).trans ?_
  exact setIntegral_le_integral hg.abs (Eventually.of_forall fun q => abs_nonneg (g q))

theorem no_small_solution {V f φ : ℝ × ℝ → ℝ} {Q : Set (ℝ × ℝ)} {M : ℝ}
    (hf : Continuous f) (hfc : HasCompactSupport f) (hfnn : ∀ p, 0 ≤ f p)
    {p₀ : ℝ × ℝ} (hfp : 0 < f p₀) (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ)
    (hQ : MeasurableSet Q) (hQfin : volume Q ≠ ⊤) (hM : 0 ≤ M)
    (hVM : ∀ p ∈ Q, |V p| ≤ M) (hsupp : ∀ p, φ p ≠ 0 → p ∈ Q)
    (heq : ∀ p, box2 φ p + V p * φ p = f p)
    (hsmall : M * (volume : Measure (ℝ × ℝ)).real Q ≤ 1 / 2) : False := by
  let g : ℝ × ℝ → ℝ := box2 φ
  let h : ℝ × ℝ → ℝ := fun p => V p * φ p
  have hg_cont : Continuous g := (contDiff_box2 hφ).continuous
  have hg_comp : HasCompactSupport g :=
    hφc.of_isClosed_subset isClosed_closure (tsupport_box2_subset φ)
  have hgi : Integrable g volume := hg_cont.integrable_of_hasCompactSupport hg_comp
  have hfi : Integrable f volume := hf.integrable_of_hasCompactSupport hfc
  have hh : h = f - g := by
    ext p
    have := heq p
    simp only [h, g, Pi.sub_apply]
    linarith
  have hhi : Integrable h volume := hh ▸ hfi.sub hgi
  obtain ⟨p₁, hp₁⟩ := (hφ.continuous.abs).exists_forall_ge_of_hasCompactSupport
    (show HasCompactSupport (fun p => |φ p|) from hφc.abs)
  let S : ℝ := |φ p₁|
  have hS : 0 ≤ S := abs_nonneg _
  have hbound : ∫ p, |h p| ≤ 1 / 2 * S := by
    have hle : ∀ p, |h p| ≤ Q.indicator (fun _ => M * S) p := by
      intro p
      by_cases hp : φ p = 0
      · have h0 : |h p| = 0 := by simp only [h, hp, mul_zero, abs_zero]
        rw [h0]
        exact indicator_nonneg (fun _ _ => mul_nonneg hM hS) p
      · have hpQ := hsupp p hp
        rw [indicator_of_mem hpQ]
        change |V p * φ p| ≤ M * S
        rw [abs_mul]
        exact mul_le_mul (hVM p hpQ) (hp₁ p) (abs_nonneg _) hM
    have hind : Integrable (Q.indicator fun _ : ℝ × ℝ => M * S) volume :=
      (integrable_indicator_iff hQ).2 (integrableOn_const hQfin)
    calc ∫ p, |h p| ≤ ∫ p, Q.indicator (fun _ => M * S) p :=
          integral_mono hhi.abs hind hle
      _ = (volume : Measure (ℝ × ℝ)).real Q * (M * S) := by
          rw [integral_indicator hQ, setIntegral_const, smul_eq_mul]
      _ = M * (volume : Measure (ℝ × ℝ)).real Q * S := by ring
      _ ≤ 1 / 2 * S := mul_le_mul_of_nonneg_right hsmall hS
  have hIeq : ∫ p, f p = ∫ p, h p := by
    have h0 : ∫ p, g p = 0 := integral_box2_eq_zero hφ hφc
    rw [hh]
    change _ = ∫ p, (f p - g p)
    rw [integral_sub hfi hgi, h0, sub_zero]
  have hIle : ∫ p, f p ≤ 1 / 2 * S := by
    rw [hIeq]
    exact ((le_abs_self _).trans abs_integral_le_integral_abs).trans hbound
  have hgle : ∫ p, |g p| ≤ S := by
    have hpt : ∀ p, |g p| ≤ f p + |h p| := by
      intro p
      have h1 : g p = f p - h p := by
        rw [hh, Pi.sub_apply, sub_sub_cancel]
      rw [h1]
      refine (abs_sub _ _).trans ?_
      rw [abs_of_nonneg (hfnn p)]
    have h2 : ∫ p, |g p| ≤ ∫ p, (f p + |h p|) :=
      integral_mono hgi.abs (hfi.add hhi.abs) hpt
    rw [integral_add hfi hhi.abs] at h2
    linarith
  have hSle : S ≤ 1 / 2 * S := by
    have h1 := abs_E_ret_le hgi p₁
    rw [E_ret_box2_apply hφ hφc p₁] at h1
    change S ≤ _ at h1
    linarith
  have hIpos : 0 < ∫ p, f p :=
    integral_pos_of_nonneg_continuous_compactSupport hf hfc hfnn hfp
  linarith

theorem exists_small_diamond {O : Set (ℝ × ℝ)} {p₀ : ℝ × ℝ} (hO : O ∈ 𝓝 p₀) {M : ℝ}
    (hM : 0 < M) :
    ∃ D : Minkowski2Region, ∃ Q : Set (ℝ × ℝ), p₀ ∈ D.carrier ∧ D.carrier ⊆ Q ∧ Q ⊆ O ∧
      MeasurableSet Q ∧ volume Q ≠ ⊤ ∧ M * (volume : Measure (ℝ × ℝ)).real Q ≤ 1 / 2 := by
  obtain ⟨r, hr, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.1 hO
  let ε : ℝ := min r (min 1 (1 / (8 * M)))
  have hε : 0 < ε := lt_min hr (lt_min one_pos (by positivity))
  have hε1 : ε ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have hεM : ε ≤ 1 / (8 * M) := (min_le_right _ _).trans (min_le_right _ _)
  let Q : Set (ℝ × ℝ) := Icc (p₀.1 - ε) (p₀.1 + ε) ×ˢ Icc (p₀.2 - ε) (p₀.2 + ε)
  have hvol : (volume : Measure (ℝ × ℝ)).real Q = (2 * ε) * (2 * ε) := by
    rw [Measure.volume_eq_prod, measureReal_prod_prod, Real.volume_real_Icc_of_le (by linarith),
      Real.volume_real_Icc_of_le (by linarith)]
    ring
  refine ⟨diamond (p₀.1 - ε, p₀.2) (p₀.1 + ε, p₀.2), Q, ?_, ?_, ?_,
    measurableSet_Icc.prod measurableSet_Icc, (isCompact_Icc.prod isCompact_Icc).measure_lt_top.ne,
    ?_⟩
  · refine ⟨(planeChronological_iff _ _).2 ⟨?_, ?_⟩, (planeChronological_iff _ _).2 ⟨?_, ?_⟩⟩ <;>
      dsimp only <;> linarith
  · rintro z ⟨h1, h2⟩
    have h1' := (planeChronological_iff _ _).1 h1
    have h2' := (planeChronological_iff _ _).1 h2
    dsimp only at h1' h2'
    exact ⟨⟨by linarith [h1'.1, h1'.2], by linarith [h2'.1, h2'.2]⟩,
      ⟨by linarith [h1'.1, h2'.2], by linarith [h1'.2, h2'.1]⟩⟩
  · rintro z ⟨h1, h2⟩
    refine hball ?_
    have hεr : ε ≤ r := min_le_left _ _
    rw [Metric.mem_closedBall, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
    refine max_le (abs_le.2 ⟨?_, ?_⟩) (abs_le.2 ⟨?_, ?_⟩)
    · linarith [h1.1]
    · linarith [h1.2]
    · linarith [h2.1]
    · linarith [h2.2]
  · rw [hvol]
    have h8 : ε * (8 * M) ≤ 1 := (le_div_iff₀ (by positivity)).1 hεM
    have hεε : ε * ε ≤ ε := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left hεε hM.le]

theorem regionPotential_exists_notMem_range (U : Minkowski2Region) (V : ℝ × ℝ → ℝ)
    (hV : ContDiffOn ℝ ∞ V U.carrier) (hne : U.carrier.Nonempty) :
    ∃ f : (regionPotentialGreenSystem U V hV potentialSolvableRet potentialSolvableAdv).TestFn,
      f ∉ LinearMap.range
        (regionPotentialGreenSystem U V hV potentialSolvableRet potentialSolvableAdv).PTest := by
  let G := regionPotentialGreenSystem U V hV potentialSolvableRet potentialSolvableAdv
  obtain ⟨p₀, hp₀⟩ := hne
  let M : ℝ := |V p₀| + 1
  have hM : 0 < M := by positivity
  have hcont : ContinuousAt V p₀ := (hV.continuousOn p₀ hp₀).continuousAt (U.isOpen.mem_nhds hp₀)
  have hO : {p | p ∈ U.carrier ∧ |V p| < M} ∈ 𝓝 p₀ :=
    inter_mem (U.isOpen.mem_nhds hp₀)
      (hcont.abs.eventually_lt continuousAt_const (lt_add_one |V p₀|))
  obtain ⟨D, Q, hpD, hDQ, hQO, hQm, hQfin, hsmall⟩ := exists_small_diamond hO hM
  obtain ⟨ρ, W, hρ, hρc, hρD, -, hpW, hρW⟩ := exists_smooth_cutoff_on_compact_subset_open
    (isCompact_singleton (x := p₀)) D.isOpen (singleton_subset_iff.2 hpD)
  let f : ℝ × ℝ → ℝ := fun p => ρ p * ρ p
  have hf : ContDiff ℝ ∞ f := hρ.mul hρ
  have hfc : HasCompactSupport f := hρc.mul_right
  have hfD : tsupport f ⊆ D.carrier := (tsupport_mul_subset_left (f := ρ) (g := ρ)).trans hρD
  have hDU : D.carrier ⊆ U.carrier := fun p hp => (hQO (hDQ hp)).1
  have hfU : tsupport f ⊆ U.carrier := hfD.trans hDU
  refine ⟨mkTest U f hf hfc hfU, ?_⟩
  rintro ⟨φT, hφT⟩
  let φ : ℝ × ℝ → ℝ := (show regionTestSubmodule U from φT).val
  have hφ : ContDiff ℝ ∞ φ := test_contDiff (U := U) φT
  have hφc : HasCompactSupport φ := test_hasCompactSupport (U := U) φT
  have hφU : tsupport φ ⊆ U.carrier := test_tsupport (U := U) φT
  have hmem : ∀ y : U.carrier,
      y ∈ tsupport (G.eval (G.toSmooth (mkTest U f hf hfc hfU))) → y.val ∈ D.carrier := by
    intro y hy
    have h1 := tsupport_restrict_val_eq U f hfU
    exact hfD (h1 ▸ mem_image_of_mem Subtype.val hy)
  have hsupp : ∀ p, φ p ≠ 0 → p ∈ Q := by
    intro p hp
    have hpU : p ∈ U.carrier := hφU (subset_tsupport φ hp)
    have hp' : G.eval (G.toSmooth φT) ⟨p, hpU⟩ ≠ 0 := hp
    have hret : G.E_ret (mkTest U f hf hfc hfU) = G.toSmooth φT := by
      rw [← hφT]
      exact G.E_ret_PTest φT
    have hadv : G.E_adv (mkTest U f hf hfc hfU) = G.toSmooth φT := by
      rw [← hφT]
      exact G.E_adv_PTest φT
    obtain ⟨a, ha, hap⟩ := G.tsupport_E_ret (mkTest U f hf hfc hfU)
      (subset_tsupport _ (show G.eval (G.E_ret (mkTest U f hf hfc hfU)) ⟨p, hpU⟩ ≠ 0 by
        rw [hret]; exact hp'))
    obtain ⟨b, hb, hpb⟩ := G.tsupport_E_adv (mkTest U f hf hfc hfU)
      (subset_tsupport _ (show G.eval (G.E_adv (mkTest U f hf hfc hfU)) ⟨p, hpU⟩ ≠ 0 by
        rw [hadv]; exact hp'))
    exact hDQ (D.causallyConvex a.val (hmem a ha) b.val (hmem b hb) p hap hpb)
  have heq : ∀ p, box2 φ p + V p * φ p = f p := by
    intro p
    by_cases hp : p ∈ U.carrier
    · have h1 := congrArg (fun u => G.eval u ⟨p, hp⟩) (G.toSmooth_PTest φT)
      have h2 : G.eval (G.toSmooth (G.PTest φT)) ⟨p, hp⟩ = f p := by
        rw [hφT]
        rfl
      have h3 : G.eval (G.P (G.toSmooth φT)) ⟨p, hp⟩ = box2 φ p + V p * φ p := by
        change box2 (extendZero U (fun x => φ x.val)) p + V p * φ p = _
        rw [box2_local U.isOpen (fun z hz => extendZero_val U (fun x => φ x.val) ⟨z, hz⟩) p hp]
      exact h3.symm.trans (h1.symm.trans h2)
    · have h1 : φ p = 0 := image_eq_zero_of_notMem_tsupport fun h => hp (hφU h)
      have h2 : box2 φ p = 0 :=
        image_eq_zero_of_notMem_tsupport fun h => hp (hφU (tsupport_box2_subset φ h))
      have h3 : f p = 0 := image_eq_zero_of_notMem_tsupport fun h => hp (hfU h)
      rw [h1, h2, h3, mul_zero, add_zero]
  refine no_small_solution hf.continuous hfc (fun p => mul_self_nonneg (ρ p)) (p₀ := p₀) ?_
    hφ hφc hQm hQfin hM.le (fun p hp => (hQO hp).2.le) hsupp heq hsmall
  change 0 < ρ p₀ * ρ p₀
  rw [hρW p₀ (hpW rfl)]
  norm_num

theorem NaturalPotential.noncommutative_of_nonempty (q : NaturalPotential) (A : ConformalRegion)
    (hne : A.region.carrier.Nonempty) : ∃ a b : q.weylCStar A, ¬ Commute a b := by
  obtain ⟨f, hf⟩ := regionPotential_exists_notMem_range A.region
    (fun p => A.factor p * q.val A p) (q.contDiffOn_factor_mul A) hne
  obtain ⟨a, b, hab⟩ := (q.flatSystem A).noncommutative_of_notMem_range hf
  let e : q.weylCStar A ≃⋆ₐ[ℂ] (q.flatSystem A).weylCStar :=
    (q.flatSystem A).conformalRescaleWeylEquiv A.factorFn A.factorInvFn
      A.factor_mul_inv (q.flatSystem_pair_mul A)
  refine ⟨e.symm a, e.symm b, fun h => hab ?_⟩
  have h2 := h.map e
  rwa [StarAlgEquiv.apply_symm_apply, StarAlgEquiv.apply_symm_apply] at h2

theorem kleinGordon_deSitterPatch_noncommutative (m ξ : ℝ) :
    ∃ a b : (massCurvaturePotential m ξ).weylCStar deSitterPatch, ¬ Commute a b :=
  (massCurvaturePotential m ξ).noncommutative_of_nonempty deSitterPatch
    ⟨((-1 : ℝ), (0 : ℝ)), show (-1 : ℝ) < 0 by norm_num⟩

end Minkowski2

end PhysProof.LCQFT.FreeScalar

assert_no_sorry PhysProof.LCQFT.FreeScalar.Minkowski2.NaturalPotential.noncommutative_of_nonempty
assert_pure_kernel PhysProof.LCQFT.FreeScalar.Minkowski2.NaturalPotential.noncommutative_of_nonempty
assert_pure_kernel PhysProof.LCQFT.FreeScalar.Minkowski2.kleinGordon_deSitterPatch_noncommutative
