import PhysProof.Linter
import PhysProof.Util.AssertPureKernel
import Mathlib.Util.AssertNoSorry
import PhysProof.Physics.QFT.HKClustering.WightmanStrongLocalNet
import PhysProof.Physics.QFT.HKClustering.FreeRealizedNotHasMassGap

/-! Wightman Strong Local Free — The free scalar satisfies `StronglyLocal`, so the field-generated net exists for it; that net violates the literal `HKTheory.hasMassGap` for every rate. Free field only. -/

noncomputable section

namespace PhysProof.WightmanStrongLocalNet

open ClosedGraphAlgebra WightmanTie Commutation BoseFockSpace FreeScalarVacuumAlgebraNet
open Filter
open scoped Topology

section Stone

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem generator_of_commute (G : StronglyContUnitaryGroup H) (B : H →L[ℂ] H)
    (h : ∀ (t : ℝ) (x : H), B ((G.U t).toClm x) = (G.U t).toClm (B x))
    (x : G.generator.domain) :
    ∃ hd : B (x : H) ∈ G.generator.domain,
      G.generator.toFun ⟨B (x : H), hd⟩ = B (G.generator.toFun x) := by
  have hx := x.property.choose_spec
  have hlim : Tendsto
      (fun t : ℝ => ((t : ℂ) * Complex.I)⁻¹ • ((G.U t).toClm (B (x : H)) - B (x : H)))
      (𝓝[{(0 : ℝ)}ᶜ] 0) (𝓝 (B (G.generator.toFun x))) := by
    have h1 := (B.continuous.tendsto _).comp hx
    refine h1.congr fun t => ?_
    change B (((t : ℂ) * Complex.I)⁻¹ • ((G.U t).toClm (x : H) - (x : H))) = _
    rw [map_smul, map_sub, h]
  have hd : B (x : H) ∈ G.generator.domain := ⟨_, hlim⟩
  exact ⟨hd, tendsto_nhds_unique hd.choose_spec hlim⟩

theorem inner_orbit_hasDerivAt (G : StronglyContUnitaryGroup H) (B : H →L[ℂ] H)
    (h : ∀ x : G.generator.domain, ∃ hd : B (x : H) ∈ G.generator.domain,
      G.generator.toFun ⟨B (x : H), hd⟩ = B (G.generator.toFun x))
    (x y : G.generator.domain) (s : ℝ) :
    HasDerivAt (fun r : ℝ => (inner ℂ ((G.U r).toClm (y : H)) (B ((G.U r).toClm (x : H))) : ℂ))
      0 s := by
  have hy := G.hasDerivAt_orbit y s
  have hx := G.hasDerivAt_orbit x s
  have hBx : HasDerivAt (fun r : ℝ => B ((G.U r).toClm (x : H)))
      (B (Complex.I • (G.U s).toClm (G.generator.toFun x))) s :=
    (B.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt s hx
  have hd := hy.inner ℂ hBx
  obtain ⟨hdx, hval⟩ := h ⟨(G.U s).toClm (x : H),
    G.generator_domain_invariant s (x : H) x.property⟩
  have hsym := StronglyContUnitaryGroup.generator_isSymmetric G
    ⟨(G.U s).toClm (y : H), G.generator_domain_invariant s (y : H) y.property⟩ ⟨_, hdx⟩
  rw [hval, G.generator_commutes_value s x, G.generator_commutes_value s y] at hsym
  have hsym' : inner ℂ ((G.U s).toClm (G.generator.toFun y)) (B ((G.U s).toClm (x : H))) =
      inner ℂ ((G.U s).toClm (y : H)) (B ((G.U s).toClm (G.generator.toFun x))) := hsym
  have hz : inner ℂ ((G.U s).toClm (y : H))
        (B (Complex.I • (G.U s).toClm (G.generator.toFun x))) +
      inner ℂ (Complex.I • (G.U s).toClm (G.generator.toFun y))
        (B ((G.U s).toClm (x : H))) = 0 := by
    rw [map_smul, inner_smul_right, inner_smul_left, hsym', Complex.conj_I]
    ring
  rw [hz] at hd
  exact hd

theorem commute_of_generator (G : StronglyContUnitaryGroup H) (B : H →L[ℂ] H)
    (h : ∀ x : G.generator.domain, ∃ hd : B (x : H) ∈ G.generator.domain,
      G.generator.toFun ⟨B (x : H), hd⟩ = B (G.generator.toFun x)) (t : ℝ) (x : H) :
    B ((G.U t).toClm x) = (G.U t).toClm (B x) := by
  have hzero : ∀ z : H, (G.U 0).toClm z = z := by
    intro z
    rw [G.map_zero]
    rfl
  have hcore : ∀ z ∈ (G.generator.domain : Set H),
      (B.comp (G.U t).toClm) z = ((G.U t).toClm.comp B) z := by
    intro z hz
    have hv : (G.U (-t)).toClm (B ((G.U t).toClm z)) = B z := by
      apply G.generator.domain_dense.eq_of_inner_right ℂ
      intro y hy
      rw [← G.inner_unitaryGroup_neg t y]
      have hc := is_const_of_deriv_eq_zero
        (fun s => (inner_orbit_hasDerivAt G B h ⟨z, hz⟩ ⟨y, hy⟩ s).differentiableAt)
        (fun s => (inner_orbit_hasDerivAt G B h ⟨z, hz⟩ ⟨y, hy⟩ s).deriv) t 0
      simp only [hzero] at hc
      exact hc
    change B ((G.U t).toClm z) = (G.U t).toClm (B z)
    rw [← hv, G.apply_neg_cancel]
  have hall : B.comp (G.U t).toClm = (G.U t).toClm.comp B := by
    apply ContinuousLinearMap.ext_on (s := (G.generator.domain : Set H))
    · rw [Submodule.span_eq]
      exact G.generator.domain_dense
    · exact hcore
  exact congrArg (fun T : H →L[ℂ] H => T x) hall

end Stone

variable (m : ℝ) (hm : 0 < m)

abbrev weyl (f : SchwartzSpace4) (t : ℝ) : ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm :=
  ((segalUnitaryGroup (massShellRestriction m hm f)).U t).toClm

theorem fieldSum_free (c : Unit → ℂ) (f : SchwartzSpace4)
    (x : (freeWightman m hm).commonDomain) :
    fieldSum (freeWightman m hm) c f x =
      c () • segalField (massShellRestriction m hm f) (x : ScalarFockSpace m hm) := by
  change ∑ α : Unit, c α • segalFieldFn m hm f (x : ScalarFockSpace m hm) = _
  rw [Fintype.sum_unique]
  rfl

theorem closedGraph_of_generator (c : Unit → ℂ) (f : SchwartzSpace4)
    {a b : ScalarFockSpace m hm}
    (h : (a, b) ∈ ((segalUnitaryGroup (massShellRestriction m hm f)).generator.graph :
      Set (ScalarFockSpace m hm × ScalarFockSpace m hm))) :
    WithLp.toLp 2 (a, c () • b) ∈ fieldGraph (freeWightman m hm) c f := by
  rw [segalUnitaryGroup_generator, segalOperator_closure_graph] at h
  have hφ : Continuous (fun q : ScalarFockSpace m hm × ScalarFockSpace m hm =>
      (WithLp.toLp 2 (q.1, c () • q.2) : Pairs (ScalarFockSpace m hm))) :=
    (WithLp.prod_continuous_toLp 2 _ _).comp
      (continuous_fst.prodMk (continuous_snd.const_smul (c ())))
  have hmaps : Set.MapsTo (fun q : ScalarFockSpace m hm × ScalarFockSpace m hm =>
      (WithLp.toLp 2 (q.1, c () • q.2) : Pairs (ScalarFockSpace m hm)))
      ((segalOperator (massShellRestriction m hm f)).graph :
        Set (ScalarFockSpace m hm × ScalarFockSpace m hm))
      (rawGraph (freeWightman m hm).commonDomain (fieldSum (freeWightman m hm) c f) :
        Set (Pairs (ScalarFockSpace m hm))) := by
    rintro _ ⟨y, rfl⟩
    exact ⟨⟨(y : ScalarFockSpace m hm), y.property⟩, WithLp.ofLp_injective 2
      (Prod.ext rfl (fieldSum_free m hm c f ⟨(y : ScalarFockSpace m hm), y.property⟩).symm)⟩
  exact map_mem_closure hφ h hmaps

theorem generator_of_closedGraph (f : SchwartzSpace4) {a b : ScalarFockSpace m hm}
    (h : WithLp.toLp 2 (a, b) ∈ fieldGraph (freeWightman m hm) (fun _ => 1) f) :
    (a, b) ∈ ((segalUnitaryGroup (massShellRestriction m hm f)).generator.graph :
      Set (ScalarFockSpace m hm × ScalarFockSpace m hm)) := by
  rw [segalUnitaryGroup_generator, segalOperator_closure_graph]
  have hmaps : Set.MapsTo (fun p : Pairs (ScalarFockSpace m hm) => WithLp.ofLp p)
      (rawGraph (freeWightman m hm).commonDomain
        (fieldSum (freeWightman m hm) (fun _ => 1) f) : Set (Pairs (ScalarFockSpace m hm)))
      ((segalOperator (massShellRestriction m hm f)).graph :
        Set (ScalarFockSpace m hm × ScalarFockSpace m hm)) := by
    rintro _ ⟨y, rfl⟩
    exact ⟨⟨(y : ScalarFockSpace m hm), y.property⟩, Prod.ext rfl
      ((fieldSum_free m hm (fun _ => 1) f y).trans (one_smul ℂ _)).symm⟩
  exact map_mem_closure (WithLp.prod_continuous_ofLp 2 _ _) h hmaps

theorem preserves_of_commute (c : Unit → ℂ) (f : SchwartzSpace4)
    (B : ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm)
    (h : ∀ (t : ℝ) (x : ScalarFockSpace m hm),
      B (weyl m hm f t x) = weyl m hm f t (B x)) :
    ∀ p ∈ fieldGraph (freeWightman m hm) c f,
      double B p ∈ fieldGraph (freeWightman m hm) c f := by
  have hraw : Set.MapsTo (double B)
      (rawGraph (freeWightman m hm).commonDomain (fieldSum (freeWightman m hm) c f) :
        Set (Pairs (ScalarFockSpace m hm)))
      (fieldGraph (freeWightman m hm) c f : Set (Pairs (ScalarFockSpace m hm))) := by
    rintro _ ⟨x, rfl⟩
    obtain ⟨hdom, hval⟩ :=
      segalUnitaryGroup_generator_core (massShellRestriction m hm f) x.property
    obtain ⟨hB, hBv⟩ := generator_of_commute
      (segalUnitaryGroup (massShellRestriction m hm f)) B h ⟨(x : ScalarFockSpace m hm), hdom⟩
    have hmem := closedGraph_of_generator m hm c f
      (a := B (x : ScalarFockSpace m hm))
      (b := B (segalField (massShellRestriction m hm f) (x : ScalarFockSpace m hm)))
      ⟨⟨B (x : ScalarFockSpace m hm), hB⟩, Prod.ext rfl (hBv.trans (congrArg B hval))⟩
    change double B _ ∈ fieldGraph (freeWightman m hm) c f
    rw [double_toLp, fieldSum_free, map_smul]
    exact hmem
  intro p hp
  have hp' : p ∈ closure (rawGraph (freeWightman m hm).commonDomain
      (fieldSum (freeWightman m hm) c f) : Set (Pairs (ScalarFockSpace m hm))) := hp
  have hc := map_mem_closure (double B).continuous hp' hraw
  have hclosed : IsClosed (fieldGraph (freeWightman m hm) c f :
      Set (Pairs (ScalarFockSpace m hm))) := Submodule.isClosed_topologicalClosure _
  rw [hclosed.closure_eq] at hc
  exact hc

theorem free_stronglyLocal : StronglyLocal (freeWightman m hm) := by
  intro c d f g hfg A hA B hB
  have him := PauliJordan.im_massShell_inner_eq_zero_of_spacelike m hm f g hfg
  have hw : ∀ (s t : ℝ) (x : ScalarFockSpace m hm),
      weyl m hm g t (weyl m hm f s x) = weyl m hm f s (weyl m hm g t x) :=
    fun s t x => (segalUnitaryGroup_commute _ _ him s t x).symm
  have key : ∀ X ∈ entries (fieldGraph (freeWightman m hm) c f),
      ∀ (t : ℝ) (x : ScalarFockSpace m hm),
        X (weyl m hm g t x) = weyl m hm g t (X x) := by
    intro X hX t x
    have hc := (commute_entries_iff_preserves (fieldGraph (freeWightman m hm) c f)
      (weyl m hm g t)).mpr ⟨preserves_of_commute m hm c f _ (fun s y => hw s t y), by
        rw [segalUnitaryGroup_star]
        exact preserves_of_commute m hm c f _ (fun s y => hw s (-t) y)⟩ X hX
    exact congrArg (fun T : ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm => T x) hc.eq
  exact ((commute_entries_iff_preserves (fieldGraph (freeWightman m hm) d g) A).mpr
    ⟨preserves_of_commute m hm d g A (key A hA),
      preserves_of_commute m hm d g (star A) (key _ (star_mem_entries _ A hA))⟩ B hB).symm

theorem weyl_mem_localAlgebra (O : Set MinkowskiSpace) (f : SchwartzSpace4)
    (hf : Function.support f ⊆ WithLp.ofLp ⁻¹' O) (t : ℝ) :
    weyl m hm f t ∈ localAlgebra (freeWightman m hm) O := by
  have key : ∀ z ∈ StarSubalgebra.centralizer ℂ (regionGenerators (freeWightman m hm) O),
      z * weyl m hm f t = weyl m hm f t * z := by
    intro z hz
    have hp := ((mem_commutant_iff (freeWightman m hm) O z).mp hz (fun _ => 1) f hf).1
    apply ContinuousLinearMap.ext
    intro x
    refine commute_of_generator (segalUnitaryGroup (massShellRestriction m hm f)) z ?_ t x
    intro y
    have hy := closedGraph_of_generator m hm (fun _ => 1) f
      (a := (y : ScalarFockSpace m hm))
      (b := (segalUnitaryGroup (massShellRestriction m hm f)).generator.toFun y) ⟨y, rfl⟩
    have hy' : WithLp.toLp 2 ((y : ScalarFockSpace m hm),
        (segalUnitaryGroup (massShellRestriction m hm f)).generator.toFun y) ∈
          fieldGraph (freeWightman m hm) (fun _ => 1) f := by
      simpa only [one_smul] using hy
    have hzy := hp _ hy'
    rw [double_toLp] at hzy
    obtain ⟨w, hw⟩ := generator_of_closedGraph m hm f hzy
    obtain ⟨w, hwd⟩ := w
    have h1 : w = z (y : ScalarFockSpace m hm) := congrArg Prod.fst hw
    subst h1
    exact ⟨hwd, congrArg Prod.snd hw⟩
  apply (StarSubalgebra.mem_centralizer_iff ℂ).mpr
  intro z hz
  have hzc : z ∈ StarSubalgebra.centralizer ℂ (regionGenerators (freeWightman m hm) O) := hz
  exact ⟨key z hzc, key (star z) (star_mem hzc)⟩

theorem regionAlgebra_le_localAlgebra (O : Set MinkowskiSpace) :
    regionAlgebra m hm O ≤ localAlgebra (freeWightman m hm) O := by
  refine StarSubalgebra.topologicalClosure_minimal (StarAlgebra.adjoin_le ?_)
    (localAlgebra_closed (freeWightman m hm) O)
  rintro A ⟨v, ⟨f, hf, rfl⟩, t, rfl⟩
  exact weyl_mem_localAlgebra m hm O f hf t

theorem free_localAlgebra_nonscalar :
    ∃ A ∈ localAlgebra (freeWightman m hm) Set.univ,
      ∀ c : ℂ, A ≠ c • ContinuousLinearMap.id ℂ (ScalarFockSpace m hm) := by
  obtain ⟨A, hA, hc⟩ := FreeScalarLocalAlgebras.univ_has_nonscalar m hm
  exact ⟨A, regionAlgebra_le_localAlgebra m hm Set.univ hA, hc⟩

theorem free_fieldHKTheory_clustering :
    HasCommutationClustering
        (fieldHKTheory (freeWightman m hm) (free_stronglyLocal m hm)) (2 * Real.pi * m) ∧
      HKCollarClustering.HasCollarClustering
        (fieldHKTheory (freeWightman m hm) (free_stronglyLocal m hm)) (2 * Real.pi * m) :=
  ⟨(fieldRealization _ (free_stronglyLocal m hm)).hasCommutationClustering
      (freeWightman_hasMassGap m hm) (freeWightman_nondegenerate m hm),
    (fieldRealization _ (free_stronglyLocal m hm)).hasCollarClustering
      (freeWightman_hasMassGap m hm) (freeWightman_nondegenerate m hm)⟩

theorem free_fieldHKTheory_not_hasMassGap (Δ : ℝ) :
    ¬ (fieldHKTheory (freeWightman m hm) (free_stronglyLocal m hm)).hasMassGap Δ := by
  rintro ⟨hΔ, C, hC, hb⟩
  apply (free_realized_collar_but_not_hasMassGap m hm).2.2.2.2 Δ
  refine ⟨hΔ, C, hC, fun O₁ O₂ (a₁ : regionAlgebra m hm O₁) (a₂ : regionAlgebra m hm O₂)
    hl d hd hs => ?_⟩
  exact hb O₁ O₂
    (⟨a₁, regionAlgebra_le_localAlgebra m hm O₁ a₁.property⟩ :
      localAlgebra (freeWightman m hm) O₁)
    (⟨a₂, regionAlgebra_le_localAlgebra m hm O₂ a₂.property⟩ :
      localAlgebra (freeWightman m hm) O₂) hl d hd hs

theorem literal_gap_transfer_false_for_field_net :
    ¬ ∀ (qft : WightmanTheory Unit (ScalarFockSpace m hm)) (hloc : StronglyLocal qft) (Δ : ℝ),
      qft.hasMassGap Δ → ZeroEnergyNondegenerate qft → (fieldHKTheory qft hloc).hasMassGap Δ :=
  fun h => free_fieldHKTheory_not_hasMassGap m hm (2 * Real.pi * m)
    (h _ (free_stronglyLocal m hm) _ (freeWightman_hasMassGap m hm)
      (freeWightman_nondegenerate m hm))

end PhysProof.WightmanStrongLocalNet

assert_no_sorry PhysProof.WightmanStrongLocalNet.free_stronglyLocal
assert_no_sorry PhysProof.WightmanStrongLocalNet.literal_gap_transfer_false_for_field_net
assert_pure_kernel PhysProof.WightmanStrongLocalNet.commute_of_generator
assert_pure_kernel PhysProof.WightmanStrongLocalNet.free_stronglyLocal
assert_pure_kernel PhysProof.WightmanStrongLocalNet.regionAlgebra_le_localAlgebra
assert_pure_kernel PhysProof.WightmanStrongLocalNet.free_localAlgebra_nonscalar
assert_pure_kernel PhysProof.WightmanStrongLocalNet.free_fieldHKTheory_clustering
assert_pure_kernel PhysProof.WightmanStrongLocalNet.free_fieldHKTheory_not_hasMassGap
assert_pure_kernel PhysProof.WightmanStrongLocalNet.literal_gap_transfer_false_for_field_net
