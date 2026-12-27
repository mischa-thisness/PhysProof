import PhysProof.Linter
import PhysProof.Util.AssertPureKernel
import Mathlib.Util.AssertNoSorry
import PhysProof.Physics.QFT.HKClustering.WightmanStrongLocalNet
import PhysProof.Physics.QFT.HKClustering.FreeRealizedNotHasMassGap

/-! Wightman Strong Local Free — For m > 0 the free scalar is `StronglyLocal`, so its field-generated net exists, with collar clustering at rate 2πm. It fails `HKTheory.hasMassGap`, needing one constant for all regions. Free field only. -/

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
    rw [← hv, G.neg_apply_cancel]
  have hall : B.comp (G.U t).toClm = (G.U t).toClm.comp B := by
    apply ContinuousLinearMap.ext_on (s := (G.generator.domain : Set H))
    · rw [Submodule.span_eq]
      exact G.generator.domain_dense
    · exact hcore
  exact congrArg (fun T : H →L[ℂ] H => T x) hall

end Stone

section Segal

variable {h : Type*} [NormedAddCommGroup h] [InnerProductSpace ℂ h] [CompleteSpace h]

theorem closedGraph_of_generator (v : h) (T : finiteParticle h →ₗ[ℂ] BoseFockSpace h) (c : ℂ)
    (hT : ∀ x : finiteParticle h, T x = c • segalField v (x : BoseFockSpace h))
    {a b : BoseFockSpace h}
    (hab : (a, b) ∈ ((segalUnitaryGroup v).generator.graph :
      Set (BoseFockSpace h × BoseFockSpace h))) :
    WithLp.toLp 2 (a, c • b) ∈ closedGraph (finiteParticle h) T := by
  rw [segalUnitaryGroup_generator, segalOperator_closure_graph] at hab
  have hφ : Continuous (fun q : BoseFockSpace h × BoseFockSpace h =>
      (WithLp.toLp 2 (q.1, c • q.2) : Pairs (BoseFockSpace h))) :=
    (WithLp.prod_continuous_toLp 2 _ _).comp
      (continuous_fst.prodMk (continuous_snd.const_smul c))
  have hmaps : Set.MapsTo (fun q : BoseFockSpace h × BoseFockSpace h =>
      (WithLp.toLp 2 (q.1, c • q.2) : Pairs (BoseFockSpace h)))
      ((segalOperator v).graph : Set (BoseFockSpace h × BoseFockSpace h))
      (rawGraph (finiteParticle h) T : Set (Pairs (BoseFockSpace h))) := by
    rintro _ ⟨y, rfl⟩
    exact ⟨⟨(y : BoseFockSpace h), y.property⟩, WithLp.ofLp_injective 2
      (Prod.ext rfl (hT ⟨(y : BoseFockSpace h), y.property⟩).symm)⟩
  have hres := map_mem_closure hφ hab hmaps
  exact hres

theorem generator_of_closedGraph (v : h) (T : finiteParticle h →ₗ[ℂ] BoseFockSpace h)
    (hT : ∀ x : finiteParticle h, T x = segalField v (x : BoseFockSpace h))
    {a b : BoseFockSpace h}
    (hab : WithLp.toLp 2 (a, b) ∈ closedGraph (finiteParticle h) T) :
    (a, b) ∈ ((segalUnitaryGroup v).generator.graph :
      Set (BoseFockSpace h × BoseFockSpace h)) := by
  rw [segalUnitaryGroup_generator, segalOperator_closure_graph]
  have hmaps : Set.MapsTo (fun p : Pairs (BoseFockSpace h) => WithLp.ofLp p)
      (rawGraph (finiteParticle h) T : Set (Pairs (BoseFockSpace h)))
      ((segalOperator v).graph : Set (BoseFockSpace h × BoseFockSpace h)) := by
    rintro _ ⟨y, rfl⟩
    exact ⟨⟨(y : BoseFockSpace h), y.property⟩, Prod.ext rfl (hT y).symm⟩
  have hcont : Continuous (fun p : Pairs (BoseFockSpace h) => WithLp.ofLp p) :=
    WithLp.prod_continuous_ofLp 2 _ _
  have hres := map_mem_closure hcont hab hmaps
  exact hres

theorem preserves_of_commute (v : h) (T : finiteParticle h →ₗ[ℂ] BoseFockSpace h) (c : ℂ)
    (hT : ∀ x : finiteParticle h, T x = c • segalField v (x : BoseFockSpace h))
    (B : BoseFockSpace h →L[ℂ] BoseFockSpace h)
    (hB : ∀ (t : ℝ) (x : BoseFockSpace h),
      B (((segalUnitaryGroup v).U t).toClm x) = ((segalUnitaryGroup v).U t).toClm (B x)) :
    ∀ p ∈ closedGraph (finiteParticle h) T, double B p ∈ closedGraph (finiteParticle h) T := by
  have hraw : Set.MapsTo (double B)
      (rawGraph (finiteParticle h) T : Set (Pairs (BoseFockSpace h)))
      (closedGraph (finiteParticle h) T : Set (Pairs (BoseFockSpace h))) := by
    rintro _ ⟨x, rfl⟩
    obtain ⟨hdom, hval⟩ := segalUnitaryGroup_generator_core v x.property
    obtain ⟨hd, hBv⟩ := generator_of_commute (segalUnitaryGroup v) B hB
      ⟨(x : BoseFockSpace h), hdom⟩
    have hmem := closedGraph_of_generator v T c hT
      (a := B (x : BoseFockSpace h)) (b := B (segalField v (x : BoseFockSpace h)))
      ⟨⟨B (x : BoseFockSpace h), hd⟩, Prod.ext rfl (hBv.trans (congrArg B hval))⟩
    change double B _ ∈ closedGraph (finiteParticle h) T
    rw [double_toLp, hT, map_smul]
    exact hmem
  intro p hp
  have hp' : p ∈ closure (rawGraph (finiteParticle h) T : Set (Pairs (BoseFockSpace h))) := hp
  have hc := map_mem_closure (double B).continuous hp' hraw
  have hclosed : IsClosed (closedGraph (finiteParticle h) T : Set (Pairs (BoseFockSpace h))) :=
    Submodule.isClosed_topologicalClosure _
  rw [hclosed.closure_eq] at hc
  exact hc

theorem segal_entries_commute (v w : h) (him : (inner ℂ v w : ℂ).im = 0)
    (T S : finiteParticle h →ₗ[ℂ] BoseFockSpace h) (c d : ℂ)
    (hT : ∀ x : finiteParticle h, T x = c • segalField v (x : BoseFockSpace h))
    (hS : ∀ x : finiteParticle h, S x = d • segalField w (x : BoseFockSpace h)) :
    ∀ A ∈ entries (closedGraph (finiteParticle h) T),
      ∀ B ∈ entries (closedGraph (finiteParticle h) S), Commute A B := by
  intro A hA B hB
  have hw : ∀ (s t : ℝ) (x : BoseFockSpace h),
      ((segalUnitaryGroup w).U t).toClm (((segalUnitaryGroup v).U s).toClm x) =
        ((segalUnitaryGroup v).U s).toClm (((segalUnitaryGroup w).U t).toClm x) :=
    fun s t x => (segalUnitaryGroup_commute v w him s t x).symm
  have key : ∀ X ∈ entries (closedGraph (finiteParticle h) T),
      ∀ (t : ℝ) (x : BoseFockSpace h),
        X (((segalUnitaryGroup w).U t).toClm x) = ((segalUnitaryGroup w).U t).toClm (X x) := by
    intro X hX t x
    have h1 := preserves_of_commute v T c hT ((segalUnitaryGroup w).U t).toClm
      (fun s y => hw s t y)
    have h2 := preserves_of_commute v T c hT ((segalUnitaryGroup w).U (-t)).toClm
      (fun s y => hw s (-t) y)
    rw [← segalUnitaryGroup_star] at h2
    have hc := (commute_entries_iff_preserves (closedGraph (finiteParticle h) T)
      ((segalUnitaryGroup w).U t).toClm).mpr ⟨h1, h2⟩ X hX
    exact congrArg (fun R : BoseFockSpace h →L[ℂ] BoseFockSpace h => R x) hc.eq
  exact ((commute_entries_iff_preserves (closedGraph (finiteParticle h) S) A).mpr
    ⟨preserves_of_commute w S d hS A (key A hA),
      preserves_of_commute w S d hS (star A) (key _ (star_mem_entries _ A hA))⟩ B hB).symm

theorem commute_of_preserves (v : h) (T : finiteParticle h →ₗ[ℂ] BoseFockSpace h)
    (hT : ∀ x : finiteParticle h, T x = segalField v (x : BoseFockSpace h))
    (z : BoseFockSpace h →L[ℂ] BoseFockSpace h)
    (hz : ∀ p ∈ closedGraph (finiteParticle h) T, double z p ∈ closedGraph (finiteParticle h) T)
    (t : ℝ) (x : BoseFockSpace h) :
    z (((segalUnitaryGroup v).U t).toClm x) = ((segalUnitaryGroup v).U t).toClm (z x) := by
  refine commute_of_generator (segalUnitaryGroup v) z ?_ t x
  intro y
  have hy := closedGraph_of_generator v T 1 (fun x => (hT x).trans (one_smul ℂ _).symm)
    (a := (y : BoseFockSpace h)) (b := (segalUnitaryGroup v).generator.toFun y) ⟨y, rfl⟩
  rw [one_smul] at hy
  have hzy := hz _ hy
  rw [double_toLp] at hzy
  obtain ⟨⟨w, hwd⟩, hw⟩ := generator_of_closedGraph v T hT hzy
  have h1 : w = z (y : BoseFockSpace h) := congrArg Prod.fst hw
  subst h1
  exact ⟨hwd, congrArg Prod.snd hw⟩

end Segal

variable (m : ℝ) (hm : 0 < m)

theorem fieldSum_free (c : Unit → ℂ) (f : SchwartzSpace4)
    (x : (freeWightman m hm).commonDomain) :
    fieldSum (freeWightman m hm) c f x =
      c () • segalField (massShellRestriction m hm f) (x : ScalarFockSpace m hm) := by
  change ∑ α : Unit, c α • segalFieldFn m hm f (x : ScalarFockSpace m hm) = _
  rw [Fintype.sum_unique]
  rfl

theorem free_stronglyLocal : StronglyLocal (freeWightman m hm) := by
  intro c d f g hfg A hA B hB
  have him := PauliJordan.im_massShell_inner_eq_zero_of_spacelike m hm f g hfg
  exact segal_entries_commute (massShellRestriction m hm f) (massShellRestriction m hm g) him
    (fieldSum (freeWightman m hm) c f) (fieldSum (freeWightman m hm) d g) (c ()) (d ())
    (fieldSum_free m hm c f) (fieldSum_free m hm d g) A hA B hB

def freeUnitary (f : SchwartzSpace4) (t : ℝ) :
    ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm :=
  ((segalUnitaryGroup (massShellRestriction m hm f)).U t).toClm

theorem segalUnitary_mem_localAlgebra (O : Set MinkowskiSpace) (f : SchwartzSpace4)
    (hf : Function.support f ⊆ WithLp.ofLp ⁻¹' O) (t : ℝ) :
    freeUnitary m hm f t ∈ localAlgebra (freeWightman m hm) O := by
  have key : ∀ z ∈ StarSubalgebra.centralizer ℂ (regionGenerators (freeWightman m hm) O),
      ∀ x : ScalarFockSpace m hm,
        z (freeUnitary m hm f t x) = freeUnitary m hm f t (z x) := by
    intro z hz
    have hp := ((mem_commutant_iff (freeWightman m hm) O z).mp hz (fun _ => 1) f hf).1
    exact commute_of_preserves (massShellRestriction m hm f)
      (fieldSum (freeWightman m hm) (fun _ => 1) f)
      (fun x => (fieldSum_free m hm (fun _ => 1) f x).trans (one_smul ℂ _)) z hp t
  apply (StarSubalgebra.mem_centralizer_iff ℂ).mpr
  intro z hz
  have hzc : z ∈ StarSubalgebra.centralizer ℂ (regionGenerators (freeWightman m hm) O) := hz
  exact ⟨ContinuousLinearMap.ext (key z hzc), ContinuousLinearMap.ext (key (star z) (star_mem hzc))⟩

theorem regionAlgebra_le_localAlgebra (O : Set MinkowskiSpace) :
    regionAlgebra m hm O ≤ localAlgebra (freeWightman m hm) O := by
  refine StarSubalgebra.topologicalClosure_minimal (StarAlgebra.adjoin_le ?_)
    (localAlgebra_closed (freeWightman m hm) O)
  rintro A ⟨v, ⟨f, hf, rfl⟩, t, rfl⟩
  exact segalUnitary_mem_localAlgebra m hm O f hf t

theorem free_localAlgebra_nonscalar {O : Set MinkowskiSpace}
    (hO : FreeScalarCompactLocalMode.box ⊆ O) :
    ∃ A ∈ localAlgebra (freeWightman m hm) O,
      ∀ c : ℂ, A ≠ c • ContinuousLinearMap.id ℂ (ScalarFockSpace m hm) := by
  obtain ⟨A, _, _, hc⟩ := FreeScalarCompactLocalMode.local_observable_control m hm
  exact ⟨A, isotony (freeWightman m hm) hO
    (regionAlgebra_le_localAlgebra m hm _ A.property), hc⟩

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
