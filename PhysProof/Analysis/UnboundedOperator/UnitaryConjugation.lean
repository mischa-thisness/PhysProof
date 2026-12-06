import PhysProof.Analysis.UnboundedOperator.Basic
import PhysProof.Analysis.UnboundedOperator.Adjoint
import PhysProof.Analysis.UnboundedOperator.Spectrum

/-! Unitary conjugation and spectral transport (UnitaryConjugation) — Defines conjugation eTe⁻¹ of an UnboundedOperator by a linear isometry equivalence and proves every spectral. -/

namespace PhysProof

namespace UnboundedOperator

open scoped InnerProductSpace ComplexConjugate

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

def conjugate (e : H ≃ₗᵢ[ℂ] K) (T : UnboundedOperator H) : UnboundedOperator K where
  domain := T.domain.comap (e.symm.toLinearEquiv : K →ₗ[ℂ] H)
  domain_dense := by
    have himg : ((T.domain.comap (e.symm.toLinearEquiv : K →ₗ[ℂ] H)) : Set K)
        = (e : H → K) '' (T.domain : Set H) := by
      ext y
      constructor
      · intro hy
        exact ⟨e.symm y, hy, e.apply_symm_apply y⟩
      · rintro ⟨x, hx, rfl⟩
        change e.symm (e x) ∈ T.domain
        rwa [e.symm_apply_apply]
    change Dense ((T.domain.comap (e.symm.toLinearEquiv : K →ₗ[ℂ] H)) : Set K)
    rw [himg]
    exact e.surjective.denseRange.dense_image e.continuous T.domain_dense
  toFun :=
    { toFun := fun x => e (T.toFun ⟨e.symm ↑x, x.2⟩)
      map_add' := by
        intro x y
        have hsub : (⟨e.symm ↑(x + y), (x + y).2⟩ : T.domain)
            = ⟨e.symm ↑x, x.2⟩ + ⟨e.symm ↑y, y.2⟩ :=
          Subtype.ext (map_add e.symm (↑x : K) (↑y : K))
        rw [hsub, map_add, map_add]
      map_smul' := by
        intro c x
        have hsub : (⟨e.symm ↑(c • x), (c • x).2⟩ : T.domain)
            = c • (⟨e.symm ↑x, x.2⟩ : T.domain) :=
          Subtype.ext (map_smul e.symm c (↑x : K))
        rw [hsub, map_smul, map_smul]
        rfl }

variable (e : H ≃ₗᵢ[ℂ] K) (T : UnboundedOperator H)

lemma mem_conjugate_domain {y : K} :
    y ∈ (conjugate e T).domain ↔ e.symm y ∈ T.domain := Iff.rfl

def conjugateMk (x : T.domain) : (conjugate e T).domain :=
  ⟨e ↑x, by change e.symm (e ↑x) ∈ T.domain; rw [e.symm_apply_apply]; exact x.2⟩

@[simp] lemma conjugateMk_coe (x : T.domain) :
    ((conjugateMk e T x : (conjugate e T).domain) : K) = e ↑x := rfl

lemma conjugateMk_surjective : Function.Surjective (conjugateMk e T) := by
  rintro ⟨y, hy⟩
  exact ⟨⟨e.symm y, hy⟩, Subtype.ext (e.apply_symm_apply y)⟩

@[simp] lemma conjugate_apply (x : (conjugate e T).domain) :
    (conjugate e T).toFun x = e (T.toFun ⟨e.symm ↑x, x.2⟩) := rfl

lemma conjugate_apply_mk (x : T.domain) :
    (conjugate e T).toFun (conjugateMk e T x) = e (T.toFun x) :=
  congrArg e (congrArg T.toFun (Subtype.ext (e.symm_apply_apply (↑x : H))))

lemma conjugate_graph :
    ((conjugate e T).graph : Set (K × K))
      = (fun p : H × H => ((e p.1 : K), (e p.2 : K))) '' (T.graph : Set (H × H)) := by
  ext p
  constructor
  · rintro ⟨x, rfl⟩
    refine ⟨(e.symm ↑x, T.toFun ⟨e.symm ↑x, x.2⟩), ⟨⟨e.symm ↑x, x.2⟩, rfl⟩, ?_⟩
    change ((e (e.symm ↑x) : K), (e (T.toFun ⟨e.symm ↑x, x.2⟩) : K))
        = ((↑x : K), (conjugate e T).toFun x)
    rw [e.apply_symm_apply]
    rfl
  · rintro ⟨q, ⟨y, rfl⟩, rfl⟩
    exact ⟨conjugateMk e T y, Prod.ext rfl (conjugate_apply_mk e T y)⟩

lemma conjugate_conjugate_symm : conjugate e.symm (conjugate e T) = T := by
  apply UnboundedOperator.ext
  rw [conjugate_graph, conjugate_graph, ← Set.image_comp]
  have hcomp : ((fun p : K × K => ((e.symm p.1 : H), (e.symm p.2 : H)))
      ∘ (fun p : H × H => ((e p.1 : K), (e p.2 : K)))) = id := by
    funext p
    change ((e.symm (e p.1) : H), (e.symm (e p.2) : H)) = p
    rw [e.symm_apply_apply, e.symm_apply_apply]
  rw [hcomp, Set.image_id]

lemma conjugate_shiftByScalar (z : ℂ) (x : (conjugate e T).domain) :
    (conjugate e T).shiftByScalar z x = e (T.shiftByScalar z ⟨e.symm ↑x, x.2⟩) := by
  change (conjugate e T).toFun x - z • (↑x : K)
      = e (T.toFun ⟨e.symm ↑x, x.2⟩ - z • (e.symm ↑x))
  rw [map_sub, LinearIsometryEquiv.map_smul, e.apply_symm_apply, conjugate_apply]

lemma conjugate_shiftByScalar_mk (z : ℂ) (x : T.domain) :
    (conjugate e T).shiftByScalar z (conjugateMk e T x) = e (T.shiftByScalar z x) := by
  rw [conjugate_shiftByScalar]
  exact congrArg e (congrArg (T.shiftByScalar z) (Subtype.ext (e.symm_apply_apply (↑x : H))))

theorem conjugate_pointSpectrum :
    (conjugate e T).pointSpectrum = T.pointSpectrum := by
  ext z
  constructor
  · rintro ⟨x, hx0, hshift⟩
    refine ⟨⟨e.symm ↑x, x.2⟩, ?_, ?_⟩
    · intro h0
      apply hx0
      have hval : e.symm (↑x : K) = 0 := congrArg Subtype.val h0
      have hzero : (↑x : K) = 0 := by
        rw [← e.apply_symm_apply (↑x : K), hval, map_zero]
      exact Subtype.ext hzero
    · have htrans := conjugate_shiftByScalar e T z x
      rw [hshift] at htrans
      exact e.injective (htrans.symm.trans (map_zero e).symm)
  · rintro ⟨x, hx0, hshift⟩
    refine ⟨conjugateMk e T x, ?_, ?_⟩
    · intro h0
      apply hx0
      apply Subtype.ext
      have hval : e (↑x : H) = 0 := congrArg Subtype.val h0
      have := congrArg e.symm hval
      rwa [e.symm_apply_apply, map_zero] at this
    · rw [conjugate_shiftByScalar_mk, hshift, map_zero]

lemma resolventSet_subset_conjugate :
    T.resolventSet ⊆ (conjugate e T).resolventSet := by
  rintro z ⟨⟨hinj, hsurj⟩, R, hR⟩
  refine ⟨⟨?_, ?_⟩, ?_⟩
  ·
    intro x₁ x₂ h12
    rw [conjugate_shiftByScalar, conjugate_shiftByScalar] at h12
    have h := hinj (e.injective h12)
    have hval : e.symm (↑x₁ : K) = e.symm ↑x₂ := congrArg Subtype.val h
    exact Subtype.ext (e.symm.injective hval)
  ·
    intro y
    obtain ⟨x, hx⟩ := hsurj (e.symm y)
    refine ⟨conjugateMk e T x, ?_⟩
    rw [conjugate_shiftByScalar_mk, hx, e.apply_symm_apply]
  ·
    refine ⟨((e.toContinuousLinearEquiv : H →L[ℂ] K).comp
      (R.comp ((e.symm.toContinuousLinearEquiv : K →L[ℂ] H)))), fun y => ?_⟩
    obtain ⟨x, hx1, hx2⟩ := hR (e.symm y)
    refine ⟨conjugateMk e T x, ?_, ?_⟩
    · rw [conjugate_shiftByScalar_mk, hx1, e.apply_symm_apply]
    · change e.toContinuousLinearEquiv (R (e.symm.toContinuousLinearEquiv y))
        = ((conjugateMk e T x : (conjugate e T).domain) : K)
      rw [conjugateMk_coe]
      change e.toContinuousLinearEquiv (R (e.symm y)) = e ↑x
      rw [hx2]
      rfl

theorem conjugate_resolventSet :
    (conjugate e T).resolventSet = T.resolventSet := by
  apply Set.Subset.antisymm
  · intro z hz
    have h := resolventSet_subset_conjugate e.symm (conjugate e T) hz
    rwa [conjugate_conjugate_symm] at h
  · exact resolventSet_subset_conjugate e T

theorem conjugate_spectrum :
    (conjugate e T).spectrum = T.spectrum := by
  rw [spectrum, spectrum, conjugate_resolventSet]

lemma conjugate_range_shiftByScalar (z : ℂ) :
    Set.range ((conjugate e T).shiftByScalar z)
      = (e : H → K) '' Set.range (T.shiftByScalar z) := by
  ext y
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨T.shiftByScalar z ⟨e.symm ↑x, x.2⟩, ⟨_, rfl⟩,
      (conjugate_shiftByScalar e T z x).symm⟩
  · rintro ⟨w, ⟨x, rfl⟩, rfl⟩
    exact ⟨conjugateMk e T x, conjugate_shiftByScalar_mk e T z x⟩

omit T [CompleteSpace H] [CompleteSpace K] in
lemma dense_image_iff {s : Set H} :
    Dense ((e : H → K) '' s) ↔ Dense s := by
  constructor
  · intro h
    have himg : (e.symm : K → H) '' ((e : H → K) '' s) = s := by
      rw [← Set.image_comp]
      have hcomp : ((e.symm : K → H) ∘ (e : H → K)) = id :=
        funext fun x => e.symm_apply_apply x
      rw [hcomp, Set.image_id]
    rw [← himg]
    exact e.symm.surjective.denseRange.dense_image e.symm.continuous h
  · exact fun h => e.surjective.denseRange.dense_image e.continuous h

lemma conjugate_dense_range_shiftByScalar_iff (z : ℂ) :
    Dense (Set.range ((conjugate e T).shiftByScalar z))
      ↔ Dense (Set.range (T.shiftByScalar z)) := by
  rw [conjugate_range_shiftByScalar, dense_image_iff]

lemma conjugate_surjective_shiftByScalar_iff (z : ℂ) :
    Function.Surjective ((conjugate e T).shiftByScalar z)
      ↔ Function.Surjective (T.shiftByScalar z) := by
  constructor
  · intro hs y
    obtain ⟨x, hx⟩ := hs (e y)
    refine ⟨⟨e.symm ↑x, x.2⟩, ?_⟩
    have htrans := conjugate_shiftByScalar e T z x
    rw [hx] at htrans
    exact (e.injective htrans).symm
  · intro hs y
    obtain ⟨x, hx⟩ := hs (e.symm y)
    refine ⟨conjugateMk e T x, ?_⟩
    rw [conjugate_shiftByScalar_mk, hx, e.apply_symm_apply]

theorem conjugate_continuousSpectrum :
    (conjugate e T).continuousSpectrum = T.continuousSpectrum := by
  ext z
  simp only [continuousSpectrum, Set.mem_setOf_eq, conjugate_pointSpectrum,
    conjugate_dense_range_shiftByScalar_iff, conjugate_surjective_shiftByScalar_iff]

theorem conjugate_residualSpectrum :
    (conjugate e T).residualSpectrum = T.residualSpectrum := by
  ext z
  simp only [residualSpectrum, Set.mem_setOf_eq, conjugate_pointSpectrum,
    conjugate_dense_range_shiftByScalar_iff]

theorem conjugate_isClosed_iff :
    (conjugate e T).IsClosed ↔ T.IsClosed := by
  rw [UnboundedOperator.IsClosed, UnboundedOperator.IsClosed, conjugate_graph]
  have hmap : (fun p : H × H => ((e p.1 : K), (e p.2 : K)))
      = ⇑(e.toHomeomorph.prodCongr e.toHomeomorph) := by
    funext p
    cases p
    rfl
  rw [hmap]
  exact Homeomorph.isClosed_image _

lemma conjugate_isSymmetric (hsym : T.IsSymmetric) :
    (conjugate e T).IsSymmetric := by
  intro x y
  rw [conjugate_apply, conjugate_apply]
  calc @inner ℂ K _ (e (T.toFun ⟨e.symm ↑x, x.2⟩)) (↑y : K)
      = @inner ℂ K _ (e (T.toFun ⟨e.symm ↑x, x.2⟩)) (e (e.symm ↑y)) := by
        rw [e.apply_symm_apply]
    _ = @inner ℂ H _ (T.toFun ⟨e.symm ↑x, x.2⟩) (e.symm ↑y) := e.inner_map_map _ _
    _ = @inner ℂ H _ (e.symm ↑x) (T.toFun ⟨e.symm ↑y, y.2⟩) :=
        hsym ⟨e.symm ↑x, x.2⟩ ⟨e.symm ↑y, y.2⟩
    _ = @inner ℂ K _ (e (e.symm ↑x)) (e (T.toFun ⟨e.symm ↑y, y.2⟩)) :=
        (e.inner_map_map _ _).symm
    _ = @inner ℂ K _ (↑x : K) (e (T.toFun ⟨e.symm ↑y, y.2⟩)) := by
        rw [e.apply_symm_apply]

lemma conjugate_mem_adjointDomain_iff {y : K} :
    y ∈ (conjugate e T).adjointDomain ↔ e.symm y ∈ T.adjointDomain := by
  constructor
  · rintro ⟨z, hz⟩
    refine ⟨e.symm z, fun x => ?_⟩
    have h := hz (conjugateMk e T x)
    rw [conjugate_apply_mk] at h
    calc @inner ℂ H _ (e.symm y) (T.toFun x)
        = @inner ℂ K _ (e (e.symm y)) (e (T.toFun x)) := (e.inner_map_map _ _).symm
      _ = @inner ℂ K _ y (e (T.toFun x)) := by rw [e.apply_symm_apply]
      _ = @inner ℂ K _ z ((conjugateMk e T x : (conjugate e T).domain) : K) := h
      _ = @inner ℂ K _ (e (e.symm z)) (e ↑x) := by rw [e.apply_symm_apply, conjugateMk_coe]
      _ = @inner ℂ H _ (e.symm z) (↑x : H) := e.inner_map_map _ _
  · rintro ⟨z, hz⟩
    refine ⟨e z, fun x => ?_⟩
    rw [conjugate_apply]
    calc @inner ℂ K _ y (e (T.toFun ⟨e.symm ↑x, x.2⟩))
        = @inner ℂ K _ (e (e.symm y)) (e (T.toFun ⟨e.symm ↑x, x.2⟩)) := by
          rw [e.apply_symm_apply]
      _ = @inner ℂ H _ (e.symm y) (T.toFun ⟨e.symm ↑x, x.2⟩) := e.inner_map_map _ _
      _ = @inner ℂ H _ z (e.symm ↑x) := hz ⟨e.symm ↑x, x.2⟩
      _ = @inner ℂ K _ (e z) (e (e.symm ↑x)) := (e.inner_map_map _ _).symm
      _ = @inner ℂ K _ (e z) (↑x : K) := by rw [e.apply_symm_apply]

theorem conjugate_isSelfAdjoint (hsa : T.IsSelfAdjoint) :
    (conjugate e T).IsSelfAdjoint := by
  refine ⟨?_, ?_⟩
  ·
    ext y
    simp only [SetLike.mem_coe]
    rw [mem_conjugate_domain, conjugate_mem_adjointDomain_iff]
    have hdom := Set.ext_iff.mp hsa.1 (e.symm y)
    simp only [SetLike.mem_coe] at hdom
    exact hdom
  ·
    intro x hmem
    apply (conjugate e T).domain_dense.eq_of_inner_left ℂ
    intro v hv
    have hspec := (⟨↑x, hmem⟩ : (conjugate e T).adjointDomain).property.choose_spec
      (⟨v, hv⟩ : (conjugate e T).domain)
    rw [← hspec]
    exact (conjugate_isSymmetric e T hsa.isSymmetric x ⟨v, hv⟩).symm

end UnboundedOperator

end PhysProof

namespace PhysProof
assert_no_sorry UnboundedOperator.conjugate
assert_no_sorry UnboundedOperator.conjugate_graph
assert_no_sorry UnboundedOperator.conjugate_conjugate_symm
assert_no_sorry UnboundedOperator.conjugate_pointSpectrum
assert_no_sorry UnboundedOperator.resolventSet_subset_conjugate
assert_no_sorry UnboundedOperator.conjugate_resolventSet
assert_no_sorry UnboundedOperator.conjugate_spectrum
assert_no_sorry UnboundedOperator.conjugate_continuousSpectrum
assert_no_sorry UnboundedOperator.conjugate_residualSpectrum
assert_no_sorry UnboundedOperator.conjugate_isClosed_iff
assert_no_sorry UnboundedOperator.conjugate_isSymmetric
assert_no_sorry UnboundedOperator.conjugate_mem_adjointDomain_iff
assert_no_sorry UnboundedOperator.conjugate_isSelfAdjoint
end PhysProof
