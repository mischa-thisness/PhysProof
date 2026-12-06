import PhysProof.Analysis.UnboundedOperator.Basic
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Util.AssertNoSorry

/-! Adjoint & Self-Adjoint — Self-adjointness ensures real eigenvalues and spectral decomposition; symmetric ≠ self-adjoint for unbounded ops. -/

noncomputable section

namespace PhysProof

open InnerProductSpace ComplexConjugate

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

namespace UnboundedOperator

variable (T : UnboundedOperator H)

def adjointDomain : Submodule ℂ H where
  carrier := { y : H | ∃ (z : H), ∀ (x : T.domain),
    @inner ℂ H _ y (T.toFun x) = @inner ℂ H _ z (↑x) }
  add_mem' := by
    intro a b ha hb
    obtain ⟨za, hza⟩ := ha
    obtain ⟨zb, hzb⟩ := hb
    exact ⟨za + zb, fun x => by
      simp only [inner_add_left]
      rw [hza x, hzb x]⟩
  zero_mem' := ⟨0, fun x => by simp [inner_zero_left]⟩
  smul_mem' := by
    intro c y hy
    obtain ⟨z, hz⟩ := hy
    exact ⟨c • z, fun x => by
      simp only [inner_smul_left]
      rw [hz x]⟩

def adjoint (hclosable : T.IsClosable) : UnboundedOperator H where
  domain := T.adjointDomain
  domain_dense := by
    rw [dense_iff_closure_eq]
    have horth : T.adjointDomainᗮ = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro y hy
      apply hclosable y
      set G : Submodule ℂ (WithLp 2 (H × H)) :=
        T.graph.map (WithLp.linearEquiv 2 ℂ (H × H)).symm.toLinearMap with hG_def
      have hset : (T.graph : Set (H × H)) =
          (WithLp.homeomorphProd 2 H H) '' (G : Set (WithLp 2 (H × H))) := by
        ext p; constructor
        · intro ⟨x, hx⟩
          exact ⟨WithLp.toLp 2 (↑x, T.toFun x),
            Submodule.mem_map_of_mem (⟨x, rfl⟩ : (↑x, T.toFun x) ∈ T.graph),
            by simp [WithLp.homeomorphProd, ← hx]⟩
        · rintro ⟨w, hw, rfl⟩
          obtain ⟨q, hq, rfl⟩ := Submodule.mem_map.mp hw
          obtain ⟨x, hx⟩ := hq
          exact ⟨x, by simp [WithLp.homeomorphProd, ← hx]⟩
      rw [hset, ← (WithLp.homeomorphProd 2 H H).image_closure]
      refine ⟨WithLp.toLp 2 ((0 : H), y), ?_, rfl⟩
      rw [← Submodule.topologicalClosure_coe, ← Submodule.orthogonal_orthogonal_eq_closure,
        SetLike.mem_coe, Submodule.mem_orthogonal]
      intro w hw
      have hw_adj : w.snd ∈ T.adjointDomain := by
        refine ⟨-w.fst, fun x => ?_⟩
        have hmemG : WithLp.toLp 2 ((↑x : H), T.toFun x) ∈ G :=
          Submodule.mem_map_of_mem (⟨x, rfl⟩ : (↑x, T.toFun x) ∈ T.graph)
        have h := hw _ hmemG
        simp only [WithLp.prod_inner_apply, WithLp.ofLp_fst, WithLp.ofLp_snd] at h
        have hc := congr_arg (starRingEnd ℂ) h
        simp only [map_add, inner_conj_symm, map_zero] at hc
        rw [inner_neg_left]
        linear_combination hc
      simp only [WithLp.prod_inner_apply, WithLp.ofLp_fst, WithLp.ofLp_snd,
        inner_zero_right, zero_add]
      exact (Submodule.mem_orthogonal _ y |>.mp hy) w.snd hw_adj
    haveI : CompleteSpace T.adjointDomain.topologicalClosure :=
      isClosed_closure.completeSpace_coe
    have hcl_top : T.adjointDomain.topologicalClosure = ⊤ :=
      Submodule.orthogonal_eq_bot_iff.mp
        (by rw [Submodule.orthogonal_closure]; exact horth)
    have h := SetLike.ext'_iff.mp hcl_top
    simp only [Submodule.topologicalClosure_coe, Submodule.top_coe] at h
    exact h
  toFun :=
    { toFun := fun y => y.property.choose
      map_add' := by
        intro a b
        apply T.domain_dense.eq_of_inner_left ℂ
        intro v hv
        have hab := (a + b).property.choose_spec (⟨v, hv⟩ : T.domain)
        have ha := a.property.choose_spec (⟨v, hv⟩ : T.domain)
        have hb := b.property.choose_spec (⟨v, hv⟩ : T.domain)
        rw [inner_add_left, ← ha, ← hb, ← inner_add_left]
        exact hab.symm
      map_smul' := by
        intro c y
        apply T.domain_dense.eq_of_inner_left ℂ
        intro v hv
        have hcy := (c • y).property.choose_spec (⟨v, hv⟩ : T.domain)
        have hy := y.property.choose_spec (⟨v, hv⟩ : T.domain)
        rw [inner_smul_left, ← hy, ← inner_smul_left]
        exact hcy.symm }

def IsSymmetric (T : UnboundedOperator H) : Prop :=
  ∀ (x y : T.domain), @inner ℂ H _ (T.toFun x) (↑y) = @inner ℂ H _ (↑x) (T.toFun y)

def IsSelfAdjoint (T : UnboundedOperator H) : Prop :=
  (T.domain : Set H) = (T.adjointDomain : Set H) ∧
  ∀ (x : T.domain) (hmem : (↑x : H) ∈ T.adjointDomain),
    (⟨↑x, hmem⟩ : T.adjointDomain).property.choose = T.toFun x

def IsEssSelfAdjoint (T : UnboundedOperator H) : Prop :=
  ∃ (T_bar : UnboundedOperator H),
    T_bar.IsClosed ∧
    T_bar.IsExtensionOf T ∧
    (∀ (S : UnboundedOperator H), S.IsClosed → S.IsExtensionOf T →
      S.IsExtensionOf T_bar) ∧
    T_bar.IsSelfAdjoint

theorem isSelfAdjoint_of_isSymmetric_of_adjointDomain_le {T : UnboundedOperator H}
    (hsym : T.IsSymmetric)
    (hle : (T.adjointDomain : Set H) ⊆ (T.domain : Set H)) :
    T.IsSelfAdjoint := by
  have hfwd : (T.domain : Set H) ⊆ (T.adjointDomain : Set H) := by
    intro y hy
    rw [SetLike.mem_coe] at hy ⊢
    refine ⟨T.toFun ⟨y, hy⟩, ?_⟩
    intro x
    have h2 := congrArg (starRingEnd ℂ) (hsym x ⟨y, hy⟩)
    simpa [inner_conj_symm] using h2
  refine ⟨Set.Subset.antisymm hfwd hle, ?_⟩
  intro x hmem
  apply T.domain_dense.eq_of_inner_left ℂ
  intro v hv
  have hspec := (⟨(↑x : H), hmem⟩ : T.adjointDomain).property.choose_spec
    (⟨v, hv⟩ : T.domain)
  rw [← hspec]
  have h2 := congrArg (starRingEnd ℂ) (hsym (⟨v, hv⟩ : T.domain) x)
  simpa [inner_conj_symm] using h2

theorem IsSelfAdjoint.isSymmetric {T : UnboundedOperator H}
    (hsa : T.IsSelfAdjoint) : T.IsSymmetric := by
  intro x y
  have hx_mem : (↑x : H) ∈ T.adjointDomain := by
    have hmem : (↑x : H) ∈ (T.domain : Set H) := x.property
    rw [hsa.1] at hmem
    exact hmem
  have hval := hsa.2 x hx_mem
  have spec := (⟨↑x, hx_mem⟩ : T.adjointDomain).property.choose_spec y
  rw [hval] at spec
  exact spec.symm

theorem adjoint_isClosed (hclosable : T.IsClosable) :
    (T.adjoint hclosable).IsClosed := by
  change _root_.IsClosed ((T.adjoint hclosable).graph : Set (H × H))
  suffices h : ((T.adjoint hclosable).graph : Set (H × H)) =
      ⋂ (x : T.domain), { p : H × H |
        @inner ℂ H _ p.1 (T.toFun x) = @inner ℂ H _ p.2 (↑x) } by
    rw [h]
    apply isClosed_iInter
    intro x
    exact isClosed_eq
      (continuous_fst.inner continuous_const)
      (continuous_snd.inner continuous_const)
  ext p
  simp only [Set.mem_iInter, Set.mem_setOf_eq]
  constructor
  ·
    rintro ⟨y, hy⟩
    intro x
    have h1 : p.1 = ↑y := (congr_arg Prod.fst hy).symm
    have h2 : p.2 = (T.adjoint hclosable).toFun y := (congr_arg Prod.snd hy).symm
    rw [h1, h2]
    exact y.property.choose_spec x
  ·
    intro h
    have hmem : p.1 ∈ T.adjointDomain := ⟨p.2, h⟩
    refine ⟨⟨p.1, hmem⟩, ?_⟩
    have key : (⟨p.1, hmem⟩ : T.adjointDomain).property.choose = p.2 := by
      apply T.domain_dense.eq_of_inner_left ℂ
      intro v hv
      have spec := (⟨p.1, hmem⟩ : T.adjointDomain).property.choose_spec
        (⟨v, hv⟩ : T.domain)
      exact spec.symm.trans (h ⟨v, hv⟩)
    exact Prod.ext rfl key

theorem IsSelfAdjoint.isClosable {T : UnboundedOperator H}
    (hsa : T.IsSelfAdjoint) : T.IsClosable := by
  intro y hy
  have hS_closed : _root_.IsClosed (⋂ (x : T.domain), { p : H × H |
      @inner ℂ H _ p.1 (T.toFun x) = @inner ℂ H _ p.2 (↑x) }) :=
    isClosed_iInter fun x => isClosed_eq
      (continuous_fst.inner continuous_const) (continuous_snd.inner continuous_const)
  have hgraph_sub : (T.graph : Set (H × H)) ⊆ ⋂ (x : T.domain), { p : H × H |
      @inner ℂ H _ p.1 (T.toFun x) = @inner ℂ H _ p.2 (↑x) } := by
    intro p ⟨u, hu⟩
    simp only [Set.mem_iInter, Set.mem_setOf_eq]
    intro x
    have h1 : p.1 = ↑u := (congr_arg Prod.fst hu).symm
    have h2 : p.2 = T.toFun u := (congr_arg Prod.snd hu).symm
    rw [h1, h2]
    exact (hsa.isSymmetric u x).symm
  have hmem := closure_minimal hgraph_sub hS_closed hy
  simp only [Set.mem_iInter, Set.mem_setOf_eq] at hmem
  apply T.domain_dense.eq_of_inner_left ℂ
  intro v hv
  rw [inner_zero_left]
  have h := hmem ⟨v, hv⟩
  rw [inner_zero_left] at h
  exact h.symm

theorem IsSelfAdjoint.isClosed {T : UnboundedOperator H}
    (hsa : T.IsSelfAdjoint) : T.IsClosed := by
  change _root_.IsClosed (T.graph : Set (H × H))
  have hclosable := hsa.isClosable
  have hset : (T.graph : Set (H × H)) =
      ((T.adjoint hclosable).graph : Set (H × H)) := by
    ext p
    constructor
    ·
      rintro ⟨u, hu⟩
      have hmem : (↑u : H) ∈ T.adjointDomain := by
        change (↑u : H) ∈ (T.adjointDomain : Set H)
        rw [← hsa.1]
        exact u.property
      refine ⟨⟨↑u, hmem⟩, ?_⟩
      rw [← hu]
      exact Prod.ext rfl (hsa.2 u hmem)
    ·
      rintro ⟨v, hv⟩
      have hmem : (↑v : H) ∈ T.domain := by
        change (↑v : H) ∈ (T.domain : Set H)
        rw [hsa.1]
        exact v.property
      refine ⟨⟨↑v, hmem⟩, ?_⟩
      rw [← hv]
      have hmem' : (↑(⟨↑v, hmem⟩ : T.domain) : H) ∈ T.adjointDomain := by
        exact v.property
      exact Prod.ext rfl (hsa.2 ⟨↑v, hmem⟩ hmem').symm
  rw [hset]
  exact adjoint_isClosed T hclosable

theorem hellinger_toeplitz (f : H →ₗ[ℂ] H)
    (hsym : ∀ (x y : H), @inner ℂ H _ (f x) y = @inner ℂ H _ x (f y)) :
    ∃ (C : ℝ), ∀ (x : H), ‖f x‖ ≤ C * ‖x‖ := by
  have hcont : Continuous f := by
    apply LinearMap.continuous_of_seq_closed_graph
    intro u x y hux hfuy
    have key : ∀ z : H, @inner ℂ H _ y z = @inner ℂ H _ (f x) z := by
      intro z
      have t1 : Filter.Tendsto (fun n => @inner ℂ H _ (f (u n)) z) Filter.atTop
          (nhds (@inner ℂ H _ y z)) :=
        Filter.Tendsto.inner hfuy tendsto_const_nhds
      simp_rw [hsym _ z] at t1
      have t2 : Filter.Tendsto (fun n => @inner ℂ H _ (u n) (f z)) Filter.atTop
          (nhds (@inner ℂ H _ x (f z))) :=
        Filter.Tendsto.inner hux tendsto_const_nhds
      have := tendsto_nhds_unique t1 t2
      rw [this, (hsym x z).symm]
    have hdense : Dense (Set.univ : Set H) := dense_univ
    exact (hdense.eq_of_inner_left ℂ (fun v _ => (key v).symm)).symm
  let F : H →L[ℂ] H := ⟨f, hcont⟩
  exact ⟨‖F‖, fun x => F.le_opNorm x⟩

theorem le_adjoint_adjoint {T : UnboundedOperator H}
    (hT : T.IsClosable) :
    ((T.adjoint hT).adjoint (adjoint_isClosed T hT).isClosable).IsExtensionOf T := by
  set Ts := T.adjoint hT
  set Tss := Ts.adjoint (adjoint_isClosed T hT).isClosable
  intro p hp
  obtain ⟨x, hx⟩ := hp
  have hmem : (↑x : H) ∈ Ts.adjointDomain := by
    refine ⟨T.toFun x, fun y => ?_⟩
    have spec := y.property.choose_spec x
    have h := congr_arg (starRingEnd ℂ) spec
    rw [inner_conj_symm, inner_conj_symm] at h
    exact h.symm
  refine ⟨⟨↑x, hmem⟩, ?_⟩
  rw [← hx]; congr 1
  change hmem.choose = T.toFun x
  apply Ts.domain_dense.eq_of_inner_left ℂ
  intro v hv
  have h1 := hmem.choose_spec (⟨v, hv⟩ : Ts.domain)
  have h2 := (⟨v, hv⟩ : T.adjointDomain).property.choose_spec x
  have h3 := congr_arg (starRingEnd ℂ) h2
  rw [inner_conj_symm, inner_conj_symm] at h3
  rw [← h1, h3, show Ts.toFun ⟨v, hv⟩ = (⟨v, hv⟩ : T.adjointDomain).property.choose from rfl]

end UnboundedOperator

end PhysProof

namespace PhysProof
assert_no_sorry UnboundedOperator.hellinger_toeplitz
assert_no_sorry UnboundedOperator.le_adjoint_adjoint
assert_no_sorry UnboundedOperator.isSelfAdjoint_of_isSymmetric_of_adjointDomain_le
end PhysProof
