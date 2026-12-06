import PhysProof.Analysis.UnboundedOperator.Basic
import PhysProof.Analysis.UnboundedOperator.Adjoint
import Mathlib.LinearAlgebra.LinearPMap
import Mathlib.Analysis.InnerProductSpace.LinearPMap
import Mathlib.Topology.Algebra.Module.Basic

/-! Closure of a closable operator (Closure) — Constructs the closure T-bar of a closable in-house UnboundedOperator. -/

namespace PhysProof

namespace UnboundedOperator

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def ofLinearPMap (f : H →ₗ.[ℂ] H) (hd : Dense (f.domain : Set H)) : UnboundedOperator H where
  domain := f.domain
  domain_dense := hd
  toFun := f.toFun

@[simp] lemma ofLinearPMap_domain (f : H →ₗ.[ℂ] H) (hd : Dense (f.domain : Set H)) :
    (ofLinearPMap f hd).domain = f.domain := rfl

@[simp] lemma ofLinearPMap_toFun (f : H →ₗ.[ℂ] H) (hd : Dense (f.domain : Set H)) :
    (ofLinearPMap f hd).toFun = f.toFun := rfl

lemma ofLinearPMap_graph (f : H →ₗ.[ℂ] H) (hd : Dense (f.domain : Set H)) :
    ((ofLinearPMap f hd).graph : Set (H × H)) = (f.graph : Set (H × H)) := by
  ext p
  simp only [SetLike.mem_coe, LinearPMap.mem_graph_iff]
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨x, congrArg Prod.fst hx, congrArg Prod.snd hx⟩
  · rintro ⟨y, hy1, hy2⟩
    exact ⟨y, Prod.ext hy1 hy2⟩

lemma ofLinearPMap_adjointDomain_eq (f : H →ₗ.[ℂ] H) (hd : Dense (f.domain : Set H)) :
    ((ofLinearPMap f hd).adjointDomain : Set H) = (f.adjoint.domain : Set H) := by
  ext y
  simp only [SetLike.mem_coe]
  constructor
  · rintro ⟨z, hz⟩
    exact LinearPMap.mem_adjoint_domain_of_exists y ⟨z, fun x => (hz x).symm⟩
  · intro hy
    exact ⟨f.adjoint ⟨y, hy⟩, fun x => (LinearPMap.adjoint_isFormalAdjoint hd ⟨y, hy⟩ x).symm⟩

lemma ofLinearPMap_adjoint_choose_eq (f : H →ₗ.[ℂ] H) (hd : Dense (f.domain : Set H)) (y : H)
    (hy : y ∈ (ofLinearPMap f hd).adjointDomain) (hy' : y ∈ f.adjoint.domain) :
    (⟨y, hy⟩ : (ofLinearPMap f hd).adjointDomain).property.choose = f.adjoint ⟨y, hy'⟩ := by
  apply hd.eq_of_inner_left ℂ
  intro v hv
  have hspec := (⟨y, hy⟩ : (ofLinearPMap f hd).adjointDomain).property.choose_spec
    (⟨v, hv⟩ : (ofLinearPMap f hd).domain)
  have hfa := LinearPMap.adjoint_isFormalAdjoint hd ⟨y, hy'⟩ ⟨v, hv⟩
  rw [← hspec, hfa]
  rfl

theorem ofLinearPMap_isSelfAdjoint {f : H →ₗ.[ℂ] H} (hd : Dense (f.domain : Set H))
    (hsa : _root_.IsSelfAdjoint f) : (ofLinearPMap f hd).IsSelfAdjoint := by
  rw [LinearPMap.isSelfAdjoint_def] at hsa
  have hdomeq : f.adjoint.domain = f.domain := congrArg LinearPMap.domain hsa
  refine ⟨?_, ?_⟩
  ·
    rw [ofLinearPMap_adjointDomain_eq f hd, hdomeq]
    rfl
  ·
    intro x hmem
    apply hd.eq_of_inner_left ℂ
    intro v hv
    have hspec := (⟨↑x, hmem⟩ : (ofLinearPMap f hd).adjointDomain).property.choose_spec
      (⟨v, hv⟩ : (ofLinearPMap f hd).domain)
    have hxfd : (↑x : H) ∈ f.adjoint.domain := by rw [hdomeq]; exact x.property
    have hfa := LinearPMap.adjoint_isFormalAdjoint hd ⟨↑x, hxfd⟩ ⟨v, hv⟩
    have hval : f.adjoint ⟨↑x, hxfd⟩ = f.toFun x := by
      rw [(LinearPMap.ext_iff.mp hsa).2 (x := (↑x : H)) (hf := hxfd) (hg := x.property)]
      rfl
    rw [← hspec]
    show @inner ℂ H _ (↑x : H) (f.toFun ⟨v, hv⟩) = @inner ℂ H _ (f.toFun x) (↑v)
    rw [LinearPMap.toFun_eq_coe, ← hfa, hval]

lemma isClosable_single_valued {T : UnboundedOperator H} (hT : T.IsClosable)
    (x : H × H) (hx : x ∈ T.graph.topologicalClosure) (hx1 : x.fst = 0) : x.snd = 0 := by
  apply hT x.snd
  have hmem : x ∈ closure (T.graph : Set (H × H)) := by
    rw [← Submodule.topologicalClosure_coe]; exact hx
  have heq : ((0 : H), x.snd) = x := by rw [← hx1]
  rwa [heq]

lemma closure_domain_dense (T : UnboundedOperator H) :
    Dense ((T.graph.topologicalClosure.toLinearPMap).domain : Set H) := by
  rw [Submodule.toLinearPMap_domain]
  refine T.domain_dense.mono ?_
  intro x hx
  rw [SetLike.mem_coe] at hx ⊢
  rw [Submodule.mem_map]
  exact ⟨(x, T.toFun ⟨x, hx⟩),
    Submodule.le_topologicalClosure _ ⟨⟨x, hx⟩, rfl⟩, rfl⟩

noncomputable def closure (T : UnboundedOperator H) : UnboundedOperator H :=
  ofLinearPMap (T.graph.topologicalClosure).toLinearPMap (closure_domain_dense T)

lemma closure_graph {T : UnboundedOperator H} (hT : T.IsClosable) :
    ((closure T).graph : Set (H × H)) = _root_.closure (T.graph : Set (H × H)) := by
  rw [closure, ofLinearPMap_graph,
    Submodule.toLinearPMap_graph_eq _ (isClosable_single_valued hT),
    Submodule.topologicalClosure_coe]

lemma closure_isClosed {T : UnboundedOperator H} (hT : T.IsClosable) :
    (closure T).IsClosed := by
  rw [UnboundedOperator.IsClosed, closure_graph hT]
  exact isClosed_closure

lemma closure_isExtension {T : UnboundedOperator H} (hT : T.IsClosable) :
    (closure T).IsExtensionOf T := by
  rw [UnboundedOperator.IsExtensionOf, closure_graph hT]
  exact subset_closure

lemma graph_zero_snd {S : UnboundedOperator H} {y : H}
    (h : ((0 : H), y) ∈ S.graph) : y = 0 := by
  obtain ⟨x, hx⟩ := h
  have hx1 : (↑x : H) = 0 := congrArg Prod.fst hx
  have hx2 : S.toFun x = y := congrArg Prod.snd hx
  rw [← hx2, Submodule.coe_eq_zero.mp hx1, map_zero]

lemma isClosable_of_closed_extension {T S : UnboundedOperator H}
    (hSc : S.IsClosed) (hSe : S.IsExtensionOf T) : T.IsClosable := by
  intro y hy
  have hmem : ((0 : H), y) ∈ (S.graph : Set (H × H)) := closure_minimal hSe hSc hy
  exact graph_zero_snd (SetLike.mem_coe.mp hmem)

lemma closure_isMinimal {T S : UnboundedOperator H}
    (hSc : S.IsClosed) (hSe : S.IsExtensionOf T) : S.IsExtensionOf (closure T) := by
  rw [UnboundedOperator.IsExtensionOf,
    closure_graph (isClosable_of_closed_extension hSc hSe)]
  exact closure_minimal hSe hSc

lemma closure_idempotent_graph {T : UnboundedOperator H} (hT : T.IsClosable) :
    ((closure (closure T)).graph : Set (H × H)) = ((closure T).graph : Set (H × H)) := by
  rw [closure_graph (closure_isClosed hT).isClosable]
  exact (closure_isClosed hT).closure_eq

lemma closure_closure_eq {T : UnboundedOperator H} (hT : T.IsClosable) :
    closure (closure T) = closure T :=
  UnboundedOperator.ext (closure_idempotent_graph hT)

lemma closure_eq_self {T : UnboundedOperator H} (hT : T.IsClosed) :
    closure T = T :=
  UnboundedOperator.ext (by rw [closure_graph hT.isClosable]; exact hT.closure_eq)

theorem isEssSelfAdjoint_of_closure_isSelfAdjoint {T : UnboundedOperator H}
    (hT : T.IsClosable) (hsa : (closure T).IsSelfAdjoint) : T.IsEssSelfAdjoint :=
  ⟨closure T, closure_isClosed hT, closure_isExtension hT,
    fun _ hSc hSe => closure_isMinimal hSc hSe, hsa⟩

theorem isSelfAdjoint_closure_of_isEssSelfAdjoint {T : UnboundedOperator H}
    (hess : T.IsEssSelfAdjoint) : (closure T).IsSelfAdjoint := by
  obtain ⟨Tbar, hTbar_closed, hTbar_ext, hTbar_min, hTbar_sa⟩ := hess
  have hT : T.IsClosable := isClosable_of_closed_extension hTbar_closed hTbar_ext
  have h1 : (Tbar.graph : Set (H × H)) ⊆ ((closure T).graph : Set (H × H)) :=
    hTbar_min (closure T) (closure_isClosed hT) (closure_isExtension hT)
  have h2 : ((closure T).graph : Set (H × H)) ⊆ (Tbar.graph : Set (H × H)) :=
    closure_isMinimal hTbar_closed hTbar_ext
  have heq : closure T = Tbar := UnboundedOperator.ext (Set.Subset.antisymm h2 h1)
  rw [heq]; exact hTbar_sa

theorem isEssSelfAdjoint_iff_closure_isSelfAdjoint {T : UnboundedOperator H}
    (hT : T.IsClosable) : T.IsEssSelfAdjoint ↔ (closure T).IsSelfAdjoint :=
  ⟨isSelfAdjoint_closure_of_isEssSelfAdjoint, isEssSelfAdjoint_of_closure_isSelfAdjoint hT⟩

end UnboundedOperator

end PhysProof

namespace PhysProof
assert_no_sorry UnboundedOperator.ofLinearPMap
assert_no_sorry UnboundedOperator.ofLinearPMap_graph
assert_no_sorry UnboundedOperator.ofLinearPMap_adjointDomain_eq
assert_no_sorry UnboundedOperator.ofLinearPMap_adjoint_choose_eq
assert_no_sorry UnboundedOperator.ofLinearPMap_isSelfAdjoint
assert_no_sorry UnboundedOperator.isClosable_single_valued
assert_no_sorry UnboundedOperator.closure_domain_dense
assert_no_sorry UnboundedOperator.closure
assert_no_sorry UnboundedOperator.closure_graph
assert_no_sorry UnboundedOperator.closure_isClosed
assert_no_sorry UnboundedOperator.closure_isExtension
assert_no_sorry UnboundedOperator.graph_zero_snd
assert_no_sorry UnboundedOperator.isClosable_of_closed_extension
assert_no_sorry UnboundedOperator.closure_isMinimal
assert_no_sorry UnboundedOperator.closure_idempotent_graph
assert_no_sorry UnboundedOperator.isEssSelfAdjoint_of_closure_isSelfAdjoint
assert_no_sorry UnboundedOperator.isSelfAdjoint_closure_of_isEssSelfAdjoint
assert_no_sorry UnboundedOperator.isEssSelfAdjoint_iff_closure_isSelfAdjoint
assert_no_sorry UnboundedOperator.closure_closure_eq
assert_no_sorry UnboundedOperator.closure_eq_self
end PhysProof
