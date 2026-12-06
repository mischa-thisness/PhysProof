import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Topology.Algebra.Module.Basic
import Mathlib.Util.AssertNoSorry

/-! Unbounded Operators — Linear operators not defined on the full Hilbert space; foundation of quantum mechanics. -/

noncomputable section

namespace PhysProof

open scoped InnerProductSpace ComplexConjugate

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

structure UnboundedOperator (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] where
  domain : Submodule ℂ H
  domain_dense : Dense (domain : Set H)
  toFun : domain →ₗ[ℂ] H

namespace UnboundedOperator

variable (T : UnboundedOperator H)

instance : CoeFun (UnboundedOperator H) (fun T => T.domain → H) :=
  ⟨fun T => T.toFun⟩

def graph : Submodule ℂ (H × H) where
  carrier := { p | ∃ (x : T.domain), (↑x, T.toFun x) = p }
  add_mem' := by
    intro a b ha hb
    obtain ⟨xa, hxa⟩ := ha
    obtain ⟨xb, hxb⟩ := hb
    exact ⟨xa + xb, by
      simp only [map_add, Submodule.coe_add]
      rw [← hxa, ← hxb]
      simp [Prod.mk_add_mk]⟩
  zero_mem' := ⟨0, by simp⟩
  smul_mem' := by
    intro c p hp
    obtain ⟨x, hx⟩ := hp
    exact ⟨c • x, by
      simp only [map_smul, Submodule.coe_smul]
      rw [← hx]
      simp [Prod.smul_mk]⟩

def IsClosed (T : UnboundedOperator H) : Prop :=
  _root_.IsClosed (T.graph : Set (H × H))

def IsClosable (T : UnboundedOperator H) : Prop :=
  ∀ (y : H), ((0 : H), y) ∈ closure (T.graph : Set (H × H)) → y = 0

def IsCore (T : UnboundedOperator H) (S : Submodule ℂ H) (hST : S ≤ T.domain) : Prop :=
  closure ({ p : H × H | ∃ (x : S), ((x : H), T.toFun ⟨x, hST x.property⟩) = p })
    = (T.graph : Set (H × H))

def IsExtensionOf (T S : UnboundedOperator H) : Prop :=
  (S.graph : Set (H × H)) ⊆ (T.graph : Set (H × H))

theorem ext {S T : UnboundedOperator H}
    (h : (S.graph : Set (H × H)) = (T.graph : Set (H × H))) : S = T := by
  have hdom_set : (S.domain : Set H) = (T.domain : Set H) := by
    ext x
    constructor
    · intro hx
      have hmem : (x, S.toFun ⟨x, hx⟩) ∈ (T.graph : Set (H × H)) := by
        rw [← h]; exact ⟨⟨x, hx⟩, rfl⟩
      obtain ⟨⟨y, hy⟩, heq⟩ := hmem
      have : y = x := congr_arg Prod.fst heq
      rw [← this]; exact hy
    · intro hx
      have hmem : (x, T.toFun ⟨x, hx⟩) ∈ (S.graph : Set (H × H)) := by
        rw [h]; exact ⟨⟨x, hx⟩, rfl⟩
      obtain ⟨⟨y, hy⟩, heq⟩ := hmem
      have : y = x := congr_arg Prod.fst heq
      rw [← this]; exact hy
  have hdom : S.domain = T.domain := SetLike.ext' hdom_set
  obtain ⟨Sd, Sd_dense, Sf⟩ := S
  obtain ⟨Td, Td_dense, Tf⟩ := T
  simp only at hdom
  subst hdom
  simp only [mk.injEq, heq_eq_eq, true_and]
  ext ⟨x, hx⟩
  have hmem : (x, Sf ⟨x, hx⟩) ∈ (graph { domain := Sd, domain_dense := Td_dense, toFun := Tf } : Set (H × H)) := by
    rw [← h]; exact ⟨⟨x, hx⟩, rfl⟩
  obtain ⟨⟨y, hy⟩, heq⟩ := hmem
  have hfst : y = x := congr_arg Prod.fst heq
  have hsnd : Tf ⟨y, hy⟩ = Sf ⟨x, hx⟩ := congr_arg Prod.snd heq
  subst hfst
  exact hsnd.symm

def restrict (T : UnboundedOperator H) (S : Submodule ℂ H) (hST : S ≤ T.domain)
    (hS_dense : Dense (S : Set H)) : UnboundedOperator H where
  domain := S
  domain_dense := hS_dense
  toFun := T.toFun.comp (Submodule.inclusion hST)

theorem IsClosed.isClosable (hT : T.IsClosed) : T.IsClosable := by
  intro y hy
  rw [hT.closure_eq] at hy
  obtain ⟨x, hx⟩ := hy
  have hx1 : (↑x : H) = 0 := congr_arg Prod.fst hx
  have hx2 : T.toFun x = y := congr_arg Prod.snd hx
  rw [← hx2]
  have : x = 0 := by
    ext
    exact hx1
  rw [this, map_zero]

def ofContinuousLinearMap (f : H →L[ℂ] H) : UnboundedOperator H where
  domain := ⊤
  domain_dense := by
    rw [Submodule.top_coe]
    exact dense_univ
  toFun := f.toLinearMap.comp (Submodule.subtype ⊤)

end UnboundedOperator

end PhysProof

namespace PhysProof
assert_no_sorry UnboundedOperator.ext
end PhysProof
