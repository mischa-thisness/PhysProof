import PhysProof.Analysis.Distribution.TemperedDistribution
import PhysProof.Analysis.UnboundedOperator.Basic
import Mathlib.Util.AssertNoSorry
import PhysProof.Util.AssertPureKernel

/-! Op-Valued Distributions — Maps from test functions to operators on Hilbert space; quantum fields are these. -/

namespace PhysProof

structure OperatorValuedDistribution (n : ℕ)
    (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] where
  commonDomain : Submodule ℂ H
  domain_dense : Dense (commonDomain : Set H)
  fieldMap : SchwartzSpace n → (commonDomain →ₗ[ℂ] H)
  map_add : ∀ (f g : SchwartzSpace n), fieldMap (f + g) = fieldMap f + fieldMap g
  map_smul : ∀ (c : ℝ) (f : SchwartzSpace n),
    fieldMap (c • f) = (c : ℂ) • fieldMap f
  domain_invariant : ∀ (f : SchwartzSpace n) (x : commonDomain),
    fieldMap f x ∈ commonDomain
  adjoint_vector_exists : ∀ (f : SchwartzSpace n) (y : commonDomain),
    ∃ (z : H), ∀ (x : commonDomain),
      @inner ℂ H _ (x : H) z = @inner ℂ H _ (fieldMap f x) (y : H)
  domain_invariant_adjoint : ∀ (f : SchwartzSpace n) (y : commonDomain),
    ∀ (z : H), (∀ (x : commonDomain),
      @inner ℂ H _ (x : H) z = @inner ℂ H _ (fieldMap f x) (y : H)) →
    z ∈ commonDomain
  weakly_continuous : ∀ (x y : commonDomain),
    ∃ (T : TemperedDistributionC n),
      ∀ (f : SchwartzSpace n), T f = @inner ℂ H _ (x : H) (fieldMap f y)

namespace OperatorValuedDistribution

variable {n : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

noncomputable def applyFields (φ : OperatorValuedDistribution n H)
    (fs : List (SchwartzSpace n)) (ψ : φ.commonDomain) : φ.commonDomain :=
  match fs with
  | [] => ψ
  | f :: rest =>
    let ψ' := applyFields φ rest ψ
    ⟨φ.fieldMap f ψ', φ.domain_invariant f ψ'⟩

noncomputable def wightmanFunction (φ : OperatorValuedDistribution n H)
    (Ω : φ.commonDomain) (fs : List (SchwartzSpace n)) : ℂ :=
  @inner ℂ H _ (Ω : H) (↑(φ.applyFields fs Ω) : H)

noncomputable def adjointFieldMap_vec (φ : OperatorValuedDistribution n H)
    (f : SchwartzSpace n) (y : φ.commonDomain) : H :=
  Classical.choose (φ.adjoint_vector_exists f y)

theorem adjointFieldMap_vec_spec (φ : OperatorValuedDistribution n H)
    (f : SchwartzSpace n) (y : φ.commonDomain) :
    ∀ (x : φ.commonDomain),
      @inner ℂ H _ (x : H) (φ.adjointFieldMap_vec f y) =
      @inner ℂ H _ (φ.fieldMap f x) (y : H) :=
  Classical.choose_spec (φ.adjoint_vector_exists f y)

noncomputable def adjointFieldMap (φ : OperatorValuedDistribution n H)
    (f : SchwartzSpace n) : φ.commonDomain →ₗ[ℂ] H where
  toFun := fun y => φ.adjointFieldMap_vec f y
  map_add' := by
    intro a b
    apply φ.domain_dense.eq_of_inner_right ℂ
    intro v hv
    have h_ab := φ.adjointFieldMap_vec_spec f (a + b) ⟨v, hv⟩
    have h_a := φ.adjointFieldMap_vec_spec f a ⟨v, hv⟩
    have h_b := φ.adjointFieldMap_vec_spec f b ⟨v, hv⟩
    rw [inner_add_right, h_a, h_b, ← inner_add_right, h_ab]
    norm_cast
  map_smul' := by
    intro c a
    apply φ.domain_dense.eq_of_inner_right ℂ
    intro v hv
    have h_ca := φ.adjointFieldMap_vec_spec f (c • a) ⟨v, hv⟩
    have h_a := φ.adjointFieldMap_vec_spec f a ⟨v, hv⟩
    rw [RingHom.id_apply, inner_smul_right, h_a, ← inner_smul_right, h_ca]
    norm_cast

noncomputable def adjoint (φ : OperatorValuedDistribution n H) :
    OperatorValuedDistribution n H where
  commonDomain := φ.commonDomain
  domain_dense := φ.domain_dense
  fieldMap := φ.adjointFieldMap
  map_add := by
    intro f g
    ext y
    show φ.adjointFieldMap (f + g) y = (φ.adjointFieldMap f + φ.adjointFieldMap g) y
    apply φ.domain_dense.eq_of_inner_right ℂ
    intro v hv
    have h_fg := φ.adjointFieldMap_vec_spec (f + g) y ⟨v, hv⟩
    have h_f := φ.adjointFieldMap_vec_spec f y ⟨v, hv⟩
    have h_g := φ.adjointFieldMap_vec_spec g y ⟨v, hv⟩
    change @inner ℂ H _ v (φ.adjointFieldMap_vec (f + g) y) =
      @inner ℂ H _ v (φ.adjointFieldMap_vec f y + φ.adjointFieldMap_vec g y)
    rw [show @inner ℂ H _ v (φ.adjointFieldMap_vec (f + g) y) =
        @inner ℂ H _ (↑(⟨v, hv⟩ : φ.commonDomain)) (φ.adjointFieldMap_vec (f + g) y) from rfl,
      h_fg, φ.map_add, LinearMap.add_apply, inner_add_left,
      show @inner ℂ H _ v (φ.adjointFieldMap_vec f y + φ.adjointFieldMap_vec g y) =
        @inner ℂ H _ (↑(⟨v, hv⟩ : φ.commonDomain)) (φ.adjointFieldMap_vec f y) +
        @inner ℂ H _ (↑(⟨v, hv⟩ : φ.commonDomain)) (φ.adjointFieldMap_vec g y) from
        inner_add_right v _ _,
      h_f, h_g]
  map_smul := by
    intro c f
    ext y
    show φ.adjointFieldMap (c • f) y = ((c : ℂ) • φ.adjointFieldMap f) y
    apply φ.domain_dense.eq_of_inner_right ℂ
    intro v hv
    have h_cf := φ.adjointFieldMap_vec_spec (c • f) y ⟨v, hv⟩
    have h_f := φ.adjointFieldMap_vec_spec f y ⟨v, hv⟩
    change @inner ℂ H _ v (φ.adjointFieldMap_vec (c • f) y) =
      @inner ℂ H _ v ((c : ℂ) • φ.adjointFieldMap_vec f y)
    rw [show @inner ℂ H _ v (φ.adjointFieldMap_vec (c • f) y) =
        @inner ℂ H _ (↑(⟨v, hv⟩ : φ.commonDomain)) (φ.adjointFieldMap_vec (c • f) y) from rfl,
      h_cf, φ.map_smul, LinearMap.smul_apply, inner_smul_left,
      show @inner ℂ H _ v ((c : ℂ) • φ.adjointFieldMap_vec f y) =
        (c : ℂ) * @inner ℂ H _ (↑(⟨v, hv⟩ : φ.commonDomain)) (φ.adjointFieldMap_vec f y) from
        inner_smul_right v _ _,
      h_f]
    congr 1
    exact RCLike.conj_ofReal c
  domain_invariant := by
    intro f x
    exact φ.domain_invariant_adjoint f x (φ.adjointFieldMap_vec f x)
      (φ.adjointFieldMap_vec_spec f x)
  weakly_continuous := by
    intro x y
    obtain ⟨T', hT'⟩ := φ.weakly_continuous y x
    refine ⟨(Complex.conjCLE : ℂ →L[ℝ] ℂ).comp T', fun f => ?_⟩
    simp only [ContinuousLinearMap.comp_apply]
    rw [hT']
    change (starRingEnd ℂ) (@inner ℂ H _ (↑y) (φ.fieldMap f x)) =
      @inner ℂ H _ (↑x) (φ.adjointFieldMap f y)
    rw [inner_conj_symm]
    exact (φ.adjointFieldMap_vec_spec f y x).symm
  adjoint_vector_exists := by
    intro f y
    refine ⟨φ.fieldMap f y, fun x => ?_⟩
    have h := φ.adjointFieldMap_vec_spec f x y
    calc @inner ℂ H _ (x : H) (φ.fieldMap f y)
        = (starRingEnd ℂ) (@inner ℂ H _ (φ.fieldMap f y) (x : H)) :=
          (inner_conj_symm _ _).symm
      _ = (starRingEnd ℂ) (@inner ℂ H _ (y : H) (φ.adjointFieldMap_vec f x)) :=
          congrArg _ h.symm
      _ = @inner ℂ H _ (φ.adjointFieldMap f x) (y : H) := inner_conj_symm _ _
  domain_invariant_adjoint := by
    intro f y z hz
    have heq : z = φ.fieldMap f y := by
      apply φ.domain_dense.eq_of_inner_left ℂ
      intro v hv
      have h1 := hz ⟨v, hv⟩
      have h2 := φ.adjointFieldMap_vec_spec f ⟨v, hv⟩ y
      have conj1 : @inner ℂ H _ z v =
          (starRingEnd ℂ) (@inner ℂ H _ v z) := by
        rw [inner_conj_symm (𝕜 := ℂ)]
      have conj2 : (starRingEnd ℂ) (@inner ℂ H _
          (φ.adjointFieldMap f ⟨v, hv⟩) (↑y)) =
        @inner ℂ H _ (↑y) (φ.adjointFieldMap f ⟨v, hv⟩) := by
        rw [inner_conj_symm (𝕜 := ℂ)]
      rw [conj1, h1, conj2]
      exact h2
    rw [heq]
    exact φ.domain_invariant f y

def IsHermitian (φ : OperatorValuedDistribution n H) : Prop :=
  ∀ (f : SchwartzSpace n) (x y : φ.commonDomain),
    @inner ℂ H _ (x : H) (φ.fieldMap f y) =
    @inner ℂ H _ (φ.fieldMap f x) (y : H)

end OperatorValuedDistribution

end PhysProof

namespace PhysProof
assert_no_sorry OperatorValuedDistribution.wightmanFunction
assert_no_sorry OperatorValuedDistribution.adjointFieldMap_vec
assert_no_sorry OperatorValuedDistribution.adjointFieldMap_vec_spec
assert_no_sorry OperatorValuedDistribution.adjointFieldMap
assert_no_sorry OperatorValuedDistribution.adjoint
assert_pure_kernel OperatorValuedDistribution.adjointFieldMap_vec
assert_pure_kernel OperatorValuedDistribution.adjointFieldMap_vec_spec
assert_pure_kernel OperatorValuedDistribution.adjointFieldMap
assert_pure_kernel OperatorValuedDistribution.adjoint
end PhysProof
