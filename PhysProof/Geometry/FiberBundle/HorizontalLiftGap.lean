import PhysProof.Geometry.FiberBundle.Connection
import PhysProof.Geometry.FiberBundle.LocalTriviality
import Mathlib.Util.AssertNoSorry
import PhysProof.Util.AssertPureKernel

/-! Why horizontalLift_unique is underdetermined, as a theorem — The wall under the ranked #1 target, converted from an in-file NOTE into kernel-checked mathematics. -/

namespace PhysProof
namespace HorizontalLiftGap

open Set

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

def canonicalForm (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (P : Type*) [TopologicalSpace P] :
    LieAlgValued1Form G P where
  apply := fun _ v => ⟨v.coords⟩
  linear_in_coords := fun _ _ _ => rfl
  smooth := LieAlgValued1FormIsSmooth.placeholder _

def canonicalConnection {P M : Type*} [TopologicalSpace P] [MulAction G P]
    [TopologicalSpace M] (PB : PrincipalBundle G P M) :
    ConnectionForm G P M PB where
  form := canonicalForm G P
  reproduces_fundamental := fun _ _ => rfl
  equivariant := fun _ _ _ => rfl

theorem zeroAssignment_isWitness (P : Type*) [TopologicalSpace P] :
    ∀ (p : P) (t : Set.Icc (0 : ℝ) 1),
      (fun (_ : Set.Icc (0 : ℝ) 1 → P) (_ : Set.Icc (0 : ℝ) 1) (_ : ℕ) => (0 : ℝ))
        (fun _ => p) t = fun _ => 0 :=
  fun _ _ => rfl

theorem horizontal_of_zeroAssignment {P M : Type*} [TopologicalSpace P]
    [MulAction G P] [TopologicalSpace M] {PB : PrincipalBundle G P M}
    (ω : ConnectionForm G P M PB) (l : Set.Icc (0 : ℝ) 1 → P) :
    ∀ t : Set.Icc (0 : ℝ) 1,
      ω.form.apply (l t) ⟨l t, fun _ => (0 : ℝ)⟩ = LieAlgebraOf.zero G :=
  fun t => ConnectionForm.connectionForm_apply_zero ω (l t)

def zeroPt : Set.Icc (0 : ℝ) 1 := ⟨0, by norm_num⟩

def onePt : Set.Icc (0 : ℝ) 1 := ⟨1, by norm_num⟩

open scoped Classical in
noncomputable def jumpLift (x : G) : Set.Icc (0 : ℝ) 1 → G :=
  fun t => if (t : ℝ) = 0 then 1 else x

theorem jumpLift_zero (x : G) : jumpLift x zeroPt = 1 := by
  simp [jumpLift, zeroPt]

theorem jumpLift_one (x : G) : jumpLift x onePt = x := by
  simp [jumpLift, onePt]

theorem lift_uniqueness_underdetermined (x : G) (hx : x ≠ 1) :
    ∃ (PB : PrincipalBundle G G Unit) (ω : ConnectionForm G G Unit PB)
      (γ : Set.Icc (0 : ℝ) 1 → Unit) (l₁ l₂ : Set.Icc (0 : ℝ) 1 → G),
      (∀ t, PB.proj (l₁ t) = γ t)
      ∧ (∀ t, PB.proj (l₂ t) = γ t)
      ∧ (∀ t, ω.form.apply (l₁ t) ⟨l₁ t, fun _ => (0 : ℝ)⟩ = LieAlgebraOf.zero G)
      ∧ (∀ t, ω.form.apply (l₂ t) ⟨l₂ t, fun _ => (0 : ℝ)⟩ = LieAlgebraOf.zero G)
      ∧ l₁ zeroPt = l₂ zeroPt
      ∧ l₁ onePt ≠ l₂ onePt := by
  refine ⟨probeUnitBundle, canonicalConnection (probeUnitBundle), fun _ => (),
    fun _ => 1, jumpLift x, fun _ => rfl, fun _ => rfl,
    horizontal_of_zeroAssignment _ _, horizontal_of_zeroAssignment _ _, ?_, ?_⟩
  · exact (jumpLift_zero x).symm
  · rw [jumpLift_one]
    exact fun h => hx h.symm

theorem gap_hypothesis_inhabited :
    ∃ (x : Multiplicative (ZMod 2)), x ≠ 1 := by
  refine ⟨Multiplicative.ofAdd 1, ?_⟩
  intro h
  have : (1 : ZMod 2) = 0 := by
    simpa using congrArg Multiplicative.toAdd h
  exact absurd this (by decide)

example (P : Type) [TopologicalSpace P] (p : P) (v : TangentData P) :
    ((canonicalForm (Multiplicative (ZMod 2)) P).apply p v).coords = v.coords := rfl

end HorizontalLiftGap
end PhysProof

namespace PhysProof.HorizontalLiftGap
assert_no_sorry canonicalForm
assert_no_sorry canonicalConnection
assert_no_sorry zeroAssignment_isWitness
assert_no_sorry horizontal_of_zeroAssignment
assert_no_sorry lift_uniqueness_underdetermined
assert_no_sorry gap_hypothesis_inhabited
end PhysProof.HorizontalLiftGap

namespace PhysProof.HorizontalLiftGap
assert_pure_kernel zeroAssignment_isWitness
assert_pure_kernel gap_hypothesis_inhabited
end PhysProof.HorizontalLiftGap
