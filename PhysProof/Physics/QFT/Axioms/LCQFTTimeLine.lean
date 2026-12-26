import PhysProof.Physics.QFT.Axioms.LCQFT
import Mathlib.Algebra.FreeMonoid.Basic
import PhysProof.Util.AssertPureKernel

/-! A Non-Commutative Locally Covariant Theory — Has the same non-commutative algebra on each spacetime that is a single causal line, and the trivial algebra on all others. On Minkowski space it is trivial. -/

namespace PhysProof.LCQFT

def IsTimeLine (M : GlobHypSpacetime) : Prop :=
  Nonempty M.carrier ∧ ∀ x y : M.carrier, causallyPrecedes x y ∨ causallyPrecedes y x

theorem IsTimeLine.of_morphism {M N : GlobHypSpacetime} (f : LocMorphism M N)
    (hM : Nonempty M.carrier) (hN : IsTimeLine N) : IsTimeLine M :=
  ⟨hM, fun x y => (hN.2 (f.map x) (f.map y)).imp (f.preservesCausalOrder x y).1
    (f.preservesCausalOrder y x).1⟩

theorem LocMorphism.nonempty {M N : GlobHypSpacetime} (f : LocMorphism M N)
    (hM : IsTimeLine M) : Nonempty N.carrier :=
  hM.1.map f.map

open Classical in
noncomputable def timeLinePush {M N : GlobHypSpacetime} (_f : LocMorphism M N)
    (a : PLift (IsTimeLine M) → FreeMonoid Bool) : PLift (IsTimeLine N) → FreeMonoid Bool :=
  fun _ => if h : IsTimeLine M then a ⟨h⟩ else 1

theorem timeLinePush_of_isTimeLine {M N : GlobHypSpacetime} (f : LocMorphism M N)
    (a : PLift (IsTimeLine M) → FreeMonoid Bool) (hM : IsTimeLine M) (hN : IsTimeLine N) :
    timeLinePush f a ⟨hN⟩ = a ⟨hM⟩ :=
  dite_eq_left hM

theorem timeLinePush_of_not_isTimeLine {M N : GlobHypSpacetime} (f : LocMorphism M N)
    (a : PLift (IsTimeLine M) → FreeMonoid Bool) (hM : ¬ IsTimeLine M) (hN : IsTimeLine N) :
    timeLinePush f a ⟨hN⟩ = 1 :=
  dite_eq_right hM

noncomputable def timeLineTheory : LocCovQFTTheory where
  algebra := fun M => PLift (IsTimeLine M) → FreeMonoid Bool
  algMonoid := fun _ => inferInstance
  push := timeLinePush
  push_id := fun M a => funext fun ⟨h⟩ => timeLinePush_of_isTimeLine _ a h h
  push_comp := fun {M N P} f g a => funext fun ⟨hP⟩ => by
    by_cases hM : IsTimeLine M
    · have hN : IsTimeLine N := hP.of_morphism f (g.nonempty hM)
      rw [timeLinePush_of_isTimeLine _ _ hM hP, timeLinePush_of_isTimeLine _ _ hN hP,
        timeLinePush_of_isTimeLine _ _ hM hN]
    · rw [timeLinePush_of_not_isTimeLine _ _ hM hP]
      by_cases hN : IsTimeLine N
      · rw [timeLinePush_of_isTimeLine _ _ hN hP, timeLinePush_of_not_isTimeLine _ _ hM hN]
      · rw [timeLinePush_of_not_isTimeLine _ _ hN hP]
  push_one := fun {M N} f => funext fun ⟨hN⟩ => by
    by_cases hM : IsTimeLine M
    · exact timeLinePush_of_isTimeLine f _ hM hN
    · exact timeLinePush_of_not_isTimeLine f _ hM hN
  push_mul := fun {M N} f a b => funext fun ⟨hN⟩ => by
    change timeLinePush f (a * b) ⟨hN⟩ = timeLinePush f a ⟨hN⟩ * timeLinePush f b ⟨hN⟩
    by_cases hM : IsTimeLine M
    · rw [timeLinePush_of_isTimeLine _ _ hM hN, timeLinePush_of_isTimeLine _ _ hM hN,
        timeLinePush_of_isTimeLine _ _ hM hN]
      rfl
    · rw [timeLinePush_of_not_isTimeLine _ _ hM hN, timeLinePush_of_not_isTimeLine _ _ hM hN,
        timeLinePush_of_not_isTimeLine _ _ hM hN, one_mul]
  einsteinCausality := fun M₁ M₂ N f₁ f₂ hsep a₁ a₂ => funext fun ⟨hN⟩ => by
    change timeLinePush f₁ a₁ ⟨hN⟩ * timeLinePush f₂ a₂ ⟨hN⟩ =
      timeLinePush f₂ a₂ ⟨hN⟩ * timeLinePush f₁ a₁ ⟨hN⟩
    by_cases h₁ : IsTimeLine M₁
    · by_cases h₂ : IsTimeLine M₂
      · obtain ⟨x⟩ := h₁.1
        obtain ⟨y⟩ := h₂.1
        have h := hsep _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
        exact ((hN.2 (f₁.map x) (f₂.map y)).elim h.1 h.2).elim
      · rw [timeLinePush_of_not_isTimeLine _ _ h₂ hN, mul_one, one_mul]
    · rw [timeLinePush_of_not_isTimeLine _ _ h₁ hN, mul_one, one_mul]
  timeSlice := fun M N f hf b => by
    by_cases hN : IsTimeLine N
    · obtain ⟨y⟩ := hN.1
      obtain ⟨x, -⟩ := hf.exists_comparable y
      have hM : IsTimeLine M := hN.of_morphism f ⟨x⟩
      exact ⟨fun _ => b ⟨hN⟩, funext fun ⟨h⟩ => timeLinePush_of_isTimeLine f _ hM h⟩
    · exact ⟨fun _ => 1, funext fun h => (hN h.down).elim⟩

theorem isTimeLine_realLine : IsTimeLine realLine :=
  ⟨⟨(0 : ℝ)⟩, fun x y => @le_total ℝ _ x y⟩

theorem exists_noncommutative_locCovQFTTheory :
    ∃ (A : LocCovQFTTheory.{0}) (M : GlobHypSpacetime) (a b : A.algebra M),
      (A.algMonoid M).mul a b ≠ (A.algMonoid M).mul b a := by
  refine ⟨timeLineTheory, realLine, fun _ => FreeMonoid.of true, fun _ => FreeMonoid.of false,
    fun h => ?_⟩
  have h1 : FreeMonoid.of true * FreeMonoid.of false =
      FreeMonoid.of false * FreeMonoid.of true := congrFun h ⟨isTimeLine_realLine⟩
  exact absurd (congrArg FreeMonoid.toList h1) (by decide)

theorem timeLineTheory_trivial_of_spacelike {M : GlobHypSpacetime} {x y : M.carrier}
    (h : PhysProof.SpacelikeSeparated x y) : Subsingleton (timeLineTheory.algebra M) :=
  ⟨fun _ _ => funext fun hM => ((hM.down.2 x y).elim h.1 h.2).elim⟩

end PhysProof.LCQFT

assert_pure_kernel PhysProof.LCQFT.timeLineTheory
assert_pure_kernel PhysProof.LCQFT.exists_noncommutative_locCovQFTTheory
assert_pure_kernel PhysProof.LCQFT.timeLineTheory_trivial_of_spacelike
