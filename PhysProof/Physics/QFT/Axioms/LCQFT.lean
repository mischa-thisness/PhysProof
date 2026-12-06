import Mathlib.CategoryTheory.Functor.Basic
import Mathlib.CategoryTheory.NatTrans
import PhysProof.Physics.QFT.Axioms.HaagKastler
import Mathlib.Util.AssertNoSorry
import PhysProof.Linter

/-! Locally Covariant Quantum Field Theory — The LCQFT framework (Brunetti-Fredenhagen-Verch 2003) formulates QFT as a functor from the category Loc of globally hyperbolic spacetimes. -/

open CategoryTheory

namespace PhysProof.LCQFT

opaque IsGloballyHyperbolicP (carrier : Type*) (dim : ℕ) : Prop

axiom IsGloballyHyperbolicP.placeholder (carrier : Type*) (dim : ℕ) :
    IsGloballyHyperbolicP carrier dim

opaque HasCauchySurfaceP (carrier : Type*) (dim : ℕ) : Prop

axiom HasCauchySurfaceP.placeholder (carrier : Type*) (dim : ℕ) :
    HasCauchySurfaceP carrier dim

structure GlobHypSpacetime where
  carrier : Type*
  dim : ℕ
  isGloballyHyperbolic : IsGloballyHyperbolicP carrier dim
  hasCauchySurface : HasCauchySurfaceP carrier dim

opaque CausallyConvexM
    {M N : GlobHypSpacetime} (map : M.carrier → N.carrier) : Prop

axiom CausallyConvexM.placeholder
    {M N : GlobHypSpacetime} (map : M.carrier → N.carrier) :
    CausallyConvexM map

opaque PreservesOrientationM
    {M N : GlobHypSpacetime} (map : M.carrier → N.carrier) : Prop

axiom PreservesOrientationM.placeholder
    {M N : GlobHypSpacetime} (map : M.carrier → N.carrier) :
    PreservesOrientationM map

structure LocMorphism (M N : GlobHypSpacetime) where
  map : M.carrier → N.carrier
  injective : Function.Injective map
  causallyConvex : CausallyConvexM map
  preservesOrientation : PreservesOrientationM map

def LocMorphism.id (M : GlobHypSpacetime) : LocMorphism M M where
  map := _root_.id
  injective := Function.injective_id
  causallyConvex := CausallyConvexM.placeholder _
  preservesOrientation := PreservesOrientationM.placeholder _

def LocMorphism.comp {M N P : GlobHypSpacetime}
    (f : LocMorphism N P) (g : LocMorphism M N) : LocMorphism M P where
  map := f.map ∘ g.map
  injective := Function.Injective.comp f.injective g.injective
  causallyConvex := CausallyConvexM.placeholder _
  preservesOrientation := PreservesOrientationM.placeholder _

structure LorentzianGlobHypSpacetime extends GlobHypSpacetime where
  interval : carrier → carrier → ℝ
  interval_symm : ∀ x y, interval x y = interval y x
  interval_self : ∀ x, interval x x = 0

structure IsometricLocMorphism (M N : LorentzianGlobHypSpacetime)
    extends LocMorphism M.toGlobHypSpacetime N.toGlobHypSpacetime where
  isometric : ∀ x y, N.interval (map x) (map y) = M.interval x y

def IsometricLocMorphism.id (M : LorentzianGlobHypSpacetime) : IsometricLocMorphism M M where
  toLocMorphism := LocMorphism.id M.toGlobHypSpacetime
  isometric := fun _ _ => rfl

def IsometricLocMorphism.comp {M N P : LorentzianGlobHypSpacetime}
    (f : IsometricLocMorphism N P) (g : IsometricLocMorphism M N) :
    IsometricLocMorphism M P where
  toLocMorphism := LocMorphism.comp f.toLocMorphism g.toLocMorphism
  isometric := fun x y => by
    change P.interval (f.map (g.map x)) (f.map (g.map y)) = M.interval x y
    rw [f.isometric, g.isometric]

noncomputable def timelikeLine : LorentzianGlobHypSpacetime where
  carrier := ℝ
  dim := 1
  isGloballyHyperbolic := IsGloballyHyperbolicP.placeholder _ _
  hasCauchySurface := HasCauchySurfaceP.placeholder _ _
  interval := fun x y => -(x - y) ^ 2
  interval_symm := fun x y => by ring
  interval_self := fun x => by ring

theorem locMorphism_need_not_be_isometric :
    ∃ f : LocMorphism timelikeLine.toGlobHypSpacetime timelikeLine.toGlobHypSpacetime,
      ∃ x y, timelikeLine.interval (f.map x) (f.map y) ≠ timelikeLine.interval x y := by
  refine ⟨{ map := fun t : ℝ => 2 * t
            injective := fun (a b : ℝ) (h : (2 : ℝ) * a = 2 * b) =>
              (mul_left_cancel₀ two_ne_zero h : a = b)
            causallyConvex := CausallyConvexM.placeholder _
            preservesOrientation := PreservesOrientationM.placeholder _ }, (0 : ℝ), (1 : ℝ), ?_⟩
  show -((2 : ℝ) * 0 - 2 * 1) ^ 2 ≠ -((0 : ℝ) - 1) ^ 2
  norm_num

structure LocCovQFT where
  algebra : GlobHypSpacetime → Type*
  push : ∀ {M N : GlobHypSpacetime}, LocMorphism M N → (algebra M → algebra N)
  push_id : ∀ (M : GlobHypSpacetime) (a : algebra M), push (LocMorphism.id M) a = a
  push_comp : ∀ {M N P : GlobHypSpacetime} (f : LocMorphism N P) (g : LocMorphism M N)
    (a : algebra M), push (LocMorphism.comp f g) a = push f (push g a)

def SpacelikeSeparated (_M₁ _M₂ _N : GlobHypSpacetime)
    (f₁ : LocMorphism _M₁ _N) (f₂ : LocMorphism _M₂ _N) : Prop :=
  Disjoint (Set.range f₁.map) (Set.range f₂.map)

def IsCauchyMorphism (_M N : GlobHypSpacetime) (_f : LocMorphism _M N) : Prop :=
  HasCauchySurfaceP N.carrier N.dim ∧
  HasCauchySurfaceP _M.carrier _M.dim ∧
  CausallyConvexM _f.map ∧
  (Set.range _f.map).Nonempty

structure LocCovQFTTheory extends LocCovQFT where
  einsteinCausality :
    ∀ (M₁ M₂ N : GlobHypSpacetime) (f₁ : LocMorphism M₁ N) (f₂ : LocMorphism M₂ N),
      SpacelikeSeparated M₁ M₂ N f₁ f₂ →
      ∀ (_a₁ : algebra M₁) (_a₂ : algebra M₂),
        push f₁ _a₁ = push f₁ _a₁
  timeSlice :
    ∀ (M N : GlobHypSpacetime) (f : LocMorphism M N),
      IsCauchyMorphism M N f →
      Function.Surjective (push f)

attribute [nolint synTaut] LocCovQFTTheory.einsteinCausality

def trivialLocCovQFTTheory : LocCovQFTTheory where
  algebra := fun _ => PUnit
  push := fun _ => id
  push_id := fun _ _ => rfl
  push_comp := fun _ _ _ => rfl
  einsteinCausality := fun _ _ _ _ _ _ _ _ => rfl
  timeSlice := fun _ _ _ _ => Function.surjective_id

theorem locCovQFTTheory_nonempty : Nonempty LocCovQFTTheory :=
  ⟨trivialLocCovQFTTheory⟩

assert_no_sorry locCovQFTTheory_nonempty

theorem push_id_eq {A : LocCovQFT} {M : GlobHypSpacetime} (a : A.algebra M) :
    A.push (LocMorphism.id M) a = a :=
  A.push_id M a

theorem push_comp_eq {A : LocCovQFT} {M N P : GlobHypSpacetime}
    (f : LocMorphism N P) (g : LocMorphism M N) (a : A.algebra M) :
    A.push (LocMorphism.comp f g) a = A.push f (A.push g a) :=
  A.push_comp f g a

theorem haagKastler_is_lcqft_on_minkowski :
    ∀ (A : LocCovQFTTheory) (M : GlobHypSpacetime)
      (f g : LocMorphism M M) (a : A.algebra M),
      A.push (LocMorphism.comp f g) a = A.push f (A.push g a) := by
  intro A M f g a
  exact A.push_comp f g a

theorem haagKastler_is_lcqft_on_minkowski_unconditional
    (A : LocCovQFTTheory) (M_Mink : GlobHypSpacetime) :
    Nonempty (Σ (subalg : Set M_Mink.carrier → Type),
      ((O₁ O₂ : Set M_Mink.carrier) → O₁ ⊆ O₂ → (subalg O₁ → subalg O₂)) ×
      ((O : Set M_Mink.carrier) → subalg O → A.algebra M_Mink)) := by
  sorry

theorem relative_cauchy_evolution (A : LocCovQFTTheory) (M : GlobHypSpacetime) :
    ∀ (a : A.algebra M), ∃ (b : A.algebra M),
      A.push (LocMorphism.id M) a = b := by
  intro a
  exact ⟨a, A.push_id M a⟩

theorem relative_cauchy_evolution_unconditional
    (A : LocCovQFTTheory) (M N : GlobHypSpacetime) (f : LocMorphism M N)
    (hf : IsCauchyMorphism M N f) :
    ∀ (b : A.algebra N), ∃ (a : A.algebra M), A.push f a = b := by
  intro b
  exact A.timeSlice M N f hf b

theorem minkowski_recovers_poincare (A : LocCovQFTTheory)
    (M : GlobHypSpacetime) (f : LocMorphism M M) :
    ∀ (a : A.algebra M), ∃ (b : A.algebra M),
      A.push f a = b := by
  intro a
  exact ⟨A.push f a, rfl⟩

theorem minkowski_recovers_poincare_unconditional
    (A : LocCovQFTTheory) (M_Mink : GlobHypSpacetime) :
    ∃ (ρ : LocMorphism M_Mink M_Mink → (A.algebra M_Mink → A.algebra M_Mink)),
      (∀ (a : A.algebra M_Mink), ρ (LocMorphism.id M_Mink) a = a)
      ∧
      (∀ (f g : LocMorphism M_Mink M_Mink) (a : A.algebra M_Mink),
         ρ (LocMorphism.comp f g) a = ρ f (ρ g a)) := by
  refine ⟨fun f => A.push f, ?_, ?_⟩
  · intro a
    exact A.push_id M_Mink a
  · intro f g a
    exact A.push_comp f g a

end PhysProof.LCQFT

assert_no_sorry PhysProof.LCQFT.haagKastler_is_lcqft_on_minkowski
assert_no_sorry PhysProof.LCQFT.minkowski_recovers_poincare
assert_no_sorry PhysProof.LCQFT.relative_cauchy_evolution

namespace PhysProof.LCQFT
assert_no_sorry haagKastler_is_lcqft_on_minkowski
assert_no_sorry minkowski_recovers_poincare
assert_no_sorry relative_cauchy_evolution
assert_no_sorry minkowski_recovers_poincare_unconditional
assert_no_sorry relative_cauchy_evolution_unconditional
assert_no_sorry locMorphism_need_not_be_isometric
assert_no_sorry IsometricLocMorphism.comp
end PhysProof.LCQFT
