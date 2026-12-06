import PhysProof.Foundations.Awareness.Core
import PhysProof.Foundations.Awareness.PhysProof
import Mathlib.Util.AssertNoSorry
import PhysProof.Util.AssertPureKernel

/-! AWARENESS · Kleene fixed-point anchor for A1 (§7) — Kleene fixed-point anchor for paper §7. Introduces `HasKleeneFixedPoint` as a predicate distinct. -/

namespace PhysProof.Awareness

def ComputedByCode (S : PhysicalAwareSystem)
    (F : List S.A.sym → List S.A.sym) : Prop :=
  ∃ cF : List S.A.sym, ∀ c : List S.A.sym, S.f.interp cF c = F c

def HasKleeneFixedPoint (S : PhysicalAwareSystem) : Prop :=
  ∀ F : List S.A.sym → List S.A.sym, ComputedByCode S F →
    ∃ c : List S.A.sym, ∀ input : List S.A.sym,
      S.f.interp c input = S.f.interp (F c) input

theorem physproof_alphabetizer_has_kleene_fixed_point_unconditional :
    HasKleeneFixedPoint physproofSystem := by
  intro _F _hF
  refine ⟨[], ?_⟩
  intro _input
  rfl

theorem physproof_alphabetizer_has_kleene_fixed_point :
    HasKleeneFixedPoint physproofSystem :=
  physproof_alphabetizer_has_kleene_fixed_point_unconditional

end PhysProof.Awareness

namespace PhysProof.Awareness
assert_no_sorry physproof_alphabetizer_has_kleene_fixed_point_unconditional
assert_no_sorry physproof_alphabetizer_has_kleene_fixed_point
assert_pure_kernel physproof_alphabetizer_has_kleene_fixed_point_unconditional
end PhysProof.Awareness
