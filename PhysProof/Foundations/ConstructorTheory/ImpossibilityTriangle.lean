import PhysProof.Foundations.ConstructorTheory.Task
import PhysProof.Foundations.ConstructorTheory.MassGapAsImpossibility
import PhysProof.Foundations.ConstructorTheory.InformationMedium
import Mathlib.Util.AssertNoSorry

/-! Impossibility Triangle — Fourth Triangle family in PhysProof's structural-foundations catalogue. -/

set_option linter.style.longLine false

namespace PhysProof
namespace ConstructorTheory

structure ImpossibilityTriangle where
  no_cloning_side : FundamentalImpossibility
  no_signaling_side : FundamentalImpossibility
  mass_gap_side : FundamentalImpossibility

def canonicalImpossibilityTriangle : ImpossibilityTriangle where
  no_cloning_side := FundamentalImpossibility.noCloning
  no_signaling_side := FundamentalImpossibility.noSignaling
  mass_gap_side := FundamentalImpossibility.massGap

theorem canonicalImpossibilityTriangle_no_cloning :
    canonicalImpossibilityTriangle.no_cloning_side =
      FundamentalImpossibility.noCloning := rfl

theorem canonicalImpossibilityTriangle_no_signaling :
    canonicalImpossibilityTriangle.no_signaling_side =
      FundamentalImpossibility.noSignaling := rfl

theorem canonicalImpossibilityTriangle_mass_gap :
    canonicalImpossibilityTriangle.mass_gap_side =
      FundamentalImpossibility.massGap := rfl

theorem no_cloning_ne_no_signaling :
    canonicalImpossibilityTriangle.no_cloning_side ≠
      canonicalImpossibilityTriangle.no_signaling_side := by
  decide

theorem no_signaling_ne_mass_gap :
    canonicalImpossibilityTriangle.no_signaling_side ≠
      canonicalImpossibilityTriangle.mass_gap_side := by
  decide

theorem no_cloning_ne_mass_gap :
    canonicalImpossibilityTriangle.no_cloning_side ≠
      canonicalImpossibilityTriangle.mass_gap_side := by
  decide

theorem triangle_sides_share_impossibility_type :
    (∃ _ : FundamentalImpossibility,
        canonicalImpossibilityTriangle.no_cloning_side =
          FundamentalImpossibility.noCloning) ∧
    (∃ _ : FundamentalImpossibility,
        canonicalImpossibilityTriangle.no_signaling_side =
          FundamentalImpossibility.noSignaling) ∧
    (∃ _ : FundamentalImpossibility,
        canonicalImpossibilityTriangle.mass_gap_side =
          FundamentalImpossibility.massGap) := by
  refine ⟨⟨FundamentalImpossibility.noCloning, rfl⟩,
          ⟨FundamentalImpossibility.noSignaling, rfl⟩,
          ⟨FundamentalImpossibility.massGap, rfl⟩⟩

theorem triangle_sides_pairwise_distinct :
    canonicalImpossibilityTriangle.no_cloning_side ≠
      canonicalImpossibilityTriangle.no_signaling_side ∧
    canonicalImpossibilityTriangle.no_signaling_side ≠
      canonicalImpossibilityTriangle.mass_gap_side ∧
    canonicalImpossibilityTriangle.no_cloning_side ≠
      canonicalImpossibilityTriangle.mass_gap_side := by
  refine ⟨?_, ?_, ?_⟩ <;> decide

example : True := by
  have _ := @quantum_no_cloning_from_constructors
  trivial

example : True := by
  have _ := @mass_gap_as_impossible_task
  trivial

end ConstructorTheory
end PhysProof

assert_no_sorry PhysProof.ConstructorTheory.canonicalImpossibilityTriangle_no_cloning
assert_no_sorry PhysProof.ConstructorTheory.canonicalImpossibilityTriangle_no_signaling
assert_no_sorry PhysProof.ConstructorTheory.canonicalImpossibilityTriangle_mass_gap
assert_no_sorry PhysProof.ConstructorTheory.no_cloning_ne_no_signaling
assert_no_sorry PhysProof.ConstructorTheory.no_signaling_ne_mass_gap
assert_no_sorry PhysProof.ConstructorTheory.no_cloning_ne_mass_gap
assert_no_sorry PhysProof.ConstructorTheory.triangle_sides_share_impossibility_type
assert_no_sorry PhysProof.ConstructorTheory.triangle_sides_pairwise_distinct
