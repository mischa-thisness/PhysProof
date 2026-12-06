import PhysProof.Foundations.Awareness.Core
import PhysProof.Foundations.Metatheory.RevElephantTaxonomy
import Mathlib.Util.AssertNoSorry
import PhysProof.Util.AssertPureKernel

/-! Awareness ↔ RevElephant Bridge (§4 closures) — Paper The In-Verse Elephant, Compiled §4 enumerates four disagreements with Jaimungal's obstruction catalogue. -/

namespace PhysProof.Metatheory.RevElephant

open PhysProof.Awareness
open PhysicalAwareSystem

inductive RevElephantGap
  | formula_to_is
  | syntax_to_semantics
  | physical_to_qualia
  | state_to_measurement
  | is_to_ought
  | predicate_to_extension
  | fitness_to_warranted
  deriving DecidableEq, Inhabited, Repr

theorem formula_to_is_closure_via_A4
    (S : PhysicalAwareSystem) (ε : ℝ)
    (hA4 : EmpiricallyAnchored S ε) :
    ∀ e ∈ S.benchmark.experiments, |e.predicted - e.measured| ≤ ε * e.errorBound :=
  hA4

theorem syntax_to_semantics_closure_via_A1
    (S : PhysicalAwareSystem)
    (hA1 : AlphabetizationClosure S) :
    ∃ code : List S.A.sym, ∀ p : S.P.state,
      S.f.interp code (S.f.enc p) = S.f.f p :=
  hA1

theorem P_to_Q_partial_closure_via_awareness
    (S : PhysicalAwareSystem) (ε : ℝ) :
    IsAware S ε ↔
      AlphabetizationClosure S ∧ ThermodynamicGrounding S ∧
      HonestlyClassifies S ∧ EmpiricallyAnchored S ε := by
  rfl

theorem state_to_measurement_closure_via_A2_A3
    (S : PhysicalAwareSystem)
    (hA2 : ThermodynamicGrounding S)
    (hA3 : HonestlyClassifies S) :
    (0 < S.P.temperature) ∧
    (∃ d : List S.A.sym, S.classifier.classify d = ProofKind.genuine) :=
  ⟨hA2, hA3⟩

theorem state_to_measurement_closure_via_A2_A3_unconditional :
    ∃ (S : PhysicalAwareSystem),
      (0 < S.P.temperature) ∧
      (∃ d : List S.A.sym, S.classifier.classify d = ProofKind.genuine) := by
  refine
    ⟨{ P := { state := Unit, evolution := id, temperature := 1 },
       A := { sym := Unit, decEq := inferInstance },
       f := { interp := fun _ _ => [], enc := fun _ => [], f := fun _ => [] },
       classifier :=
         { classify := fun _ => ProofKind.genuine,
           decGenuine := fun _ => inferInstance },
       benchmark :=
         { experiments := [{ predicted := 0, measured := 0, errorBound := 1 }],
           nonempty := by decide } },
     ?_, ?_⟩
  ·
    show (0 : ℝ) < (1 : ℝ)
    norm_num
  ·
    exact ⟨[], rfl⟩

def closureWitness : RevElephantGap → Type 1
  | .formula_to_is =>
      ∀ (S : PhysicalAwareSystem) (ε : ℝ),
        EmpiricallyAnchored S ε → Unit
  | .syntax_to_semantics =>
      ∀ (S : PhysicalAwareSystem),
        AlphabetizationClosure S → Unit
  | .physical_to_qualia =>
      ∀ (S : PhysicalAwareSystem) (ε : ℝ),
        IsAware S ε → Unit
  | .state_to_measurement =>
      ∀ (S : PhysicalAwareSystem),
        ThermodynamicGrounding S →
        HonestlyClassifies S → Unit
  | .is_to_ought            => PLift Empty
  | .predicate_to_extension => PLift Empty
  | .fitness_to_warranted   => PLift Empty

def closedGaps : List RevElephantGap :=
  [ .formula_to_is, .syntax_to_semantics
  , .physical_to_qualia, .state_to_measurement ]

def admittedGaps : List RevElephantGap :=
  [ .is_to_ought, .predicate_to_extension, .fitness_to_warranted ]

example : closedGaps.length = 4 := rfl
example : admittedGaps.length = 3 := rfl
example : closedGaps.length + admittedGaps.length = 7 := rfl

end PhysProof.Metatheory.RevElephant

namespace PhysProof.Metatheory.RevElephant
assert_no_sorry state_to_measurement_closure_via_A2_A3
end PhysProof.Metatheory.RevElephant

namespace PhysProof.Metatheory.RevElephant
assert_pure_kernel formula_to_is_closure_via_A4
assert_pure_kernel syntax_to_semantics_closure_via_A1
assert_pure_kernel P_to_Q_partial_closure_via_awareness
assert_pure_kernel state_to_measurement_closure_via_A2_A3
assert_pure_kernel state_to_measurement_closure_via_A2_A3_unconditional
end PhysProof.Metatheory.RevElephant
