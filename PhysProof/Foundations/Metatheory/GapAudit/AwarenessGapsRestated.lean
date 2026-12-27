import PhysProof.Foundations.Metatheory.GapAudit.AwarenessGaps
import PhysProof.Foundations.Awareness.Sun
import PhysProof.Foundations.Cognition.AwarenessBridge
import PhysProof.Foundations.Metatheory.HonestGaps
import PhysProof.Foundations.Metatheory.LanguageOfThought
import PhysProof.Foundations.Metatheory.ChiangTest

/-! Gap audit: AWARENESS gaps restated — Non-trivial restatements of the fourteen empty AWARENESS permanent-gap statements, with verdicts recorded in burst-sorries/restated-awareness.md. -/

set_option linter.style.longLine false

namespace PhysProof.GapAudit.Restated

open PhysProof.Awareness
open PhysProof.Awareness.PhysicalAwareSystem
open PhysProof.Awareness.AlphabetRelativity
open PhysProof.InformationTheory

def sun_alphabetization_closure_open_restated : Prop :=
  ∀ g : Alphabetizer sunSubstrate sunCharAlphabet, Closure g

def sun_honest_classifier_absent_restated : Prop :=
  ∀ c : HonestClassifier sunCharAlphabet,
    (∀ d, c.classify d = ProofKind.genuine → ∃ p, sunAlphabetizer.f p = d) →
      ∀ d, c.classify d ≠ ProofKind.genuine

def sun_empirical_self_coupling_open_restated : Prop :=
  ∀ S : PhysicalAwareSystem, S.P = sunSubstrate → EmpiricallyAnchored S 0.03

def smm_convergence_unexhibited_restated : Prop :=
  ∀ P : PhysProof.Cognition.ConvergenceProblem,
    PhysProof.Cognition.ProofTheoreticConvergence P →
      PhysProof.Cognition.SemanticConvergence P

def boxological_alignment_not_verification_restated : Prop :=
  ∀ P : PhysProof.Cognition.ConvergenceProblem,
    (∀ x y, P.actr.Proves x y) → (∀ x y, P.soar.Proves x y) → (∀ x y, P.sigma.Proves x y) →
      PhysProof.Cognition.SemanticConvergence P

def exogenous_parameters_unpriced_restated : Prop :=
  ∀ S : PhysProof.Cognition.ReflexiveSystem, S.SelfRepresenting →
    ∀ c, S.present c → S.modelsSelf c

def is_implies_ought_gap_restated : Prop :=
  ∀ (S T : PhysicalAwareSystem) (h : S.P = T.P) (moral : ∀ U : PhysicalAwareSystem, U.P.state → Prop),
    (∀ ε, EmpiricallyAnchored S ε ↔ EmpiricallyAnchored T ε) →
      ∀ p : S.P.state, moral S p ↔ moral T (cast (congrArg PhysicalSystem.state h) p)

def predicate_extension_gap_restated : Prop :=
  ∀ (A : DiscreteAlphabet) (pred determinate : List A.sym → Prop),
    (∃ b : List A.sym, ¬ determinate b) →
      ∃ (model1 model2 : List A.sym → Bool),
        (∀ x, determinate x → (model1 x = true ↔ pred x)) ∧
        (∀ x, determinate x → (model2 x = true ↔ pred x)) ∧
        model1 ≠ model2

def vagueness_ontological_gap_restated : Prop :=
  ∀ (bench : EmpiricalBenchmark), ∀ e ∈ bench.experiments, 0 ≤ e.errorBound

def single_channel_report_independence_gap_restated : Prop :=
  ∀ (S T : PhysicalAwareSystem), S.P = T.P →
    (∀ ε, IsAware S ε ↔ IsAware T ε) → S.benchmark = T.benchmark

def lot_positive_format_open_restated : Prop :=
  ∀ (P : PhysicalSystem) (A : DiscreteAlphabet) (g : Alphabetizer P A),
    Closure g → ∃ code, ∀ x, g.interp code x = x

def language_as_compression_tool_uncompared_restated : Prop :=
  ∀ {α : Type} [Fintype α] (d q : FinDist α), crossEntropy d d ≤ crossEntropy d q

def first_person_voice_tension_restated : Prop :=
  ∀ (S : PhysicalAwareSystem) (ε : ℝ), IsAware S ε →
    ∀ T : PhysicalAwareSystem, T.A = S.A → T.P = S.P → IsAware T ε

def structural_weightiness_gap_restated : Prop :=
  ∀ (S : PhysicalAwareSystem), AlphabetizationClosure S → ∀ ε, IsAware S ε

def badSunAlphabetizer : Alphabetizer sunSubstrate sunCharAlphabet where
  interp := fun _ _ => []
  enc := fun _ => []
  f := fun _ => ['a']

theorem sun_alphabetization_closure_open_restated_false :
    ¬ sun_alphabetization_closure_open_restated := by
  intro h
  obtain ⟨code, hc⟩ := h badSunAlphabetizer
  have h1 : ([] : List Char) = ['a'] := hc ()
  cases h1

theorem predicate_extension_gap_restated_holds :
    predicate_extension_gap_restated :=
  PhysProof.GapAudit.predicate_extension_gap_holds

end PhysProof.GapAudit.Restated
