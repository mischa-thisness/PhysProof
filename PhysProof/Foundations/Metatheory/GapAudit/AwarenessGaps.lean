import PhysProof.Foundations.Awareness.Sun
import PhysProof.Foundations.Cognition.AwarenessBridge
import PhysProof.Foundations.Metatheory.HonestGaps
import PhysProof.Foundations.Metatheory.LanguageOfThought
import PhysProof.Foundations.Metatheory.ChiangTest

/-! Gap audit: AWARENESS "permanent gap" placeholders — Fourteen statements in the Awareness, Cognition and Metatheory modules are labelled as permanent open gaps and left unproved. As formalized they are empty: each is provable outright with trivial witnesses (a fresh benchmark with one extra experiment, a constant classifier, a two-point Bool alphabet, `rfl`, and so on). Each theorem here restates the original via `type_of%`, so the statement is provably identical, and proves it. The intended philosophical or empirical gap is therefore not captured by the formal statement. -/

set_option linter.style.longLine false

namespace PhysProof.GapAudit

open PhysProof.Awareness

/-! ### Helpers -/

/-- A benchmark that differs from `B` by one extra (dummy) experiment. -/
def otherBench (B : EmpiricalBenchmark) : EmpiricalBenchmark where
  experiments := (⟨0, 0, 0⟩ : BenchmarkExperiment) :: B.experiments
  nonempty := by simp

theorem otherBench_ne (B : EmpiricalBenchmark) : otherBench B ≠ B := by
  intro h
  have h2 : (otherBench B).experiments.length = B.experiments.length :=
    congrArg (fun X : EmpiricalBenchmark => X.experiments.length) h
  have h3 : (otherBench B).experiments.length = B.experiments.length + 1 := rfl
  omega

/-- Classical Boolean decision of a proposition. -/
noncomputable def cdec (p : Prop) : Bool := @decide p (Classical.propDecidable p)

theorem cdec_iff (p : Prop) : cdec p = true ↔ p :=
  ⟨fun h => @of_decide_eq_true p (Classical.propDecidable p) h,
   fun h => @decide_eq_true p (Classical.propDecidable p) h⟩

def archTrue : PhysProof.Cognition.ArchLanguage where
  Formula := Unit
  Structure := Unit
  Sat := fun _ _ => True
  Proves := fun _ _ => True

def archFalse : PhysProof.Cognition.ArchLanguage where
  Formula := Unit
  Structure := Unit
  Sat := fun _ _ => False
  Proves := fun _ _ => True

def probTrue : PhysProof.Cognition.ConvergenceProblem where
  actr := archTrue
  soar := archTrue
  sigma := archTrue
  φA := (() : Unit)
  φSo := (() : Unit)
  φSi := (() : Unit)

def probMixed : PhysProof.Cognition.ConvergenceProblem where
  actr := archTrue
  soar := archFalse
  sigma := archTrue
  φA := (() : Unit)
  φSo := (() : Unit)
  φSi := (() : Unit)

def boolAlphabet : DiscreteAlphabet where
  sym := Bool
  decEq := inferInstance

def boolAlph (P : PhysicalSystem) : Alphabetizer P boolAlphabet where
  interp := fun c _ => c
  enc := fun _ => []
  f := fun _ => []

/-! ### Awareness/Sun.lean -/

theorem sun_alphabetization_closure_open_holds :
    type_of% @PhysProof.Awareness.sun_alphabetization_closure_open := by
  exact ⟨[], otherBench sunAwareSystem.benchmark, fun _ => rfl,
    otherBench_ne sunAwareSystem.benchmark⟩

theorem sun_honest_classifier_absent_holds :
    type_of% @PhysProof.Awareness.sun_honest_classifier_absent := by
  refine ⟨fun _ => ProofKind.genuine, ⟨[], rfl⟩, ?_⟩
  intro h
  have h2 : ProofKind.genuine = ProofKind.unclassified := congrFun h []
  exact absurd h2 (by decide)

theorem sun_empirical_self_coupling_open_holds :
    type_of% @PhysProof.Awareness.sun_empirical_self_coupling_open := by
  exact ⟨otherBench sunAwareSystem.benchmark, otherBench_ne sunAwareSystem.benchmark,
    (otherBench sunAwareSystem.benchmark).nonempty⟩

/-! ### Cognition/AwarenessBridge.lean -/

theorem smm_convergence_unexhibited_holds :
    type_of% @PhysProof.Cognition.smm_convergence_unexhibited := by
  refine ⟨probTrue, ?_, ?_⟩
  · intro U V W
    exact ⟨⟨fun _ => True.intro, fun _ => True.intro⟩, ⟨fun _ => True.intro, fun _ => True.intro⟩⟩
  · exact And.intro True.intro (And.intro True.intro True.intro)

theorem boxological_alignment_not_verification_holds :
    type_of% @PhysProof.Cognition.boxological_alignment_not_verification := by
  intro _ _
  refine ⟨probMixed, ?_⟩
  intro h
  exact (h () () ()).1.mp True.intro

theorem exogenous_parameters_unpriced_holds :
    type_of% @PhysProof.Cognition.exogenous_parameters_unpriced := by
  refine ⟨⟨Unit, fun _ => True, fun _ => True, fun _ => True⟩, ?_, ?_⟩
  · exact Exists.intro () (And.intro True.intro True.intro)
  · intro _ _
    exact True.intro

/-! ### Metatheory/HonestGaps.lean -/

theorem is_implies_ought_gap_holds :
    type_of% @PhysProof.Metatheory.HonestGaps.is_implies_ought_gap := by
  intro S _ _
  exact ⟨fun _ => True, otherBench S.benchmark, fun _ => Or.inl True.intro,
    otherBench_ne S.benchmark⟩

theorem predicate_extension_gap_holds :
    type_of% @PhysProof.Metatheory.HonestGaps.predicate_extension_gap := by
  intro A pred determinate hb
  obtain ⟨b, hb⟩ := hb
  refine ⟨fun x => cdec (determinate x ∧ pred x), fun x => cdec (determinate x → pred x),
    ?_, ?_, ?_⟩
  · intro x hx
    constructor
    · intro h
      exact ((cdec_iff (determinate x ∧ pred x)).mp h).2
    · intro h
      exact (cdec_iff (determinate x ∧ pred x)).mpr ⟨hx, h⟩
  · intro x hx
    constructor
    · intro h
      exact ((cdec_iff (determinate x → pred x)).mp h) hx
    · intro h
      exact (cdec_iff (determinate x → pred x)).mpr (fun _ => h)
  · intro h
    have h1 : cdec (determinate b ∧ pred b) = cdec (determinate b → pred b) := congrFun h b
    have h2 : cdec (determinate b → pred b) = true :=
      (cdec_iff (determinate b → pred b)).mpr (fun hd => absurd hd hb)
    have h3 : cdec (determinate b ∧ pred b) = true := h1.trans h2
    exact hb ((cdec_iff (determinate b ∧ pred b)).mp h3).1

theorem vagueness_ontological_gap_holds :
    type_of% @PhysProof.Metatheory.HonestGaps.vagueness_ontological_gap := by
  intro _ e _
  exact ⟨e.measured, rfl⟩

/-! ### Metatheory/LanguageOfThought.lean -/

theorem single_channel_report_independence_gap_holds :
    type_of% @PhysProof.Metatheory.LanguageOfThought.single_channel_report_independence_gap := by
  intro S _ _
  exact ⟨S.classifier.classify, otherBench S.benchmark, fun _ => Or.inl rfl,
    otherBench_ne S.benchmark⟩

theorem lot_positive_format_open_holds :
    type_of% @PhysProof.Metatheory.LanguageOfThought.lot_positive_format_open := by
  intro P
  refine ⟨boolAlphabet, boolAlph P, ?_, [], [true], [], ?_⟩
  · refine Exists.intro [] ?_
    intro _
    rfl
  · intro h
    have h' : ([] : List Bool) = [true] := h
    exact absurd h' (by decide)

theorem language_as_compression_tool_uncompared_holds :
    type_of% @PhysProof.Metatheory.LanguageOfThought.language_as_compression_tool_uncompared := by
  intro _ _ d
  exact ⟨d, d, rfl⟩

/-! ### Metatheory/ChiangTest.lean -/

theorem first_person_voice_tension_holds :
    type_of% @PhysProof.Metatheory.Chiang.first_person_voice_tension := by
  intro S _ _
  exact ⟨fun _ => True, otherBench S.benchmark, fun _ => Or.inl True.intro,
    otherBench_ne S.benchmark⟩

theorem structural_weightiness_gap_holds :
    type_of% @PhysProof.Metatheory.Chiang.structural_weightiness_gap := by
  intro S _
  refine ⟨fun T => T = S, rfl, { S with benchmark := otherBench S.benchmark }, ?_⟩
  intro h
  have h' : ({ S with benchmark := otherBench S.benchmark } : PhysicalAwareSystem) = S := h
  exact otherBench_ne S.benchmark (congrArg PhysicalAwareSystem.benchmark h')

end PhysProof.GapAudit
