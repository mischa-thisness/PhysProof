import PhysProof.Foundations.ItFromBit.ShortGapDetector
import Mathlib.Data.Finset.Card
import Mathlib.Logic.Relation

/-! Certification around untrusted program search — This module adds the incumbent algorithm and refinement invariant. -/

namespace PhysProof.ItFromBit.CertifiedSuperoptimization

universe u v w

structure Problem (Program : Type u) (Input : Type v) (Output : Type w) where
  run : Program → Input → Option Output
  expected : Input → Output
  domain : Finset Input
  cost : Program → Nat

variable {Program : Type u} {Input : Type v} {Output : Type w}

def Passes (P : Problem Program Input Output) (tests : Finset Input) (p : Program) : Prop :=
  ∀ x ∈ tests, P.run p x = some (P.expected x)

instance [DecidableEq Output] (P : Problem Program Input Output)
    (tests : Finset Input) (p : Program) : Decidable (Passes P tests p) := by
  unfold Passes
  infer_instance

def check [DecidableEq Output] (P : Problem Program Input Output) (p : Program) : Bool :=
  decide (Passes P P.domain p)

theorem check_iff [DecidableEq Output] (P : Problem Program Input Output) (p : Program) :
    check P p = true ↔ Passes P P.domain p := by
  simp [check]

def accept [DecidableEq Output] (P : Problem Program Input Output)
    (incumbent candidate : Program) : Program :=
  if check P candidate && decide (P.cost candidate ≤ P.cost incumbent)
  then candidate else incumbent

def search [DecidableEq Output] (P : Problem Program Input Output)
    (incumbent : Program) (proposals : List Program) : Program :=
  proposals.foldl (accept P) incumbent

theorem accept_preserves [DecidableEq Output] (P : Problem Program Input Output)
    (incumbent candidate : Program) (h : Passes P P.domain incumbent) :
    Passes P P.domain (accept P incumbent candidate) ∧
      P.cost (accept P incumbent candidate) ≤ P.cost incumbent := by
  unfold accept
  split
  · rename_i hcheck
    have hc : check P candidate = true ∧ P.cost candidate ≤ P.cost incumbent := by
      simpa only [Bool.and_eq_true, decide_eq_true_eq] using hcheck
    exact ⟨(check_iff P candidate).mp hc.1, hc.2⟩
  · exact ⟨h, le_rfl⟩

theorem search_preserves [DecidableEq Output] (P : Problem Program Input Output)
    (incumbent : Program) (proposals : List Program) (h : Passes P P.domain incumbent) :
    Passes P P.domain (search P incumbent proposals) ∧
      P.cost (search P incumbent proposals) ≤ P.cost incumbent := by
  induction proposals generalizing incumbent with
  | nil => exact ⟨h, le_rfl⟩
  | cons candidate rest ih =>
    have hs := accept_preserves P incumbent candidate h
    have hr := ih (accept P incumbent candidate) hs.1
    exact ⟨hr.1, hr.2.trans hs.2⟩

theorem accept_of_passes [DecidableEq Output] (P : Problem Program Input Output)
    (incumbent candidate : Program) (h : Passes P P.domain candidate)
    (hc : P.cost candidate ≤ P.cost incumbent) :
    accept P incumbent candidate = candidate := by
  simp [accept, (check_iff P candidate).mpr h, hc]

theorem checked_isSome [DecidableEq Output] (P : Problem Program Input Output)
    (p : Program) (h : check P p = true) {x : Input} (hx : x ∈ P.domain) :
    (P.run p x).isSome = true := by
  rw [(check_iff P p).mp h x hx]
  rfl

def counterexamples [DecidableEq Output] (P : Problem Program Input Output)
    (p : Program) : Finset Input :=
  P.domain.filter fun x => P.run p x ≠ some (P.expected x)

theorem counterexamples_nonempty_iff [DecidableEq Output]
    (P : Problem Program Input Output) (p : Program) :
    (counterexamples P p).Nonempty ↔ ¬ Passes P P.domain p := by
  simp only [counterexamples, Finset.filter_nonempty_iff, Passes]
  simp

def refine [DecidableEq Input] (tests : Finset Input) (x : Input) : Finset Input :=
  insert x tests

theorem refinement_progress [DecidableEq Input] [DecidableEq Output]
    (P : Problem Program Input Output) (tests : Finset Input) (p : Program)
    (hpass : Passes P tests p) {x : Input} (hx : x ∈ counterexamples P p) :
    x ∉ tests ∧ (refine tests x).card = tests.card + 1 ∧
      ¬ Passes P (refine tests x) p := by
  have hbad := (Finset.mem_filter.mp hx).2
  have hfresh : x ∉ tests := fun hm => hbad (hpass x hm)
  refine ⟨hfresh, Finset.card_insert_of_notMem hfresh, ?_⟩
  intro hnew
  exact hbad (hnew x (Finset.mem_insert_self x tests))

theorem refinement_count_bound
    (domain : Finset Input) (tests : Nat → Finset Input) (n : Nat)
    (hsub : tests n ⊆ domain)
    (hgrow : ∀ k < n, (tests (k + 1)).card = (tests k).card + 1) :
    (tests 0).card + n ≤ domain.card := by
  have hcard : ∀ k ≤ n, (tests k).card = (tests 0).card + k := by
    intro k hk
    induction k with
    | zero => omega
    | succ k ih =>
      rw [hgrow k (by omega), ih (by omega)]
      omega
  rw [← hcard n le_rfl]
  exact Finset.card_le_card hsub

theorem passes_refine_mono [DecidableEq Input] (P : Problem Program Input Output)
    (tests : Finset Input) (x : Input) (p : Program)
    (h : Passes P (refine tests x) p) : Passes P tests p := by
  intro y hy
  exact h y (Finset.mem_insert_of_mem hy)

def sampleProblem : Problem Bool Bool Bool where
  run p x := some (p && x)
  expected := id
  domain := {false, true}
  cost p := if p then 2 else 1

theorem samples_insufficient :
    Passes sampleProblem {false} false ∧
      check sampleProblem false = false ∧
      accept sampleProblem true false = true := by
  decide +kernel

example : search sampleProblem true [false, false, true, false] = true := by
  decide +kernel

example : check (Problem.mk (fun (_ : Unit) (_ : Bool) => none)
    id {false, true} (fun _ => 0)) () = false := by
  decide +kernel

def runNots : Nat → Bool → Bool
  | 0, b => b
  | n + 1, b => !(runNots n b)

def notProblem : Problem Nat Bool Bool where
  run n b := some (runNots n b)
  expected := id
  domain := {false, true}
  cost := id

def NotMove (p q : Nat) : Prop := p + 1 = q ∨ q + 1 = p

theorem not_no_correct_move {q : Nat} (hmove : NotMove 2 q) :
    ¬ Passes notProblem notProblem.domain q := by
  have hq : q = 1 ∨ q = 3 := by unfold NotMove at hmove; omega
  rcases hq with rfl | rfl <;> decide +kernel

theorem not_no_correct_path :
    ¬ Relation.ReflTransGen
      (fun p q => NotMove p q ∧ Passes notProblem notProblem.domain q) 2 0 := by
  intro h
  have hfixed : ∀ {q : Nat}, Relation.ReflTransGen
      (fun p q => NotMove p q ∧ Passes notProblem notProblem.domain q) 2 q → q = 2 := by
    intro q hpath
    induction hpath with
    | refl => rfl
    | @tail b c _ hstep ih =>
      subst b
      exact False.elim (not_no_correct_move hstep.1 hstep.2)
  have := hfixed h
  omega

theorem not_path_through_wrong_candidate :
    NotMove 2 1 ∧ NotMove 1 0 ∧
      check notProblem 2 = true ∧ check notProblem 1 = false ∧
      check notProblem 0 = true ∧
      accept notProblem 2 1 = 2 ∧ search notProblem 2 [1, 0] = 0 ∧
      notProblem.cost 0 < notProblem.cost 2 := by
  unfold NotMove
  decide +kernel

open PhysProof.Interpretability PhysProof.ItFromBit.ShortGapDetector

def gapProblem (spectra : Finset FiniteSpectrum) (fuel : Nat) :
    Problem (List BFInstruction) FiniteSpectrum (List UInt8) where
  run p spec := bfRunOnInput p (encodeUnary spec) fuel
  expected spec := [if hasGap spec then 1 else 0]
  domain := spectra
  cost := flatCount

theorem gap_passes_iff (spectra : Finset FiniteSpectrum) (fuel : Nat)
    (p : List BFInstruction) :
    Passes (gapProblem spectra fuel) spectra p ↔
      BFFuelBoundedMeets spectra encodeUnary fuel p gapOracle := Iff.rfl

theorem gap_initial_passes (spectra : Finset FiniteSpectrum) (fuel : Nat)
    (hfuel : ∀ spec ∈ spectra, (encodeUnary spec).length * 25 + 1200 ≤ fuel) :
    Passes (gapProblem spectra fuel) spectra gapDetectorUnaryAST :=
  (gap_passes_iff spectra fuel _).mpr (gapDetector_meets_gapOracle spectra fuel hfuel)

theorem gap_tiny_passes (spectra : Finset FiniteSpectrum) (fuel : Nat)
    (hfuel : ∀ spec ∈ spectra, (encodeUnary spec).length * 25 + 1200 ≤ fuel) :
    Passes (gapProblem spectra fuel) spectra tinyGapDetector := by
  intro spec hs
  change bfRunOnInput tinyGapDetector (encodeUnary spec) fuel = _
  rw [tinyGapDetector_agrees_on_encodings spec fuel (hfuel spec hs)]
  exact gapDetectorUnary_correct spec fuel (hfuel spec hs)

theorem gap_accepts_tiny (spectra : Finset FiniteSpectrum) (fuel : Nat)
    (hfuel : ∀ spec ∈ spectra, (encodeUnary spec).length * 25 + 1200 ≤ fuel) :
    accept (gapProblem spectra fuel) gapDetectorUnaryAST tinyGapDetector = tinyGapDetector := by
  apply accept_of_passes _ _ _ (gap_tiny_passes spectra fuel hfuel)
  change flatCount tinyGapDetector ≤ flatCount gapDetectorUnaryAST
  rw [flatCount_tinyGapDetector, flatCount_gapDetectorUnaryAST]
  decide

theorem gapSearch_with_tiny (spectra : Finset FiniteSpectrum) (fuel : Nat)
    (hfuel : ∀ spec ∈ spectra, (encodeUnary spec).length * 25 + 1200 ≤ fuel)
    (rest : List (List BFInstruction)) :
    BFFuelBoundedMeets spectra encodeUnary fuel
        (search (gapProblem spectra fuel) gapDetectorUnaryAST (tinyGapDetector :: rest))
        gapOracle ∧
      flatCount (search (gapProblem spectra fuel) gapDetectorUnaryAST
        (tinyGapDetector :: rest)) ≤ 19 := by
  have hstart := gap_tiny_passes spectra fuel hfuel
  have h := search_preserves (gapProblem spectra fuel) tinyGapDetector rest hstart
  simp only [search, List.foldl_cons, gap_accepts_tiny spectra fuel hfuel]
  exact ⟨(gap_passes_iff spectra fuel _).mp h.1,
    by simpa only [gapProblem, search, flatCount_tinyGapDetector] using h.2⟩

theorem tiny_rejected_off_image (inputs : Finset (List UInt8))
    (hinput : [2, 1] ∈ inputs) (fuel : Nat) (hfuel : 1250 ≤ fuel) :
    ¬ BFFuelBoundedAgree inputs fuel tinyGapDetector gapDetectorUnaryAST := by
  intro h
  exact tinyGapDetector_differs_off_image_fuel fuel hfuel (h [2, 1] hinput)

example : accept (gapProblem {[0, 2], [0, 1]} 1300)
    gapDetectorUnaryAST tinyGapDetector = tinyGapDetector := by
  apply gap_accepts_tiny
  intro spec hs
  simp only [Finset.mem_insert, Finset.mem_singleton] at hs
  rcases hs with rfl | rfl <;> decide +kernel

assert_pure_kernel check_iff
assert_pure_kernel accept_preserves
assert_pure_kernel search_preserves
assert_pure_kernel checked_isSome
assert_pure_kernel counterexamples_nonempty_iff
assert_pure_kernel refinement_progress
assert_pure_kernel refinement_count_bound
assert_pure_kernel samples_insufficient
assert_pure_kernel not_no_correct_path
assert_pure_kernel not_path_through_wrong_candidate
assert_pure_kernel gap_accepts_tiny
assert_pure_kernel gapSearch_with_tiny
assert_pure_kernel tiny_rejected_off_image

end PhysProof.ItFromBit.CertifiedSuperoptimization
