import PhysProof.Util.HeadlineScope
import PhysProof.Util.AssertPureKernel
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Util.AssertNoSorry

/-! Statement Fidelity — Tao SAIR claim tags, 0F5X premise vacuity, and bound collapse. -/

set_option linter.style.longLine false

namespace PhysProof.Metatheory.StatementFidelity

inductive SAIRClaimTag
  | proved
  | leanVerified
  | computed
  | cited
  | heuristic
  | conjectured
  deriving DecidableEq, Inhabited, Repr, BEq

def SAIRClaimTag.epistemicRank : SAIRClaimTag → ℕ
  | .conjectured  => 0
  | .heuristic    => 1
  | .cited        => 2
  | .computed     => 3
  | .leanVerified => 4
  | .proved       => 5

def gradeRank : PhysProof.HeadlineScope.Grade → ℕ
  | .statementOnly => 0
  | .toyModel      => 1
  | .conditionalOn => 2
  | .specialCase   => 3
  | .clauses       => 4
  | .whole         => 5
  | .moreGeneral   => 5
  | .refutes       => 5

def maxAdmissibleGrade : SAIRClaimTag → PhysProof.HeadlineScope.Grade
  | .conjectured  => .statementOnly
  | .heuristic    => .toyModel
  | .cited        => .conditionalOn
  | .computed     => .clauses
  | .leanVerified => .whole
  | .proved       => .whole

def GradeRespectsTag (tag : SAIRClaimTag) (g : PhysProof.HeadlineScope.Grade) : Prop :=
  gradeRank g ≤ gradeRank (maxAdmissibleGrade tag)

theorem maxAdmissibleGrade_monotone {t₁ t₂ : SAIRClaimTag}
    (h : t₁.epistemicRank ≤ t₂.epistemicRank) :
    gradeRank (maxAdmissibleGrade t₁) ≤ gradeRank (maxAdmissibleGrade t₂) := by
  cases t₁ <;> cases t₂ <;> simp_all [SAIRClaimTag.epistemicRank, maxAdmissibleGrade, gradeRank]

theorem conjectured_cannot_claim_content {g : PhysProof.HeadlineScope.Grade}
    (h : GradeRespectsTag .conjectured g) : g.claimsContent = false := by
  cases g <;> simp_all [GradeRespectsTag, maxAdmissibleGrade, gradeRank,
    PhysProof.HeadlineScope.Grade.claimsContent]

theorem heuristic_cannot_claim_full {g : PhysProof.HeadlineScope.Grade}
    (h : GradeRespectsTag .heuristic g) : g.claimsFullResult = false := by
  cases g <;> simp_all [GradeRespectsTag, maxAdmissibleGrade, gradeRank,
    PhysProof.HeadlineScope.Grade.claimsFullResult]

theorem cited_cannot_claim_full {g : PhysProof.HeadlineScope.Grade}
    (h : GradeRespectsTag .cited g) : g.claimsFullResult = false := by
  cases g <;> simp_all [GradeRespectsTag, maxAdmissibleGrade, gradeRank,
    PhysProof.HeadlineScope.Grade.claimsFullResult]

theorem leanVerified_strictly_below_proved :
    SAIRClaimTag.leanVerified.epistemicRank < SAIRClaimTag.proved.epistemicRank ∧
      SAIRClaimTag.leanVerified ≠ SAIRClaimTag.proved := by
  decide

theorem statementOnly_never_claims_content :
    PhysProof.HeadlineScope.Grade.statementOnly.claimsContent = false ∧
      PhysProof.HeadlineScope.Grade.statementOnly.claimsFullResult = false := by
  decide

def PredicativeSpec (α : Type*) (P Q : α → Prop) : Prop :=
  ∀ x : α, P x → Q x

def HasWitness (α : Type*) (P : α → Prop) : Prop :=
  ∃ x : α, P x

theorem unwitnessed_spec_proves_all {α : Type*} {P : α → Prop}
    (h : ¬ HasWitness α P) (Q : α → Prop) :
    PredicativeSpec α P Q :=
  fun x hx => False.elim (h ⟨x, hx⟩)

theorem unwitnessed_spec_proves_contradiction {α : Type*} {P : α → Prop}
    (h : ¬ HasWitness α P) (Q : α → Prop) :
    PredicativeSpec α P Q ∧ PredicativeSpec α P (fun x => ¬ Q x) :=
  ⟨unwitnessed_spec_proves_all h Q, unwitnessed_spec_proves_all h (fun x => ¬ Q x)⟩

theorem witness_blocks_contradictory_specs {α : Type*} {P : α → Prop}
    (h : HasWitness α P) (Q : α → Prop) :
    ¬ (PredicativeSpec α P Q ∧ PredicativeSpec α P (fun x => ¬ Q x)) := by
  rintro ⟨hQ, hNQ⟩
  obtain ⟨x, hx⟩ := h
  exact hNQ x hx (hQ x hx)

theorem hasWitness_iff_exists_uncontradicted_spec {α : Type*} (P : α → Prop) :
    HasWitness α P ↔
      ∃ Q : α → Prop, ¬ (PredicativeSpec α P Q ∧ PredicativeSpec α P (fun x => ¬ Q x)) := by
  constructor
  · intro h
    exact ⟨fun _ => True, witness_blocks_contradictory_specs h (fun _ => True)⟩
  · rintro ⟨Q, hQ⟩
    by_contra hno
    exact hQ (unwitnessed_spec_proves_contradiction hno Q)

theorem witness_separation_concrete :
    (∀ Q : ℕ → Prop,
      PredicativeSpec ℕ (fun n => n < 0) Q ∧ PredicativeSpec ℕ (fun n => n < 0) (fun n => ¬ Q n)) ∧
    ¬ (PredicativeSpec ℕ (fun n => 0 < n) (fun n => n = 1) ∧
      PredicativeSpec ℕ (fun n => 0 < n) (fun n => ¬ (n = 1))) := by
  refine ⟨fun Q => unwitnessed_spec_proves_contradiction ?_ Q,
    witness_blocks_contradictory_specs ⟨1, Nat.zero_lt_one⟩ (fun n => n = 1)⟩
  rintro ⟨n, hn⟩
  exact Nat.not_lt_zero n hn

def ParametricSpec {ι : Type*} (Regime : ι → Prop) (α : ι → Type*)
    (Premise : ∀ i, α i → Prop) (Q : ∀ i, α i → Prop) : Prop :=
  ∀ i, Regime i → ∀ x : α i, Premise i x → Q i x

def HasParametricWitness {ι : Type*} (Regime : ι → Prop) (α : ι → Type*)
    (Premise : ∀ i, α i → Prop) : Prop :=
  ∀ i, Regime i → ∃ x : α i, Premise i x

theorem tail_vacuous_spec_proves_contradiction {ι : Type*} {Regime : ι → Prop}
    {α : ι → Type*} {Premise : ∀ i, α i → Prop}
    (hvac : ∃ i, Regime i ∧ ¬ ∃ x : α i, Premise i x) (Q : ∀ i, α i → Prop) :
    ∃ i, Regime i ∧
      (∀ x : α i, Premise i x → Q i x) ∧
      (∀ x : α i, Premise i x → ¬ Q i x) := by
  obtain ⟨i, hi, hno⟩ := hvac
  exact ⟨i, hi, fun x hx => False.elim (hno ⟨x, hx⟩), fun x hx => False.elim (hno ⟨x, hx⟩)⟩

theorem parametric_witness_blocks_regime_contradiction {ι : Type*} {Regime : ι → Prop}
    {α : ι → Type*} {Premise : ∀ i, α i → Prop}
    (hw : HasParametricWitness Regime α Premise) {i : ι} (hi : Regime i)
    (Q : ∀ i, α i → Prop) :
    ¬ ((∀ x : α i, Premise i x → Q i x) ∧ (∀ x : α i, Premise i x → ¬ Q i x)) := by
  rintro ⟨hQ, hNQ⟩
  obtain ⟨x, hx⟩ := hw i hi
  exact hNQ x hx (hQ x hx)

theorem parametric_witness_blocks_global_contradiction {ι : Type*} {Regime : ι → Prop}
    {α : ι → Type*} {Premise : ∀ i, α i → Prop}
    (hreg : ∃ i, Regime i) (hw : HasParametricWitness Regime α Premise)
    (Q : ∀ i, α i → Prop) :
    ¬ (ParametricSpec Regime α Premise Q ∧
      ParametricSpec Regime α Premise (fun i x => ¬ Q i x)) := by
  rintro ⟨hQ, hNQ⟩
  obtain ⟨i, hi⟩ := hreg
  exact parametric_witness_blocks_regime_contradiction hw hi Q ⟨hQ i hi, hNQ i hi⟩

theorem hasParametricWitness_iff_no_contradictory_regime_spec {ι : Type*}
    (Regime : ι → Prop) (α : ι → Type*) (Premise : ∀ i, α i → Prop) :
    HasParametricWitness Regime α Premise ↔
      ∀ i, Regime i →
        ∃ Q : α i → Prop,
          ¬ ((∀ x : α i, Premise i x → Q x) ∧ (∀ x : α i, Premise i x → ¬ Q x)) := by
  constructor
  · intro hw i hi
    exact ⟨fun _ => True,
      parametric_witness_blocks_regime_contradiction hw hi (fun _ _ => True)⟩
  · intro h i hi
    obtain ⟨Q, hQ⟩ := h i hi
    by_contra hno
    exact hQ ⟨fun x hx => False.elim (hno ⟨x, hx⟩), fun x hx => False.elim (hno ⟨x, hx⟩)⟩

def SinglePointOnlyPremise (N : ℕ) (k : ℕ) : Prop :=
  N = 0 ∧ k = 0

def ThresholdWitnessPremise (N : ℕ) (k : ℕ) : Prop :=
  16 ≤ N ∧ k = N

theorem parametric_witness_nat_threshold_separation :
    (∃ k : ℕ, SinglePointOnlyPremise 0 k) ∧
    (¬ HasParametricWitness (fun N : ℕ => 16 ≤ N) (fun _ => ℕ) SinglePointOnlyPremise) ∧
    (∀ Q : ℕ → ℕ → Prop,
      ParametricSpec (fun N : ℕ => 16 ≤ N) (fun _ => ℕ) SinglePointOnlyPremise Q ∧
      ParametricSpec (fun N : ℕ => 16 ≤ N) (fun _ => ℕ) SinglePointOnlyPremise
        (fun N k => ¬ Q N k)) ∧
    HasParametricWitness (fun N : ℕ => 16 ≤ N) (fun _ => ℕ) ThresholdWitnessPremise ∧
    (∀ N : ℕ, 16 ≤ N →
      ¬ ((∀ k : ℕ, ThresholdWitnessPremise N k → k = 0) ∧
        (∀ k : ℕ, ThresholdWitnessPremise N k → k ≠ 0))) := by
  have h16 : (16 : ℕ) ≤ 16 := le_rfl
  have hSingleEmpty : ∀ N : ℕ, 16 ≤ N → ¬ ∃ k : ℕ, SinglePointOnlyPremise N k := by
    rintro N hN ⟨k, hN0, _⟩
    omega
  have hThresh : HasParametricWitness (fun N : ℕ => 16 ≤ N) (fun _ => ℕ) ThresholdWitnessPremise :=
    fun N hN => ⟨N, hN, rfl⟩
  refine ⟨⟨0, rfl, rfl⟩, ?_, ?_, hThresh, ?_⟩
  · intro hw
    exact hSingleEmpty 16 h16 (hw 16 h16)
  · intro Q
    exact ⟨fun N hN k hk => False.elim (hSingleEmpty N hN ⟨k, hk⟩),
      fun N hN k hk => False.elim (hSingleEmpty N hN ⟨k, hk⟩)⟩
  · intro N hN
    exact parametric_witness_blocks_regime_contradiction hThresh hN (fun _ k => k = 0)

theorem quantifier_nesting_order_strict :
    ∃ f : ℕ → ℕ → Prop,
      (∀ V : ℕ, ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → f V N) ∧
      ¬ (∃ N₀ : ℕ, ∀ V : ℕ, ∀ N : ℕ, N₀ ≤ N → f V N) := by
  refine ⟨fun V N => V ≤ N, fun V => ⟨V, fun _ hN => hN⟩, ?_⟩
  rintro ⟨N₀, h⟩
  have hbad := h (N₀ + 1) N₀ le_rfl
  omega

def AdditiveBoundSpec {α : Type*} (lhs rhs : α → ℝ) : Prop :=
  ∃ C : ℝ, ∀ x : α, lhs x ≤ rhs x + C

def NonnegRHS {α : Type*} (rhs : α → ℝ) : Prop :=
  ∀ x : α, 0 ≤ rhs x

theorem collapsed_lhs_satisfies_every_nonneg_bound {α : Type*} {f g : α → ℝ}
    (hcol : ∀ x : α, f x + g x ≤ 0) {rhs : α → ℝ} (hrhs : NonnegRHS rhs) :
    AdditiveBoundSpec (fun x => f x + g x) rhs :=
  ⟨0, fun x => by linarith [hcol x, hrhs x]⟩

theorem nontrivial_bound_requires_positive_lhs {α : Type*} {f g : α → ℝ}
    (hfail : ∃ rhs : α → ℝ, NonnegRHS rhs ∧ ¬ AdditiveBoundSpec (fun x => f x + g x) rhs) :
    ∃ x : α, 0 < f x + g x := by
  by_contra h
  obtain ⟨rhs, hrhs, hnot⟩ := hfail
  exact hnot (collapsed_lhs_satisfies_every_nonneg_bound
    (fun x => not_lt.mp fun hpos => h ⟨x, hpos⟩) hrhs)

theorem additive_collapse_separation_concrete :
    (∀ rhs : ℕ → ℝ, NonnegRHS rhs →
      AdditiveBoundSpec (fun n : ℕ => (n : ℝ) + (-(n : ℝ))) rhs) ∧
    ¬ AdditiveBoundSpec (fun n : ℕ => (2 * (n : ℝ)) + (-(n : ℝ))) (fun _ => 0) := by
  refine ⟨fun rhs hrhs => collapsed_lhs_satisfies_every_nonneg_bound
    (fun n => by linarith) hrhs, ?_⟩
  rintro ⟨C, hC⟩
  obtain ⟨n, hn⟩ := exists_nat_gt C
  have h := hC n
  linarith

assert_no_sorry maxAdmissibleGrade_monotone
assert_no_sorry conjectured_cannot_claim_content
assert_no_sorry heuristic_cannot_claim_full
assert_no_sorry cited_cannot_claim_full
assert_no_sorry leanVerified_strictly_below_proved
assert_no_sorry statementOnly_never_claims_content
assert_no_sorry unwitnessed_spec_proves_all
assert_no_sorry unwitnessed_spec_proves_contradiction
assert_no_sorry witness_blocks_contradictory_specs
assert_no_sorry hasWitness_iff_exists_uncontradicted_spec
assert_no_sorry witness_separation_concrete
assert_no_sorry tail_vacuous_spec_proves_contradiction
assert_no_sorry parametric_witness_blocks_regime_contradiction
assert_no_sorry parametric_witness_blocks_global_contradiction
assert_no_sorry hasParametricWitness_iff_no_contradictory_regime_spec
assert_no_sorry parametric_witness_nat_threshold_separation
assert_no_sorry quantifier_nesting_order_strict
assert_no_sorry collapsed_lhs_satisfies_every_nonneg_bound
assert_no_sorry nontrivial_bound_requires_positive_lhs
assert_no_sorry additive_collapse_separation_concrete

assert_pure_kernel maxAdmissibleGrade_monotone
assert_pure_kernel conjectured_cannot_claim_content
assert_pure_kernel heuristic_cannot_claim_full
assert_pure_kernel cited_cannot_claim_full
assert_pure_kernel leanVerified_strictly_below_proved
assert_pure_kernel statementOnly_never_claims_content
assert_pure_kernel unwitnessed_spec_proves_all
assert_pure_kernel unwitnessed_spec_proves_contradiction
assert_pure_kernel witness_blocks_contradictory_specs
assert_pure_kernel hasWitness_iff_exists_uncontradicted_spec
assert_pure_kernel witness_separation_concrete
assert_pure_kernel tail_vacuous_spec_proves_contradiction
assert_pure_kernel parametric_witness_blocks_regime_contradiction
assert_pure_kernel parametric_witness_blocks_global_contradiction
assert_pure_kernel hasParametricWitness_iff_no_contradictory_regime_spec
assert_pure_kernel parametric_witness_nat_threshold_separation
assert_pure_kernel quantifier_nesting_order_strict
assert_pure_kernel collapsed_lhs_satisfies_every_nonneg_bound
assert_pure_kernel nontrivial_bound_requires_positive_lhs
assert_pure_kernel additive_collapse_separation_concrete

end PhysProof.Metatheory.StatementFidelity
