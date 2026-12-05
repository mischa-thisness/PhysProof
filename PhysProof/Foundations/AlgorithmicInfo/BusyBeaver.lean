/-
Dedicated to the public domain under CC0 1.0 Universal (see LICENSE).
-/

/- @dashboard
id: busy_beaver
label: Busy Beaver Dominance & Fuel-Settling Modulus
phase: 10
difficulty: medium
blocks:
blockedBy: kolmogorov_uncomputable, gap_undecidability, physical_search_budget
witness_level: intended
domain: information_theory
desc: Pure-kernel Radó Busy Beaver theory over Mathlib's Nat.Partrec.Code: AST-size BBOutSize and BBFuelSize eventually strictly dominate every computable function, index-based BBFuel bounds the KcFuel settling modulus, BBFuelSize asymptotically exceeds 2^k and Lloyd's 10^120 physical operation budget, hypothesis-form spectral-gap stabilization has no computable lattice cutoff on the CPW family, and finite-state B-bit machines stay bounded by 2^B.
relevance: Busy Beaver is the quantitative ruler linking algorithmic complexity, undecidable physics, superoptimization limits, and finite-state hardware verification. This module provides the pure-kernel bridge tying KolmogorovUncomputable (KcFuel settling time), PhysicalSearchBudget (2^k and Lloyd's 10^120 budget), SpectralGapUndecidability (no computable finite-lattice stabilization horizon on CPW-encoded families, without touching the confined CPW axioms), and the finite-state 2^B silicon horizon.
diffRationale: Medium. Five clean, self-contained pure-kernel parts with zero sorrys and zero project axioms. Part A builds an explicit constructive enumeration of all Nat.Partrec.Code ASTs of combinator size ≤ k, proves the fuel-beats-output inequality (the S-beats-Σ analog, with +2 combinator overhead) BBOutSize k < BBFuelSize (k + 2) for all k : ℕ via evaln on Code.comp Code.zero c, and proves full eventual dominance (∃ N, ∀ k ≥ N, f k < BBOutSize k and f k < BBFuelSize k) for every computable f using runMax f (3 * m) + 1. Part B ties index-based BBFuel directly to KolmogorovUncomputable.KcFuel (KcSettle x ≤ BBFuel (Kc x)) and proves Radó non-boundedness against Mathlib's halting problem. Part C composes BBFuelSize_eventually_gt with PhysicalSearchBudget's 399-bit universe and 228-bit laptop crossovers. Part D proves hypothesis-form pure-kernel spectral-gap stabilization undecidability restricted to the Δ⁰₂-consistent CPW-encoded family without importing any CPW axiom into the closure. Part E proves finite-state reachability is strictly below Fintype.card S (2^B for B-bit synchronous hardware), contrasting decidable finite silicon against Turing-complete Busy Beaver growth (including arbitrary linear bit scaling 2^(c * B)).
integrity: 100
findings: 0
contagion: 0
auditDate: 2026-12-05
ref: Radó, "On Non-Computable Functions", Bell System Technical Journal 41(3):877-884 (1962); Aaronson, "The Busy Beaver Frontier", SIGACT News 51(3):32-54 (2020); Cubitt, Perez-Garcia & Wolf, Nature 528:207-211 (2015); Lloyd, PRL 88, 237901 (2002)
url: https://doi.org/10.1002/j.1538-7305.1962.tb00480.x
links:
  - Radó 1962, On Non-Computable Functions (BSTJ) | https://doi.org/10.1002/j.1538-7305.1962.tb00480.x | paper
  - Aaronson 2020, The Busy Beaver Frontier (SIGACT News) | https://doi.org/10.1145/3427361.3427369 | paper
  - Cubitt, Perez-Garcia & Wolf 2015 (arXiv:1502.04573) | https://arxiv.org/abs/1502.04573 | paper
  - Lloyd 2002, Computational capacity of the universe | https://doi.org/10.1103/PhysRevLett.88.237901 | paper
  - Mathlib: Computability.PartrecCode | https://leanprover-community.github.io/mathlib4_docs/Mathlib/Computability/PartrecCode.html | mathlib
  - Busy beaver (Wikipedia) | https://en.wikipedia.org/wiki/Busy_beaver | wiki
---
# Busy Beaver Dominance & Fuel-Settling Modulus

Pure-kernel formalization of Radó's Busy Beaver growth functions over Mathlib's
`Nat.Partrec.Code`, bridging algorithmic complexity (`KolmogorovUncomputable`),
physical operation budgets (`PhysicalSearchBudget`), thermodynamic-limit spectral-gap
horizons (`SpectralGapUndecidability`, strictly hypothesis-form with zero project axioms),
and the finite-state `2^B` silicon reachability horizon.
-/

/- NARRATIVE
This module formalizes Radó's Busy Beaver phenomenon directly in pure Lean 4
(`0 sorryAx`, `0` project axioms, strictly `propext`, `Classical.choice`, and
`Quot.sound`) over Mathlib's `Nat.Partrec.Code` model, closing the formal bridge
between three existing parts of PhysProof (`KolmogorovUncomputable`,
`PhysicalSearchBudget`, and `SpectralGapUndecidability`) and contrasting them with
finite-state synchronous hardware.

PART A — AST-SIZE BUSY BEAVER AND EVENTUAL RADÓ DOMINANCE (`codeSize`,
`codesOfSizeLe`, `BBOutSize`, `BBFuelSize`, `BBOutSize_lt_BBFuelSize`,
`BBOutSize_eventually_gt`, `BBFuelSize_eventually_gt`). Measuring a `Code` by its
combinator node count `codeSize` gives a linear encoding of natural numbers
(`codeSize (constCode m) = 2 * m + 1`) and a constructively enumerable finite set
`codesOfSizeLe k` of all programs of size `≤ k`. Taking suprema over halting codes
yields Radó's output function `BBOutSize` and `evaln`-fuel function `BBFuelSize`.
Composing any halting program `c` with `Code.zero` adds 2 combinators and forces
`evaln` to inspect the output of `c` as an input to `Code.zero`, giving the exact
fuel-beats-output inequality (the `S`-beats-`Σ` analog, with `+2` combinator
overhead) `BBOutSize k < BBFuelSize (k + 2)` for every `k : ℕ`.
For any computable `f`, encoding `m ↦ runMax f (3 * m) + 1` as a fixed code `cg`
of size `S` and evaluating at `m = (k + 2) / 3` fits inside size `k` for all
`k ≥ 3 * S + 15`, proving full eventual strict dominance: `∃ N, ∀ k ≥ N, f k < BBOutSize k`
and `∃ N, ∀ k ≥ N, f k < BBFuelSize k`.

PART B — INDEX-BASED `BBFuel` AS A SUFFICIENT `KcFuel` SETTLING BOUND (`BBFuel`,
`KcSettle`, `KcSettleMax`, `KcSettle_le_BBFuel_Kc`, `KcFuel_eq_Kc_of_BBFuel_le`,
`BBFuel_not_eventually_le_computable`, `KcSettle_not_bounded_by_computable`).
`KolmogorovUncomputable.lean` proved that `KcFuel t x` converges to the least-index
complexity `Kc x` (in Mathlib's one `Code` numbering, not shown additively optimal)
with no computable stopping rule, while fuel-charged `KT` is computable. Defining
`BBFuel n` as the maximum halting fuel among codes of Gödel index `≤ n` exhibits an
explicit sufficient upper bound on the exact settling modulus `KcSettle x`:
`KcSettle x ≤ BBFuel (Kc x)`, so running `KcFuel` past `BBFuel (Kc x)` guarantees
`KcFuel t x = Kc x`. Conversely, no computable function can eventually upper-bound
`BBFuel` (reducing directly to Mathlib's halting problem by hard-coding the finite
prefix below `N`) or `KcSettleMax` (via `no_computable_boredom_time`).

PART C — PHYSICAL SEARCH BUDGETS (`BBFuelSize_eventually_gt_two_pow`,
`BBFuelSize_eventually_exceeds_universe`, `BBFuelSize_eventually_exceeds_laptop`).
Because `k ↦ 2 ^ k` is computable, `BBFuelSize` eventually outstrips the `2 ^ k`
brute-force haystack of `PhysicalSearchBudget.lean`, and therefore numerically exceeds
both Lloyd's `10^120` observable-universe operation ceiling (`universeOps_lloyd2002`)
and a lifetime of the 1 kg Margolus–Levitin laptop (`laptopLifetimeOps`).

PART D — SPECTRAL-GAP STABILIZATION HORIZON (`no_computable_spectral_gap_stabilization_horizon`,
`fixed_lattice_size_misses_cpw_code`). Working strictly in the pure-kernel hypothesis
form of Cubitt–Perez-Garcia–Wolf Theorem 1 (`CubittPerezWolfTheorem1Property`,
touching zero project axioms), for any abstract limit-computable decision family
`decideAt L desc` that converges to `(encode c).hasSpectralGap` on the CPW-encoded
family (where `h_halting` guarantees `hasSpectralGap` is `Σ⁰₁ ⊆ Δ⁰₂`, avoiding any
global `Δ⁰₂` vacuity hazard; note `decideAt` is an abstract computable family, not
raw `finiteVolumeHasGap L`), no computable stabilization cutoff `M desc` exists —
the generic limit-lemma reduction analogous to
`KolmogorovUncomputable.generic_no_computable_modulus`. Independently, every fixed
lattice size `L : ℕ` misclassifies at least one encoded program even though
`finiteVolumeHasGap L` is computable (`computable_finiteVolumeHasGap`).

PART E — FINITE-STATE SILICON CONTRAST (`finite_state_orbit_revisits`,
`finite_state_reachability_lt_card`, `bitvec_machine_reachability_lt_two_pow`,
`busy_beaver_exceeds_scaled_bit_horizon`).
In stark contrast to Turing-complete `Nat.Partrec.Code`, any deterministic synchronous
machine over a finite state space `S` revisits a state within `Fintype.card S` cycles,
so every reachable predicate is attained strictly before `Fintype.card S` steps —
strictly before `2 ^ B` cycles for a `B`-bit hardware machine (`Fin B → Bool`). Thus
finite silicon is horizon-bounded by a computable exponential `2 ^ B`, which
`BBFuelSize` eventually overtakes even under arbitrary fixed bit-scaling `2 ^ (c * B)`.

WHAT IS NOT CLAIMED. This module formalizes Busy Beaver functions over Mathlib's
`Nat.Partrec.Code` combinator size (`codeSize`) and Gödel index (`encode`) using
`evaln` fuel — NOT classical 2-symbol Turing machine state counts (`BB(5) = 47,176,870`
or concrete lower bounds on `BB(6)`). In Part C, any unbounded monotone function
(even `k ↦ k`) eventually exceeds the fixed constants `10^120` and `laptopLifetimeOps`;
the genuine Busy Beaver content is beating `2 ^ k` (and every computable `f`), and
comparing dimensionless `evaln` fuel against published physical operation counts is
numerical arithmetic against literature constants, not a theorem of physics. The
physical-budget crossovers are asymptotic (`∃ N, ∀ k ≥ N, ...`) and do not compute a
concrete threshold `N`. Part D takes the CPW Theorem 1 encoding strictly as a
hypothesis and proves neither the CPW construction nor any concrete lattice-size lower
bound for Yang–Mills.
-/

/- PLAIN
Suppose you organize a contest for tiny computer programs: among all recipes built
from at most k basic building blocks that eventually finish, what is the largest
number any of them prints, and how much fuel does the slowest finisher burn? That
winning score is the **Busy Beaver** function. This file proves that no matter what
formula a programmer writes to predict or cap the winning score, there is a fixed
size past which the Busy Beaver beats that formula every single time — eventually
outrunning exponential search and even numerically passing the total number of
operations the observable universe has ever performed. A closely related catalogue-index
version gives a sufficient (but still uncomputable) upper bound on the waiting time
needed for a fuel-bounded search to settle onto the earliest-numbered recipe for a
datum, and explains why no computable finite-size cutoff can certify stabilization of
a limit-computable spectral-gap detector on CPW-encoded Hamiltonians. By contrast, a
real finite chip with B memory bits has only 2^B possible snapshots, so any state it
can ever reach appears strictly before 2^B clock ticks — huge in practice, yet forever
tame compared to the Busy Beaver wall.
confidence: 86
breaks: "basic building blocks" are Mathlib Nat.Partrec.Code combinator nodes and "fuel" is evaln depth/input bound rather than classical Turing-machine states and tape steps; Part B uses Gödel-index BBFuel (upper-bounding settling time for least-index Kc in one Code numbering, not Kolmogorov complexity on an optimal UTM) rather than AST-size BBFuelSize; the 10^120 universe-budget crossover is asymptotic (some N exists, comparing evaln fuel numerically against a literature constant) rather than a concrete small N like BB(6); and Part D assumes the Cubitt-Perez-Garcia-Wolf encoding and an abstract limit-computable family as explicit hypotheses rather than constructing them.
<svg viewBox="0 0 80 80" fill="none" stroke="currentColor" stroke-width="1.6" stroke-linecap="round" stroke-linejoin="round">
  <line x1="10" y1="68" x2="72" y2="68" stroke="var(--text3)"/>
  <line x1="10" y1="10" x2="10" y2="68" stroke="var(--text3)"/>
  <line x1="10" y1="42" x2="72" y2="42" stroke="var(--amber)" stroke-dasharray="2 3"/>
  <path d="M12 65 Q38 62 70 46" stroke="var(--green)" stroke-width="1.8"/>
  <path d="M12 66 C26 65 34 58 42 12" stroke="var(--red)" stroke-width="2.2"/>
  <circle cx="37" cy="42" r="2.6" fill="var(--red)" stroke="var(--red)"/>
  <text x="45" y="16" font-size="6.5" fill="var(--red)" stroke="none">BB(k)</text>
  <text x="53" y="54" font-size="6" fill="var(--green)" stroke="none">2^k</text>
  <text x="48" y="39" font-size="5.5" fill="var(--amber)" stroke="none">10^120</text>
</svg>
-/

/- REFERENCES
PAPER: Radó, "On Non-Computable Functions", Bell System Technical Journal 41(3):877-884 (1962)
  url: https://doi.org/10.1002/j.1538-7305.1962.tb00480.x
  doi: 10.1002/j.1538-7305.1962.tb00480.x
  "Original definition of Busy Beaver functions Σ and S and proof that both eventually strictly exceed every computable function — formalized here for Nat.Partrec.Code combinator size as BBOutSize_eventually_gt and BBFuelSize_eventually_gt."

PAPER: Aaronson, "The Busy Beaver Frontier", ACM SIGACT News 51(3):32-54 (2020)
  url: https://doi.org/10.1145/3427361.3427369
  doi: 10.1145/3427361.3427369
  "Survey connecting Busy Beaver growth to Kolmogorov complexity, undecidable physics, and formal-system horizons."

PAPER: Cubitt, Perez-Garcia & Wolf, "Undecidability of the spectral gap", Nature 528:207-211 (2015), arXiv:1502.04573
  url: https://arxiv.org/abs/1502.04573
  doi: 10.1038/nature16059
  "Theorem 1 halting-to-gap reduction (taken strictly in pure-kernel hypothesis form here for no_computable_spectral_gap_stabilization_horizon)."

PAPER: Lloyd, "Computational capacity of the universe", Physical Review Letters 88, 237901 (2002)
  url: https://doi.org/10.1103/PhysRevLett.88.237901
  doi: 10.1103/PhysRevLett.88.237901
  "Physical operation budget 10^120 imported from PhysProof.Foundations.Complexity.PhysicalSearchBudget."
-/

import Mathlib.Computability.Halting
import Mathlib.Tactic
import Mathlib.Util.AssertNoSorry
import PhysProof.Util.AssertPureKernel
import PhysProof.Foundations.AlgorithmicInfo.KolmogorovUncomputable
import PhysProof.Foundations.Complexity.PhysicalSearchBudget
import PhysProof.Targets.SpectralGapUndecidability

/-! # PhysProof.Foundations.AlgorithmicInfo.BusyBeaver

Pure-kernel Radó Busy Beaver theory over Mathlib's `Nat.Partrec.Code`:

* **Part A (`codeSize`, `BBOutSize`, `BBFuelSize`):** Constructive enumeration of all
  codes of combinator size `≤ k`, fuel-beats-output inequality (the `S`-beats-`Σ`
  analog, with `+2` combinator overhead) `BBOutSize k < BBFuelSize (k + 2)` for all
  `k : ℕ`, and full eventual dominance over every computable function
  (`BBOutSize_eventually_gt`, `BBFuelSize_eventually_gt`).
* **Part B (`BBFuel`, `KcSettle`, `KcSettleMax`):** Index-based Busy Beaver fuel as
  a sufficient upper bound on the settling modulus of `KolmogorovUncomputable.KcFuel`
  (`KcSettle_le_BBFuel_Kc`, `KcFuel_eq_Kc_of_BBFuel_le`), with Radó non-boundedness
  via Mathlib's halting problem.
* **Part C (`PhysicalSearchBudget` bridge):** `BBFuelSize` eventually outruns `2 ^ k`,
  and numerically passes Lloyd's `universeOps_lloyd2002` (`10^120`) and
  `laptopLifetimeOps`.
* **Part D (`SpectralGapUndecidability` bridge, pure-kernel hypothesis form):**
  `no_computable_spectral_gap_stabilization_horizon` (restricted to the `Δ⁰₂`-consistent
  CPW-encoded family) and `fixed_lattice_size_misses_cpw_code` with zero project axioms.
* **Part E (Finite-state silicon contrast):** Any deterministic machine over a finite
  state space `S` attains every reachable property strictly before `Fintype.card S`
  steps (`< 2 ^ B` for a `B`-bit synchronous chip), contrasted against `BBFuelSize`
  even under arbitrary linear bit-scaling `2 ^ (c * B)`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.style.longLine false

namespace PhysProof.BusyBeaver

open Nat.Partrec (Code)
open Nat.Partrec.Code
open Encodable Denumerable
open PhysProof.KolmogorovUncomputable
open PhysProof.Complexity

/-! ## Part A — Combinator size, finite enumeration, and eventual Radó dominance -/

/-- Combinator AST node count of a `Nat.Partrec.Code`. Every leaf combinator has size `1`,
    unary `rfind'` adds `1`, and binary combinators (`pair`, `comp`, `prec`) add `1` to
    the sum of their children's sizes. -/
def codeSize : Code → ℕ
  | Code.zero => 1
  | Code.succ => 1
  | Code.left => 1
  | Code.right => 1
  | Code.pair c₁ c₂ => 1 + codeSize c₁ + codeSize c₂
  | Code.comp c₁ c₂ => 1 + codeSize c₁ + codeSize c₂
  | Code.prec c₁ c₂ => 1 + codeSize c₁ + codeSize c₂
  | Code.rfind' c => 1 + codeSize c

/-- Every `Nat.Partrec.Code` has positive combinator size. -/
theorem codeSize_pos (c : Code) : 1 ≤ codeSize c := by
  cases c <;> simp [codeSize] <;> omega

/-- Explicit constant-output code constructed via `n` applications of `Code.succ` on
    `Code.zero`, giving exact linear combinator size `2 * n + 1`. -/
def constCode : ℕ → Code
  | 0 => Code.zero
  | n + 1 => Code.comp Code.succ (constCode n)

/-- `constCode n` has exact combinator size `2 * n + 1`. -/
theorem codeSize_constCode (n : ℕ) : codeSize (constCode n) = 2 * n + 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [constCode, codeSize, ih]
    omega

/-- `constCode n` evaluates to `Part.some n` on input `0`. -/
theorem eval_constCode (n : ℕ) : eval (constCode n) 0 = Part.some n := by
  induction n with
  | zero =>
    exact Part.eq_some_iff.mpr (by change (0 : ℕ) ∈ Part.some 0; exact Part.mem_some 0)
  | succ n ih =>
    apply Part.eq_some_iff.mpr
    simp only [constCode, eval, ih]
    exact Part.mem_bind (Part.mem_some n) (Part.mem_some (n + 1))

/-- Constructive list enumerating all `Nat.Partrec.Code` terms of combinator size `≤ k`. -/
def codesOfSizeLeList : ℕ → List Code
  | 0 => []
  | k + 1 =>
      let prev := codesOfSizeLeList k
      let binary := prev.flatMap fun c₁ =>
        (prev.filter fun c₂ => decide (codeSize c₁ + codeSize c₂ ≤ k)).flatMap fun c₂ =>
          [Code.pair c₁ c₂, Code.comp c₁ c₂, Code.prec c₁ c₂]
      let unary := prev.map Code.rfind'
      [Code.zero, Code.succ, Code.left, Code.right] ++ binary ++ unary

/-- `codesOfSizeLeList k` contains exactly the codes of combinator size `≤ k`. -/
theorem mem_codesOfSizeLeList (c : Code) (k : ℕ) :
    c ∈ codesOfSizeLeList k ↔ codeSize c ≤ k := by
  induction k generalizing c with
  | zero =>
    have hpos := codeSize_pos c
    simp only [codesOfSizeLeList, List.not_mem_nil, false_iff]
    omega
  | succ k ih =>
    cases c with
    | zero =>
      simp [codesOfSizeLeList, codeSize]
    | succ =>
      simp [codesOfSizeLeList, codeSize]
    | left =>
      simp [codesOfSizeLeList, codeSize]
    | right =>
      simp [codesOfSizeLeList, codeSize]
    | pair c₁ c₂ =>
      simp only [codesOfSizeLeList, List.mem_append, List.mem_cons, List.not_mem_nil,
        List.mem_flatMap, List.mem_filter, List.mem_map, decide_eq_true_eq,
        reduceCtorEq, false_or, or_false, Code.pair.injEq, codeSize]
      constructor
      · rintro (⟨a, _, b, ⟨_, hsum⟩, rfl, rfl⟩ | ⟨a, _, h⟩)
        · omega
        · cases h
      · intro hle
        have h1 : 1 ≤ codeSize c₁ := codeSize_pos c₁
        have h2 : 1 ≤ codeSize c₂ := codeSize_pos c₂
        left
        exact ⟨c₁, (ih c₁).mpr (by omega), c₂, ⟨(ih c₂).mpr (by omega), by omega⟩, rfl, rfl⟩
    | comp c₁ c₂ =>
      simp only [codesOfSizeLeList, List.mem_append, List.mem_cons, List.not_mem_nil,
        List.mem_flatMap, List.mem_filter, List.mem_map, decide_eq_true_eq,
        reduceCtorEq, false_or, or_false, Code.comp.injEq, codeSize]
      constructor
      · rintro (⟨a, _, b, ⟨_, hsum⟩, rfl, rfl⟩ | ⟨a, _, h⟩)
        · omega
        · cases h
      · intro hle
        have h1 : 1 ≤ codeSize c₁ := codeSize_pos c₁
        have h2 : 1 ≤ codeSize c₂ := codeSize_pos c₂
        left
        exact ⟨c₁, (ih c₁).mpr (by omega), c₂, ⟨(ih c₂).mpr (by omega), by omega⟩, rfl, rfl⟩
    | prec c₁ c₂ =>
      simp only [codesOfSizeLeList, List.mem_append, List.mem_cons, List.not_mem_nil,
        List.mem_flatMap, List.mem_filter, List.mem_map, decide_eq_true_eq,
        reduceCtorEq, false_or, or_false, Code.prec.injEq, codeSize]
      constructor
      · rintro (⟨a, _, b, ⟨_, hsum⟩, rfl, rfl⟩ | ⟨a, _, h⟩)
        · omega
        · cases h
      · intro hle
        have h1 : 1 ≤ codeSize c₁ := codeSize_pos c₁
        have h2 : 1 ≤ codeSize c₂ := codeSize_pos c₂
        left
        exact ⟨c₁, (ih c₁).mpr (by omega), c₂, ⟨(ih c₂).mpr (by omega), by omega⟩, rfl, rfl⟩
    | rfind' c₁ =>
      simp only [codesOfSizeLeList, List.mem_append, List.mem_cons, List.not_mem_nil,
        List.mem_flatMap, List.mem_filter, List.mem_map, decide_eq_true_eq,
        reduceCtorEq, false_or, or_false, Code.rfind'.injEq, codeSize]
      constructor
      · rintro (⟨a, _, b, _, h⟩ | ⟨a, ha, rfl⟩)
        · cases h
        · have := (ih a).mp ha
          omega
      · intro hle
        right
        exact ⟨c₁, (ih c₁).mpr (by omega), rfl⟩

open Classical in
/-- Finite set of all `Nat.Partrec.Code` terms of combinator size `≤ k`. -/
noncomputable def codesOfSizeLe (k : ℕ) : Finset Code :=
  (codesOfSizeLeList k).toFinset

open Classical in
/-- Membership characterization of `codesOfSizeLe`. -/
theorem mem_codesOfSizeLe {c : Code} {k : ℕ} :
    c ∈ codesOfSizeLe k ↔ codeSize c ≤ k := by
  simp [codesOfSizeLe, mem_codesOfSizeLeList]

open Classical in
/-- Existence of a finite `evaln` fuel witnessing termination of a halting code on input `0`. -/
theorem exists_evaln_isSome_of_dom {c : Code} (h : (eval c 0).Dom) :
    ∃ t : ℕ, (evaln t c 0).isSome = true := by
  obtain ⟨t, ht⟩ := evaln_complete.mp (Part.get_mem h)
  rw [Option.mem_def] at ht
  exact ⟨t, by simp [ht]⟩

open Classical in
/-- **Least halting `evaln` fuel of a code on input `0`.** Returns the minimum `t` at which
    `evaln t c 0` returns `some _`, or `0` if `eval c 0` diverges. -/
noncomputable def haltFuelCode (c : Code) : ℕ :=
  if h : (eval c 0).Dom then Nat.find (exists_evaln_isSome_of_dom h) else 0

open Classical in
/-- **Output of a code on input `0`.** Returns the value printed by `c` on input `0`, or
    `0` if `eval c 0` diverges. -/
noncomputable def outputOfCode (c : Code) : ℕ :=
  if h : (eval c 0).Dom then (eval c 0).get h else 0

open Classical in
/-- For a halting code `c`, `evaln (haltFuelCode c) c 0` terminates with `some _`. -/
theorem haltFuelCode_isSome {c : Code} (h : (eval c 0).Dom) :
    (evaln (haltFuelCode c) c 0).isSome = true := by
  simp only [haltFuelCode, h, ↓reduceDIte]
  exact Nat.find_spec (exists_evaln_isSome_of_dom h)

open Classical in
/-- For a code printing `x` on input `0`, `evaln` at `haltFuelCode c` returns `some x`. -/
theorem evaln_haltFuelCode_eq_some {c : Code} {x : ℕ} (h : x ∈ eval c 0) :
    evaln (haltFuelCode c) c 0 = some x := by
  have hdom : (eval c 0).Dom := Part.dom_iff_mem.mpr ⟨x, h⟩
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp (haltFuelCode_isSome hdom)
  have hyx : y = x := Part.mem_unique (evaln_sound (Option.mem_def.mpr hy)) h
  simpa [hyx] using hy

open Classical in
/-- Any `evaln` fuel that succeeds on `c` upper-bounds `haltFuelCode c`. -/
theorem haltFuelCode_le_of_evaln {c : Code} {t x : ℕ} (h : evaln t c 0 = some x) :
    haltFuelCode c ≤ t := by
  have hdom : (eval c 0).Dom := Part.dom_iff_mem.mpr ⟨x, evaln_sound (Option.mem_def.mpr h)⟩
  simp only [haltFuelCode, hdom, ↓reduceDIte]
  exact Nat.find_min' (exists_evaln_isSome_of_dom hdom) (by simp [h])

open Classical in
/-- A diverging code has `haltFuelCode c = 0`. -/
theorem haltFuelCode_eq_zero_of_not_dom {c : Code} (h : ¬ (eval c 0).Dom) :
    haltFuelCode c = 0 := by
  simp only [haltFuelCode, h, ↓reduceDIte]

open Classical in
/-- For a code printing `x` on input `0`, `outputOfCode c = x`. -/
theorem outputOfCode_eq_of_mem {c : Code} {x : ℕ} (h : x ∈ eval c 0) :
    outputOfCode c = x := by
  have hdom : (eval c 0).Dom := Part.dom_iff_mem.mpr ⟨x, h⟩
  simp only [outputOfCode, hdom, ↓reduceDIte]
  exact Part.mem_unique (Part.get_mem hdom) h

open Classical in
/-- A diverging code has `outputOfCode c = 0`. -/
theorem outputOfCode_eq_zero_of_not_dom {c : Code} (h : ¬ (eval c 0).Dom) :
    outputOfCode c = 0 := by
  simp only [outputOfCode, h, ↓reduceDIte]

open Classical in
/-- **Radó Busy Beaver output function (`Σ`-analog) over combinator size.**
    `BBOutSize k` is the largest output printed on input `0` by any halting
    `Nat.Partrec.Code` of combinator size `≤ k`. -/
noncomputable def BBOutSize (k : ℕ) : ℕ :=
  (codesOfSizeLe k).sup outputOfCode

open Classical in
/-- **Radó Busy Beaver fuel function (`S`-analog) over combinator size.**
    `BBFuelSize k` is the maximum `evaln` halting fuel on input `0` over all halting
    `Nat.Partrec.Code` terms of combinator size `≤ k`. -/
noncomputable def BBFuelSize (k : ℕ) : ℕ :=
  (codesOfSizeLe k).sup haltFuelCode

open Classical in
/-- Monotonicity of `BBOutSize`. -/
theorem BBOutSize_mono : Monotone BBOutSize := fun _ _ h =>
  Finset.sup_mono (fun _ hc => mem_codesOfSizeLe.mpr ((mem_codesOfSizeLe.mp hc).trans h))

open Classical in
/-- Monotonicity of `BBFuelSize`. -/
theorem BBFuelSize_mono : Monotone BBFuelSize := fun _ _ h =>
  Finset.sup_mono (fun _ hc => mem_codesOfSizeLe.mpr ((mem_codesOfSizeLe.mp hc).trans h))

open Classical in
/-- Any halting code of combinator size `≤ k` has output at most `BBOutSize k`. -/
theorem le_BBOutSize_of_mem {c : Code} {x k : ℕ} (hsize : codeSize c ≤ k)
    (heval : x ∈ eval c 0) : x ≤ BBOutSize k := by
  rw [← outputOfCode_eq_of_mem heval]
  exact Finset.le_sup (f := outputOfCode) (mem_codesOfSizeLe.mpr hsize)

open Classical in
/-- Any code of combinator size `≤ k` has halting fuel at most `BBFuelSize k`. -/
theorem haltFuelCode_le_BBFuelSize {c : Code} {k : ℕ} (hsize : codeSize c ≤ k) :
    haltFuelCode c ≤ BBFuelSize k :=
  Finset.le_sup (f := haltFuelCode) (mem_codesOfSizeLe.mpr hsize)

/-- Sanity bound: `BBOutSize 1 ≥ 1` (witnessed by `Code.succ` on input `0`). -/
theorem one_le_BBOutSize_one : 1 ≤ BBOutSize 1 :=
  le_BBOutSize_of_mem (c := Code.succ) (by simp [codeSize]) (by simp [eval])

/-- Sanity bound: `BBFuelSize 1 ≥ 1` (witnessed by `Code.zero` needing fuel `1`). -/
theorem one_le_BBFuelSize_one : 1 ≤ BBFuelSize 1 := by
  have h1 : 1 ≤ haltFuelCode Code.zero := by
    have hz : (0 : ℕ) ∈ eval Code.zero 0 := by
      change (0 : ℕ) ∈ Part.some 0
      exact Part.mem_some 0
    have hspec := evaln_haltFuelCode_eq_some hz
    rcases Nat.eq_zero_or_pos (haltFuelCode Code.zero) with h0 | hpos
    · rw [h0] at hspec
      simp [evaln] at hspec
    · exact hpos
  exact h1.trans (haltFuelCode_le_BBFuelSize (c := Code.zero) (by simp [codeSize]))

/-- `evaln t Code.zero y = some z` forces `y < t`, because `evaln` bounds the size of every
    input passed to a sub-program. -/
theorem lt_of_evaln_zero {t y z : ℕ} (h : evaln t Code.zero y = some z) : y < t := by
  cases t with
  | zero =>
    simp [evaln] at h
  | succ k =>
    by_cases hy : y ≤ k
    · omega
    · exfalso
      simp [evaln, guard, Option.guard, hy] at h

/-- **Output strictly below composed halting fuel.** Evaluating `Code.comp Code.zero c` on
    input `0` feeds the output `y` of `c` into `Code.zero`, forcing `evaln` fuel strictly
    greater than `y`. -/
theorem output_lt_haltFuel_comp_zero {c : Code} {y : ℕ} (hy : y ∈ eval c 0) :
    y < haltFuelCode (Code.comp Code.zero c) := by
  have h0 : (0 : ℕ) ∈ eval (Code.comp Code.zero c) 0 := by
    rw [eval]
    exact Part.mem_bind hy (Part.mem_some 0)
  have hspec := evaln_haltFuelCode_eq_some h0
  cases ht : haltFuelCode (Code.comp Code.zero c) with
  | zero =>
    rw [ht] at hspec
    simp [evaln] at hspec
  | succ k =>
    rw [ht] at hspec
    cases hw : evaln (k + 1) c 0 with
    | none =>
      simp [evaln, hw] at hspec
    | some w =>
      have hw' : w ∈ eval c 0 := evaln_sound (Option.mem_def.mpr hw)
      have hwy : w = y := Part.mem_unique hw' hy
      subst hwy
      have hz : evaln (k + 1) Code.zero w = some 0 := by
        simpa [evaln, hw] using hspec
      exact lt_of_evaln_zero hz

open Classical in
/-- **Fuel-beats-output inequality (the `S`-beats-`Σ` analog, with `+2` combinator
    overhead):** for every combinator budget `k : ℕ` (including `k = 0`), the maximum
    output `BBOutSize k` is strictly below `BBFuelSize (k + 2)`. The `+2` shift is
    structurally needed because `evaln` guards sub-program inputs only
    (`KolmogorovUncomputable.fuel_one_prints_everything`). -/
theorem BBOutSize_lt_BBFuelSize (k : ℕ) : BBOutSize k < BBFuelSize (k + 2) := by
  have hpos : 0 < BBFuelSize (k + 2) := by
    have h1 : 1 ≤ BBFuelSize 1 := one_le_BBFuelSize_one
    have h2 : BBFuelSize 1 ≤ BBFuelSize (k + 2) := BBFuelSize_mono (by omega)
    omega
  unfold BBOutSize
  rw [Finset.sup_lt_iff hpos]
  intro c hc
  have hsize : codeSize c ≤ k := mem_codesOfSizeLe.mp hc
  by_cases hdom : (eval c 0).Dom
  · have hmem : outputOfCode c ∈ eval c 0 := by
      simp only [outputOfCode, hdom, ↓reduceDIte]
      exact Part.get_mem hdom
    have hlt : outputOfCode c < haltFuelCode (Code.comp Code.zero c) :=
      output_lt_haltFuel_comp_zero hmem
    have hsize' : codeSize (Code.comp Code.zero c) ≤ k + 2 := by
      simp only [codeSize]
      omega
    exact lt_of_lt_of_le hlt (haltFuelCode_le_BBFuelSize hsize')
  · rw [outputOfCode_eq_zero_of_not_dom hdom]
    exact hpos

/-- **Radó's Eventual Dominance Theorem (`BBOutSize` / `Σ`-analog).**
    For every computable function `f : ℕ → ℕ`, there is a threshold `N` past which
    `BBOutSize k` strictly exceeds `f k` for every `k ≥ N`. -/
theorem BBOutSize_eventually_gt (f : ℕ → ℕ) (hf : Computable f) :
    ∃ N : ℕ, ∀ k : ℕ, N ≤ k → f k < BBOutSize k := by
  have hg : Computable (fun m : ℕ => runMax f (3 * m) + 1) := by
    have hmul : Computable (fun m : ℕ => 3 * m) :=
      (Primrec.nat_mul.comp (Primrec.const 3) Primrec.id).to_comp
    exact Computable.succ.comp ((runMax_computable hf).comp hmul)
  obtain ⟨cg, hcg⟩ := Code.exists_code.mp (Partrec.nat_iff.mp hg)
  refine ⟨3 * codeSize cg + 15, fun k hk => ?_⟩
  let m := (k + 2) / 3
  have hkm : k ≤ 3 * m := by omega
  have h3m : 3 * m ≤ k + 2 := by omega
  let prog : Code := Code.comp cg (constCode m)
  have hsize : codeSize prog ≤ k := by
    simp only [prog, codeSize, codeSize_constCode]
    omega
  have heval : runMax f (3 * m) + 1 ∈ eval prog 0 := by
    simp only [prog, eval, eval_constCode, hcg]
    exact Part.mem_bind (Part.mem_some m) (Part.mem_some _)
  have hbb : runMax f (3 * m) + 1 ≤ BBOutSize k := le_BBOutSize_of_mem hsize heval
  have hfk : f k ≤ runMax f (3 * m) := runMax_ge f (3 * m) k hkm
  omega

/-- **Radó's Eventual Dominance Theorem (`BBFuelSize` / `S`-analog).**
    For every computable function `f : ℕ → ℕ`, there is a threshold `N` past which
    `BBFuelSize k` strictly exceeds `f k` for every `k ≥ N`. -/
theorem BBFuelSize_eventually_gt (f : ℕ → ℕ) (hf : Computable f) :
    ∃ N : ℕ, ∀ k : ℕ, N ≤ k → f k < BBFuelSize k := by
  have hf2 : Computable (fun k : ℕ => f (k + 2)) :=
    hf.comp (Computable.succ.comp Computable.succ)
  obtain ⟨N, hN⟩ := BBOutSize_eventually_gt (fun k => f (k + 2)) hf2
  refine ⟨N + 2, fun k hk => ?_⟩
  have h1 : f k < BBOutSize (k - 2) := by
    have hsub : k - 2 + 2 = k := by omega
    simpa [hsub] using hN (k - 2) (by omega)
  have h2 : BBOutSize (k - 2) < BBFuelSize k := by
    have hsub : k - 2 + 2 = k := by omega
    simpa [hsub] using BBOutSize_lt_BBFuelSize (k - 2)
  omega

/-- `BBOutSize` is not computable. -/
theorem BBOutSize_not_computable : ¬ Computable BBOutSize := by
  intro h
  obtain ⟨N, hN⟩ := BBOutSize_eventually_gt BBOutSize h
  exact lt_irrefl _ (hN N le_rfl)

/-- `BBFuelSize` is not computable. -/
theorem BBFuelSize_not_computable : ¬ Computable BBFuelSize := by
  intro h
  obtain ⟨N, hN⟩ := BBFuelSize_eventually_gt BBFuelSize h
  exact lt_irrefl _ (hN N le_rfl)

/-- No computable function upper-bounds `BBFuelSize` everywhere. -/
theorem BBFuelSize_not_bounded_by_computable (f : ℕ → ℕ) (hf : Computable f) :
    ¬ ∀ k : ℕ, BBFuelSize k ≤ f k := by
  intro hle
  obtain ⟨N, hN⟩ := BBFuelSize_eventually_gt f hf
  have h1 := hN N le_rfl
  have h2 := hle N
  omega

/-! ## Part B — Index-based `BBFuel` as the `KcFuel` settling modulus -/

open Classical in
/-- **Index-based Busy Beaver fuel.** `BBFuel n` is the maximum `evaln` halting fuel on
    input `0` across all `Nat.Partrec.Code` indices `e ≤ n`. -/
noncomputable def BBFuel (n : ℕ) : ℕ :=
  (Finset.range (n + 1)).sup (fun e => haltFuelCode (ofNat Code e))

open Classical in
/-- Monotonicity of `BBFuel`. -/
theorem BBFuel_mono : Monotone BBFuel := fun _ _ h =>
  Finset.sup_mono (Finset.range_mono (Nat.succ_le_succ h))

open Classical in
/-- Every code with index `e ≤ n` has halting fuel at most `BBFuel n`. -/
theorem haltFuelCode_le_BBFuel {e n : ℕ} (he : e ≤ n) :
    haltFuelCode (ofNat Code e) ≤ BBFuel n :=
  Finset.le_sup (f := fun i => haltFuelCode (ofNat Code i))
    (Finset.mem_range.mpr (by omega))

open Classical in
/-- **`BBFuel n` decides halting for all codes of index `≤ n`:** a code of index `e ≤ n`
    halts on input `0` iff it terminates within `evaln` fuel `BBFuel n`. -/
theorem BBFuel_halts_iff {e n : ℕ} (he : e ≤ n) :
    (eval (ofNat Code e) 0).Dom ↔ (evaln (BBFuel n) (ofNat Code e) 0).isSome = true := by
  constructor
  · intro hdom
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp (haltFuelCode_isSome hdom)
    have hmon := evaln_mono (haltFuelCode_le_BBFuel he) (Option.mem_def.mpr hy)
    rw [Option.mem_def] at hmon
    simp [hmon]
  · intro hsome
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp hsome
    exact Part.dom_iff_mem.mpr ⟨y, evaln_sound (Option.mem_def.mpr hy)⟩

/-- Bookkeeping: membership in a fixed constant list of naturals is primitive recursive. -/
private theorem primrec_mem_const_list (S : List ℕ) :
    Primrec (fun e : ℕ => decide (e ∈ S)) := by
  induction S with
  | nil =>
    exact (Primrec.const false).of_eq (fun _ => by simp)
  | cons a l ih =>
    have h1 : Primrec (fun e : ℕ => decide (e = a)) :=
      Primrec.eq.decide.comp Primrec.id (Primrec.const a)
    exact (Primrec.or.comp h1 ih).of_eq (fun e => by simp)

open Classical in
/-- **No computable function eventually upper-bounds `BBFuel`.**
    If a computable `f` bounded `BBFuel n` for all `n ≥ N`, hard-coding the finite halting
    prefix below `N` and simulating `evaln (f (encode c))` above `N` would decide
    Mathlib's halting problem on input `0`. -/
theorem BBFuel_not_eventually_le_computable (f : ℕ → ℕ) (hf : Computable f) :
    ¬ ∃ N : ℕ, ∀ n : ℕ, N ≤ n → BBFuel n ≤ f n := by
  rintro ⟨N, hN⟩
  let S : List ℕ := (List.range N).filter (fun e => decide ((eval (ofNat Code e) 0).Dom))
  let g : Code → Bool := fun c =>
    (decide (encode c < N) && decide (encode c ∈ S)) ||
      (!decide (encode c < N) && !decide (evaln (f (encode c)) c 0 = none))
  have hg : Computable g := by
    have henc : Computable (fun c : Code => encode c) := Computable.encode
    obtain ⟨_, hlt_p⟩ := Primrec.nat_lt
    have hlt : Computable (fun c : Code => decide (encode c < N)) :=
      (hlt_p.to_comp.comp (henc.pair (Computable.const N))).of_eq (fun c => by simp)
    have hmem : Computable (fun c : Code => decide (encode c ∈ S)) :=
      (primrec_mem_const_list S).to_comp.comp henc
    have hfenc : Computable (fun c : Code => f (encode c)) := hf.comp henc
    have hev : Computable (fun c : Code => evaln (f (encode c)) c 0) :=
      primrec_evaln.to_comp.comp ((hfenc.pair Computable.id).pair (Computable.const 0))
    have hne : Computable (fun c : Code => !decide (evaln (f (encode c)) c 0 = none)) :=
      Primrec.not.to_comp.comp
        (Primrec.eq.decide.to_comp.comp hev (Computable.const none))
    have hleft : Computable (fun c : Code => decide (encode c < N) && decide (encode c ∈ S)) :=
      Primrec.and.to_comp.comp hlt hmem
    have hright : Computable (fun c : Code =>
        !decide (encode c < N) && !decide (evaln (f (encode c)) c 0 = none)) :=
      Primrec.and.to_comp.comp (Primrec.not.to_comp.comp hlt) hne
    exact Primrec.or.to_comp.comp hleft hright
  apply ComputablePred.halting_problem 0
  refine ComputablePred.computable_iff.mpr ⟨g, hg, ?_⟩
  funext c
  apply propext
  by_cases hlt : encode c < N
  · have hS : encode c ∈ S ↔ (eval c 0).Dom := by
      simp [S, List.mem_filter, List.mem_range, hlt, ofNat_encode]
    simp [g, hlt, hS]
  · have hge : N ≤ encode c := Nat.le_of_not_lt hlt
    have hbound : BBFuel (encode c) ≤ f (encode c) := hN (encode c) hge
    have hiff : evaln (f (encode c)) c 0 ≠ none ↔ (eval c 0).Dom := by
      constructor
      · intro hne
        obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.mp hne
        exact Part.dom_iff_mem.mpr ⟨y, evaln_sound (Option.mem_def.mpr hy)⟩
      · intro hdom
        have hdom' : (eval (ofNat Code (encode c)) 0).Dom := by
          simpa [ofNat_encode] using hdom
        obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp (haltFuelCode_isSome hdom')
        have hle : haltFuelCode (ofNat Code (encode c)) ≤ f (encode c) :=
          (haltFuelCode_le_BBFuel le_rfl).trans hbound
        have hy' := evaln_mono hle (Option.mem_def.mpr hy)
        rw [ofNat_encode, Option.mem_def] at hy'
        simp [hy']
    simp [g, hlt, hiff]

/-- Infinitely-often dominance of `BBFuel` over every computable function. -/
theorem BBFuel_exceeds_computable_io (f : ℕ → ℕ) (hf : Computable f) (N : ℕ) :
    ∃ n : ℕ, N ≤ n ∧ f n < BBFuel n := by
  by_contra h
  push Not at h
  exact BBFuel_not_eventually_le_computable f hf ⟨N, h⟩

/-- `BBFuel` is not computable. -/
theorem BBFuel_not_computable : ¬ Computable BBFuel := fun h =>
  BBFuel_not_eventually_le_computable BBFuel h ⟨0, fun _ _ => le_rfl⟩

open Classical in
/-- **Exact settling fuel of `KolmogorovUncomputable.KcFuel`:** the least fuel `T` from
    which `KcFuel t x = Kc x` holds for every `t ≥ T`. -/
noncomputable def KcSettle (x : ℕ) : ℕ :=
  Nat.find (KcFuel_eventually_eq x)

open Classical in
/-- From `KcSettle x` onward, `KcFuel t x` permanently equals `Kc x`. -/
theorem KcFuel_eq_Kc_of_KcSettle_le {x t : ℕ} (ht : KcSettle x ≤ t) :
    KcFuel t x = Kc x :=
  Nat.find_spec (KcFuel_eventually_eq x) t ht

open Classical in
/-- **`BBFuel` bounds the exact `KcFuel` settling modulus (`KcSettle x ≤ BBFuel (Kc x)`).**
    The Busy Beaver fuel at the least-index program `Kc x` is a sufficient stopping rule
    for `KolmogorovUncomputable.KcFuel`. -/
theorem KcSettle_le_BBFuel_Kc (x : ℕ) : KcSettle x ≤ BBFuel (Kc x) := by
  refine Nat.find_min' (KcFuel_eventually_eq x) (fun t ht => ?_)
  have h1 : Kc x ≤ KcFuel t x := Kc_le_KcFuel t x
  have h2 : evaln (haltFuelCode (ofNat Code (Kc x))) (ofNat Code (Kc x)) 0 = some x :=
    evaln_haltFuelCode_eq_some (Kc_spec x)
  have hle : haltFuelCode (ofNat Code (Kc x)) ≤ t :=
    (haltFuelCode_le_BBFuel le_rfl).trans ht
  have h3 : KcFuel t x ≤ Kc x := KcFuel_le_of t x (Kc x) (Or.inl (evaln_mono hle h2))
  exact le_antisymm h3 h1

/-- **Stopping rule via `BBFuel`:** running `KcFuel` with fuel at least `BBFuel (Kc x)`
    recovers the true least-index complexity `Kc x`. -/
theorem KcFuel_eq_Kc_of_BBFuel_le {x t : ℕ} (ht : BBFuel (Kc x) ≤ t) :
    KcFuel t x = Kc x :=
  KcFuel_eq_Kc_of_KcSettle_le ((KcSettle_le_BBFuel_Kc x).trans ht)

/-- **Explicit stopping rule via `Code.const x`:** running `KcFuel` with fuel at least
    `BBFuel (encode (Code.const x))` recovers `Kc x`. -/
theorem KcFuel_eq_Kc_of_BBFuel_const_le {x t : ℕ}
    (ht : BBFuel (encode (Code.const x)) ≤ t) :
    KcFuel t x = Kc x :=
  KcFuel_eq_Kc_of_BBFuel_le ((BBFuel_mono (Kc_le_const x)).trans ht)

open Classical in
/-- Worst-case `KcFuel` settling fuel across all data `x ≤ n`. -/
noncomputable def KcSettleMax (n : ℕ) : ℕ :=
  (Finset.range (n + 1)).sup KcSettle

open Classical in
/-- Every datum `x ≤ n` settles by `KcSettleMax n`. -/
theorem KcSettle_le_KcSettleMax {x n : ℕ} (hx : x ≤ n) : KcSettle x ≤ KcSettleMax n :=
  Finset.le_sup (f := KcSettle) (Finset.mem_range.mpr (by omega))

/-- **No computable function upper-bounds `KcSettle`.** Directly bridges to
    `KolmogorovUncomputable.no_computable_boredom_time`. -/
theorem KcSettle_not_bounded_by_computable (B : ℕ → ℕ) (hB : Computable B) :
    ¬ ∀ x : ℕ, KcSettle x ≤ B x := by
  intro hle
  refine no_computable_boredom_time ⟨B, hB, fun x t ht => ?_⟩
  rw [KcFuel_eq_Kc_of_KcSettle_le ((hle x).trans ht),
    KcFuel_eq_Kc_of_KcSettle_le (hle x)]

/-- **No computable function eventually upper-bounds `KcSettleMax`.** -/
theorem KcSettleMax_not_eventually_le_computable (f : ℕ → ℕ) (hf : Computable f) :
    ¬ ∃ N : ℕ, ∀ n : ℕ, N ≤ n → KcSettleMax n ≤ f n := by
  rintro ⟨N, hN⟩
  let M : ℕ := KcSettleMax N
  have hB : Computable (fun x : ℕ => max M (f x)) :=
    Primrec.nat_max.to_comp.comp (Computable.const M) hf
  refine KcSettle_not_bounded_by_computable (fun x => max M (f x)) hB (fun x => ?_)
  by_cases hx : x ≤ N
  · exact (KcSettle_le_KcSettleMax hx).trans (le_max_left _ _)
  · exact (KcSettle_le_KcSettleMax le_rfl).trans
      ((hN x (by omega)).trans (le_max_right _ _))

/-- Index-based contrast with `KolmogorovUncomputable.KT`: in the same Gödel-index
    numbering, the uncharged Busy Beaver fuel `BBFuel` is uncomputable, whereas the
    fuel-charged minimum `KT` is computable. -/
theorem BBFuel_uncomputable_while_KT_computable :
    ¬ Computable BBFuel ∧ Computable KT :=
  ⟨BBFuel_not_computable, KT_computable⟩

/-- Cross-parameterization contrast: AST-size `BBFuelSize` is uncomputable while
    index-based fuel-charged `KT` is computable. -/
theorem BBFuelSize_uncomputable_while_KT_computable :
    ¬ Computable BBFuelSize ∧ Computable KT :=
  ⟨BBFuelSize_not_computable, KT_computable⟩

/-! ## Part C — Bridge to `PhysicalSearchBudget` (`2^k`, Lloyd `10^120`, ultimate laptop) -/

/-- `BBFuelSize` eventually strictly exceeds the `2^k` brute-force search haystack.
    This is the load-bearing Busy Beaver content of Part C (exceeding a fixed constant
    alone holds for any unbounded function). -/
theorem BBFuelSize_eventually_gt_two_pow :
    ∃ N : ℕ, ∀ k : ℕ, N ≤ k → 2 ^ k < BBFuelSize k :=
  BBFuelSize_eventually_gt (fun k => 2 ^ k) primrec_two_pow.to_comp

/-- **Busy Beaver asymptotically passes Lloyd's `10^120` universe operation budget.**
    Combines `BBFuelSize_eventually_gt_two_pow` with `PhysicalSearchBudget.brute_force_exceeds_universe`.
    Asymptotic (`∃ N`) numerical comparison of dimensionless `evaln` fuel against the
    published budget constant `10^120` — not a concrete threshold `N` and not a theorem
    of physics. -/
theorem BBFuelSize_eventually_exceeds_universe :
    ∃ N : ℕ, ∀ k : ℕ, N ≤ k → universeOps_lloyd2002 < (BBFuelSize k : ℚ) := by
  obtain ⟨N₀, hN₀⟩ := BBFuelSize_eventually_gt_two_pow
  refine ⟨max N₀ 399, fun k hk => ?_⟩
  have h1 : universeOps_lloyd2002 < (2 : ℚ) ^ k :=
    brute_force_exceeds_universe k (le_trans (le_max_right _ _) hk)
  have h2 : (2 : ℚ) ^ k < (BBFuelSize k : ℚ) := by
    exact_mod_cast hN₀ k (le_trans (le_max_left _ _) hk)
  exact lt_trans h1 h2

/-- **Busy Beaver asymptotically passes a lifetime of the 1 kg Margolus–Levitin laptop.**
    Combines `BBFuelSize_eventually_gt_two_pow` with `PhysicalSearchBudget.brute_force_exceeds_laptop_lifetime`
    (numerical comparison against a published budget constant). -/
theorem BBFuelSize_eventually_exceeds_laptop :
    ∃ N : ℕ, ∀ k : ℕ, N ≤ k → laptopLifetimeOps < (BBFuelSize k : ℚ) := by
  obtain ⟨N₀, hN₀⟩ := BBFuelSize_eventually_gt_two_pow
  refine ⟨max N₀ 228, fun k hk => ?_⟩
  have h1 : laptopLifetimeOps < (2 : ℚ) ^ k :=
    brute_force_exceeds_laptop_lifetime k (le_trans (le_max_right _ _) hk)
  have h2 : (2 : ℚ) ^ k < (BBFuelSize k : ℚ) := by
    exact_mod_cast hN₀ k (le_trans (le_max_left _ _) hk)
  exact lt_trans h1 h2

/-- Combined physical-budget crossover: eventually `BBFuelSize k` numerically exceeds both
    the observable universe budget (`10^120`) and the ultimate-laptop lifetime budget. -/
theorem BBFuelSize_eventually_exceeds_physical_budgets :
    ∃ N : ℕ, ∀ k : ℕ, N ≤ k →
      universeOps_lloyd2002 < (BBFuelSize k : ℚ) ∧
      laptopLifetimeOps < (BBFuelSize k : ℚ) := by
  obtain ⟨N₁, hN₁⟩ := BBFuelSize_eventually_exceeds_universe
  obtain ⟨N₂, hN₂⟩ := BBFuelSize_eventually_exceeds_laptop
  exact ⟨max N₁ N₂, fun k hk =>
    ⟨hN₁ k (le_trans (le_max_left _ _) hk), hN₂ k (le_trans (le_max_right _ _) hk)⟩⟩

/-! ## Part D — Bridge to `SpectralGapUndecidability` (pure-kernel hypothesis form) -/

/-- **No computable finite-size stabilization horizon on the CPW family (hypothesis form).**
    Given any computable CPW Theorem-1 encoding `encode` (`halts ↔ gapped`, taken strictly as
    a hypothesis with zero project axioms) and any abstract computable finite-size decision
    family `decideAt L desc` that converges to `(encode c).hasSpectralGap` on the encoded
    family `encode c` (where `h_halting` ensures `hasSpectralGap` is `Σ⁰₁ ⊆ Δ⁰₂`, avoiding
    any global `Δ⁰₂` vacuity hazard), no computable cutoff `M : LatticeHamiltonianDesc → ℕ`
    certifies stabilization `∀ L ≥ M (encode c)`. This is the generic limit-lemma reduction
    analogous to `KolmogorovUncomputable.generic_no_computable_modulus`; `decideAt` is an
    abstract limit-computable family, not raw `finiteVolumeHasGap L`. -/
theorem no_computable_spectral_gap_stabilization_horizon
    (encode : Code → PhysProof.LatticeHamiltonianDesc)
    (h_comp : Computable encode)
    (h_halting : ∀ c : Code, (eval c 0).Dom ↔ (encode c).hasSpectralGap)
    (decideAt : ℕ → PhysProof.LatticeHamiltonianDesc → Bool)
    (h_dec : Computable₂ decideAt)
    (h_lim : ∀ c : Code,
      ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L →
        (decideAt L (encode c) = true ↔ (encode c).hasSpectralGap)) :
    ¬ ∃ M : PhysProof.LatticeHamiltonianDesc → ℕ, Computable M ∧
      ∀ (c : Code) (L : ℕ),
        M (encode c) ≤ L →
          decideAt L (encode c) = decideAt (M (encode c)) (encode c) := by
  rintro ⟨M, hM, hstab⟩
  apply ComputablePred.halting_problem 0
  refine ComputablePred.computable_iff.mpr
    ⟨fun c => decideAt (M (encode c)) (encode c), ?_, ?_⟩
  · exact h_dec.comp (hM.comp h_comp) h_comp
  · funext c
    apply propext
    dsimp only
    obtain ⟨L₀, hL₀⟩ := h_lim c
    have h1 : decideAt (max L₀ (M (encode c))) (encode c) =
        decideAt (M (encode c)) (encode c) :=
      hstab c (max L₀ (M (encode c))) (le_max_right _ _)
    rw [← h1]
    exact (h_halting c).trans (hL₀ (max L₀ (M (encode c))) (le_max_left _ _)).symm

/-- Packaged form taking `PhysProof.CubittPerezWolfTheorem1Property` directly (still 100%
    pure-kernel with zero project axioms, quantifying convergence strictly over the encoded
    family `encode c`). -/
theorem no_computable_spectral_gap_horizon_of_thm1
    (hcpw : PhysProof.CubittPerezWolfTheorem1Property) :
    ∃ (encode : Code → PhysProof.LatticeHamiltonianDesc),
      Computable encode ∧
      (∀ c : Code, (eval c 0).Dom ↔ (encode c).hasSpectralGap) ∧
      ∀ (decideAt : ℕ → PhysProof.LatticeHamiltonianDesc → Bool),
        Computable₂ decideAt →
        (∀ c : Code, ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L →
          (decideAt L (encode c) = true ↔ (encode c).hasSpectralGap)) →
        ¬ ∃ M : PhysProof.LatticeHamiltonianDesc → ℕ, Computable M ∧
          ∀ (c : Code) (L : ℕ),
            M (encode c) ≤ L →
              decideAt L (encode c) = decideAt (M (encode c)) (encode c) := by
  obtain ⟨encode, h_comp, h_halting⟩ := hcpw
  exact ⟨encode, h_comp, h_halting, fun decideAt h_dec h_lim =>
    no_computable_spectral_gap_stabilization_horizon
      encode h_comp h_halting decideAt h_dec h_lim⟩

/-- **Every fixed finite lattice size `L : ℕ` misclassifies some CPW-encoded Hamiltonian.**
    Pairs the pure-kernel decidability of finite-volume gaps (`computable_finiteVolumeHasGap L`)
    with Mathlib's halting problem: finite checks are computable for every fixed `L`, so no
    fixed `L` agrees with the thermodynamic limit on all CPW-encoded codes. -/
theorem fixed_lattice_size_misses_cpw_code
    (encode : Code → PhysProof.LatticeHamiltonianDesc)
    (h_comp : Computable encode)
    (h_halting : ∀ c : Code, (eval c 0).Dom ↔ (encode c).hasSpectralGap)
    (L : ℕ) :
    ∃ c : Code, ¬ ((encode c).hasSpectralGap ↔ (encode c).finiteVolumeHasGap L) := by
  by_contra h
  push Not at h
  obtain ⟨f, hf, hfp⟩ :=
    ComputablePred.computable_iff.mp
      (PhysProof.LatticeHamiltonianDesc.computable_finiteVolumeHasGap L)
  apply ComputablePred.halting_problem 0
  refine ComputablePred.computable_iff.mpr ⟨fun c => f (encode c), hf.comp h_comp, ?_⟩
  funext c
  apply propext
  dsimp only
  exact (h_halting c).trans ((h c).trans (congrFun hfp (encode c)).to_iff)

/-- Positive control on Part D: for a computable property of `LatticeHamiltonianDesc`
    (such as `localDim = 2`), a constant stabilization horizon `M := fun _ => 0` exists. -/
example :
    let decideAt : ℕ → PhysProof.LatticeHamiltonianDesc → Bool :=
      fun _ desc => decide (desc.localDim = 2)
    ∃ M : PhysProof.LatticeHamiltonianDesc → ℕ, Computable M ∧
      ∀ (desc : PhysProof.LatticeHamiltonianDesc) (L : ℕ),
        M desc ≤ L → decideAt L desc = decideAt (M desc) desc :=
  ⟨fun _ => 0, Computable.const 0, fun _ _ _ => rfl⟩

/-! ## Part E — Finite-state silicon horizon (`2^B`) vs. Busy Beaver -/

/-- **Finite-state orbit pigeonhole:** any deterministic transition function `step` on a
    finite state space `S` revisits some state within `Fintype.card S` steps. -/
theorem finite_state_orbit_revisits {S : Type} [Fintype S] (step : S → S) (s₀ : S) :
    ∃ i j : ℕ, i < j ∧ j ≤ Fintype.card S ∧ step^[i] s₀ = step^[j] s₀ := by
  have hlt : Fintype.card S < Fintype.card (Fin (Fintype.card S + 1)) := by simp
  obtain ⟨a, b, hab, heq⟩ :=
    Fintype.exists_ne_map_eq_of_card_lt (fun k : Fin (Fintype.card S + 1) => step^[k.val] s₀) hlt
  rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hab) with h | h
  · exact ⟨a.val, b.val, h, Nat.lt_succ_iff.mp b.isLt, heq⟩
  · exact ⟨b.val, a.val, h, Nat.lt_succ_iff.mp a.isLt, heq.symm⟩

open Classical in
/-- **Finite-state reachability horizon:** if a deterministic machine over a finite state
    space `S` *ever* reaches a state satisfying `P`, it already reaches one strictly before
    `Fintype.card S` steps. -/
theorem finite_state_reachability_lt_card {S : Type} [Fintype S]
    (step : S → S) (s₀ : S) (P : S → Prop) (h : ∃ t : ℕ, P (step^[t] s₀)) :
    ∃ t : ℕ, t < Fintype.card S ∧ P (step^[t] s₀) := by
  let t₀ : ℕ := Nat.find h
  have ht₀ : P (step^[t₀] s₀) := Nat.find_spec h
  by_cases hlt : t₀ < Fintype.card S
  · exact ⟨t₀, hlt, ht₀⟩
  · exfalso
    obtain ⟨i, j, hij, hj, heq⟩ := finite_state_orbit_revisits step s₀
    have hj_le : j ≤ t₀ := hj.trans (Nat.le_of_not_lt hlt)
    let r : ℕ := t₀ - j
    have hjr : j + r = t₀ := by omega
    have hir_lt : i + r < t₀ := by omega
    have hstep : step^[i + r] s₀ = step^[t₀] s₀ := by
      rw [Nat.add_comm i r, Function.iterate_add_apply, heq,
        ← Function.iterate_add_apply, Nat.add_comm r j, hjr]
    have hP : P (step^[i + r] s₀) := by rwa [hstep]
    exact Nat.find_min h hir_lt hP

/-- **`B`-bit synchronous hardware horizon:** any deterministic machine with `B` state bits
    (`Fin B → Bool`, modeling finite silicon flip-flops and SRAM) attains every reachable
    predicate strictly before `2 ^ B` clock cycles. -/
theorem bitvec_machine_reachability_lt_two_pow (B : ℕ)
    (step : (Fin B → Bool) → (Fin B → Bool)) (s₀ : Fin B → Bool)
    (P : (Fin B → Bool) → Prop) (h : ∃ t : ℕ, P (step^[t] s₀)) :
    ∃ t : ℕ, t < 2 ^ B ∧ P (step^[t] s₀) := by
  obtain ⟨t, ht, hP⟩ := finite_state_reachability_lt_card step s₀ P h
  have hcard : Fintype.card (Fin B → Bool) = 2 ^ B := by
    simp [Fintype.card_pi, Fintype.card_bool]
  exact ⟨t, hcard ▸ ht, hP⟩

/-- **Separation between finite silicon (`2^B`) and Turing-complete Busy Beaver (`BBFuelSize`):**
    definitional alias of `BBFuelSize_eventually_gt_two_pow` comparing the `2^B` cycle horizon
    of a `B`-bit hardware machine numerically against `evaln` fuel `BBFuelSize B` for `B`
    combinator nodes. See `busy_beaver_exceeds_scaled_bit_horizon` for arbitrary bit-to-node
    scaling `2 ^ (c * B)`. -/
theorem busy_beaver_exceeds_finite_bit_horizon :
    ∃ N : ℕ, ∀ B : ℕ, N ≤ B → 2 ^ B < BBFuelSize B :=
  BBFuelSize_eventually_gt_two_pow

/-- **Scaling-invariant separation (`2^(c * B) < BBFuelSize B`):** for any fixed constant `c`,
    `BBFuelSize B` eventually exceeds `2 ^ (c * B)`, removing any dependence on the unit
    conversion ratio between hardware state bits and `Code` combinator nodes. -/
theorem busy_beaver_exceeds_scaled_bit_horizon (c : ℕ) :
    ∃ N : ℕ, ∀ B : ℕ, N ≤ B → 2 ^ (c * B) < BBFuelSize B :=
  BBFuelSize_eventually_gt (fun B => 2 ^ (c * B))
    (primrec_two_pow.to_comp.comp
      ((Primrec.nat_mul.comp (Primrec.const c) Primrec.id).to_comp))

/-- Tightness witness for the `2^B` horizon at `B = 2`: a 2-bit binary counter reaches state
    `(true, true)` at step `3 = 2^2 - 1` and not earlier. -/
theorem two_bit_counter_tight :
    let step : (Fin 2 → Bool) → (Fin 2 → Bool) := fun s i =>
      if i.val = 0 then !s 0 else xor (s 1) (s 0)
    let s₀ : Fin 2 → Bool := fun _ => false
    (step^[3] s₀ 0 = true ∧ step^[3] s₀ 1 = true) ∧
    ∀ t < 3, ¬ (step^[t] s₀ 0 = true ∧ step^[t] s₀ 1 = true) := by
  refine ⟨by decide, fun t ht => ?_⟩
  interval_cases t <;> decide

/-! ## Pure-kernel honesty & sorry regression guards -/

assert_no_sorry codeSize
assert_no_sorry codeSize_pos
assert_no_sorry constCode
assert_no_sorry codeSize_constCode
assert_no_sorry eval_constCode
assert_no_sorry codesOfSizeLeList
assert_no_sorry mem_codesOfSizeLeList
assert_no_sorry codesOfSizeLe
assert_no_sorry mem_codesOfSizeLe
assert_no_sorry exists_evaln_isSome_of_dom
assert_no_sorry haltFuelCode
assert_no_sorry outputOfCode
assert_no_sorry haltFuelCode_isSome
assert_no_sorry evaln_haltFuelCode_eq_some
assert_no_sorry haltFuelCode_le_of_evaln
assert_no_sorry haltFuelCode_eq_zero_of_not_dom
assert_no_sorry outputOfCode_eq_of_mem
assert_no_sorry outputOfCode_eq_zero_of_not_dom
assert_no_sorry BBOutSize
assert_no_sorry BBFuelSize
assert_no_sorry BBOutSize_mono
assert_no_sorry BBFuelSize_mono
assert_no_sorry le_BBOutSize_of_mem
assert_no_sorry haltFuelCode_le_BBFuelSize
assert_no_sorry one_le_BBOutSize_one
assert_no_sorry one_le_BBFuelSize_one
assert_no_sorry lt_of_evaln_zero
assert_no_sorry output_lt_haltFuel_comp_zero
assert_no_sorry BBOutSize_lt_BBFuelSize
assert_no_sorry BBOutSize_eventually_gt
assert_no_sorry BBFuelSize_eventually_gt
assert_no_sorry BBOutSize_not_computable
assert_no_sorry BBFuelSize_not_computable
assert_no_sorry BBFuelSize_not_bounded_by_computable
assert_no_sorry BBFuel
assert_no_sorry BBFuel_mono
assert_no_sorry haltFuelCode_le_BBFuel
assert_no_sorry BBFuel_halts_iff
assert_no_sorry BBFuel_not_eventually_le_computable
assert_no_sorry BBFuel_exceeds_computable_io
assert_no_sorry BBFuel_not_computable
assert_no_sorry KcSettle
assert_no_sorry KcFuel_eq_Kc_of_KcSettle_le
assert_no_sorry KcSettle_le_BBFuel_Kc
assert_no_sorry KcFuel_eq_Kc_of_BBFuel_le
assert_no_sorry KcFuel_eq_Kc_of_BBFuel_const_le
assert_no_sorry KcSettleMax
assert_no_sorry KcSettle_le_KcSettleMax
assert_no_sorry KcSettle_not_bounded_by_computable
assert_no_sorry KcSettleMax_not_eventually_le_computable
assert_no_sorry BBFuel_uncomputable_while_KT_computable
assert_no_sorry BBFuelSize_uncomputable_while_KT_computable
assert_no_sorry BBFuelSize_eventually_gt_two_pow
assert_no_sorry BBFuelSize_eventually_exceeds_universe
assert_no_sorry BBFuelSize_eventually_exceeds_laptop
assert_no_sorry BBFuelSize_eventually_exceeds_physical_budgets
assert_no_sorry no_computable_spectral_gap_stabilization_horizon
assert_no_sorry no_computable_spectral_gap_horizon_of_thm1
assert_no_sorry fixed_lattice_size_misses_cpw_code
assert_no_sorry finite_state_orbit_revisits
assert_no_sorry finite_state_reachability_lt_card
assert_no_sorry bitvec_machine_reachability_lt_two_pow
assert_no_sorry busy_beaver_exceeds_finite_bit_horizon
assert_no_sorry busy_beaver_exceeds_scaled_bit_horizon
assert_no_sorry two_bit_counter_tight

assert_pure_kernel codeSize
assert_pure_kernel codeSize_pos
assert_pure_kernel constCode
assert_pure_kernel codeSize_constCode
assert_pure_kernel eval_constCode
assert_pure_kernel codesOfSizeLeList
assert_pure_kernel mem_codesOfSizeLeList
assert_pure_kernel codesOfSizeLe
assert_pure_kernel mem_codesOfSizeLe
assert_pure_kernel exists_evaln_isSome_of_dom
assert_pure_kernel haltFuelCode
assert_pure_kernel outputOfCode
assert_pure_kernel haltFuelCode_isSome
assert_pure_kernel evaln_haltFuelCode_eq_some
assert_pure_kernel haltFuelCode_le_of_evaln
assert_pure_kernel haltFuelCode_eq_zero_of_not_dom
assert_pure_kernel outputOfCode_eq_of_mem
assert_pure_kernel outputOfCode_eq_zero_of_not_dom
assert_pure_kernel BBOutSize
assert_pure_kernel BBFuelSize
assert_pure_kernel BBOutSize_mono
assert_pure_kernel BBFuelSize_mono
assert_pure_kernel le_BBOutSize_of_mem
assert_pure_kernel haltFuelCode_le_BBFuelSize
assert_pure_kernel one_le_BBOutSize_one
assert_pure_kernel one_le_BBFuelSize_one
assert_pure_kernel lt_of_evaln_zero
assert_pure_kernel output_lt_haltFuel_comp_zero
assert_pure_kernel BBOutSize_lt_BBFuelSize
assert_pure_kernel BBOutSize_eventually_gt
assert_pure_kernel BBFuelSize_eventually_gt
assert_pure_kernel BBOutSize_not_computable
assert_pure_kernel BBFuelSize_not_computable
assert_pure_kernel BBFuelSize_not_bounded_by_computable
assert_pure_kernel BBFuel
assert_pure_kernel BBFuel_mono
assert_pure_kernel haltFuelCode_le_BBFuel
assert_pure_kernel BBFuel_halts_iff
assert_pure_kernel BBFuel_not_eventually_le_computable
assert_pure_kernel BBFuel_exceeds_computable_io
assert_pure_kernel BBFuel_not_computable
assert_pure_kernel KcSettle
assert_pure_kernel KcFuel_eq_Kc_of_KcSettle_le
assert_pure_kernel KcSettle_le_BBFuel_Kc
assert_pure_kernel KcFuel_eq_Kc_of_BBFuel_le
assert_pure_kernel KcFuel_eq_Kc_of_BBFuel_const_le
assert_pure_kernel KcSettleMax
assert_pure_kernel KcSettle_le_KcSettleMax
assert_pure_kernel KcSettle_not_bounded_by_computable
assert_pure_kernel KcSettleMax_not_eventually_le_computable
assert_pure_kernel BBFuel_uncomputable_while_KT_computable
assert_pure_kernel BBFuelSize_uncomputable_while_KT_computable
assert_pure_kernel BBFuelSize_eventually_gt_two_pow
assert_pure_kernel BBFuelSize_eventually_exceeds_universe
assert_pure_kernel BBFuelSize_eventually_exceeds_laptop
assert_pure_kernel BBFuelSize_eventually_exceeds_physical_budgets
assert_pure_kernel no_computable_spectral_gap_stabilization_horizon
assert_pure_kernel no_computable_spectral_gap_horizon_of_thm1
assert_pure_kernel fixed_lattice_size_misses_cpw_code
assert_pure_kernel finite_state_orbit_revisits
assert_pure_kernel finite_state_reachability_lt_card
assert_pure_kernel bitvec_machine_reachability_lt_two_pow
assert_pure_kernel busy_beaver_exceeds_finite_bit_horizon
assert_pure_kernel busy_beaver_exceeds_scaled_bit_horizon
assert_pure_kernel two_bit_counter_tight

end PhysProof.BusyBeaver
