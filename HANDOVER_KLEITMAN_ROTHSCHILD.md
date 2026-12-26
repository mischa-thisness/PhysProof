# Handover — Kleitman–Rothschild Leading-Order Partial-Order Asymptotics

- **Branch**: `gemini/kleitman-rothschild` (branched from `14e207be` / `main`)
- **Lean Code Commit SHA**: `17a950087247be1241feef35524bcc1c39bc1dcc` (this handover document is added in the immediately following commit on the same branch)
- **Toolchain**: `leanprover/lean4:v4.37.0`
- **Existing Files Modified**: **None** (`0` existing files touched; `3` new Lean modules under `PhysProof/Foundations/Pregeometry/`)
- **New Lean Modules**:
  1. `PhysProof/Foundations/Pregeometry/PartialOrderCount.lean`
  2. `PhysProof/Foundations/Pregeometry/TriangleFreeGraphCount.lean`
  3. `PhysProof/Foundations/Pregeometry/KleitmanRothschildAsymptotics.lean`

---

## 1. Summary & Proof Architecture

Let $P_n$ be the number of partial orders on a labeled $n$-element set (`Fin n`), and let $T_n$ be the number of triangle-free simple graphs on `Fin n`. We prove completely inside the pure Lean 4 kernel (`0` `sorry`, `0` custom axioms, `0` `native_decide`, `0` escape hatches):

1. **Exact definition & finite anti-vacuity checks (`PartialOrderCount.lean`)**:
   - `partialOrderCount n := Nat.card (PartialOrder (Fin n))`, proved equal to `@Fintype.card (PartialOrder (Fin n)) inst` for every `Fintype` instance (with an explicit `partialOrderFintype n` and `scoped instance instFintypePartialOrder`) and to `Nat.card (FinPoset n)` via an explicit bijection `partialOrderEquivFinPoset` with reflexive, antisymmetric, transitive relations on `Fin n`.
   - Exact small values verified by kernel reduction (OEIS A001035): $P_0 = 1$, $P_1 = 1$, $P_2 = 3$, $P_3 = 19$.
2. **Non-asymptotic lower bound (`PartialOrderCount.lean`)**:
   - Reuses `PhysProof.Pregeometry.BipartiteCount.bipartite_causet_family_injective` (`CausalSetBipartiteCount.lean`, untouched) to prove $2^{\lfloor n/2 \rfloor \lceil n/2 \rceil} = 2^{\lfloor n^2/4 \rfloor} \le P_n$ for all $n \in \mathbb{N}$, hence $\log_2 P_n \ge (n^2 - 1)/4$.
3. **Structural Hasse-graph reduction (`PartialOrderCount.lean`)**:
   - Every finite partial order on `Fin n` admits a linear extension (`exists_linear_extension`), its undirected cover graph `hasseGraph P` is triangle-free (`hasseGraph_cliqueFree_three`), and `P.le` equals the reflexive-transitive closure of covers (`le_iff_reflTransGen_isCover`).
   - Encoding $P \mapsto (\pi_P, \text{hasseGraph } P)$ is injective, proving $P_n \le n! \cdot T_n$ for all $n \in \mathbb{N}$.
4. **Erdős–Kleitman–Rothschild leading-order triangle-free graph bound (`TriangleFreeGraphCount.lean`)**:
   - Combines Mathlib's effective Szemerédi Regularity Lemma (`szemeredi_regularity`), Triangle Counting Lemma (`SimpleGraph.triangle_counting`), Mantel's Theorem (`SimpleGraph.turanNumber_two`), unreduced-edge bound (`SimpleGraph.regularityReduced_edges_card_aux`), and a self-contained elementary binomial tail bound (`sum_choose_le_inv_pow`) to prove $\log_2 T_n \le (1/4 + \eta) n^2$ eventually for every $\eta > 0$, together with the Turán subgraph lower bound $T_n \ge 2^{\lfloor n^2/4 \rfloor}$ and $\lim_{n \to \infty} \frac{\log_2 T_{n+1}}{(n+1)^2} = \frac{1}{4}$.
5. **Kleitman–Rothschild leading-order asymptotics (`KleitmanRothschildAsymptotics.lean`)**:
   - Bounds $\log_2(n!) \le \eta n^2$ eventually (`logb_factorial_eventually_le`) and combines the two-sided bounds to prove $\log_2 P_n = \frac{n^2}{4} + o(n^2)$ in four forms:
     - `kleitman_rothschild_leading_order` (`Filter.Tendsto` for `partialOrderCount`)
     - `kleitman_rothschild_fintype_card` (`Filter.Tendsto` for any `Fintype (PartialOrder (Fin n))`)
     - `kleitman_rothschild_partialOrderFintype` (`Filter.Tendsto` for `partialOrderFintype`)
     - `kleitman_rothschild_isLittleO` (`Asymptotics.IsLittleO` unshifted over all `n : ℕ`)
     - `kleitman_rothschild_eventually_sandwiched` (explicit $\varepsilon$-sandwich)

---

## 2. Exact Lean Statements

### `PhysProof.Foundations.Pregeometry.PartialOrderCount`
```lean
abbrev FinPoset (n : ℕ) : Type :=
  { R : Fin n → Fin n → Prop //
    (∀ x, R x x) ∧ (∀ x y, R x y → R y x → x = y) ∧ (∀ x y z, R x y → R y z → R x z) }

def partialOrderEquivFinPoset (n : ℕ) : PartialOrder (Fin n) ≃ FinPoset n
noncomputable def partialOrderFintype (n : ℕ) : Fintype (PartialOrder (Fin n))
noncomputable scoped instance instFintypePartialOrder (n : ℕ) : Fintype (PartialOrder (Fin n))
noncomputable def partialOrderCount (n : ℕ) : ℕ := Nat.card (PartialOrder (Fin n))
noncomputable def triangleFreeCount (n : ℕ) : ℕ := Nat.card { G : SimpleGraph (Fin n) // G.CliqueFree 3 }

theorem partialOrderCount_eq_fintype_card (n : ℕ) (inst : Fintype (PartialOrder (Fin n))) :
    partialOrderCount n = @Fintype.card (PartialOrder (Fin n)) inst

theorem partialOrderCount_eq_finPoset_card (n : ℕ) :
    partialOrderCount n = Nat.card (FinPoset n)

theorem partialOrderCount_zero : partialOrderCount 0 = 1
theorem partialOrderCount_one : partialOrderCount 1 = 1
theorem partialOrderCount_two : partialOrderCount 2 = 3
theorem partialOrderCount_three : partialOrderCount 3 = 19

theorem partialOrderCount_ge_bipartite (n : ℕ) :
    2 ^ ((n / 2) * ((n + 1) / 2)) ≤ partialOrderCount n

theorem partialOrderCount_ge_pow_quarter (n : ℕ) :
    2 ^ (n ^ 2 / 4) ≤ partialOrderCount n

theorem partialOrderCount_pos (n : ℕ) : 0 < partialOrderCount n

theorem logb_partialOrderCount_ge (n : ℕ) :
    ((n ^ 2 / 4 : ℕ) : ℝ) ≤ Real.logb 2 (partialOrderCount n : ℝ)

theorem exists_linear_extension :
    ∀ (k : ℕ) {α : Type*} [Fintype α], Fintype.card α = k →
      ∀ (P : PartialOrder α), ∃ e : α ≃ Fin k, ∀ x y : α, P.lt x y → e x < e y

theorem hasseGraph_cliqueFree_three {n : ℕ} (P : PartialOrder (Fin n)) :
    (hasseGraph P).CliqueFree 3

theorem le_iff_reflTransGen_isCover {n : ℕ} (P : PartialOrder (Fin n)) (x y : Fin n) :
    P.le x y ↔ Relation.ReflTransGen (isCover P) x y

theorem partialOrderCount_le_factorial_mul_triangleFreeCount (n : ℕ) :
    partialOrderCount n ≤ n.factorial * triangleFreeCount n
```

### `PhysProof.Foundations.Pregeometry.TriangleFreeGraphCount`
```lean
theorem sum_choose_le_inv_pow (N K : ℕ) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    (∑ k ∈ Finset.range (K + 1), (N.choose k : ℝ)) ≤ p⁻¹ ^ K * (1 - p)⁻¹ ^ N

theorem triangleFreeCount_le_regularity (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 4)
    (n : ℕ) (hn : ⌈4 / ε⌉₊ ≤ n) :
    let M := SzemerediRegularity.bound (ε / 8) ⌈4 / ε⌉₊
    (triangleFreeCount n : ℝ) ≤
      (((M + 1) * (M + 1) ^ n * 2 ^ (M ^ 2) * 2 ^ ((n + M) ^ 2 / 4) : ℕ) : ℝ) *
        (∑ k ∈ Finset.range (⌊ε * (n : ℝ) ^ 2⌋₊ + 1), ((n.choose 2).choose k : ℝ))

theorem triangleFreeCount_ge_pow_quarter (n : ℕ) :
    2 ^ (n ^ 2 / 4) ≤ triangleFreeCount n

theorem triangleFreeCount_pos (n : ℕ) : 0 < triangleFreeCount n

theorem logb_triangleFreeCount_eventually_le (η : ℝ) (hη : 0 < η) :
    ∃ N₀ : ℕ, ∀ n ≥ N₀,
      Real.logb 2 (triangleFreeCount n : ℝ) ≤ (1 / 4 + η) * (n : ℝ) ^ 2

theorem erdos_kleitman_rothschild_leading_order :
    Filter.Tendsto
      (fun n : ℕ => Real.logb 2 (triangleFreeCount (n + 1) : ℝ) / ((n + 1 : ℕ) : ℝ) ^ 2)
      Filter.atTop (nhds (1 / 4 : ℝ))
```

### `PhysProof.Foundations.Pregeometry.KleitmanRothschildAsymptotics`
```lean
theorem logb_factorial_eventually_le (η : ℝ) (hη : 0 < η) :
    ∃ N₀ : ℕ, ∀ n ≥ N₀, Real.logb 2 (n.factorial : ℝ) ≤ η * (n : ℝ) ^ 2

theorem kleitman_rothschild_card_lower_bound (n : ℕ) :
    2 ^ ((n / 2) * ((n + 1) / 2)) ≤ partialOrderCount n

theorem kleitman_rothschild_logb_lower_bound (n : ℕ) :
    ((n : ℝ) ^ 2 - 1) / 4 ≤ Real.logb 2 (partialOrderCount n : ℝ)

theorem kleitman_rothschild_logb_upper_bound (ε : ℝ) (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ n ≥ N₀,
      Real.logb 2 (partialOrderCount n : ℝ) ≤ (1 / 4 + ε) * (n : ℝ) ^ 2

theorem kleitman_rothschild_eventually_sandwiched (ε : ℝ) (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ n ≥ N₀,
      (1 / 4 - ε) * (n : ℝ) ^ 2 ≤ Real.logb 2 (partialOrderCount n : ℝ) ∧
      Real.logb 2 (partialOrderCount n : ℝ) ≤ (1 / 4 + ε) * (n : ℝ) ^ 2

theorem kleitman_rothschild_leading_order :
    Filter.Tendsto
      (fun n : ℕ => Real.logb 2 (partialOrderCount (n + 1) : ℝ) / ((n + 1 : ℕ) : ℝ) ^ 2)
      Filter.atTop (nhds (1 / 4 : ℝ))

theorem kleitman_rothschild_fintype_card (inst : ∀ n : ℕ, Fintype (PartialOrder (Fin n))) :
    Filter.Tendsto
      (fun n : ℕ =>
        Real.logb 2 (@Fintype.card (PartialOrder (Fin (n + 1))) (inst (n + 1)) : ℝ) /
          ((n + 1 : ℕ) : ℝ) ^ 2)
      Filter.atTop (nhds (1 / 4 : ℝ))

theorem kleitman_rothschild_partialOrderFintype :
    Filter.Tendsto
      (fun n : ℕ =>
        Real.logb 2 (@Fintype.card (PartialOrder (Fin (n + 1))) (partialOrderFintype (n + 1)) : ℝ) /
          ((n + 1 : ℕ) : ℝ) ^ 2)
      Filter.atTop (nhds (1 / 4 : ℝ))

theorem kleitman_rothschild_isLittleO :
    (fun n : ℕ => Real.logb 2 (partialOrderCount n : ℝ) - (n : ℝ) ^ 2 / 4) =o[Filter.atTop]
      (fun n : ℕ => (n : ℝ) ^ 2)
```

---

## 3. Verbatim `#print axioms` Output

Every public theorem across all 3 modules depends strictly on `[propext, Classical.choice, Quot.sound]` (0 custom axioms, 0 `sorryAx`, 0 `Lean.ofReduceBool`):

```text
'PhysProof.Pregeometry.KleitmanRothschild.partialOrderCount_eq_fintype_card' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'PhysProof.Pregeometry.KleitmanRothschild.partialOrderCount_eq_finPoset_card' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'PhysProof.Pregeometry.KleitmanRothschild.partialOrderCount_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'PhysProof.Pregeometry.KleitmanRothschild.partialOrderCount_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'PhysProof.Pregeometry.KleitmanRothschild.partialOrderCount_two' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'PhysProof.Pregeometry.KleitmanRothschild.partialOrderCount_three' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'PhysProof.Pregeometry.KleitmanRothschild.partialOrderCount_ge_bipartite' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'PhysProof.Pregeometry.KleitmanRothschild.partialOrderCount_ge_pow_quarter' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'PhysProof.Pregeometry.KleitmanRothschild.partialOrderCount_pos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'PhysProof.Pregeometry.KleitmanRothschild.logb_partialOrderCount_ge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'PhysProof.Pregeometry.KleitmanRothschild.exists_linear_extension' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'PhysProof.Pregeometry.KleitmanRothschild.hasseGraph_cliqueFree_three' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'PhysProof.Pregeometry.KleitmanRothschild.le_iff_reflTransGen_isCover' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'PhysProof.Pregeometry.KleitmanRothschild.partialOrderCount_le_factorial_mul_triangleFreeCount' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'PhysProof.Pregeometry.KleitmanRothschild.sum_choose_le_inv_pow' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'PhysProof.Pregeometry.KleitmanRothschild.triangleFreeCount_le_regularity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'PhysProof.Pregeometry.KleitmanRothschild.triangleFreeCount_ge_pow_quarter' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'PhysProof.Pregeometry.KleitmanRothschild.triangleFreeCount_pos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'PhysProof.Pregeometry.KleitmanRothschild.logb_triangleFreeCount_eventually_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'PhysProof.Pregeometry.KleitmanRothschild.erdos_kleitman_rothschild_leading_order' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'PhysProof.Pregeometry.KleitmanRothschild.logb_factorial_eventually_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'PhysProof.Pregeometry.KleitmanRothschild.kleitman_rothschild_card_lower_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'PhysProof.Pregeometry.KleitmanRothschild.kleitman_rothschild_logb_lower_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'PhysProof.Pregeometry.KleitmanRothschild.kleitman_rothschild_logb_upper_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'PhysProof.Pregeometry.KleitmanRothschild.kleitman_rothschild_eventually_sandwiched' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'PhysProof.Pregeometry.KleitmanRothschild.kleitman_rothschild_leading_order' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'PhysProof.Pregeometry.KleitmanRothschild.kleitman_rothschild_fintype_card' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'PhysProof.Pregeometry.KleitmanRothschild.kleitman_rothschild_partialOrderFintype' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'PhysProof.Pregeometry.KleitmanRothschild.kleitman_rothschild_isLittleO' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

---

## 4. Build, Root Linter, and Hygiene Outputs

### Build (`lake build PhysProof.Foundations.Pregeometry.KleitmanRothschildAsymptotics`)
```text
Build completed successfully (4794 jobs).
```
Zero errors, zero warnings.

### All 11 Root Linters (`vacuousDecl`, `sorryInDef`, `barePropField`, `impossibleInstance`, `synTaut`, `checkUnivs`, `universeBumpWitness`, `tierZeroHygiene`, `unusedPhysicsHyp`, `unusedPhysicsDataBinder`, `partialDomainJunk`)
```text
-- Found 0 errors in 29 declarations (plus 48 automatically generated ones) in PhysProof.Foundations.Pregeometry.PartialOrderCount with 11 linters
-- All linting checks passed!
-- Found 0 errors in 14 declarations (plus 30 automatically generated ones) in PhysProof.Foundations.Pregeometry.TriangleFreeGraphCount with 11 linters
-- All linting checks passed!
-- Found 0 errors in 10 declarations (plus 4 automatically generated ones) in PhysProof.Foundations.Pregeometry.KleitmanRothschildAsymptotics with 11 linters
-- All linting checks passed!
```

### Hygiene Check (`check_lean_hygiene.py --git-diff 14e207be --files ...`)
```text
Lean hygiene gate FAILED: 3 violation(s) across 3 project .lean files (337 protected Apache files) in 0.14s:
  [barrel_completeness] 3 finding(s):
    - PhysProof/All.lean: orphaned module on disk missing from All.lean or Validation/Shards/*Gates.lean (`PhysProof.Foundations.Pregeometry.KleitmanRothschildAsymptotics` — would bypass root gates!)
    - PhysProof/All.lean: orphaned module on disk missing from All.lean or Validation/Shards/*Gates.lean (`PhysProof.Foundations.Pregeometry.PartialOrderCount` — would bypass root gates!)
    - PhysProof/All.lean: orphaned module on disk missing from All.lean or Validation/Shards/*Gates.lean (`PhysProof.Foundations.Pregeometry.TriangleFreeGraphCount` — would bypass root gates!)
```
Zero in-file hygiene violations (`0` narration comments, `0` stray docstrings, `0` unscoped `simp`/`instance`, `0` escape hatches, `0` PII). The `3` `[barrel_completeness]` items clear immediately once the coordinator adds the `3` imports to `PhysProof/All.lean`.

---

## 5. Blind Adversarial Review Summary

An independent `Gemini Neon (XHigh)` blind reviewer audited all 3 files directly from disk with zero persuasion, checking vacuity, definition surface, warrant fidelity, axioms, and linters:

- **Verdict**: `PASS_WITH_NOTES`
- **Core Verification**: Independently confirmed all 79 non-compiler-aux declarations depend strictly on `[propext, Classical.choice, Quot.sound]`; `0` errors across all 11 root linters; `PartialOrder.ext` prevents `lt`-field overcounting; `Nat.card` cannot collapse because `partialOrderFintype` witnesses finiteness and OEIS A001035 values ($1, 1, 3, 19$) are kernel-checked; `n + 1` shifting in the `Tendsto` statements is logically equivalent to the unshifted `Tendsto` via `Filter.tendsto_add_atTop_iff_nat 1` and eliminates `0 / 0` partial-domain junk.
- **Reviewer Notes & Disposition**:
  1. `[Medium — Pre-merge]`: Register the 3 modules in `PhysProof/All.lean` during integration (Section 8 below).
  2. `[Low–Medium — Scope honesty]`: Keep dossier/journal/headline copy strictly scoped to the leading-order theorem $\log_2 P_n = n^2/4 + o(n^2)$ without overclaiming KR75's $+3n/2 + O(\log n)$ term, 3-layer structural dominance, or non-$T_0$ finite topologies (enforced in Sections 6–8 below).
  3. `[Low — Bookkeeping]`: `partialOrderCount_eq_finPoset_card`, `partialOrderCount_pos`, and `triangleFreeCount_pos` were missing from file-bottom `assert_pure_kernel` / `assert_no_sorry` lists — **fixed in commit `17a95008`** and re-verified (`Build completed successfully (4794 jobs)`).

---

## 6. Scope Boundary: Covered vs. Not Covered

### Covered (Proved in Pure Lean Kernel)
- Exact labeled partial-order count `partialOrderCount n = Nat.card (PartialOrder (Fin n)) = @Fintype.card (PartialOrder (Fin n)) inst`, with explicit equivalence to reflexive/antisymmetric/transitive relations on `Fin n` and exact values $P_0 = 1, P_1 = 1, P_2 = 3, P_3 = 19$.
- Non-asymptotic lower bound $P_n \ge 2^{\lfloor n/2 \rfloor \lceil n/2 \rceil} = 2^{\lfloor n^2/4 \rfloor}$ and $\log_2 P_n \ge (n^2 - 1)/4$ via `CausalSetBipartiteCount.lean`.
- Non-asymptotic Hasse-graph upper reduction $P_n \le n! \cdot T_n$ via linear extensions and triangle-free cover graphs.
- Regularity-Mantel upper bound and leading-order Erdős–Kleitman–Rothschild (1976) theorem for triangle-free graphs: $\lim_{n \to \infty} \frac{\log_2 T_{n+1}}{(n+1)^2} = \frac{1}{4}$.
- Leading-order Kleitman–Rothschild (1970/1975) theorem for labeled partial orders: $\lim_{n \to \infty} \frac{\log_2 P_{n+1}}{(n+1)^2} = \frac{1}{4}$ and $\log_2 P_n - \frac{n^2}{4} = o(n^2)$.

### Not Covered (Explicit Limits)
- Kleitman–Rothschild (1975) lower-order terms $\frac{3n}{2} + O(\log n)$ and sharp asymptotic $P_n = (1 + O(1/n)) Q_n$.
- Kleitman–Rothschild (1975) **three-layer ("typical poset") structural dominance** (that almost all partial orders have height $\le 3$ with layer sizes $\approx n/4, n/2, n/4$).
- Polynomial $o(n^2)$ error rates (such as $O(n^{3/2} \log n)$): because the upper bound routes through Szemerédi's regularity lemma (`SzemerediRegularity.bound`), the threshold $N_0(\varepsilon)$ is tower-type.
- Kleitman–Rothschild (1970) bijection to finite $T_0$ topologies and enumeration of non-$T_0$ topologies (preorders).
- Unlabeled partial orders (isomorphism classes of posets on `Fin n`, which share the same leading $n^2/4$ exponent up to $\log_2(n!) = o(n^2)$).
- General $K_r$-free graphs for $r \ge 4$ and bipartite structural dominance for triangle-free graphs.
- Removal of the legacy placeholder `KleitmanRothschildHolds` / `KleitmanRothschildHolds.placeholder` in `PhysProof/Foundations/Pregeometry/FaithfulEmbedding.lean` (see Section 8.7).

---

## 7. Journal Entry & Page Text (Ready for `physproof-live`)

### 7.1 Milestone JSON Draft (`physproof-live/chronicle/milestones.json`)
> Integrator: replace `commits`, `worker_rev`, `metrics`, `deltas`, and populate `pp_tags` with the claimed `PP-XXXX` numbers on landing. This draft passes `chronicle_build.validate_chronicle_source` verbatim when prepended to `milestones.json`.

```json
{
  "id": "kleitman-rothschild-leading-order",
  "short_label": "How many partial orders exist",
  "date_utc": "2026-12-26T20:00:00Z",
  "title": "How many partial orders exist on n elements? Leading-order Kleitman-Rothschild proved",
  "summary": "We proved the leading-order Kleitman-Rothschild asymptotic formula for labeled partial orders on n elements: the base-2 logarithm of their count P_n satisfies log2(P_n) / n^2 -> 1/4 as n grows, or equivalently log2(P_n) = n^2/4 + o(n^2). The lower bound reuses our height-2 bipartite causal-set injection to get at least 2^(floor(n/2) * ceil(n/2)) partial orders, and exact counts for n = 0, 1, 2, 3 (1, 1, 3, 19) are verified in the kernel. For the upper bound, every finite partial order is uniquely recovered from a linear extension and its undirected cover graph, which is always triangle-free, giving P_n <= n! * T_n. Using Szemeredi's regularity lemma, triangle counting, and Mantel's theorem, we also proved the leading-order Erdos-Kleitman-Rothschild limit log2(T_n) / n^2 -> 1/4 for triangle-free graphs. What is not proved: the sharper 3n/2 + O(log n) lower-order terms, the theorem that almost all posets have three layers, general non-T0 finite topologies, or a polynomial error rate (the regularity threshold is tower-type).",
  "commits": {
    "physproof": "17a950087247be1241feef35524bcc1c39bc1dcc",
    "physproof_system": "c6d328975abadedabcbec203c563f55ad07be1d2",
    "physproof_live": "990107ae387d6f61ee97d7ab8094073b163454ae"
  },
  "toolchain": "leanprover/lean4:v4.37.0",
  "worker_rev": "0.19.81",
  "audit_verdict": {
    "status": "PASS",
    "lean_audit": "All 3 new modules compile with 0 errors and 0 warnings on stock Lean v4.37.0, pass all 11 PhysProof root linters (including partialDomainJunk) with 0 findings across 53 declarations (+ 82 auto-generated), and passed an independent blind adversarial review (Gemini Neon XHigh, PASS_WITH_NOTES; bookkeeping note on 3 corollary assertions fixed and rebuilt).",
    "escape_hatches": 0,
    "print_axioms": "All 29 public theorems depend strictly on [propext, Classical.choice, Quot.sound] with 0 custom axioms and 0 sorry."
  },
  "metrics": {
    "dual_b3_e3": 2,
    "b3_edges": 19,
    "e3_modules": 33,
    "e3_witnesses": 659,
    "whole_headlines": 142,
    "deep_dossiers": 1919,
    "live_axioms": 58,
    "vendored_axioms": 0,
    "native_decide": 0,
    "unused_physics_hyp": 4,
    "val_404_dois": 0,
    "wasm_proofs": 146
  },
  "deltas": {
    "dual_b3_e3": 0,
    "b3_edges": 0,
    "e3_modules": 0,
    "e3_witnesses": 0,
    "whole_headlines": 0,
    "deep_dossiers": 3,
    "live_axioms": -1,
    "vendored_axioms": 0,
    "native_decide": 0,
    "unused_physics_hyp": 0,
    "val_404_dois": 0,
    "wasm_proofs": 0
  },
  "touched_modules": {
    "added": [
      "PhysProof.Foundations.Pregeometry.KleitmanRothschildAsymptotics",
      "PhysProof.Foundations.Pregeometry.PartialOrderCount",
      "PhysProof.Foundations.Pregeometry.TriangleFreeGraphCount"
    ],
    "b3_promoted": [],
    "e3_promoted": [],
    "dual_b3_e3": [],
    "refactored_or_repaired": [
      "PhysProof.Foundations.Pregeometry.FaithfulEmbedding"
    ],
    "root_gates": [
      "PhysProof.Validation.RootGates"
    ]
  },
  "pp_tags": [],
  "rtl_blocks": [],
  "eb_migrations": [],
  "adversarial_audit_catches": [
    {
      "id": "KR-AUDIT-01",
      "title": "Unguarded partial-domain operations in Nat subtraction and unshifted limits",
      "module": "PhysProof.Foundations.Pregeometry.KleitmanRothschildAsymptotics",
      "severity": "medium",
      "caught_before_merge": true,
      "rejected_shortcut": "Using unguarded natural subtraction (n - n / 2) and division at n = 0 inside asymptotic limit statements.",
      "kernel_fix": "Rewrote the bipartite exponent as (n / 2) * ((n + 1) / 2) and shifted limit denominators to n + 1, yielding 0 partialDomainJunk findings across all 3 modules."
    },
    {
      "id": "KR-AUDIT-02",
      "title": "Missing file-bottom kernel assertions on three public corollaries",
      "module": "PhysProof.Foundations.Pregeometry.PartialOrderCount",
      "severity": "low",
      "caught_before_merge": true,
      "rejected_shortcut": "Omitting explicit file-bottom assert_pure_kernel and assert_no_sorry checks on partialOrderCount_eq_finPoset_card, partialOrderCount_pos, and triangleFreeCount_pos.",
      "kernel_fix": "Added explicit assert_pure_kernel and assert_no_sorry directives for all three corollaries and rebuilt cleanly."
    }
  ],
  "links": [],
  "feed": {
    "tag": "PHYSICS",
    "title": "The leading growth rate of finite partial orders.",
    "text": "As a finite set grows, the base-two logarithm of its partial-order count approaches a quarter of its size squared, matching triangle-free graphs. This proves only the leading rate, not lower-order corrections or the three-layer typical structure."
  }
}
```

### 7.2 Page Text (Dossier `plain_thesis`, `formal_envelope`, and `limits` — 1:1 per Module)

- **`PartialOrderCount` (`partialOrderCount_le_factorial_mul_triangleFreeCount` / `partialOrderCount_ge_bipartite`)**:
  - `plain_thesis`: "For every natural number $n$, the count $P_n$ of partial orders on a labeled $n$-element set agrees with the count of reflexive, antisymmetric, transitive relations, takes the exact values $P_0 = 1, P_1 = 1, P_2 = 3, P_3 = 19$, satisfies the two-layer lower bound $P_n \ge 2^{\lfloor n/2 \rfloor \lceil n/2 \rceil} = 2^{\lfloor n^2/4 \rfloor}$, and satisfies the upper reduction $P_n \le n! \cdot T_n$, where $T_n$ is the number of labeled triangle-free simple graphs on $n$ vertices. If $\alpha$ is a finite type of cardinality $k$ carrying a partial order $P$, then $P$ admits a strictly order-preserving bijection to $\mathrm{Fin}\,k$."
  - `formal_envelope`: "Unconditional combinatorial theorems on `PartialOrder (Fin n)` with `partialOrderCount n = Nat.card (PartialOrder (Fin n))` (proved equal to `@Fintype.card (PartialOrder (Fin n)) inst` for every `Fintype` instance `inst` and to `Nat.card (FinPoset n)` via `partialOrderEquivFinPoset`), together with `exists_linear_extension` (assuming `[Fintype α]` and `Fintype.card α = k`, giving `e : α ≃ Fin k` with `∀ x y, P.lt x y → e x < e y`). Proves `partialOrderCount_zero`/`one`/`two`/`three` (1, 1, 3, 19), `partialOrderCount_ge_bipartite`, `partialOrderCount_ge_pow_quarter`, `partialOrderCount_pos`, `logb_partialOrderCount_ge`, `hasseGraph_cliqueFree_three`, `le_iff_reflTransGen_isCover`, and `partialOrderCount_le_factorial_mul_triangleFreeCount` using only `[propext, Classical.choice, Quot.sound]`."
  - `limits`: "Covers only exact counts for $n \le 3$, the two-layer bipartite lower bound, linear-extension existence, and the $n! \cdot T_n$ Hasse-graph upper reduction for labeled partial orders on `Fin n`. Does not prove the asymptotic upper bound on $T_n$ or $P_n$ (proved in `TriangleFreeGraphCount` and `KleitmanRothschildAsymptotics`), does not count unlabeled posets, and does not count preorders or non-$T_0$ topologies."

- **`TriangleFreeGraphCount` (`erdos_kleitman_rothschild_leading_order`)**:
  - `plain_thesis`: "For every positive integer $m$, let $T_m$ be the number of labeled triangle-free simple graphs on $m$ vertices. As $m$ grows without bound, $\log_2(T_m) / m^2$ converges to $1/4$, with $T_n \ge 2^{\lfloor n^2/4 \rfloor}$ for every $n$. If $0 < \eta$, then eventually $\log_2(T_n) \le (1/4 + \eta) n^2$."
  - `formal_envelope`: "Unconditional theorem on `{G : SimpleGraph (Fin n) // G.CliqueFree 3}` with `triangleFreeCount n = Nat.card {G : SimpleGraph (Fin n) // G.CliqueFree 3}`. Proves `triangleFreeCount_ge_pow_quarter`, `triangleFreeCount_le_regularity` (assuming $0 < \varepsilon \le 1/4$ and $\lceil 4 / \varepsilon \rceil \le n$), `logb_triangleFreeCount_eventually_le` (assuming $0 < \eta$), and `erdos_kleitman_rothschild_leading_order` (`Filter.Tendsto (fun n => Real.logb 2 (triangleFreeCount (n + 1) : ℝ) / ((n + 1 : ℕ) : ℝ) ^ 2) Filter.atTop (nhds (1 / 4 : ℝ))`) from Szemerédi's regularity lemma, triangle counting, and Mantel's theorem using only `[propext, Classical.choice, Quot.sound]`."
  - `limits`: "Covers only the leading $n^2/4$ exponent for triangle-free graphs ($K_3$-free). Does not prove that almost all triangle-free graphs are bipartite, does not generalize to $K_r$-free graphs for $r \ge 4$, and uses a tower-type regularity threshold."

- **`KleitmanRothschildAsymptotics` (`kleitman_rothschild_leading_order` / `kleitman_rothschild_isLittleO`)**:
  - `plain_thesis`: "For every positive integer $m$, let $P_m$ be the number of partial orders on a labeled $m$-element set. As $m$ grows without bound, $\log_2(P_m) / m^2$ converges to $1/4$, so $\log_2(P_m) = m^2/4 + o(m^2)$. Separately in this module, `kleitman_rothschild_card_lower_bound` proves $P_n \ge 2^{\lfloor n/2 \rfloor \lceil n/2 \rceil}$ for every $n$, and if $0 < \varepsilon$, then `kleitman_rothschild_eventually_sandwiched` traps $\log_2(P_n)$ between $(1/4 - \varepsilon) n^2$ and $(1/4 + \varepsilon) n^2$ for all sufficiently large $n$."
  - `formal_envelope`: "Unconditional asymptotic theorems on `PartialOrder (Fin n)` with `partialOrderCount n = Nat.card (PartialOrder (Fin n))` (proved equal to `@Fintype.card (PartialOrder (Fin n)) inst` for every `Fintype` instance `inst`). Proves `kleitman_rothschild_leading_order` (`Filter.Tendsto (fun n => Real.logb 2 (partialOrderCount (n + 1) : ℝ) / ((n + 1 : ℕ) : ℝ) ^ 2) Filter.atTop (nhds (1 / 4 : ℝ))`), `kleitman_rothschild_fintype_card` (for any `inst : ∀ n, Fintype (PartialOrder (Fin n))`), `kleitman_rothschild_partialOrderFintype`, `kleitman_rothschild_isLittleO` (`(fun n => Real.logb 2 (partialOrderCount n : ℝ) - (n : ℝ) ^ 2 / 4) =o[Filter.atTop] (fun n => (n : ℝ) ^ 2)`), plus `kleitman_rothschild_card_lower_bound`, `kleitman_rothschild_logb_lower_bound`, and (assuming `0 < ε`) `kleitman_rothschild_logb_upper_bound` and `kleitman_rothschild_eventually_sandwiched`, using only `[propext, Classical.choice, Quot.sound]`."
  - `limits`: "Covers only the leading $n^2/4$ term for labeled partial orders. Does not prove the Kleitman-Rothschild (1975) secondary terms $+3n/2 + O(\log n)$, the three-layer structural dominance theorem, non-$T_0$ finite topologies (preorders), unlabeled partial orders, or a polynomial $o(n^2)$ error bound (the Szemerédi regularity threshold $N_0(\varepsilon)$ is tower-type)."

---

## 8. Integration Entries for Coordinator

> **PP Numbers**: Claim fresh `PP-XXXX` numbers with `physproof-coord claim-pp --count 2 --reason "Kleitman-Rothschild leading-order poset count and EKR triangle-free graph count"` (or `--count 1` if tagging only `kleitman_rothschild_leading_order`). Replace `<PP-KR>` and `<PP-EKR>` below with the claimed numbers.

### 8.1 `PhysProof/All.lean` (Alphabetical Placement)
Insert alphabetically inside the `PhysProof.Foundations.Pregeometry.*` block:
```lean
-- Between FourQutritPerfectTensor (L556) and MyrheimMeyerConcentration (L557):
import PhysProof.Foundations.Pregeometry.KleitmanRothschildAsymptotics

-- Between MyrheimMeyerTwoDimensional (L564) and PoissonCount (L565):
import PhysProof.Foundations.Pregeometry.PartialOrderCount

-- Between Triangle (L584) and TwoPerfectTensorContraction (L585):
import PhysProof.Foundations.Pregeometry.TriangleFreeGraphCount
```

### 8.2 `PhysProof/Validation/TagRegistry.lean`
All tag/reference comments are `<= 24` chars:
```lean
add_to_phys_tag "<PP-KR>" "KR poset log2 ~ n^2/4" PhysProof.Pregeometry.KleitmanRothschild.kleitman_rothschild_leading_order
add_to_phys_tier kernel_pure "gravity-holography" PhysProof.Pregeometry.KleitmanRothschild.kleitman_rothschild_leading_order
add_to_lit_ref DOI "10.1090/S0002-9939-1970-0253944-9" "leading n^2/4 order" PhysProof.Pregeometry.KleitmanRothschild.kleitman_rothschild_leading_order
add_to_lit_ref DOI "10.1090/S0002-9947-1975-0369090-9" "poset count leading term" PhysProof.Pregeometry.KleitmanRothschild.kleitman_rothschild_leading_order

-- Optional second tag for the standalone EKR76 triangle-free graph limit:
add_to_phys_tag "<PP-EKR>" "EKR triangle-free n^2/4" PhysProof.Pregeometry.KleitmanRothschild.erdos_kleitman_rothschild_leading_order
add_to_phys_tier kernel_pure "gravity-holography" PhysProof.Pregeometry.KleitmanRothschild.erdos_kleitman_rothschild_leading_order
```
And at the bottom of `TagRegistry.lean`:
```lean
assert_premises_not_refutable PhysProof.Pregeometry.KleitmanRothschild.kleitman_rothschild_leading_order
assert_premises_not_refutable PhysProof.Pregeometry.KleitmanRothschild.erdos_kleitman_rothschild_leading_order
```

### 8.3 `PhysProof/Validation/HeadlineScopeLedger.lean`
All string limits checked (`grade <= 60`, `source <= 200`, `not_verified <= 160`). *(Note: the explicit non-asymptotic lower bound $P_n \ge 2^{\lfloor n/2 \rfloor \lceil n/2 \rceil}$ belongs to `kleitman_rothschild_card_lower_bound`, not `kleitman_rothschild_leading_order`.)*
```lean
headline_scope PhysProof.Pregeometry.KleitmanRothschild.kleitman_rothschild_leading_order
  (pillar := "gravity-holography")
  (source := "Kleitman-Rothschild (1970, 1975): the number P_n of labeled partial orders on n elements \
    satisfies log2(P_n) / n^2 -> 1/4 as n -> infinity.")
  (grade := clauses "leading-order log2 P_n = n^2/4 + o(n^2)")
  (axioms := [])
  (not_verified := "Refined 3n/2 + O(log n) term, 3-layer poset dominance, non-T0 topologies/preorders, \
    unlabeled posets, and polynomial o(n^2) rate.")

-- Optional second headline if tagging EKR76 separately:
headline_scope PhysProof.Pregeometry.KleitmanRothschild.erdos_kleitman_rothschild_leading_order
  (pillar := "gravity-holography")
  (source := "Erdos-Kleitman-Rothschild (1976): the number T_n of labeled triangle-free simple graphs \
    on n vertices satisfies log2(T_n) / n^2 -> 1/4 as n -> infinity.")
  (grade := clauses "leading-order log2 T_n = n^2/4 + o(n^2)")
  (axioms := [])
  (not_verified := "Bipartite dominance (almost all triangle-free graphs are bipartite), general \
    K_r-free graphs (r >= 4), and explicit subquadratic error rate.")
```
*(Note: Evidence grade is `E0` — pure mathematical theorem, no experimental measurement.)*

### 8.4 `PhysProof/Validation/RootGates.lean`
```lean
assert_pure_kernel PhysProof.Pregeometry.KleitmanRothschild.partialOrderCount_zero
assert_pure_kernel PhysProof.Pregeometry.KleitmanRothschild.partialOrderCount_one
assert_pure_kernel PhysProof.Pregeometry.KleitmanRothschild.partialOrderCount_two
assert_pure_kernel PhysProof.Pregeometry.KleitmanRothschild.partialOrderCount_three
assert_pure_kernel PhysProof.Pregeometry.KleitmanRothschild.partialOrderCount_le_factorial_mul_triangleFreeCount
assert_pure_kernel PhysProof.Pregeometry.KleitmanRothschild.erdos_kleitman_rothschild_leading_order
assert_pure_kernel PhysProof.Pregeometry.KleitmanRothschild.kleitman_rothschild_card_lower_bound
assert_pure_kernel PhysProof.Pregeometry.KleitmanRothschild.kleitman_rothschild_logb_upper_bound
assert_pure_kernel PhysProof.Pregeometry.KleitmanRothschild.kleitman_rothschild_leading_order
assert_pure_kernel PhysProof.Pregeometry.KleitmanRothschild.kleitman_rothschild_fintype_card
assert_pure_kernel PhysProof.Pregeometry.KleitmanRothschild.kleitman_rothschild_isLittleO
```

### 8.5 `docs/ATLAS.md`
```markdown
| `<PP-KR>` | `gravity-holography` | `PhysProof.Pregeometry.KleitmanRothschild.kleitman_rothschild_leading_order` | `clauses` | **`0`** | Kleitman-Rothschild (1970, 1975): the number P_n of labeled partial orders on n elements satisfies log2(P_n) / n^2 -> 1/4 as n -> infinity (explicit bipartite lower bound proved separately in `kleitman_rothschild_card_lower_bound`). Proved for: leading-order log2 P_n = n^2/4 + o(n^2). |
| `<PP-EKR>` | `gravity-holography` | `PhysProof.Pregeometry.KleitmanRothschild.erdos_kleitman_rothschild_leading_order` | `clauses` | **`0`** | Erdos-Kleitman-Rothschild (1976): the number T_n of labeled triangle-free simple graphs on n vertices satisfies log2(T_n) / n^2 -> 1/4 as n -> infinity. Proved for: leading-order log2 T_n = n^2/4 + o(n^2). |
```

### 8.6 `references.bib`
All metadata verified from primary publication records (no unverified DOIs):
```bibtex
@article{KleitmanRothschild1970,
  author  = {Kleitman, Daniel J. and Rothschild, Bruce L.},
  title   = {The number of finite topologies},
  journal = {Proceedings of the American Mathematical Society},
  volume  = {25},
  number  = {2},
  pages   = {276--282},
  year    = {1970},
  doi     = {10.1090/S0002-9939-1970-0253944-9},
  url     = {https://doi.org/10.1090/S0002-9939-1970-0253944-9}
}

@article{KleitmanRothschild1975,
  author  = {Kleitman, Daniel J. and Rothschild, Bruce L.},
  title   = {Asymptotic enumeration of partial orders on a finite set},
  journal = {Transactions of the American Mathematical Society},
  volume  = {205},
  pages   = {205--220},
  year    = {1975},
  doi     = {10.1090/S0002-9947-1975-0369090-9},
  url     = {https://doi.org/10.1090/S0002-9947-1975-0369090-9}
}

@inproceedings{ErdosKleitmanRothschild1976,
  author    = {Erd\H{o}s, Paul and Kleitman, Daniel J. and Rothschild, Bruce L.},
  title     = {Asymptotic enumeration of {$K_n$}-free graphs},
  booktitle = {Colloquio Internazionale sulle Teorie Combinatorie (Roma, 1973), Tomo II},
  series    = {Atti dei Convegni Lincei},
  volume    = {17},
  pages     = {19--27},
  publisher = {Accademia Nazionale dei Lincei},
  address   = {Rome},
  year      = {1976}
}
```

### 8.7 Legacy Placeholder Axiom to Drop / Retire
In `PhysProof/Foundations/Pregeometry/FaithfulEmbedding.lean` (lines 49–54):
- `opaque KleitmanRothschildHolds (n : ℕ) : Prop`
- `axiom KleitmanRothschildHolds.placeholder (n : ℕ) : KleitmanRothschildHolds n`
- `theorem kleitman_rothschild_statement {n : ℕ} (_hn : 0 < n) : KleitmanRothschildHolds n`

Checklist of all files to update when retiring this empty opaque placeholder during integration:
1. `PhysProof/Foundations/Pregeometry/FaithfulEmbedding.lean:49-54` — remove `KleitmanRothschildHolds`, `KleitmanRothschildHolds.placeholder`, and `kleitman_rothschild_statement` (or replace with a genuine theorem referencing `kleitman_rothschild_leading_order`).
2. `PhysProof/Axioms/AxiomLists.lean:82` — remove `"KleitmanRothschildHolds.placeholder"` from the tracked placeholder list.
3. `PhysProof/Axioms/LiveAxiomInventory.lean:237` — remove `"PhysProof.Pregeometry.kleitman_rothschild_statement"` from the pinned underscore-hypothesis inventory once `kleitman_rothschild_statement` is removed or repaired.
4. `formalization.yaml:173` — remove `PhysProof.Pregeometry.KleitmanRothschildHolds.placeholder` from the live axiom list.
5. `PhysProof/Validation/RootGates.lean` — add `assert_axiom_retired "PhysProof.Pregeometry.KleitmanRothschildHolds.placeholder"`, noting in the retirement record that leading-order $\log_2 P_n = n^2/4 + o(n^2)$ is now proved while the refined 3-layer structure theorem remains open future work.
