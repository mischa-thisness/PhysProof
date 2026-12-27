# Handover: SU(2) Wigner 6j Symbols (`gemini/su2-6j-symbols`)

## 1. Branch, Commits & Scope

- **Branch**: `gemini/su2-6j-symbols`
- **Base commit (`main`)**: `14e207be0d15c297ee5f72fcd08ba22d1d04ff67`
- **Verified Lean code commit**: `bd2f165a0f4d6447ef90f1f7db10563086c06ddf`
- **Toolchain**: `leanprover/lean4:v4.37.0`
- **New Lean files added (0 existing files modified)**:
  1. `PhysProof/Algebra/LieGroup/SU2Racah6j.lean`
  2. `PhysProof/Algebra/LieGroup/SU2Recoupling.lean`
  3. `PhysProof/Algebra/LieGroup/SU2RecouplingSpinHalf.lean`
  4. `PhysProof/Algebra/LieGroup/SU2Wigner6j.lean`

## 2. Exact Public Lean Statements (`PhysProof.SU2Wigner6j`)

Spin labels use `PhysProof.SU2Irreps.SpinLabel` (`ℕ`), where `n : SpinLabel` encodes the doubled spin $2j \in \mathbb{N}$ (so representation dimension is `n + 1 = 2j + 1`, spin $0$ is `0`, spin $1/2$ is `1`, spin $1$ is `2`, spin $2$ is `4`). The six-argument call `wigner6j a b c d e f` encodes the standard Wigner 6j symbol $\begin{Bmatrix} a/2 & b/2 & c/2 \\ d/2 & e/2 & f/2 \end{Bmatrix}$.

```lean
theorem recoupling6j_eq_racah6j (a b c d e f : SpinLabel) :
    recoupling6j a b c d e f = racah6j a b c d e f

def wigner6j (a b c d e f : SpinLabel) : ℝ := racah6j a b c d e f

theorem wigner6j_eq_racah6j (a b c d e f : SpinLabel) :
    wigner6j a b c d e f = racah6j a b c d e f

theorem wigner6j_eq_recoupling6j (a b c d e f : SpinLabel) :
    wigner6j a b c d e f = recoupling6j a b c d e f

theorem recouplingCoeff_eq_wigner6j (n₁ n₂ n₃ n n₁₂ n₂₃ : SpinLabel) :
    recouplingCoeff n₁ n₂ n₃ n n₁₂ n₂₃ =
      (-1 : ℝ) ^ ((n₁ + n₂ + n₃ + n) / 2) *
        Real.sqrt (((n₁₂ : ℝ) + 1) * ((n₂₃ : ℝ) + 1)) *
        wigner6j n₁ n₂ n₁₂ n₃ n n₂₃

theorem wigner6j_eq_zero_of_not_tetAdmissible {a b c d e f : SpinLabel}
    (h : ¬ tetAdmissible a b c d e f) : wigner6j a b c d e f = 0

theorem wigner6j_swap12 (a b c d e f : SpinLabel) :
    wigner6j b a c e d f = wigner6j a b c d e f

theorem wigner6j_swap23 (a b c d e f : SpinLabel) :
    wigner6j a c b d f e = wigner6j a b c d e f

theorem wigner6j_swap13 (a b c d e f : SpinLabel) :
    wigner6j c b a f e d = wigner6j a b c d e f

theorem wigner6j_flip12 (a b c d e f : SpinLabel) :
    wigner6j d e c a b f = wigner6j a b c d e f

theorem wigner6j_flip13 (a b c d e f : SpinLabel) :
    wigner6j d b f a e c = wigner6j a b c d e f

theorem wigner6j_flip23 (a b c d e f : SpinLabel) :
    wigner6j a e f d b c = wigner6j a b c d e f

theorem wigner6j_cycle_cols (a b c d e f : SpinLabel) :
    wigner6j b c a e f d = wigner6j a b c d e f

theorem wigner6j_orthogonality_left (a b d e f f' : SpinLabel)
    (h1 : triangleAdmissible b d f) (h2 : triangleAdmissible a f e) :
    (∑ c ∈ clebschGordanRange a b,
      ((c : ℝ) + 1) * ((f : ℝ) + 1) * wigner6j a b c d e f * wigner6j a b c d e f') =
      if f = f' then 1 else 0

theorem wigner6j_orthogonality_right (a b d e c c' : SpinLabel)
    (h1 : triangleAdmissible a b c) (h2 : triangleAdmissible c d e) :
    (∑ f ∈ clebschGordanRange b d,
      ((c : ℝ) + 1) * ((f : ℝ) + 1) * wigner6j a b c d e f * wigner6j a b c' d e f) =
      if c = c' then 1 else 0

theorem wigner6j_sq_le_inv_dim (a b c d e f : SpinLabel) :
    ((c : ℝ) + 1) * ((f : ℝ) + 1) * (wigner6j a b c d e f) ^ 2 ≤ 1

theorem wigner6j_biedenharn_elliott (n₁ n₂ n₃ n₄ n₁₂ n₃₄ n₁₂₃ n₂₃₄ N : SpinLabel) :
    wigner6j n₁₂ n₃ n₁₂₃ n₄ N n₃₄ * wigner6j n₁ n₂ n₁₂ n₃₄ N n₂₃₄ =
      ∑ n₂₃ ∈ clebschGordanRange n₂ n₃,
        (-1 : ℝ) ^ ((n₁ + n₂ + n₃ + n₄ + n₁₂ + n₃₄ + n₁₂₃ + n₂₃₄ + N + n₂₃) / 2) *
          ((n₂₃ : ℝ) + 1) *
          wigner6j n₁ n₂ n₁₂ n₃ n₁₂₃ n₂₃ *
          wigner6j n₁ n₂₃ n₁₂₃ n₄ N n₂₃₄ *
          wigner6j n₂ n₃ n₂₃ n₄ n₂₃₄ n₃₄

theorem wigner6j_biedenharn_elliott_dlmf (a b c d e f p q r : SpinLabel) :
    wigner6j p q r e a d * wigner6j p q r f b c =
      ∑ x ∈ clebschGordanRange a b,
        (-1 : ℝ) ^ ((a + b + c + d + e + f + p + q + r + x) / 2) *
          ((x : ℝ) + 1) *
          wigner6j a b x c d p *
          wigner6j c d x e f q *
          wigner6j e f x b a r

theorem wigner6j_zero_left {b c d : SpinLabel} (h : triangleAdmissible b c d) :
    wigner6j 0 b b d c c =
      (-1 : ℝ) ^ (triPeri b c d) * Real.sqrt (1 / (((b : ℝ) + 1) * ((c : ℝ) + 1)))

theorem wigner6j_half_plus_minus {x w z : SpinLabel}
    (h2 : triangleAdmissible w x z) :
    wigner6j 1 x (x + 1) w (z + 1) z =
      (-1 : ℝ) ^ (triPeri w (z + 1) (x + 1)) *
        Real.sqrt ((((triHalf (x + 1) (z + 1) w : ℕ) : ℝ) *
          (((triPeri w (z + 1) (x + 1) + 1 : ℕ) : ℝ))) /
          (((x : ℝ) + 1) * ((x : ℝ) + 2) * ((z : ℝ) + 1) * ((z : ℝ) + 2)))

theorem wigner6j_half_plus_plus {x w z : SpinLabel}
    (h1 : triangleAdmissible w z (x + 1)) (h2 : triangleAdmissible w x (z + 1)) :
    wigner6j 1 x (x + 1) w z (z + 1) =
      (-1 : ℝ) ^ (triPeri w (z + 1) x) *
        Real.sqrt ((((triHalf w (x + 1) z : ℕ) : ℝ) *
          (((triHalf w (z + 1) x : ℕ) : ℝ))) /
          (((x : ℝ) + 1) * ((x : ℝ) + 2) * ((z : ℝ) + 1) * ((z : ℝ) + 2)))

theorem wigner6j_half_all_triplet : wigner6j 1 1 2 1 1 2 = 1 / 6
theorem wigner6j_half_all_singlet : wigner6j 1 1 0 1 1 0 = -1 / 2
theorem wigner6j_half_mixed : wigner6j 1 1 2 1 1 0 = 1 / 2
theorem wigner6j_spin1_all : wigner6j 2 2 2 2 2 2 = 1 / 6
theorem wigner6j_spin1_singlet : wigner6j 2 2 0 2 2 0 = 1 / 3
theorem wigner6j_spin1_quintet : wigner6j 2 2 4 2 2 4 = 1 / 30
theorem wigner6j_spin1_mixed : wigner6j 2 2 2 2 2 4 = 1 / 6
```

## 3. API Guide for Downstream Task 5 (Barrett–Crane 10j Symbol)

Import the single top-level facade module:

```lean
import PhysProof.Algebra.LieGroup.SU2Wigner6j

open PhysProof.SU2Irreps PhysProof.SU2Racah6j PhysProof.SU2Wigner6j
```

Key conventions and building blocks ready for the Barrett–Crane $\{10j\}$ symbol:

1. **Doubled-spin representation (`SpinLabel := ℕ`)**:
   - Every half-integer spin $j \in \frac{1}{2}\mathbb{N}$ is represented as `twoJ : SpinLabel := 2 * j`, so the quantum dimension is `(n : ℝ) + 1` ($= 2j + 1$), avoiding rational casts and division traps.
   - The 4-simplex face spins $(j_{ab})_{1 \le a < b \le 5}$ are 10 `SpinLabel`s, and the 5 tetrahedron intertwiner spins $k_v$ are `SpinLabel`s bounded by `clebschGordanRange`.
2. **Exact 15j / Barrett–Crane 10j contraction building blocks**:
   - **Core symbol**: `wigner6j a b c d e f : ℝ`, defined concretely as Racah's factorial formula (`racah6j`) AND proved identically equal to the native `SU(2)` unitary recoupling overlap (`wigner6j_eq_recoupling6j`, `recouplingCoeff_eq_wigner6j`).
   - **Admissibility & vanishing**: `tetAdmissible a b c d e f` checks all four triangles `(a,b,c), (a,e,f), (d,b,f), (d,e,c)` simultaneously, and `wigner6j_eq_zero_of_not_tetAdmissible` zeros inadmissible symbols unconditionally. Note: to preserve zero instance-ratchet impact on `RootGates.lean`, `tetAdmissible` does not register a global or scoped `Decidable` instance; for concrete numeral checks use `by unfold tetAdmissible; decide`, and inside noncomputable `if` expressions use `open Classical in`.
   - **Finite summation range**: `clebschGordanRange a b : Finset SpinLabel` (`SU2Irreps.lean`) matches `triangleAdmissible a b c` via `triangleAdmissible_iff_mem_clebschGordanRange`. Every orthogonality and pentagon identity sums over `clebschGordanRange`.
   - **Tetrahedral symmetry group ($S_4$, order 24)**: generated by `wigner6j_swap12`, `wigner6j_swap23`, `wigner6j_flip12`, with derived helpers `wigner6j_swap13`, `wigner6j_flip13`, `wigner6j_flip23`, `wigner6j_cycle_cols`. Useful for proving $S_5$ / tetrahedral invariance of the Barrett–Crane 10j amplitude.
   - **Orthogonality & $L^\infty$ bound**: `wigner6j_orthogonality_left`, `wigner6j_orthogonality_right`, and `wigner6j_sq_le_inv_dim` (`((c : ℝ) + 1) * ((f : ℝ) + 1) * (wigner6j a b c d e f) ^ 2 ≤ 1`) immediately give uniform bounds on 10j summands and Ponzano–Regge / Barrett–Crane vertex amplitudes.
   - **Biedenharn–Elliott pentagon (2-3 Pachner move)**: available unconditionally in both recoupling-tree indexing (`wigner6j_biedenharn_elliott`) and standard Edmonds (6.2.12) indexing (`wigner6j_biedenharn_elliott_dlmf`, equivalent to DLMF 34.5.16).
   - **Degenerate & explicit evaluations**: `wigner6j_zero_left` collapses any spin-0 face cleanly (for degenerate 4-simplex boundary checks); `wigner6j_half_plus_minus`, `wigner6j_half_plus_plus`, and the 7 exact spin-1/2 and spin-1 values (`1/6`, `-1/2`, `1/2`, `1/6`, `1/3`, `1/30`, `1/6`) enable immediate non-trivial numerical witnesses for the Barrett–Crane 10j symbol.
   - **Real Condon–Shortley CG layer (`SU2Recoupling.lean`)**: if needed for direct 4-valent intertwiner construction, `cgEntry`, `cgEntry_conj`, `cgEntry_orthogonality`, `cgEntry_completeness`, `cgEntry_equivariant`, `leftTriple`, `rightTriple`, `recouplingBlock`, and `recouplingCoeff` are all directly exported.

## 4. Verification Results

### Build
- `lake build PhysProof.Algebra.LieGroup.SU2Wigner6j` (rebuilding all 4 new modules in dependency order):
  `Build completed successfully (14584 jobs).`

### Verbatim `#print axioms` (`PhysProof.SU2Wigner6j`)
```text
'PhysProof.SU2Wigner6j.wigner6j' depends on axioms: [propext, Classical.choice, Quot.sound]
'PhysProof.SU2Wigner6j.recoupling6j_eq_racah6j' depends on axioms: [propext, Classical.choice, Quot.sound]
'PhysProof.SU2Wigner6j.wigner6j_eq_racah6j' depends on axioms: [propext, Classical.choice, Quot.sound]
'PhysProof.SU2Wigner6j.wigner6j_eq_recoupling6j' depends on axioms: [propext, Classical.choice, Quot.sound]
'PhysProof.SU2Wigner6j.recouplingCoeff_eq_wigner6j' depends on axioms: [propext, Classical.choice, Quot.sound]
'PhysProof.SU2Wigner6j.wigner6j_eq_zero_of_not_tetAdmissible' depends on axioms: [propext, Classical.choice, Quot.sound]
'PhysProof.SU2Wigner6j.wigner6j_swap12' depends on axioms: [propext, Classical.choice, Quot.sound]
'PhysProof.SU2Wigner6j.wigner6j_swap23' depends on axioms: [propext, Classical.choice, Quot.sound]
'PhysProof.SU2Wigner6j.wigner6j_swap13' depends on axioms: [propext, Classical.choice, Quot.sound]
'PhysProof.SU2Wigner6j.wigner6j_flip12' depends on axioms: [propext, Classical.choice, Quot.sound]
'PhysProof.SU2Wigner6j.wigner6j_flip13' depends on axioms: [propext, Classical.choice, Quot.sound]
'PhysProof.SU2Wigner6j.wigner6j_flip23' depends on axioms: [propext, Classical.choice, Quot.sound]
'PhysProof.SU2Wigner6j.wigner6j_cycle_cols' depends on axioms: [propext, Classical.choice, Quot.sound]
'PhysProof.SU2Wigner6j.wigner6j_orthogonality_left' depends on axioms: [propext, Classical.choice, Quot.sound]
'PhysProof.SU2Wigner6j.wigner6j_orthogonality_right' depends on axioms: [propext, Classical.choice, Quot.sound]
'PhysProof.SU2Wigner6j.wigner6j_sq_le_inv_dim' depends on axioms: [propext, Classical.choice, Quot.sound]
'PhysProof.SU2Wigner6j.wigner6j_biedenharn_elliott' depends on axioms: [propext, Classical.choice, Quot.sound]
'PhysProof.SU2Wigner6j.wigner6j_biedenharn_elliott_dlmf' depends on axioms: [propext, Classical.choice, Quot.sound]
'PhysProof.SU2Wigner6j.wigner6j_zero_left' depends on axioms: [propext, Classical.choice, Quot.sound]
'PhysProof.SU2Wigner6j.wigner6j_half_plus_minus' depends on axioms: [propext, Classical.choice, Quot.sound]
'PhysProof.SU2Wigner6j.wigner6j_half_plus_plus' depends on axioms: [propext, Classical.choice, Quot.sound]
'PhysProof.SU2Wigner6j.wigner6j_half_all_triplet' depends on axioms: [propext, Classical.choice, Quot.sound]
'PhysProof.SU2Wigner6j.wigner6j_half_all_singlet' depends on axioms: [propext, Classical.choice, Quot.sound]
'PhysProof.SU2Wigner6j.wigner6j_half_mixed' depends on axioms: [propext, Classical.choice, Quot.sound]
'PhysProof.SU2Wigner6j.wigner6j_spin1_all' depends on axioms: [propext, Classical.choice, Quot.sound]
'PhysProof.SU2Wigner6j.wigner6j_spin1_singlet' depends on axioms: [propext, Classical.choice, Quot.sound]
'PhysProof.SU2Wigner6j.wigner6j_spin1_quintet' depends on axioms: [propext, Classical.choice, Quot.sound]
'PhysProof.SU2Wigner6j.wigner6j_spin1_mixed' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### All 11 Root Linters & Ratchet Checks
Executed `#lint only vacuousDecl sorryInDef barePropField impossibleInstance synTaut checkUnivs universeBumpWitness tierZeroHygiene unusedPhysicsHyp unusedPhysicsDataBinder partialDomainJunk` on all 4 modules plus `simpExtension` / `instanceExtension` inspection:

```text
-- Found 0 errors in 72 declarations (plus 178 automatically generated ones) in PhysProof.Algebra.LieGroup.SU2Racah6j with 11 linters
-- All linting checks passed!
-- Found 0 errors in 67 declarations (plus 33 automatically generated ones) in PhysProof.Algebra.LieGroup.SU2Recoupling with 11 linters
-- All linting checks passed!
-- Found 0 errors in 26 declarations (plus 327 automatically generated ones) in PhysProof.Algebra.LieGroup.SU2RecouplingSpinHalf with 11 linters
-- All linting checks passed!
-- Found 0 errors in 44 declarations (plus 263 automatically generated ones) in PhysProof.Algebra.LieGroup.SU2Wigner6j with 11 linters
-- All linting checks passed!
ratchet_delta: gSimp=0 sSimp=0 gInst=0 sInst=0
```

- **Zero impact on `pins/partial_domain_junk.txt`** (0 new `partialDomainJunk` findings).
- **Zero impact on `#ratchet_simp_and_mathlib_instances`** (`gSimp=0`, `sSimp=0`, `gInst=0`, `sInst=0`; zero new `structure`/`inductive` declarations).

### Hygiene Gate (`check_lean_hygiene.py`)
```text
Lean hygiene gate FAILED: 4 violation(s) across 4 project .lean files (337 protected Apache files) in 0.22s:
  [barrel_completeness] 4 finding(s):
    - PhysProof/All.lean: orphaned module on disk missing from All.lean or Validation/Shards/*Gates.lean (`PhysProof.Algebra.LieGroup.SU2Racah6j` — would bypass root gates!)
    - PhysProof/All.lean: orphaned module on disk missing from All.lean or Validation/Shards/*Gates.lean (`PhysProof.Algebra.LieGroup.SU2Recoupling` — would bypass root gates!)
    - PhysProof/All.lean: orphaned module on disk missing from All.lean or Validation/Shards/*Gates.lean (`PhysProof.Algebra.LieGroup.SU2RecouplingSpinHalf` — would bypass root gates!)
    - PhysProof/All.lean: orphaned module on disk missing from All.lean or Validation/Shards/*Gates.lean (`PhysProof.Algebra.LieGroup.SU2Wigner6j` — would bypass root gates!)
```

0 per-file violations (only the expected 4 `barrel_completeness` items because `PhysProof/All.lean` is untouched on this branch).

## 5. Blind Review Summary

An independent fresh blind reviewer (`Gemini Neon (XHigh)`) audited all four Lean files against primary literature (Racah 1942, Biedenharn 1953, Elliott 1953, Edmonds 1957, Varshalovich–Moskalev–Khersonskii 1988, NIST DLMF §§34.4–34.5) and upstream `SU2PolynomialUnitaryClebschGordan` without seeing our reasoning.

- **Verdict**: `CRITICAL: 0`, `MAJOR: 0`, `MINOR: 4`, `VERIFIED_PASS` across all 4 audit axes (phases/signs/indices/parity, vacuity & edge cases, representation-theoretic faithfulness & induction bridge, trust surface & linters).
- **Independent cross-checks performed by reviewer**:
  - Condon–Shortley sign ratio `+1` on every nonzero CG entry for $0 \le n, m \le 4$.
  - Recoupling-to-Racah agreement across all 421 admissible tuples with $a,b,d \le 3$ (0 errors).
  - Biedenharn–Elliott agreement across 3,867 admissible tuples (0 errors).
  - Exhaustive audit of all 1,000 pre-fix constants (1,010 post-fix constants at `bd2f165a`) across the 4 modules: `badAx = 0`, `sorrys = 0`, `nonSafe = 0`.
- **All 4 `MINOR` findings resolved before handover**:
  1. `MINOR-1` (Redundant spin-1/2 triangle hypothesis): Removed redundant `h1 : triangleAdmissible w (z + 1) (x + 1)` from `racah6j_half_plus_minus`, `racah6j_half_plus_minus_ne_zero`, `wigner6j_half_plus_minus`, `recoupling6j_one_plus_minus`, and redundant `h2` from `recoupling6j_one_minus_plus` (now proved internally from the single remaining triangle hypothesis).
  2. `MINOR-2` (Spin-2 multiplet terminology): Renamed `racah6j_spin1_quadruplet` / `wigner6j_spin1_quadruplet` to `racah6j_spin1_quintet` / `wigner6j_spin1_quintet` (since label `4` is spin $j = 2$, a 5-dimensional quintet).
  3. `MINOR-3` (Scope wording): Scoped all page texts and milestone copy strictly to concrete unitary recoupling matrices (`leftTriple`, `rightTriple`, `recouplingBlock`, `recouplingCoeff`) and `SU(2)`-equivariant `Representation.IntertwiningMap` blocks rather than abstract bundled `LinearIsometryEquiv` objects.
  4. `MINOR-4` (Scoped instance ratchet delta): Removed `scoped instance instDecidableTetAdmissible` and used `open Classical in` on `racah6j` and `recoupling6j`, bringing the instance ratchet delta to `gInst=0, sInst=0` so `RootGates.lean` needs zero ratchet edit on merge.

## 6. Coverage vs. Not Covered

- **Covered**:
  - Concrete Racah factorial definition (`racah6j`) and native `SU(2)` polynomial-representation unitary recoupling definition (`recoupling6j`) proved equal for all half-integer spins (`recoupling6j_eq_racah6j`).
  - Exact recoupling relation `recouplingCoeff_eq_wigner6j` matching Edmonds (6.1.5) / Varshalovich (§9.1.1) and Condon–Shortley real-orthogonal CG phase conventions.
  - All 24 tetrahedral symmetries (column permutations and two-column row flips).
  - Row and column orthogonality (`wigner6j_orthogonality_left`, `wigner6j_orthogonality_right`) and uniform square bound (`wigner6j_sq_le_inv_dim`).
  - Unconditional Biedenharn–Elliott pentagon identity in both recoupling-tree form (`wigner6j_biedenharn_elliott`) and Edmonds (6.2.12) form (`wigner6j_biedenharn_elliott_dlmf`, equivalent to DLMF 34.5.16).
  - Spin-0 boundary formula, spin-1/2 closed forms (`+,-` and `+,+`), and 7 exact rational spin-1/2 and spin-1 evaluations.
- **Not covered**:
  - The 144-element Regge symmetries (beyond the 24 tetrahedral symmetries).
  - Racah's back-coupling sum rule is not in these four `SU2*6j` modules themselves; it is proved in `PhysProof.Pregeometry.wigner6j_racah_backcoupling` (`BarrettCraneRecoupling.lean`) on `gemini/barrett-crane-10j`, which lands together with this branch.
  - Separate Wigner 3j symbol packaging (CG entries `cgEntry` and their reality/orthogonality/completeness are proved directly).
  - Ponzano–Regge semiclassical asymptotics ($j \to \infty$) or $q$-deformed $U_q(\mathfrak{su}(2))$ 6j symbols.
  - Bundled categorical associator `LinearIsometryEquiv` on abstract tensor spaces (recoupling is formulated via concrete unitary matrices and equivariant `Representation.IntertwiningMap` blocks).

## 7. Ready-to-Merge Registration Snippets

### 7.1 `PhysProof/All.lean` (alphabetical, between `SU2PolynomialUnitaryClebschGordan` and `SU2Sphere`)
```lean
import PhysProof.Algebra.LieGroup.SU2Racah6j
import PhysProof.Algebra.LieGroup.SU2Recoupling
import PhysProof.Algebra.LieGroup.SU2RecouplingSpinHalf
import PhysProof.Algebra.LieGroup.SU2Wigner6j
```

### 7.2 `PhysProof/Validation/HeadlineScopeLedger.lean`
*(Import `PhysProof.Algebra.LieGroup.SU2Wigner6j` and append; all `source` strings ≤ 200 chars, each matched strictly to its tagged declaration's exact Lean type.)*
```lean
headline_scope PhysProof.SU2Wigner6j.recoupling6j_eq_racah6j
  (pillar := "qft-gauge-geometry")
  (source := "Racah (1942), Edmonds (1957), Varshalovich et al. (1988): native SU(2) unitary recoupling 6j equals Racah's explicit factorial formula for all half-integer spins.")
  (grade := whole)
  (axioms := [])

headline_scope PhysProof.SU2Wigner6j.wigner6j_orthogonality_left
  (pillar := "qft-gauge-geometry")
  (source := "Edmonds (1957) Eq. (6.2.9) / DLMF 34.4.3: Wigner 6j row orthogonality assuming fixed-channel triangle admissibility.")
  (grade := whole)
  (axioms := [])

headline_scope PhysProof.SU2Wigner6j.wigner6j_biedenharn_elliott
  (pillar := "qft-gauge-geometry")
  (source := "Biedenharn (1953), Elliott (1953), Edmonds (1957) Eq. (6.2.12) / DLMF 34.5.16: unconditional Biedenharn-Elliott pentagon identity for SU(2) Wigner 6j symbols.")
  (grade := whole)
  (axioms := [])
```

### 7.3 `PhysProof/Validation/TagRegistry.lean`
*(Import `PhysProof.Algebra.LieGroup.SU2Wigner6j` and claim fresh `PP-XXXX`..`PP-ZZZZ` via `physproof-coord claim-pp --count 3` at merge time; all tag/citation comments are ≤ 24 chars, and all project premise heads are witnessed: `#probe_headline_premises` reports `246 headlines probed: 0 refutable, 0 bumped-universe, 157/157 project premise heads witnessed` and `assert_headline_premises_witnessed` passes.)*
```lean
add_to_phys_tag "PP-XXXX" "SU(2) 6j = Racah" PhysProof.SU2Wigner6j.recoupling6j_eq_racah6j
add_to_phys_tier kernel_pure "qft-gauge-geometry" PhysProof.SU2Wigner6j.recoupling6j_eq_racah6j
add_to_lit_ref BIB "Racah1942" "Racah 6j formula" PhysProof.SU2Wigner6j.recoupling6j_eq_racah6j
add_to_lit_ref BIB "Edmonds1957" "Ch. 6 6j conventions" PhysProof.SU2Wigner6j.recoupling6j_eq_racah6j
add_to_lit_ref BIB "Varshalovich1988" "Ch. 9 6j identities" PhysProof.SU2Wigner6j.recoupling6j_eq_racah6j

add_to_phys_tag "PP-YYYY" "SU(2) 6j orthogonality" PhysProof.SU2Wigner6j.wigner6j_orthogonality_left
add_to_phys_tier kernel_pure "qft-gauge-geometry" PhysProof.SU2Wigner6j.wigner6j_orthogonality_left
add_to_lit_ref BIB "Edmonds1957" "Eq. 6.2.9 orthogonality" PhysProof.SU2Wigner6j.wigner6j_orthogonality_left
add_to_lit_ref BIB "DLMF" "Ch. 34 Eq. 34.4.3" PhysProof.SU2Wigner6j.wigner6j_orthogonality_left

add_to_phys_tag "PP-ZZZZ" "SU(2) 6j pentagon" PhysProof.SU2Wigner6j.wigner6j_biedenharn_elliott
add_to_phys_tier kernel_pure "qft-gauge-geometry" PhysProof.SU2Wigner6j.wigner6j_biedenharn_elliott
add_to_lit_ref BIB "Biedenharn1953" "Pentagon identity" PhysProof.SU2Wigner6j.wigner6j_biedenharn_elliott
add_to_lit_ref BIB "Elliott1953" "Pentagon identity" PhysProof.SU2Wigner6j.wigner6j_biedenharn_elliott
add_to_lit_ref BIB "Edmonds1957" "Eq. 6.2.12 pentagon" PhysProof.SU2Wigner6j.wigner6j_biedenharn_elliott
add_to_lit_ref BIB "DLMF" "Ch. 34 Eq. 34.5.16" PhysProof.SU2Wigner6j.wigner6j_biedenharn_elliott

def su2SpinHalfLabel : PhysProof.SU2Irreps.SpinLabel := 1

theorem su2SpinHalfLabel_ne_zero : su2SpinHalfLabel ≠ 0 := by decide

assert_pure_kernel su2SpinHalfLabel_ne_zero

register_nontrivial_witness
  PhysProof.SU2Irreps.SpinLabel
  PhysProof.TagRegistry.su2SpinHalfLabel
  PhysProof.TagRegistry.su2SpinHalfLabel_ne_zero
  "doubled spin-1/2 label (2j = 1, nonzero)"

register_nontrivial_witness
  PhysProof.SU2Irreps.triangleAdmissible
  PhysProof.SU2Irreps.triangleAdmissible_singlet
  PhysProof.SU2Wigner6j.wigner6j_half_all_singlet
  "spin-(1/2, 1/2, 0) singlet coupling triangle with nonzero Wigner 6j = -1/2"

assert_premises_not_refutable PhysProof.SU2Wigner6j.recoupling6j_eq_racah6j
assert_premises_not_refutable PhysProof.SU2Wigner6j.wigner6j_orthogonality_left
assert_premises_not_refutable PhysProof.SU2Wigner6j.wigner6j_biedenharn_elliott
```

### 7.4 `docs/ATLAS.md`
```markdown
| `PP-XXXX` | `qft-gauge-geometry` | `PhysProof.SU2Wigner6j.recoupling6j_eq_racah6j` | **`whole`** | **`0`** | **Racah (1942), Edmonds (1957), Varshalovich et al. (1988): native SU(2) unitary recoupling 6j equals Racah's explicit factorial formula for all half-integer spins.** |
| `PP-YYYY` | `qft-gauge-geometry` | `PhysProof.SU2Wigner6j.wigner6j_orthogonality_left` | **`whole`** | **`0`** | **Edmonds (1957) Eq. (6.2.9) / DLMF 34.4.3: Wigner 6j row orthogonality assuming fixed-channel triangle admissibility.** |
| `PP-ZZZZ` | `qft-gauge-geometry` | `PhysProof.SU2Wigner6j.wigner6j_biedenharn_elliott` | **`whole`** | **`0`** | **Biedenharn (1953), Elliott (1953), Edmonds (1957) Eq. (6.2.12) / DLMF 34.5.16: unconditional Biedenharn-Elliott pentagon identity for SU(2) Wigner 6j symbols.** |
```

### 7.5 `references.bib`
*(`DLMF` already exists in `references.bib`. All 5 entries below carry verified DOIs/ISBNs.)*
```bibtex
@article{Racah1942,
  author  = {Racah, Giulio},
  title   = {Theory of Complex Spectra. {II}},
  journal = {Physical Review},
  volume  = {62},
  number  = {9--10},
  pages   = {438--462},
  year    = {1942},
  doi     = {10.1103/PhysRev.62.438},
  url     = {https://doi.org/10.1103/PhysRev.62.438}
}

@article{Biedenharn1953,
  author  = {Biedenharn, Lawrence C.},
  title   = {An Identity Satisfied by the {Racah} Coefficients},
  journal = {Journal of Mathematics and Physics},
  volume  = {31},
  number  = {1--4},
  pages   = {287--293},
  year    = {1953},
  doi     = {10.1002/sapm1952311287},
  url     = {https://doi.org/10.1002/sapm1952311287}
}

@article{Elliott1953,
  author  = {Elliott, James P.},
  title   = {Theoretical Studies in Nuclear Structure {V}: The Matrix Elements of Non-Central Forces with an Application to the 2p-Shell},
  journal = {Proceedings of the Royal Society of London. Series A},
  volume  = {218},
  number  = {1134},
  pages   = {345--370},
  year    = {1953},
  doi     = {10.1098/rspa.1953.0109},
  url     = {https://doi.org/10.1098/rspa.1953.0109}
}

@book{Edmonds1957,
  author    = {Edmonds, Alan R.},
  title     = {Angular Momentum in Quantum Mechanics},
  publisher = {Princeton University Press},
  year      = {1957},
  isbn      = {978-0-691-02589-6},
  doi       = {10.1515/9781400884186},
  url       = {https://doi.org/10.1515/9781400884186}
}

@book{Varshalovich1988,
  author    = {Varshalovich, Dmitrii A. and Moskalev, Anatolii N. and Khersonskii, Valerii K.},
  title     = {Quantum Theory of Angular Momentum},
  publisher = {World Scientific},
  year      = {1988},
  isbn      = {978-9971-5-0107-5},
  doi       = {10.1142/0270},
  url       = {https://doi.org/10.1142/0270}
}
```

## 8. Page Texts (Separate for All 4 New Modules)

### 8.1 `PhysProof.Algebra.LieGroup.SU2Racah6j`
- **`plain_thesis`**: Defines Racah's factorial formula for the Wigner 6j symbol on doubled half-integer spins, proves all 24 tetrahedral symmetries unconditionally, evaluates concrete spin-1/2 and spin-1 values, and proves parametric spin-0/spin-1/2 formulas and contiguous recurrences assuming their triangle and balance hypotheses.
- **`formal_envelope`**: Covers all 6-tuples of `SpinLabel` (`2j : ℕ`) with tetrahedral admissibility `tetAdmissible`. Parametric spin-0 and spin-1/2 evaluations assume `triangleAdmissible`; `racahSumParams_caseA` and `racahSumParams_caseB_stretched` assume explicit lower-bound, ordering, and sum-balance hypotheses.
- **`proof_engine`**: Explicit factorial/square-root algebra, index reparameterization, and Zeilberger-style telescoping identities.
- **`limits`**: Purely algebraic definition and symmetry/recurrence layer; by itself it does not connect the factorial sum to `SU(2)` tensor-product representations (that bridge lives in `SU2Wigner6j`), nor does it cover Regge symmetries beyond the 24 tetrahedral ones.

### 8.2 `PhysProof.Algebra.LieGroup.SU2Recoupling`
- **`plain_thesis`**: Constructs real unitary recoupling matrices for triples of irreducible `SU(2)` polynomial representations, proves via Schur's lemma that each intertwiner block is a real scalar, and proves orthogonality and the Biedenharn–Elliott pentagon assuming the required triangle conditions hold.
- **`formal_envelope`**: Uses concrete coordinate matrices (`leftTriple`, `rightTriple`, `recouplingBlock`, `recouplingCoeff`) and `SU(2)`-equivariant representation intertwining blocks from `SU2PolynomialUnitaryClebschGordan`. Orthogonality assumes two fixed-channel `triangleAdmissible` hypotheses; `recoupling6j_biedenharn_elliott` assumes three right-channel `triangleAdmissible` hypotheses.
- **`proof_engine`**: Real Condon–Shortley unitary CG matrices, Schur's lemma, and 3-fold/4-fold matrix reassociation.
- **`limits`**: Formulated via concrete unitary matrix blocks and representation intertwining maps rather than a bundled abstract `LinearIsometryEquiv` on `(V₁ ⊗ V₂) ⊗ V₃ ≃ V₁ ⊗ (V₂ ⊗ V₃)`. Does not evaluate the recoupling scalar in closed factorial form on its own.

### 8.3 `PhysProof.Algebra.LieGroup.SU2RecouplingSpinHalf`
- **`plain_thesis`**: Computes the exact binomial Gram norm of every highest-weight polynomial Clebsch–Gordan component and closed-form spin-1/2 Clebsch–Gordan entries, then proves unconditionally that the native `SU(2)` recoupling 6j symbol equals Racah's formula whenever the first spin is 0 or 1/2.
- **`formal_envelope`**: Covers all `(n, m)` pairs for `componentGramScalar_eq`, `cgEntry_one_succ`, `cgEntry_one_pred`, and all remaining five spins for `recoupling6j_zero_eq_racah6j` and `recoupling6j_one_eq_racah6j`; helper lemmas assume `r ≤ n`, `r ≤ m`, or `triangleAdmissible n m k`.
- **`proof_engine`**: Upper-Vandermonde binomial summation and explicit matrix contraction at doubled spins 0 and 1.
- **`limits`**: Proves the recoupling-to-Racah equivalence only at first spin `0` and `1` ($j_1 \in \{0, 1/2\}$), serving as the induction base for arbitrary spins in `SU2Wigner6j`.

### 8.4 `PhysProof.Algebra.LieGroup.SU2Wigner6j`
- **`plain_thesis`**: Proves unconditionally that native `SU(2)` unitary recoupling equals Racah's 6j formula for all spins, with all 24 tetrahedral symmetries, both unconditional Biedenharn–Elliott pentagon forms, a uniform square bound, and — assuming triangle admissibility — row/column orthogonality and spin-0/spin-1/2 formulas.
- **`formal_envelope`**: Unconditional on all `SpinLabel` tuples for `recoupling6j_eq_racah6j`, symmetries, `wigner6j_sq_le_inv_dim`, `wigner6j_biedenharn_elliott`, and `wigner6j_biedenharn_elliott_dlmf`; `wigner6j_orthogonality_left`, `wigner6j_orthogonality_right`, and parametric spin-0/spin-1/2 formulas assume `triangleAdmissible`.
- **`proof_engine`**: Spin induction combining spin-0/spin-1/2 base cases with Racah recurrences and the recoupling pentagon.
- **`limits`**: Covers finite-dimensional representations of compact `SU(2)` only (not $q$-deformed quantum groups, Regge symmetries beyond the 24 tetrahedral ones, or Ponzano–Regge semiclassical asymptotics); Racah's back-coupling sum rule is not in the four `SU2*6j` modules themselves and is proved in `PhysProof.Pregeometry.wigner6j_racah_backcoupling` (`PhysProof.Foundations.Pregeometry.BarrettCraneRecoupling`, on `gemini/barrett-crane-10j`, which lands together with this branch).

## 9. Chronicle Milestone Draft (`chronicle/milestones.json`)

Validated against `chronicle_build.validate_chronicle_source`. At merge time, update `date_utc`, `commits.physproof`, `commits.physproof_live`, `worker_rev`, `metrics`, `deltas`, and replace placeholder `"PP-0000"` in `pp_tags` with the `PP-XXXX` tag claimed via `physproof-coord claim-pp`.

```json
{
  "id": "su2-wigner-6j-symbols",
  "short_label": "SU(2) Wigner 6j symbols",
  "date_utc": "2026-12-27T00:25:00Z",
  "title": "SU(2) Wigner 6j symbols: unitary recoupling equals Racah's formula for all spins",
  "summary": "Four new Lean modules construct the SU(2) Wigner 6j symbols for all half-integer spins and prove that the unitary recoupling matrices of three irreducible polynomial SU(2) representations match Racah's explicit factorial formula identically. Starting from the repository's unitary Clebsch-Gordan matrices, the proof builds real left- and right-associated triple-product matrices, shows via Schur's lemma that each SU(2)-equivariant recoupling block is a real scalar, proves orthogonality and the Biedenharn-Elliott pentagon identity from 3-fold and 4-fold unitary reassociation, evaluates the spin-0 and spin-1/2 base cases directly from the polynomial Gram norm, and closes arbitrary spins by induction using Racah's contiguous recurrences. All 24 tetrahedral symmetries, row and column orthogonality (assuming the fixed-channel triangle conditions), a uniform square bound, both forms of the unconditional Biedenharn-Elliott pentagon identity, and exact spin-0, spin-1/2, and spin-1 evaluations are proved with zero custom axioms and zero sorry. Racah's back-coupling sum rule is not in these four SU(2) 6j modules themselves and is proved in PhysProof.Pregeometry.wigner6j_racah_backcoupling (BarrettCraneRecoupling.lean) on gemini/barrett-crane-10j, which lands together with this branch. Regge symmetries beyond the 24 tetrahedral ones, q-deformed quantum groups, and Ponzano-Regge asymptotics are not covered.",
  "commits": {
    "physproof": "bd2f165a0f4d6447ef90f1f7db10563086c06ddf",
    "physproof_system": "c6d328975abadedabcbec203c563f55ad07be1d2",
    "physproof_live": "990107ae387d6f61ee97d7ab8094073b163454ae"
  },
  "toolchain": "leanprover/lean4:v4.37.0",
  "worker_rev": "0.19.81",
  "audit_verdict": {
    "status": "PASS",
    "lean_audit": "All four modules build on stock Lean v4.37.0 with 0 errors across all 11 root linters (including partialDomainJunk), 0 global or scoped simp/instance additions, and 0 refutable / 0 bumped-universe / 157/157 witnessed project premise heads under #probe_headline_premises and assert_headline_premises_witnessed. An independent blind reviewer audited all four modules against Racah (1942), Biedenharn (1953), Elliott (1953), Edmonds (1957), Varshalovich et al. (1988), and DLMF Ch. 34, returning 0 critical and 0 major findings; all 4 minor findings were resolved before handover. No person outside the project has reviewed the statements.",
    "escape_hatches": 0,
    "print_axioms": "All 28 public declarations in PhysProof.SU2Wigner6j (and all 1,010 constants across the four modules) depend only on propext, Classical.choice, and Quot.sound, with zero project axioms."
  },
  "metrics": {
    "dual_b3_e3": 2,
    "b3_edges": 19,
    "e3_modules": 33,
    "e3_witnesses": 659,
    "whole_headlines": 143,
    "deep_dossiers": 1920,
    "live_axioms": 59,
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
    "whole_headlines": 1,
    "deep_dossiers": 4,
    "live_axioms": 0,
    "vendored_axioms": 0,
    "native_decide": 0,
    "unused_physics_hyp": 0,
    "val_404_dois": 0,
    "wasm_proofs": 0
  },
  "touched_modules": {
    "added": [
      "PhysProof.Algebra.LieGroup.SU2Racah6j",
      "PhysProof.Algebra.LieGroup.SU2Recoupling",
      "PhysProof.Algebra.LieGroup.SU2RecouplingSpinHalf",
      "PhysProof.Algebra.LieGroup.SU2Wigner6j"
    ],
    "b3_promoted": [],
    "e3_promoted": [],
    "dual_b3_e3": [],
    "refactored_or_repaired": [],
    "root_gates": [
      "PhysProof.Validation.RootGates"
    ]
  },
  "pp_tags": [
    "PP-0000"
  ],
  "rtl_blocks": [],
  "eb_migrations": [],
  "adversarial_audit_catches": [
    {
      "id": "su2-6j-redundant-spin-half-hyp",
      "title": "Dropped redundant spin-1/2 triangle admissibility hypothesis",
      "module": "PhysProof.Algebra.LieGroup.SU2Wigner6j",
      "severity": "minor",
      "caught_before_merge": true,
      "rejected_shortcut": "Requiring callers of wigner6j_half_plus_minus and racah6j_half_plus_minus to prove triangleAdmissible w (z + 1) (x + 1) separately even though it follows from triangleAdmissible w x z.",
      "kernel_fix": "Derived the shifted triangle admissibility internally via omega and strengthened racah6j_half_plus_minus, racah6j_half_plus_minus_ne_zero, wigner6j_half_plus_minus, recoupling6j_one_plus_minus, and recoupling6j_one_minus_plus to take only the independent triangle hypothesis."
    },
    {
      "id": "su2-6j-spin2-quintet-name",
      "title": "Corrected spin-2 multiplet name from quadruplet to quintet",
      "module": "PhysProof.Algebra.LieGroup.SU2Wigner6j",
      "severity": "minor",
      "caught_before_merge": true,
      "rejected_shortcut": "Leaving wigner6j 2 2 4 2 2 4 = 1 / 30 named quadruplet when doubled spin 4 (j = 2) has dimension 5.",
      "kernel_fix": "Renamed racah6j_spin1_quadruplet and wigner6j_spin1_quadruplet to racah6j_spin1_quintet and wigner6j_spin1_quintet."
    },
    {
      "id": "su2-6j-zero-instance-ratchet",
      "title": "Eliminated scoped instance to preserve zero RootGates ratchet delta",
      "module": "PhysProof.Algebra.LieGroup.SU2Racah6j",
      "severity": "minor",
      "caught_before_merge": true,
      "rejected_shortcut": "Exporting scoped instance instDecidableTetAdmissible, which would bump scopedInst in RootGates.lean.",
      "kernel_fix": "Removed instDecidableTetAdmissible and used open Classical in on racah6j and recoupling6j, achieving gSimp=0, sSimp=0, gInst=0, sInst=0."
    }
  ],
  "links": [],
  "feed": {
    "tag": "PHYSICS",
    "title": "How three quantum spins regroup is now proved for every spin.",
    "text": "Changing the order in which three spins combine matches Racah's classical formula, preserves probability, and satisfies the pentagon rule for all spins. It covers finite spins of the rotation group, not quantum-deformed groups or spacetime dynamics."
  }
}
```
