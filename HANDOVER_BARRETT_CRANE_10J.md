# Handover: Relativistic Barrett–Crane 10j Vertex Amplitude (`gemini/barrett-crane-10j`)

## 1. Branch, Commits & Scope

- **Branch**: `gemini/barrett-crane-10j`
- **Base commit (merged with `gemini/su2-6j-symbols`)**: `147583a168ae2ded2e77337b42cb2b96f16b2521`
- **Verified Lean code commit**: `d253bdb72a8b4279f6f6d2491ff667688378be62`
- **Toolchain**: `leanprover/lean4:v4.37.0`
- **New Lean files added (0 existing files modified)**:
  1. `PhysProof/Foundations/Pregeometry/BarrettCraneRecoupling.lean`
  2. `PhysProof/Foundations/Pregeometry/BarrettCrane10j.lean` (`2,106` lines; `0` errors, `0` warnings under `lake build`)
- **Placeholder axiom to retire at merge**:
  - `PhysProof.Pregeometry.BarrettCraneAmplitudeHolds` / `PhysProof.Pregeometry.BarrettCraneAmplitudeHolds.placeholder` / `PhysProof.Pregeometry.barrettCraneAmplitude` in `PhysProof/Foundations/Pregeometry/SpinfoamModel.lean` (lines 67–71 and line 101 `assert_no_sorry barrettCraneAmplitude`), `PhysProof/Axioms/AxiomLists.lean` (line 60), and `formalization.yaml` (line 157).

## 2. Exact Public Lean Statements (`PhysProof.Pregeometry`)

Spin labels use `PhysProof.SU2Irreps.SpinLabel` (`ℕ`), where `n : SpinLabel` encodes the doubled spin $2j \in \mathbb{N}$ (so representation dimension is `n + 1 = 2j + 1`, spin $0$ is `0`, spin $1/2$ is `1`, spin $1$ is `2`). All symbols are built strictly on `PhysProof.SU2Wigner6j.wigner6j` and `PhysProof.SU2Irreps.clebschGordanRange`.

### 2.1 `PhysProof.Foundations.Pregeometry.BarrettCraneRecoupling`

```lean
theorem cgEntry_swap (n m k : SpinLabel) (i : Fin (n + 1)) (j : Fin (m + 1)) (l : Fin (k + 1)) :
    cgEntry n m k i j l = (-1 : ℂ) ^ (triHalf n m k) * cgEntry m n k j i l

theorem wigner6j_racah_backcoupling (a b c d p q : SpinLabel) :
    (∑ x ∈ clebschGordanRange a b,
      (-1 : ℝ) ^ ((p + q + x) / 2) * ((x : ℝ) + 1) *
        wigner6j a b x c d p * wigner6j a b x d c q) =
      wigner6j a d p b c q

def wigner9j (a b c d e f g h i : SpinLabel) : ℝ :=
  ∑ m ∈ clebschGordanRange a i,
    (-1 : ℝ) ^ m * ((m : ℝ) + 1) *
      wigner6j a d g h i m * wigner6j b e h d m f * wigner6j c f i m a b

theorem wigner9j_eq_sum_range_bf (a b c d e f g h i : SpinLabel) :
    wigner9j a b c d e f g h i =
      ∑ m ∈ clebschGordanRange b f,
        (-1 : ℝ) ^ m * ((m : ℝ) + 1) *
          wigner6j a d g h i m * wigner6j b e h d m f * wigner6j c f i m a b

theorem wigner9j_eq_sum_range_dh (a b c d e f g h i : SpinLabel) :
    wigner9j a b c d e f g h i =
      ∑ m ∈ clebschGordanRange d h,
        (-1 : ℝ) ^ m * ((m : ℝ) + 1) *
          wigner6j a d g h i m * wigner6j b e h d m f * wigner6j c f i m a b

theorem wigner9j_transpose (a b c d e f g h i : SpinLabel) :
    wigner9j a d g b e h c f i = wigner9j a b c d e f g h i

theorem wigner9j_swap_col23 (a b c d e f g h i : SpinLabel) :
    wigner9j a c b d f e g i h =
      (-1 : ℝ) ^ ((a + b + c + d + e + f + g + h + i) / 2) *
        wigner9j a b c d e f g h i

theorem wigner9j_sq_swap_col23 (a b c d e f g h i : SpinLabel) :
    (wigner9j a c b d f e g i h) ^ 2 = (wigner9j a b c d e f g h i) ^ 2

theorem wigner9j_zero_top_left (b d e f h i : SpinLabel) :
    wigner9j 0 b b d e f d h i =
      (-1 : ℝ) ^ (i + triPeri d i h + triPeri b i f) *
        Real.sqrt (1 / (((b : ℝ) + 1) * ((d : ℝ) + 1))) * wigner6j b f i d h e

theorem wigner9j_sq_zero_top_left (b d e f h i : SpinLabel) :
    (wigner9j 0 b b d e f d h i) ^ 2 =
      (wigner6j b f i d h e) ^ 2 / (((b : ℝ) + 1) * ((d : ℝ) + 1))
```

### 2.2 `PhysProof.Foundations.Pregeometry.BarrettCrane10j`

```lean
structure Simplex4Spins where
  spin : Fin 5 → Fin 5 → SpinLabel
  symm : ∀ a b, spin a b = spin b a
  diag : ∀ a, spin a a = 0

def Simplex4Spins.permute (J : Simplex4Spins) (σ : Equiv.Perm (Fin 5)) : Simplex4Spins
theorem Simplex4Spins.permute_one (J : Simplex4Spins) : J.permute 1 = J
theorem Simplex4Spins.permute_mul (J : Simplex4Spins) (σ τ : Equiv.Perm (Fin 5)) :
    (J.permute σ).permute τ = J.permute (σ * τ)
def Simplex4Spins.totalSpin (J : Simplex4Spins) : ℕ
theorem Simplex4Spins.totalSpin_permute (J : Simplex4Spins) (σ : Equiv.Perm (Fin 5)) :
    (J.permute σ).totalSpin = J.totalSpin

def su2_15j (J : Simplex4Spins) (l : Fin 5 → SpinLabel) : ℝ :=
  ∑ m ∈ clebschGordanRange (l 0) (J.spin 4 1),
    ((m : ℝ) + 1) *
      ∏ k : Fin 5,
        wigner6j (J.spin k (k + 2)) (l k) (J.spin k (k + 1))
          (J.spin (k - 1) (k + 1)) (l (k + 1)) m

theorem su2_15j_eq_sum_range (J : Simplex4Spins) (l : Fin 5 → SpinLabel) (k₀ : Fin 5) :
    su2_15j J l =
      ∑ m ∈ clebschGordanRange (l k₀) (J.spin (k₀ - 1) (k₀ + 1)),
        ((m : ℝ) + 1) *
          ∏ k : Fin 5,
            wigner6j (J.spin k (k + 2)) (l k) (J.spin k (k + 1))
              (J.spin (k - 1) (k + 1)) (l (k + 1)) m

theorem su2_15j_eq_zero_of_not_tri_fwd (J : Simplex4Spins) (l : Fin 5 → SpinLabel) (k₀ : Fin 5)
    (h : ¬ triangleAdmissible (J.spin k₀ (k₀ + 1)) (J.spin k₀ (k₀ + 2)) (l k₀)) :
    su2_15j J l = 0

theorem su2_15j_eq_zero_of_not_tri_bwd (J : Simplex4Spins) (l : Fin 5 → SpinLabel) (k₀ : Fin 5)
    (h : ¬ triangleAdmissible (J.spin k₀ (k₀ + 3)) (J.spin k₀ (k₀ + 4)) (l k₀)) :
    su2_15j J l = 0

def cycle5 : Equiv.Perm (Fin 5) := Equiv.addRight (1 : Fin 5)
def refl5 : Equiv.Perm (Fin 5) := Equiv.neg (Fin 5)

theorem su2_15j_cycle5 (J : Simplex4Spins) (l : Fin 5 → SpinLabel) :
    su2_15j (J.permute cycle5) (fun k => l (cycle5 k)) = su2_15j J l

theorem su2_15j_refl5 (J : Simplex4Spins) (l : Fin 5 → SpinLabel) :
    su2_15j (J.permute refl5) (fun k => l (refl5 k)) = su2_15j J l

def bcVertexRange (J : Simplex4Spins) (k : Fin 5) : Finset SpinLabel :=
  clebschGordanRange (J.spin k (k + 1)) (J.spin k (k + 2))

def barrettCrane10j (J : Simplex4Spins) : ℝ :=
  ∑ l0 ∈ bcVertexRange J 0, ∑ l1 ∈ bcVertexRange J 1,
    ∑ l2 ∈ bcVertexRange J 2, ∑ l3 ∈ bcVertexRange J 3, ∑ l4 ∈ bcVertexRange J 4,
      (-1 : ℝ) ^ (l0 + l1 + l2 + l3 + l4) *
        (((l0 : ℝ) + 1) * ((l1 : ℝ) + 1) * ((l2 : ℝ) + 1) * ((l3 : ℝ) + 1) * ((l4 : ℝ) + 1)) *
        (su2_15j J ![l0, l1, l2, l3, l4]) ^ 2

def barrettCrane10jUnsigned (J : Simplex4Spins) : ℝ :=
  ∑ l0 ∈ bcVertexRange J 0, ∑ l1 ∈ bcVertexRange J 1,
    ∑ l2 ∈ bcVertexRange J 2, ∑ l3 ∈ bcVertexRange J 3, ∑ l4 ∈ bcVertexRange J 4,
      (((l0 : ℝ) + 1) * ((l1 : ℝ) + 1) * ((l2 : ℝ) + 1) * ((l3 : ℝ) + 1) * ((l4 : ℝ) + 1)) *
        (su2_15j J ![l0, l1, l2, l3, l4]) ^ 2

theorem barrettCrane10jUnsigned_nonneg (J : Simplex4Spins) : 0 ≤ barrettCrane10jUnsigned J
theorem barrettCrane10j_eq_sign_mul_unsigned (J : Simplex4Spins) :
    barrettCrane10j J = (-1 : ℝ) ^ J.totalSpin * barrettCrane10jUnsigned J
theorem barrettCrane10j_nonneg_of_even (J : Simplex4Spins) (h : J.totalSpin % 2 = 0) :
    0 ≤ barrettCrane10j J
theorem barrettCrane10j_nonpos_of_odd (J : Simplex4Spins) (h : J.totalSpin % 2 = 1) :
    barrettCrane10j J ≤ 0
theorem abs_barrettCrane10j_eq_unsigned (J : Simplex4Spins) :
    |barrettCrane10j J| = barrettCrane10jUnsigned J

theorem barrettCrane10jUnsigned_eq_6j6j9j (J : Simplex4Spins) :
    barrettCrane10jUnsigned J =
      ∑ x ∈ clebschGordanRange (J.spin 0 1) (J.spin 0 4),
        ∑ y ∈ clebschGordanRange (J.spin 3 4) (J.spin 2 3),
          ∑ l1 ∈ bcVertexRange J 1, ∑ l2 ∈ bcVertexRange J 2, ∑ l4 ∈ bcVertexRange J 4,
            (((x : ℝ) + 1) * ((y : ℝ) + 1) * ((l1 : ℝ) + 1) * ((l2 : ℝ) + 1) * ((l4 : ℝ) + 1)) *
              (wigner6j (J.spin 0 1) (J.spin 0 4) x l4 l1 (J.spin 1 4) *
               wigner6j (J.spin 3 4) (J.spin 2 3) y l2 l4 (J.spin 2 4) *
               wigner9j l4 l1 x l2 (J.spin 1 2) (J.spin 0 2) y (J.spin 1 3) (J.spin 0 3)) ^ 2

theorem barrettCrane10j_eq_6j6j9j (J : Simplex4Spins) :
    barrettCrane10j J =
      (-1 : ℝ) ^ J.totalSpin *
        ∑ x ∈ clebschGordanRange (J.spin 0 1) (J.spin 0 4),
          ∑ y ∈ clebschGordanRange (J.spin 3 4) (J.spin 2 3),
            ∑ l1 ∈ bcVertexRange J 1, ∑ l2 ∈ bcVertexRange J 2, ∑ l4 ∈ bcVertexRange J 4,
              (((x : ℝ) + 1) * ((y : ℝ) + 1) * ((l1 : ℝ) + 1) * ((l2 : ℝ) + 1) * ((l4 : ℝ) + 1)) *
                (wigner6j (J.spin 0 1) (J.spin 0 4) x l4 l1 (J.spin 1 4) *
                 wigner6j (J.spin 3 4) (J.spin 2 3) y l2 l4 (J.spin 2 4) *
                 wigner9j l4 l1 x l2 (J.spin 1 2) (J.spin 0 2) y (J.spin 1 3) (J.spin 0 3)) ^ 2

theorem barrettCrane10jUnsigned_cycle5 (J : Simplex4Spins) :
    barrettCrane10jUnsigned (J.permute cycle5) = barrettCrane10jUnsigned J
theorem barrettCrane10jUnsigned_swap01 (J : Simplex4Spins) :
    barrettCrane10jUnsigned (J.permute (Equiv.swap (0 : Fin 5) 1)) = barrettCrane10jUnsigned J
theorem barrettCrane10jUnsigned_perm (J : Simplex4Spins) (σ : Equiv.Perm (Fin 5)) :
    barrettCrane10jUnsigned (J.permute σ) = barrettCrane10jUnsigned J
theorem barrettCrane10j_perm (J : Simplex4Spins) (σ : Equiv.Perm (Fin 5)) :
    barrettCrane10j (J.permute σ) = barrettCrane10j J

def tetrahedronAdmissible (J : Simplex4Spins) (v : Fin 5) : Prop :=
  ∃ l : SpinLabel,
    triangleAdmissible (J.spin v (v + 1)) (J.spin v (v + 2)) l ∧
    triangleAdmissible (J.spin v (v + 3)) (J.spin v (v + 4)) l

theorem barrettCrane10j_eq_zero_of_not_tetrahedronAdmissible (J : Simplex4Spins) (v : Fin 5)
    (h : ¬ tetrahedronAdmissible J v) : barrettCrane10j J = 0

theorem barrettCrane10j_eq_zero_of_odd_tetrahedron_sum (J : Simplex4Spins) (v : Fin 5)
    (hodd : (J.spin v (v + 1) + J.spin v (v + 2) + J.spin v (v + 3) + J.spin v (v + 4)) % 2 = 1) :
    barrettCrane10j J = 0

def degenerateSimplex (a b c d e f : SpinLabel) : Simplex4Spins
theorem barrettCrane10j_zero_vertex4 (a b c d e f : SpinLabel) :
    barrettCrane10j (degenerateSimplex a b c d e f) =
      (-1 : ℝ) ^ (a + b + c + d + e + f) * (wigner6j a b c d e f) ^ 2

def fiveCycleSimplex (n : SpinLabel) : Simplex4Spins
theorem barrettCrane10j_fiveCycle (n : SpinLabel) :
    barrettCrane10j (fiveCycleSimplex n) = (-1 : ℝ) ^ n / ((n : ℝ) + 1) ^ 3

def allZeroSimplex : Simplex4Spins := fiveCycleSimplex 0
def allHalfSimplex : Simplex4Spins

theorem barrettCrane10j_allZero : barrettCrane10j allZeroSimplex = 1
theorem barrettCrane10j_fiveCycle_half : barrettCrane10j (fiveCycleSimplex 1) = -1 / 8
theorem barrettCrane10j_fiveCycle_one : barrettCrane10j (fiveCycleSimplex 2) = 1 / 27
theorem barrettCrane10j_degenerate_half :
    barrettCrane10j (degenerateSimplex 1 1 2 1 1 2) = 1 / 36
theorem barrettCrane10j_degenerate_spin1 :
    barrettCrane10j (degenerateSimplex 2 2 2 2 2 2) = 1 / 36
theorem barrettCrane10j_allHalf : barrettCrane10j allHalfSimplex = 7 / 18

theorem abs_su2_15j_le (J : Simplex4Spins) (l : Fin 5 → SpinLabel) :
    |su2_15j J l| *
      (((l 1 : ℝ) + 1) * ((l 2 : ℝ) + 1) * ((l 3 : ℝ) + 1) * ((l 4 : ℝ) + 1)) ≤
      (J.spin 4 1 : ℝ) + 1

theorem abs_barrettCrane10j_le (J : Simplex4Spins) :
    |barrettCrane10j J| ≤
      ((J.spin 0 1 : ℝ) + 1) * ((J.spin 0 2 : ℝ) + 1) *
      (((min (J.spin 1 2) (J.spin 1 3) : ℕ) : ℝ) + 1) *
      (((min (J.spin 2 3) (J.spin 2 4) : ℕ) : ℝ) + 1) *
      (((min (J.spin 3 4) (J.spin 3 0) : ℕ) : ℝ) + 1) *
      (((min (J.spin 4 0) (J.spin 4 1) : ℕ) : ℝ) + 1) *
      ((J.spin 4 1 : ℝ) + 1) ^ 2
```

*Convention note on `su2_15j`*: `su2_15j` uses the unsigned $m$-sum convention $\sum_m (m+1) \prod_{k \in \mathrm{Fin}\,5} \{6j\}_k(m)$ matching the Möbius-ladder $M_{10}$ topology without an overall $m$-independent phase (`(-1)^m` or Yutsis's `(-1)^{S_{15}/2}`). This differs from a direct bipartite 10-Wigner-3j contraction by at most the overall parity factor `(-1)^m`, with zero effect on `(su2_15j J l)^2`, `barrettCrane10j`, or the dihedral $D_5$ symmetries (`su2_15j_cycle5`, `su2_15j_refl5`). In `barrettCrane10j`, the five vertex weights $(-1)^{l_k}(l_k+1) = (-1)^{2i_k}(2i_k+1)$ match Christensen & Egan (2002) eqs. (7)–(9), Baez & Christensen (2002) Lemmas 1–4, and Barrett (1998) `(-1)^{\sum n_e} \int_{(S^3)^4} \prod_{u<v} U_{n_{uv}}(x_u \cdot x_v)` identically.

## 3. Verification Results

### Build
- `lake build PhysProof.Foundations.Pregeometry.BarrettCrane10j` (rebuilding both `BarrettCraneRecoupling` and `BarrettCrane10j`):
  `Build completed successfully (14588 jobs).` (`0` errors and `0` warnings on `BarrettCrane10j.lean`, after resolving all 26 `if_pos`/`if_neg` deprecation warnings, 1 `unusedSimpArgs`, and 23 `longLine` style warnings in `d253bdb7`).

### Verbatim `#print axioms` (All 55 Public Declarations)
```text
'PhysProof.Pregeometry.cgEntry_swap' depends on axioms: [propext, Classical.choice, Quot.sound]
'PhysProof.Pregeometry.wigner6j_racah_backcoupling' depends on axioms: [propext, Classical.choice, Quot.sound]
'PhysProof.Pregeometry.wigner9j' depends on axioms: [propext, Classical.choice, Quot.sound]
'PhysProof.Pregeometry.wigner9j_eq_sum_range_bf' depends on axioms: [propext, Classical.choice, Quot.sound]
'PhysProof.Pregeometry.wigner9j_eq_sum_range_dh' depends on axioms: [propext, Classical.choice, Quot.sound]
'PhysProof.Pregeometry.wigner9j_transpose' depends on axioms: [propext, Classical.choice, Quot.sound]
'PhysProof.Pregeometry.wigner9j_swap_col23' depends on axioms: [propext, Classical.choice, Quot.sound]
'PhysProof.Pregeometry.wigner9j_sq_swap_col23' depends on axioms: [propext, Classical.choice, Quot.sound]
'PhysProof.Pregeometry.wigner9j_zero_top_left' depends on axioms: [propext, Classical.choice, Quot.sound]
'PhysProof.Pregeometry.wigner9j_sq_zero_top_left' depends on axioms: [propext, Classical.choice, Quot.sound]
'PhysProof.Pregeometry.Simplex4Spins' does not depend on any axioms
'PhysProof.Pregeometry.Simplex4Spins.permute' depends on axioms: [Quot.sound]
'PhysProof.Pregeometry.Simplex4Spins.permute_one' depends on axioms: [Quot.sound]
'PhysProof.Pregeometry.Simplex4Spins.permute_mul' depends on axioms: [Quot.sound]
'PhysProof.Pregeometry.Simplex4Spins.totalSpin' depends on axioms: [propext]
'PhysProof.Pregeometry.Simplex4Spins.totalSpin_permute' depends on axioms: [propext, Classical.choice, Quot.sound]
'PhysProof.Pregeometry.su2_15j' depends on axioms: [propext, Classical.choice, Quot.sound]
'PhysProof.Pregeometry.su2_15j_eq_sum_range' depends on axioms: [propext, Classical.choice, Quot.sound]
'PhysProof.Pregeometry.su2_15j_eq_zero_of_not_tri_fwd' depends on axioms: [propext, Classical.choice, Quot.sound]
'PhysProof.Pregeometry.su2_15j_eq_zero_of_not_tri_bwd' depends on axioms: [propext, Classical.choice, Quot.sound]
'PhysProof.Pregeometry.cycle5' depends on axioms: [propext, Quot.sound]
'PhysProof.Pregeometry.refl5' depends on axioms: [propext, Quot.sound]
'PhysProof.Pregeometry.su2_15j_cycle5' depends on axioms: [propext, Classical.choice, Quot.sound]
'PhysProof.Pregeometry.su2_15j_refl5' depends on axioms: [propext, Classical.choice, Quot.sound]
'PhysProof.Pregeometry.bcVertexRange' depends on axioms: [propext, Classical.choice, Quot.sound]
'PhysProof.Pregeometry.barrettCrane10j' depends on axioms: [propext, Classical.choice, Quot.sound]
'PhysProof.Pregeometry.barrettCrane10jUnsigned' depends on axioms: [propext, Classical.choice, Quot.sound]
'PhysProof.Pregeometry.barrettCrane10jUnsigned_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
'PhysProof.Pregeometry.barrettCrane10j_eq_sign_mul_unsigned' depends on axioms: [propext, Classical.choice, Quot.sound]
'PhysProof.Pregeometry.barrettCrane10j_nonneg_of_even' depends on axioms: [propext, Classical.choice, Quot.sound]
'PhysProof.Pregeometry.barrettCrane10j_nonpos_of_odd' depends on axioms: [propext, Classical.choice, Quot.sound]
'PhysProof.Pregeometry.abs_barrettCrane10j_eq_unsigned' depends on axioms: [propext, Classical.choice, Quot.sound]
'PhysProof.Pregeometry.barrettCrane10jUnsigned_eq_6j6j9j' depends on axioms: [propext, Classical.choice, Quot.sound]
'PhysProof.Pregeometry.barrettCrane10j_eq_6j6j9j' depends on axioms: [propext, Classical.choice, Quot.sound]
'PhysProof.Pregeometry.barrettCrane10jUnsigned_cycle5' depends on axioms: [propext, Classical.choice, Quot.sound]
'PhysProof.Pregeometry.barrettCrane10jUnsigned_swap01' depends on axioms: [propext, Classical.choice, Quot.sound]
'PhysProof.Pregeometry.barrettCrane10jUnsigned_perm' depends on axioms: [propext, Classical.choice, Quot.sound]
'PhysProof.Pregeometry.barrettCrane10j_perm' depends on axioms: [propext, Classical.choice, Quot.sound]
'PhysProof.Pregeometry.tetrahedronAdmissible' depends on axioms: [propext]
'PhysProof.Pregeometry.barrettCrane10j_eq_zero_of_not_tetrahedronAdmissible' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'PhysProof.Pregeometry.barrettCrane10j_eq_zero_of_odd_tetrahedron_sum' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'PhysProof.Pregeometry.degenerateSimplex' depends on axioms: [propext, Classical.choice, Quot.sound]
'PhysProof.Pregeometry.barrettCrane10j_zero_vertex4' depends on axioms: [propext, Classical.choice, Quot.sound]
'PhysProof.Pregeometry.fiveCycleSimplex' depends on axioms: [propext, Classical.choice, Quot.sound]
'PhysProof.Pregeometry.barrettCrane10j_fiveCycle' depends on axioms: [propext, Classical.choice, Quot.sound]
'PhysProof.Pregeometry.allZeroSimplex' depends on axioms: [propext, Classical.choice, Quot.sound]
'PhysProof.Pregeometry.allHalfSimplex' depends on axioms: [propext]
'PhysProof.Pregeometry.barrettCrane10j_allZero' depends on axioms: [propext, Classical.choice, Quot.sound]
'PhysProof.Pregeometry.barrettCrane10j_fiveCycle_half' depends on axioms: [propext, Classical.choice, Quot.sound]
'PhysProof.Pregeometry.barrettCrane10j_fiveCycle_one' depends on axioms: [propext, Classical.choice, Quot.sound]
'PhysProof.Pregeometry.barrettCrane10j_degenerate_half' depends on axioms: [propext, Classical.choice, Quot.sound]
'PhysProof.Pregeometry.barrettCrane10j_degenerate_spin1' depends on axioms: [propext, Classical.choice, Quot.sound]
'PhysProof.Pregeometry.barrettCrane10j_allHalf' depends on axioms: [propext, Classical.choice, Quot.sound]
'PhysProof.Pregeometry.abs_su2_15j_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'PhysProof.Pregeometry.abs_barrettCrane10j_le' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### All 11 Root Linters, Ratchet Delta, Exhaustive Axiom/Nolint Audit, & Headline Premise Probe
```text
-- Found 0 errors in 27 declarations (plus 27 automatically generated ones) in PhysProof.Foundations.Pregeometry.BarrettCraneRecoupling with 11 linters
-- All linting checks passed!
-- Found 0 errors in 76 declarations (plus 47 automatically generated ones) in PhysProof.Foundations.Pregeometry.BarrettCrane10j with 11 linters
-- All linting checks passed!
ratchet_delta: gSimp=0 sSimp=0 gInst=0 sInst=0
exhaustive_collectAxioms: 177 constants across both modules, 0 non-standard axioms
assert_shard_nolint_and_underscore_hyps_confined: 0 errors (0 nolints, 0 underscore/anon Prop hyps)
full TagRegistry + handover snippets: 244 headlines probed: 0 refutable, 0 bumped-universe, 154/154 project premise heads witnessed
```

- **Zero impact on `pins/partial_domain_junk.txt`** (0 new `partialDomainJunk` findings; `wigner9j_zero_top_left` uses `Real.sqrt (1 / (((b : ℝ) + 1) * ((d : ℝ) + 1)))` and `injection_swap` uses `degree_comm`).
- **Zero impact on `#ratchet_simp_and_mathlib_instances`** (`gSimp=0`, `sSimp=0`, `gInst=0`, `sInst=0`; `Simplex4Spins` carries `set_option genSizeOfSpec false in` and `set_option genInjectivity false in`).
- **Full `TagRegistry` headline check**: `barrettCrane10j_perm` passes `assert_premises_not_refutable`, `assert_headline_premises_witnessed`, and `#probe_headline_premises` against full `PhysProof.Validation.TagRegistry` (`244 headlines probed: 0 refutable, 0 bumped-universe, 154/154 project premise heads witnessed`) when paired with `register_nontrivial_witness` for `PhysProof.Pregeometry.Simplex4Spins`.

### Hygiene Gate (`check_lean_hygiene.py`)
0 per-file violations across `BarrettCraneRecoupling.lean` and `BarrettCrane10j.lean` (only the expected `[barrel_completeness]` notices because `PhysProof/All.lean` is untouched on this branch).

## 4. Blind Review Summary

An independent fresh blind reviewer (`Gemini Neon (XHigh)`) audited both Lean files against Barrett & Crane (1998), Barrett (1998), Christensen & Egan (2002), Baez & Christensen (2002), and DLMF §§34.3–34.7 without seeing our reasoning.

- **Verdict**: `VERIFIED_PASS` — `0 CRITICAL`, `0 MAJOR`, `3 MINOR`.
- **Independent exact-arithmetic cross-checks performed by reviewer**:
  - Three independent exact-arithmetic oracles (Barrett 1998 $(S^3)^4$ Haar polynomial moment integration, Christensen–Egan 2002 eqs. (7)–(9) Kauffman–Lins `Tet`/`theta`/`Delta`, and direct bipartite 10-Wigner-3j $M_{10}$ contraction) matched `barrettCrane10j` and `barrettCrane10j_eq_6j6j9j` identically across all 14 structured configurations (including `allZeroSimplex = 1`, `fiveCycleSimplex n = (-1)^n / (n+1)^3`, `degenerateSimplex 1 1 2 1 1 2 = 1/36`, `degenerateSimplex 2 2 2 2 2 2 = 1/36`, `allHalfSimplex = 7/18`, and 6 asymmetric even- and odd-total-spin 4-simplices) plus 14 additional random admissible 4-simplices.
  - Confirmed full 120-element $S_5$ invariance on both asymmetric odd-sum (`-5/72`) and even-sum (`7/144`) 4-simplices, and confirmed that inserting a spurious `(-1)^(m/2)` factor breaks $S_5$ invariance.
  - Verified `wigner6j_racah_backcoupling` against DLMF 34.5.15 (984/984 exact passes) and `wigner9j` plus all 9j symmetries/zero-top-left against DLMF 34.6.2 / 34.7(ii) / 34.7.1 (207/207 exact passes).
  - Independently confirmed `#print axioms` on all 55 public declarations and 0 errors across all 11 root linters.
- **Resolution of all 3 `MINOR` findings before handover**:
  1. `MINOR-1` (`su2_15j` overall sign convention): Documented explicitly in Section 2 above that `su2_15j` uses the unsigned $m$-sum convention (differing from a bipartite 10-Wigner-3j contraction by at most the overall $m$-independent parity factor `(-1)^m`, with zero effect on `barrettCrane10j` or $D_5$ symmetries).
  2. `MINOR-2` (Redundant factor in `abs_su2_15j_le` and loose degree-12 bound in `abs_barrettCrane10j_le`): Cancelled `((l 0 : ℝ) + 1)` from `abs_su2_15j_le` and retained `((l1+1)(l2+1)(l3+1)(l4+1))` inside the square in `abs_barrettCrane10j_le` using `clebschGordanRange_card`, sharpening the upper bound from degree 12 to degree 8 (`(n+1)^8`, strictly sharper than the trivial Haar integral bound `(n+1)^10`).
  3. `MINOR-3` (Assertion completeness): Added `assert_pure_kernel` to all 55 public declarations and `assert_no_sorry` to all public theorems across both files.

## 5. Coverage vs. Not Covered

- **Covered**:
  - Concrete Condon–Shortley CG swap symmetry (`cgEntry_swap`), unconditional Racah back-coupling sum rule (`wigner6j_racah_backcoupling`), and Wigner 9j symbol (`wigner9j`) with range-independence, transpose, column-2/3 swap, and top-left spin-0 reduction.
  - Concrete SU(2) 15j symbol of the first kind ($M_{10}$ topology) with summation-range invariance, triangle-admissibility vanishing, dihedral $D_5$ (`cycle5`, `refl5`) invariance, and sharp dimension bound (`abs_su2_15j_le`).
  - Concrete Riemannian $\mathrm{Spin}(4) \cong \mathrm{SU}(2) \times \mathrm{SU}(2)$ Barrett–Crane 10j vertex amplitude (`barrettCrane10j`) and unsigned form (`barrettCrane10jUnsigned`), Baez–Christensen sign law (`(-1)^J.totalSpin * barrettCrane10jUnsigned J`, nonnegativity for even total doubled spin, nonpositivity for odd total doubled spin), exact equivalence with the reduced `6j × 6j × 9j` squared contraction (`barrettCrane10j_eq_6j6j9j`), full 120-element $S_5$ permutation invariance (`barrettCrane10j_perm`), tetrahedron-admissibility and odd-sum vanishing, degenerate spin-0 vertex collapse to `(-1)^(a+b+c+d+e+f) * (wigner6j a b c d e f)^2`, 5-cycle closed form `(-1)^n / (n+1)^3`, 6 exact rational evaluations (including `allHalfSimplex = 7/18`), and degree-8 upper bound (`abs_barrettCrane10j_le`).
- **Not covered**:
  - Lorentzian $\mathrm{SL}(2,\mathbb{C})$ / $\mathrm{Spin}(3,1)$ Barrett–Crane amplitudes and EPRL/FK Immirzi-parameter vertex amplitudes.
  - Formal proof inside Lean of Barrett's (1998) $\mathrm{SU}(2)^5$ Haar integral identity (verified externally in exact Python arithmetic).
  - Multi-vertex spin foam partition functions, Baez–Christensen Theorem 1 (closed-foam sign cancellation via $\mathbb{Z}_2$ 2-cycles), and face/edge normalization choices (DFKR vs. Perez–Rovelli).
  - Large-spin asymptotics (Regge action $\cos S_R$ vs. degenerate $O(j^{-2})$ dominance) and $q$-deformed $\mathrm{SU}(2)_q$ / Kauffman–Lins Temperley–Lieb skein theory.
  - Barrett–Crane intertwiner uniqueness (Reisenberger 1999 / Yetter 1999) or explicit $\mathrm{Spin}(4) \cong \mathrm{SU}(2) \times \mathrm{SU}(2)$ balanced-representation tensor contraction in Lean.

## 6. Ready-to-Merge Registration & Placeholder Retirement Snippets

### 6.1 `PhysProof/All.lean` (alphabetical under `PhysProof.Foundations.Pregeometry`)
```lean
import PhysProof.Foundations.Pregeometry.BarrettCrane10j
import PhysProof.Foundations.Pregeometry.BarrettCraneRecoupling
```

### 6.2 Placeholder Retirement (`SpinfoamModel.lean`, `AxiomLists.lean`, `formalization.yaml`, `RootGates.lean`)
1. **`PhysProof/Foundations/Pregeometry/SpinfoamModel.lean` (lines 67–71 and line 101)**: Remove `opaque BarrettCraneAmplitudeHolds : Prop`, `axiom BarrettCraneAmplitudeHolds.placeholder : BarrettCraneAmplitudeHolds`, `theorem barrettCraneAmplitude : BarrettCraneAmplitudeHolds := BarrettCraneAmplitudeHolds.placeholder`, and `assert_no_sorry barrettCraneAmplitude` at line 101 (or replace with a thin import/re-export pointing to `PhysProof.Pregeometry.barrettCrane10j` and `PhysProof.Pregeometry.barrettCrane10j_perm`).
2. **`PhysProof/Axioms/AxiomLists.lean` (line 60)**: Remove `"BarrettCraneAmplitudeHolds.placeholder",` from `frontierResearchItems`.
3. **`formalization.yaml` (line 157)**: Remove `- PhysProof.Pregeometry.BarrettCraneAmplitudeHolds.placeholder` from the allowed-axioms list.
4. **`PhysProof/Validation/RootGates.lean`**: Add:
```lean
assert_axiom_retired "PhysProof.Pregeometry.BarrettCraneAmplitudeHolds.placeholder"
```

### 6.3 `PhysProof/Validation/HeadlineScopeLedger.lean`
*(Import `PhysProof.Foundations.Pregeometry.BarrettCrane10j` and append; `source` is 179 chars ≤ 200 and matches the exact Lean type of `barrettCrane10j_perm`, `grade` detail is 44 chars ≤ 60, `not_verified` is 156 chars ≤ 160.)*
```lean
headline_scope PhysProof.Pregeometry.barrettCrane10j_perm
  (pillar := "gravity-holography")
  (source := "Barrett & Crane (1998), Christensen & Egan (2002): Riemannian 10j, defined by the signed 15j sum of squares (equality with Barrett's SU(2)^5 integral not proved), is S5-invariant.")
  (grade := clauses "10j defined by the signed 15j sum of squares")
  (axioms := [])
  (not_verified := "Lorentzian SL(2,C) amplitudes, Barrett's (1998) SU(2)^5 Haar integral identity in Lean, multi-simplex partition functions, and large-spin Regge asymptotics.")
```

### 6.4 `PhysProof/Validation/TagRegistry.lean`
*(Claim a fresh `PP-XXXX` via `physproof-coord claim-pp` at merge time; all tag/citation comments are ≤ 24 chars.)*
```lean
register_nontrivial_witness
  PhysProof.Pregeometry.Simplex4Spins
  PhysProof.Pregeometry.allHalfSimplex
  PhysProof.Pregeometry.barrettCrane10j_allHalf
  "all spin-1/2 4-simplex with Barrett-Crane 10j amplitude 7/18"

add_to_phys_tag "PP-XXXX" "Barrett-Crane 10j" PhysProof.Pregeometry.barrettCrane10j_perm
add_to_phys_tier kernel_pure "gravity-holography" PhysProof.Pregeometry.barrettCrane10j_perm
add_to_lit_ref BIB "BarrettCrane1998" "10j vertex amplitude" PhysProof.Pregeometry.barrettCrane10j_perm
add_to_lit_ref BIB "Barrett1998" "Classical 10j integral" PhysProof.Pregeometry.barrettCrane10j_perm
add_to_lit_ref BIB "ChristensenEgan2002" "15j and 10j formula" PhysProof.Pregeometry.barrettCrane10j_perm
add_to_lit_ref BIB "BaezChristensen2002" "10j sign and positivity" PhysProof.Pregeometry.barrettCrane10j_perm
assert_premises_not_refutable PhysProof.Pregeometry.barrettCrane10j_perm
```

### 6.5 `docs/ATLAS.md`
```markdown
| `PP-XXXX` | `gravity-holography` | `PhysProof.Pregeometry.barrettCrane10j_perm` | `clauses` | **`0`** | 10j defined by the signed 15j sum of squares (Barrett & Crane (1998), Christensen & Egan (2002): Riemannian 10j, defined by the signed 15j sum of squares (equality with Barrett's SU(2)^5 integral not proved), is S5-invariant.) |
```

### 6.6 `references.bib`
*(All 4 DOIs and arXiv identifiers verified directly against primary records.)*
```bibtex
@article{BarrettCrane1998,
  author  = {Barrett, John W. and Crane, Louis},
  title   = {Relativistic spin networks and quantum gravity},
  journal = {Journal of Mathematical Physics},
  volume  = {39},
  number  = {6},
  pages   = {3296--3302},
  year    = {1998},
  doi     = {10.1063/1.532254},
  url     = {https://doi.org/10.1063/1.532254},
  eprint  = {gr-qc/9709028}
}

@article{Barrett1998,
  author  = {Barrett, John W.},
  title   = {The classical evaluation of relativistic spin networks},
  journal = {Advances in Theoretical and Mathematical Physics},
  volume  = {2},
  number  = {3},
  pages   = {593--600},
  year    = {1998},
  doi     = {10.4310/ATMP.1998.v2.n3.a7},
  url     = {https://doi.org/10.4310/ATMP.1998.v2.n3.a7},
  eprint  = {math/9803063}
}

@article{ChristensenEgan2002,
  author  = {Christensen, J. Daniel and Egan, Greg},
  title   = {An efficient algorithm for the {Riemannian} 10j symbols},
  journal = {Classical and Quantum Gravity},
  volume  = {19},
  number  = {6},
  pages   = {1185--1194},
  year    = {2002},
  doi     = {10.1088/0264-9381/19/6/310},
  url     = {https://doi.org/10.1088/0264-9381/19/6/310},
  eprint  = {gr-qc/0110045}
}

@article{BaezChristensen2002,
  author  = {Baez, John C. and Christensen, J. Daniel},
  title   = {Positivity of spin foam amplitudes},
  journal = {Classical and Quantum Gravity},
  volume  = {19},
  number  = {8},
  pages   = {2291--2306},
  year    = {2002},
  doi     = {10.1088/0264-9381/19/8/316},
  url     = {https://doi.org/10.1088/0264-9381/19/8/316},
  eprint  = {gr-qc/0110044}
}
```

## 7. Dossier Copy (Separate for Both New Modules, ≤ 85 Words Each)

### 7.1 `PhysProof.Foundations.Pregeometry.BarrettCraneRecoupling` (50 words)
- **`plain_thesis`**: Proves Clebsch-Gordan swap symmetry, Racah's back-coupling identity for Wigner 6j symbols, and the Wigner 9j symbol with transpose, column-swap, and spin-0 collapse identities.
- **`formal_envelope`**: Covers all doubled-spin `SpinLabel` tuples unconditionally for `cgEntry_swap`, `wigner6j_racah_backcoupling`, `wigner9j_transpose`, `wigner9j_swap_col23`, `wigner9j_sq_swap_col23`, `wigner9j_zero_top_left`, and `wigner9j_sq_zero_top_left`.
- **`proof_engine`**: Schur's lemma on irreducible `SU(2)` tensor blocks, finite recoupling reindexing, and `wigner6j_biedenharn_elliott_dlmf`.
- **`limits`**: Purely algebraic `SU(2)` recoupling layer; covers transpose and column-2/3 swap symmetries of `wigner9j` rather than all 72 symmetries or orthogonality of Wigner 9j symbols.

### 7.2 `PhysProof.Foundations.Pregeometry.BarrettCrane10j` (78 words)
- **`plain_thesis`**: Defines the SU(2) 15j symbol and defines the Riemannian Barrett-Crane 10j amplitude on a 4-simplex by the signed 15j sum of squares, proving 6j-6j-9j reduction, full S5 invariance, the Baez-Christensen sign law, admissibility vanishing, spin-0 collapse, bounds, and exact spin-1/2 and spin-1 values.
- **`formal_envelope`**: Unconditional on `Simplex4Spins` for `barrettCrane10j_perm`, `barrettCrane10j_eq_6j6j9j`, `barrettCrane10j_eq_sign_mul_unsigned`, `barrettCrane10j_zero_vertex4`, and `abs_barrettCrane10j_le`; sign and vanishing theorems apply if their parity or admissibility hypotheses hold.
- **`proof_engine`**: Pentagon-orthogonality reduction via `wigner6j_biedenharn_elliott_dlmf`, `wigner6j_orthogonality_right`, and `wigner9j_sq_swap_col23`, plus transposition induction on finite permutations.
- **`limits`**: Covers single-simplex Riemannian `Spin(4)` amplitudes defined by the signed 15j sum of squares; equality with Barrett's `SU(2)^5` Haar integral is not proved in Lean, and Lorentzian `SL(2,C)` amplitudes, multi-simplex partition functions, large-spin Regge asymptotics, and quantum-deformed groups are omitted.

## 8. Chronicle Milestone Draft (`chronicle/milestones.json`)

Validated against `chronicle_build.validate_chronicle_source` (`OK`). Draft `metrics` below assume `gemini/su2-6j-symbols` (`+1` whole headline, `+4` dossiers) lands immediately prior; at merge time, update `date_utc`, `commits.physproof`, `commits.physproof_live`, `worker_rev`, `metrics`, `deltas`, and replace placeholder `"PP-0000"` in `pp_tags` with the `PP-XXXX` tag claimed via `physproof-coord claim-pp`.

```json
{
  "id": "barrett-crane-10j-amplitude",
  "short_label": "Barrett-Crane 10j vertex amplitude",
  "date_utc": "2026-12-27T00:25:00Z",
  "title": "Riemannian Barrett-Crane 10j vertex amplitude: S5 invariance, 6j-6j-9j reduction, and exact spin evaluations",
  "summary": "Two new Lean modules construct the SU(2) 15j symbol of the first kind and define the Riemannian Barrett-Crane 10j vertex amplitude on a 4-simplex by the signed 5-intertwiner 15j sum of squares directly from the repository's Wigner 6j library, retiring the placeholder axiom BarrettCraneAmplitudeHolds.placeholder. Equality of this sum-of-squares definition with Barrett's SU(2)^5 Haar integral is not proved in Lean (only checked numerically externally). The helper module proves Clebsch-Gordan swap symmetry via Schur's lemma, Racah's back-coupling sum rule, and the Wigner 9j symbol with its transpose, column-swap, and spin-0 collapse identities. The main module proves the Baez-Christensen sign law, derives exact equality with the reduced 6j-6j-9j contraction form via the Biedenharn-Elliott pentagon and orthogonality identities, and establishes invariance under the full 120-element 4-simplex permutation group S5. It also proves tetrahedral admissibility vanishing (if an incident tetrahedron fails triangle admissibility or has odd doubled-spin sum), spin-0 vertex collapse to a signed squared 6j symbol, degree-8 upper bounds, and exact rational evaluations including 1 for all spin-0, (-1)^n/(n+1)^3 for the 5-cycle family, 1/36 for degenerate spin-1/2 and spin-1 simplices, and 7/18 for the all-spin-1/2 4-simplex. Equality with Barrett's SU(2)^5 integral in Lean, Lorentzian SL(2,C) amplitudes, large-spin Regge asymptotics, and multi-simplex partition functions are not covered.",
  "commits": {
    "physproof": "d253bdb72a8b4279f6f6d2491ff667688378be62",
    "physproof_system": "c6d328975abadedabcbec203c563f55ad07be1d2",
    "physproof_live": "990107ae387d6f61ee97d7ab8094073b163454ae"
  },
  "toolchain": "leanprover/lean4:v4.37.0",
  "worker_rev": "0.19.81",
  "audit_verdict": {
    "status": "PASS",
    "lean_audit": "Both modules build on stock Lean v4.37.0 with 0 errors across all 11 root linters (including partialDomainJunk and unusedPhysicsHyp), 0 warnings on BarrettCrane10j.lean, 0 global or scoped simp/instance additions, and 0 bumped universes. An independent blind reviewer audited both modules against Barrett & Crane (1998), Barrett (1998), Christensen & Egan (2002), Baez & Christensen (2002), and DLMF §§34.3-34.7, returning VERIFIED_PASS with 0 critical, 0 major, and 3 minor findings (all resolved or explicitly documented before handover). No person outside the project has reviewed the statements.",
    "escape_hatches": 0,
    "print_axioms": "All 55 public declarations across BarrettCraneRecoupling and BarrettCrane10j depend only on subsets of propext, Classical.choice, and Quot.sound, with zero project axioms and zero sorry."
  },
  "metrics": {
    "dual_b3_e3": 2,
    "b3_edges": 19,
    "e3_modules": 33,
    "e3_witnesses": 659,
    "whole_headlines": 143,
    "deep_dossiers": 1922,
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
    "deep_dossiers": 2,
    "live_axioms": -1,
    "vendored_axioms": 0,
    "native_decide": 0,
    "unused_physics_hyp": 0,
    "val_404_dois": 0,
    "wasm_proofs": 0
  },
  "touched_modules": {
    "added": [
      "PhysProof.Foundations.Pregeometry.BarrettCraneRecoupling",
      "PhysProof.Foundations.Pregeometry.BarrettCrane10j"
    ],
    "b3_promoted": [],
    "e3_promoted": [],
    "dual_b3_e3": [],
    "refactored_or_repaired": [
      "PhysProof.Foundations.Pregeometry.SpinfoamModel"
    ],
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
      "id": "bc10j-15j-no-m-alternation",
      "title": "Eliminated spurious alternating phase in SU(2) 15j m-sum via 120-element S5 oracle",
      "module": "PhysProof.Foundations.Pregeometry.BarrettCrane10j",
      "severity": "major",
      "caught_before_merge": true,
      "rejected_shortcut": "Inserting an unverified (-1)^(m/2) factor inside the 15j sum over m, which violates S5 vertex-permutation invariance and disagrees with Christensen-Egan (2002) and the SU(2)^5 Haar integral.",
      "kernel_fix": "Verified that the five Kauffman-Lins theta denominators and single ladder twist contribute 5 + 1 = 6 = 0 (mod 2) parity shifts in m, cancelling the m-alternation identically, and proved full S5 invariance in Lean."
    },
    {
      "id": "bc10j-sharpen-bounds",
      "title": "Cancelled redundant factor in abs_su2_15j_le and tightened abs_barrettCrane10j_le to degree 8",
      "module": "PhysProof.Foundations.Pregeometry.BarrettCrane10j",
      "severity": "minor",
      "caught_before_merge": true,
      "rejected_shortcut": "Leaving ((l 0 : ℝ) + 1) on both sides of abs_su2_15j_le and dropping ((l1+1)(l2+1)(l3+1)(l4+1)) before squaring in abs_barrettCrane10j_le, producing a loose O(n^12) bound.",
      "kernel_fix": "Cancelled ((l 0 : ℝ) + 1) in abs_su2_15j_le and kept the four intertwiner dimensions inside the square with clebschGordanRange_card, tightening abs_barrettCrane10j_le to degree 8."
    }
  ],
  "links": [],
  "feed": {
    "tag": "PHYSICS",
    "title": "A four-dimensional quantum simplex weight keeps all 120 symmetries.",
    "text": "Defined by the signed 15j sum of squares, this Riemannian Barrett-Crane 10j weight is unchanged by any corner relabeling and obeys an exact sign rule. Equality with Barrett's SU(2)^5 integral, Lorentzian models, and large-spin limits are not proved."
  }
}
```
