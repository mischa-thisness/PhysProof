import PhysProof.Physics.Quantum.HarmonicLatticeAreaLaw1D

/-! Multi-Dimensional Harmonic Lattice Area Law — Uniform d-dimensional finite-box Williamson symplectic entropy area law (Cramer, Eisert, Plenio, Dreißig 2006; Fock-state bridge and continuum/interacting QFT omitted). -/

noncomputable section

open scoped BigOperators Matrix
open PhysProof.Physics.CondensedMatter.GappedFreeFermionAreaLaw
open PhysProof.Physics.Quantum.GaussianOscillatorDecay
open PhysProof.Physics.Quantum.HarmonicLatticeAreaLaw1D

namespace PhysProof.Physics.Quantum.HarmonicLatticeAreaLawND

def harmonicAreaLawConstND (d : ℕ) (g M R : ℝ) : ℝ :=
  let r := harmonicDecayFactor g M R
  let s := ((1 + r) / (1 - r)) ^ d
  Real.sqrt (M / g) * Real.sqrt (Real.sqrt (M / g)) * (s * (s - 1))

def boxOneEquiv (N : ℕ) : Box ![N] ≃ Fin N where
  toFun x := x 0
  invFun i k := Fin.cases (motive := fun k : Fin 1 => Fin (![N] k)) i (fun j => Fin.elim0 j) k
  left_inv x := by
    funext k
    fin_cases k
    rfl
  right_inv _ := rfl

open Classical in
def gappedBoxCoupling {d : ℕ} (L : Fin d → ℕ) : Matrix (Box L) (Box L) ℝ :=
  Matrix.of fun x y =>
    if x = y then 2 * (d : ℝ) + 1
    else if boxAdj L x y then -1
    else 0

def unitCubeOrigin (d : ℕ) : Box (fun _ : Fin d => 2) :=
  fun _ => ⟨0, Nat.zero_lt_two⟩

def halfBox2D (L : ℕ) : Finset (Box ![2 * L, L]) :=
  Finset.univ.filter fun x : Box ![2 * L, L] => (x 0).val < L

def nonlocalBoxPairCoupling2D (L : ℕ) :
    Matrix (Box ![2 * L, L]) (Box ![2 * L, L]) ℝ :=
  Matrix.of fun x y =>
    if x = y then 2
    else if x 1 = y 1 ∧ ((x 0).val + L = (y 0).val ∨ (y 0).val + L = (x 0).val) then -1
    else 0

open Classical in
def box2x2Laplacian (ε : ℝ) : Matrix (Box ![2, 2]) (Box ![2, 2]) ℝ :=
  Matrix.of fun x y =>
    if x = y then 2 + ε
    else if boxAdj ![2, 2] x y then -1
    else 0

theorem harmonicAreaLawConstND_one_eq_1D (g M R : ℝ) :
    harmonicAreaLawConstND 1 g M R = harmonicAreaLawConst1D g M R := by
  sorry

theorem harmonic_lattice_nd_area_law
    (d : ℕ) (g M R : ℝ) (hg : 0 < g) (hgM : g ≤ M) (hR : 0 < R) :
    0 ≤ harmonicAreaLawConstND d g M R ∧
    (1 ≤ d → g < M → 0 < harmonicAreaLawConstND d g M R) ∧
    (d = 0 ∨ g = M → harmonicAreaLawConstND d g M R = 0) ∧
    ∀ (L : Fin d → ℕ) (V : Matrix (Box L) (Box L) ℝ) (hV : V.IsHermitian),
      (∀ k : Box L, g ≤ hV.eigenvalues k) →
      (∀ k : Box L, hV.eigenvalues k ≤ M) →
      (∀ x y : Box L, R < (boxDist L).dist x y → V x y = 0) →
      ∀ A : Finset (Box L),
        gaussianGroundEntropy V A ≤
          harmonicAreaLawConstND d g M R * ((innerBoundary (boxAdj L) A).card : ℝ) := by
  sorry

theorem harmonic_lattice_nd_recovers_1d :
    (∀ g M R : ℝ, harmonicAreaLawConstND 1 g M R = harmonicAreaLawConst1D g M R) ∧
    (∀ (N : ℕ) (x y : Box ![N]),
      (boxDist ![N]).dist x y = (chainDist N).dist (boxOneEquiv N x) (boxOneEquiv N y)) ∧
    (∀ (N : ℕ) (x y : Box ![N]),
      boxAdj ![N] x y ↔ chainAdj N (boxOneEquiv N x) (boxOneEquiv N y)) ∧
    (∀ (N : ℕ) (A : Finset (Fin N)),
      (innerBoundary (boxAdj ![N]) (A.map (boxOneEquiv N).symm.toEmbedding)).card =
        (innerBoundary (chainAdj N) A).card) ∧
    (∀ (N : ℕ) (V : Matrix (Fin N) (Fin N) ℝ) (A : Finset (Fin N)),
      gaussianGroundEntropy (V.submatrix (boxOneEquiv N) (boxOneEquiv N))
        (A.map (boxOneEquiv N).symm.toEmbedding) = gaussianGroundEntropy V A) ∧
    (∀ N : ℕ,
      (gappedChainCoupling N).submatrix (boxOneEquiv N) (boxOneEquiv N) =
        gappedBoxCoupling ![N]) ∧
    (∀ (g M R : ℝ), 0 < g → g ≤ M → 0 < R →
      ∀ (N : ℕ) (V : Matrix (Fin N) (Fin N) ℝ) (hV : V.IsHermitian),
        (∀ k : Fin N, g ≤ hV.eigenvalues k) →
        (∀ k : Fin N, hV.eigenvalues k ≤ M) →
        (∀ i j : Fin N, R < (chainDist N).dist i j → V i j = 0) →
        ∀ A : Finset (Fin N),
          gaussianGroundEntropy V A ≤
            harmonicAreaLawConstND 1 g M R * ((innerBoundary (chainAdj N) A).card : ℝ)) := by
  sorry

theorem harmonic_lattice_nd_area_law_witnesses_and_controls :
    (∀ d : ℕ, 1 ≤ d →
      (∀ L : Fin d → ℕ,
        (∃ hV : (gappedBoxCoupling L).IsHermitian,
          (∀ k : Box L, (1 : ℝ) ≤ hV.eigenvalues k ∧ hV.eigenvalues k ≤ 4 * (d : ℝ) + 1) ∧
          (∀ x y : Box L, (1 : ℝ) < (boxDist L).dist x y → gappedBoxCoupling L x y = 0)) ∧
        (∀ A : Finset (Box L),
          (innerBoundary (boxAdj L) A).Nonempty →
          0 < gaussianGroundEntropy (gappedBoxCoupling L) A ∧
          gaussianGroundEntropy (gappedBoxCoupling L) A ≤
            harmonicAreaLawConstND d 1 (4 * (d : ℝ) + 1) 1 *
              ((innerBoundary (boxAdj L) A).card : ℝ))) ∧
      (innerBoundary (boxAdj (fun _ : Fin d => 2))
        ({unitCubeOrigin d} : Finset (Box (fun _ : Fin d => 2)))).card = 1 ∧
      0 < gaussianGroundEntropy (gappedBoxCoupling (fun _ : Fin d => 2)) {unitCubeOrigin d} ∧
      gaussianGroundEntropy (gappedBoxCoupling (fun _ : Fin d => 2)) {unitCubeOrigin d} ≤
        harmonicAreaLawConstND d 1 (4 * (d : ℝ) + 1) 1) ∧
    ((∃ hV : (gappedBoxCoupling ![2, 2]).IsHermitian,
        (∀ k : Box ![2, 2], (1 : ℝ) ≤ hV.eigenvalues k ∧ hV.eigenvalues k ≤ 9) ∧
        (∀ x y : Box ![2, 2], (1 : ℝ) < (boxDist ![2, 2]).dist x y →
          gappedBoxCoupling ![2, 2] x y = 0)) ∧
      (innerBoundary (boxAdj ![2, 2]) ({origin2x2} : Finset (Box ![2, 2]))).card = 1 ∧
      (1 / 200 : ℝ) < gaussianGroundEntropy (gappedBoxCoupling ![2, 2]) {origin2x2} ∧
      gaussianGroundEntropy (gappedBoxCoupling ![2, 2]) {origin2x2} ≤
        harmonicAreaLawConstND 2 1 9 1) ∧
    (∀ (d : ℕ) (L : Fin d → ℕ) (ω : ℝ), 0 < ω →
      (∃ hV : ((ω ^ 2 : ℝ) • (1 : Matrix (Box L) (Box L) ℝ)).IsHermitian,
        (∀ k : Box L, ω ^ 2 ≤ hV.eigenvalues k ∧ hV.eigenvalues k ≤ ω ^ 2) ∧
        (∀ x y : Box L, (1 : ℝ) < (boxDist L).dist x y →
          ((ω ^ 2 : ℝ) • (1 : Matrix (Box L) (Box L) ℝ)) x y = 0)) ∧
      (∀ A : Finset (Box L),
        gaussianGroundEntropy ((ω ^ 2 : ℝ) • (1 : Matrix (Box L) (Box L) ℝ)) A = 0) ∧
      harmonicAreaLawConstND d (ω ^ 2) (ω ^ 2) 1 = 0) ∧
    (∀ L : ℕ,
      (∃ hV : (nonlocalBoxPairCoupling2D L).IsHermitian,
        ∀ k : Box ![2 * L, L], (1 : ℝ) ≤ hV.eigenvalues k ∧ hV.eigenvalues k ≤ 3) ∧
      (innerBoundary (boxAdj ![2 * L, L]) (halfBox2D L)).card = L ∧
      (L : ℝ) ^ 2 / 100 ≤
        gaussianGroundEntropy (nonlocalBoxPairCoupling2D L) (halfBox2D L)) ∧
    (¬ ∃ C : ℝ, ∀ (L : Fin 2 → ℕ) (V : Matrix (Box L) (Box L) ℝ) (hV : V.IsHermitian),
      (∀ k : Box L, (1 : ℝ) ≤ hV.eigenvalues k) →
      (∀ k : Box L, hV.eigenvalues k ≤ 3) →
      ∀ A : Finset (Box L),
        gaussianGroundEntropy V A ≤ C * ((innerBoundary (boxAdj L) A).card : ℝ)) ∧
    (∀ B : ℝ, ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧
      (∃ hV : (box2x2Laplacian ε).IsHermitian,
        (∀ k : Box ![2, 2], ε ≤ hV.eigenvalues k ∧ hV.eigenvalues k ≤ 5) ∧
        (∀ x y : Box ![2, 2], (1 : ℝ) < (boxDist ![2, 2]).dist x y →
          box2x2Laplacian ε x y = 0)) ∧
      (innerBoundary (boxAdj ![2, 2]) ({origin2x2} : Finset (Box ![2, 2]))).card = 1 ∧
      B < gaussianGroundEntropy (box2x2Laplacian ε) {origin2x2}) ∧
    (¬ ∃ C : ℝ, ∀ (V : Matrix (Box ![2, 2]) (Box ![2, 2]) ℝ) (hV : V.IsHermitian),
      (∀ k : Box ![2, 2], (0 : ℝ) < hV.eigenvalues k) →
      (∀ k : Box ![2, 2], hV.eigenvalues k ≤ 5) →
      (∀ x y : Box ![2, 2], (1 : ℝ) < (boxDist ![2, 2]).dist x y → V x y = 0) →
      ∀ A : Finset (Box ![2, 2]),
        gaussianGroundEntropy V A ≤ C * ((innerBoundary (boxAdj ![2, 2]) A).card : ℝ)) := by
  sorry

assert_pure_kernel harmonicAreaLawConstND
assert_pure_kernel boxOneEquiv
assert_pure_kernel gappedBoxCoupling
assert_pure_kernel unitCubeOrigin
assert_pure_kernel halfBox2D
assert_pure_kernel nonlocalBoxPairCoupling2D
assert_pure_kernel box2x2Laplacian

end PhysProof.Physics.Quantum.HarmonicLatticeAreaLawND
