import PhysProof.Physics.Quantum.GaussianOscillatorDecay

/-! 1D Harmonic Lattice Area Law — Uniform N- and |A|-independent area law for the Williamson symplectic entropy of finite 1D gapped local harmonic lattices (no Fock-state bridge, d >= 2, or interacting/continuum QFT yet). -/

noncomputable section

open scoped BigOperators Matrix
open PhysProof.Physics.CondensedMatter.GappedFreeFermionAreaLaw
open PhysProof.Physics.Quantum.GaussianOscillatorDecay

namespace PhysProof.Physics.Quantum.HarmonicLatticeAreaLaw1D

universe u

def bosonicModeEntropy (ν : ℝ) : ℝ :=
  (ν + 1 / 2) * Real.log (ν + 1 / 2) - (ν - 1 / 2) * Real.log (ν - 1 / 2)

def posCovBlockSqrt {ι : Type u} [Fintype ι] [DecidableEq ι]
    (V : Matrix ι ι ℝ) (A : Finset ι) : Matrix A A ℝ :=
  cfc Real.sqrt (blockDiag (gaussianPosCov V) A)

def symplecticSqBlock {ι : Type u} [Fintype ι] [DecidableEq ι]
    (V : Matrix ι ι ℝ) (A : Finset ι) : Matrix A A ℝ :=
  let S := posCovBlockSqrt V A
  S * blockDiag (gaussianMomCov V) A * S

def symplecticEigenvalue {ι : Type u} [Fintype ι] [DecidableEq ι]
    {K : Matrix ι ι ℝ} (hK : K.IsHermitian) (k : ι) : ℝ :=
  Real.sqrt (hK.eigenvalues k)

def gaussianGroundEntropy {ι : Type u} [Fintype ι] [DecidableEq ι]
    (V : Matrix ι ι ℝ) (A : Finset ι) : ℝ :=
  Matrix.trace (cfc (fun μ : ℝ => bosonicModeEntropy (Real.sqrt μ)) (symplecticSqBlock V A))

def harmonicDecayFactor (g M R : ℝ) : ℝ :=
  (1 - g / M) ^ (1 / R)

def harmonicAreaLawConst1D (g M R : ℝ) : ℝ :=
  let r := harmonicDecayFactor g M R
  Real.sqrt (M / g) * Real.sqrt (Real.sqrt (M / g)) * (2 * r * (1 + r) / (1 - r) ^ 2)

def chainInterval (N a b : ℕ) : Finset (Fin N) :=
  Finset.univ.filter fun i : Fin N => a ≤ i.val ∧ i.val < b

def gappedChainCoupling (N : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j =>
    if i = j then 3
    else if (chainDist N).dist i j = 1 then -1
    else 0

def nonlocalPairCoupling (L : ℕ) : Matrix (Fin (2 * L)) (Fin (2 * L)) ℝ :=
  Matrix.of fun i j =>
    if i = j then 2
    else if i.val + L = j.val ∨ j.val + L = i.val then -1
    else 0

theorem gaussianGroundEntropy_symplectic_and_cut_bound
    {ι : Type u} [Fintype ι] [DecidableEq ι]
    (V : Matrix ι ι ℝ) (hV : V.IsHermitian)
    (g M : ℝ) (hg : 0 < g) (hgM : g ≤ M)
    (hlow : ∀ k : ι, g ≤ hV.eigenvalues k)
    (hhigh : ∀ k : ι, hV.eigenvalues k ≤ M)
    (A : Finset ι) :
    let X := gaussianPosCov V
    let P := gaussianMomCov V
    let X_A := blockDiag X A
    let P_A := blockDiag P A
    let S_A := posCovBlockSqrt V A
    let K_A := symplecticSqBlock V A
    ∃ hK : K_A.IsHermitian,
      K_A.PosDef ∧
      S_A * S_A = X_A ∧
      S_A * K_A = X_A * P_A * S_A ∧
      (∃ W_q W_p : Matrix A A ℝ,
        W_qᵀ * W_p = 1 ∧
        W_qᵀ * X_A * W_q = Matrix.diagonal (symplecticEigenvalue hK) ∧
        W_pᵀ * P_A * W_p = Matrix.diagonal (symplecticEigenvalue hK)) ∧
      (∀ k : A,
        (1 / 4 : ℝ) ≤ hK.eigenvalues k ∧
        hK.eigenvalues k ≤ (1 / 4 : ℝ) * Real.sqrt (M / g) ∧
        (1 / 2 : ℝ) ≤ symplecticEigenvalue hK k ∧
        (symplecticEigenvalue hK k) ^ 2 = hK.eigenvalues k ∧
        0 ≤ bosonicModeEntropy (symplecticEigenvalue hK k) ∧
        Real.log (symplecticEigenvalue hK k + 1 / 2) ≤
          bosonicModeEntropy (symplecticEigenvalue hK k) ∧
        bosonicModeEntropy (symplecticEigenvalue hK k) ≤
          2 * Real.sqrt (hK.eigenvalues k - 1 / 4)) ∧
      gaussianGroundEntropy V A =
        ∑ k : A, bosonicModeEntropy (symplecticEigenvalue hK k) ∧
      0 ≤ gaussianGroundEntropy V A ∧
      (gaussianGroundEntropy V A = 0 ↔ blockOffDiag V A = 0) ∧
      gaussianGroundEntropy V A ≤
        2 * Real.sqrt M * Real.sqrt (Real.sqrt (M / g)) *
          ∑ x ∈ A, ∑ y ∈ Aᶜ, |X x y| := by
  sorry

theorem harmonic_lattice_1d_area_law
    (g M R : ℝ) (hg : 0 < g) (hgM : g ≤ M) (hR : 0 < R) :
    0 ≤ harmonicAreaLawConst1D g M R ∧
    (g < M → 0 < harmonicAreaLawConst1D g M R) ∧
    (g = M → harmonicAreaLawConst1D g M R = 0) ∧
    ∀ (N : ℕ) (V : Matrix (Fin N) (Fin N) ℝ) (hV : V.IsHermitian),
      (∀ k : Fin N, g ≤ hV.eigenvalues k) →
      (∀ k : Fin N, hV.eigenvalues k ≤ M) →
      (∀ i j : Fin N, R < (chainDist N).dist i j → V i j = 0) →
      (∀ A : Finset (Fin N),
        gaussianGroundEntropy V A ≤
          harmonicAreaLawConst1D g M R * ((innerBoundary (chainAdj N) A).card : ℝ)) ∧
      (∀ a b : ℕ,
        (innerBoundary (chainAdj N) (chainInterval N a b)).card ≤ 2 ∧
        gaussianGroundEntropy V (chainInterval N a b) ≤ 2 * harmonicAreaLawConst1D g M R) := by
  sorry

theorem harmonic_lattice_1d_area_law_witnesses_and_controls :
    (∀ N : ℕ, 2 ≤ N →
      (∃ hV : (gappedChainCoupling N).IsHermitian,
        (∀ k : Fin N, (1 : ℝ) ≤ hV.eigenvalues k ∧ hV.eigenvalues k ≤ 5) ∧
        (∀ i j : Fin N, (1 : ℝ) < (chainDist N).dist i j → gappedChainCoupling N i j = 0)) ∧
      (∀ a b : ℕ, a < b → b ≤ N → (0 < a ∨ b < N) →
        0 < gaussianGroundEntropy (gappedChainCoupling N) (chainInterval N a b) ∧
        gaussianGroundEntropy (gappedChainCoupling N) (chainInterval N a b) ≤
          2 * harmonicAreaLawConst1D 1 5 1)) ∧
    ((1 / 200 : ℝ) < gaussianGroundEntropy (gappedChainCoupling 2) (chainInterval 2 0 1) ∧
      gappedChainCoupling 3 = chain3Coupling) ∧
    (∀ (N : ℕ) (ω : ℝ), 0 < ω →
      (∃ hV : ((ω ^ 2 : ℝ) • (1 : Matrix (Fin N) (Fin N) ℝ)).IsHermitian,
        (∀ k : Fin N, ω ^ 2 ≤ hV.eigenvalues k ∧ hV.eigenvalues k ≤ ω ^ 2) ∧
        (∀ i j : Fin N, (1 : ℝ) < (chainDist N).dist i j →
          ((ω ^ 2 : ℝ) • (1 : Matrix (Fin N) (Fin N) ℝ)) i j = 0)) ∧
      (∀ A : Finset (Fin N),
        gaussianGroundEntropy ((ω ^ 2 : ℝ) • (1 : Matrix (Fin N) (Fin N) ℝ)) A = 0) ∧
      harmonicAreaLawConst1D (ω ^ 2) (ω ^ 2) 1 = 0) ∧
    (∀ L : ℕ, 1 ≤ L →
      (∃ hV : (nonlocalPairCoupling L).IsHermitian,
        ∀ k : Fin (2 * L), (1 : ℝ) ≤ hV.eigenvalues k ∧ hV.eigenvalues k ≤ 3) ∧
      (innerBoundary (chainAdj (2 * L)) (chainInterval (2 * L) 0 L)).card = 1 ∧
      (L : ℝ) / 100 ≤
        gaussianGroundEntropy (nonlocalPairCoupling L) (chainInterval (2 * L) 0 L)) ∧
    (¬ ∃ C : ℝ, ∀ (N : ℕ) (V : Matrix (Fin N) (Fin N) ℝ) (hV : V.IsHermitian),
      (∀ k : Fin N, (1 : ℝ) ≤ hV.eigenvalues k) →
      (∀ k : Fin N, hV.eigenvalues k ≤ 3) →
      ∀ a b : ℕ, gaussianGroundEntropy V (chainInterval N a b) ≤ C) ∧
    (∀ B : ℝ, ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧
      (∃ hV : (threeSiteLaplacian ε).IsHermitian,
        (∀ k : Fin 3, ε ≤ hV.eigenvalues k ∧ hV.eigenvalues k ≤ 4) ∧
        (∀ i j : Fin 3, (1 : ℝ) < (chainDist 3).dist i j → threeSiteLaplacian ε i j = 0)) ∧
      (innerBoundary (chainAdj 3) (chainInterval 3 0 1)).card = 1 ∧
      B < gaussianGroundEntropy (threeSiteLaplacian ε) (chainInterval 3 0 1)) ∧
    (¬ ∃ C : ℝ, ∀ (V : Matrix (Fin 3) (Fin 3) ℝ) (hV : V.IsHermitian),
      (∀ k : Fin 3, (0 : ℝ) < hV.eigenvalues k) →
      (∀ k : Fin 3, hV.eigenvalues k ≤ 4) →
      (∀ i j : Fin 3, (1 : ℝ) < (chainDist 3).dist i j → V i j = 0) →
      ∀ a b : ℕ, gaussianGroundEntropy V (chainInterval 3 a b) ≤ C) := by
  sorry

assert_pure_kernel bosonicModeEntropy
assert_pure_kernel posCovBlockSqrt
assert_pure_kernel symplecticSqBlock
assert_pure_kernel symplecticEigenvalue
assert_pure_kernel gaussianGroundEntropy
assert_pure_kernel harmonicDecayFactor
assert_pure_kernel harmonicAreaLawConst1D
assert_pure_kernel chainInterval
assert_pure_kernel gappedChainCoupling
assert_pure_kernel nonlocalPairCoupling

end PhysProof.Physics.Quantum.HarmonicLatticeAreaLaw1D
