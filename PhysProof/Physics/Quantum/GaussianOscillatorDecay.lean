import PhysProof.Physics.CondensedMatter.GappedFreeFermionAreaLaw

/-! Gaussian Oscillator Decay — Exponential off-diagonal decay of `V^(±1/2)` and block-product off-diagonal identity for finite-site gapped local real symmetric harmonic couplings (no bosonic area law or continuum QFT yet). -/

noncomputable section

open scoped BigOperators Matrix
open PhysProof.Physics.CondensedMatter.GappedFreeFermionAreaLaw

namespace PhysProof.Physics.Quantum.GaussianOscillatorDecay

universe u

def gaussianPosCov {ι : Type u} [Fintype ι] [DecidableEq ι]
    (V : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  (1 / 2 : ℝ) • cfc (fun t : ℝ => (Real.sqrt t)⁻¹) V

def gaussianMomCov {ι : Type u} [Fintype ι] [DecidableEq ι]
    (V : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  (1 / 2 : ℝ) • cfc Real.sqrt V

def blockDiag {ι : Type u} (M : Matrix ι ι ℝ) (A : Finset ι) : Matrix A A ℝ :=
  M.submatrix Subtype.val Subtype.val

def blockOffDiag {ι : Type u} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) (A : Finset ι) : Matrix A (Aᶜ : Finset ι) ℝ :=
  M.submatrix Subtype.val Subtype.val

def chain3Coupling : Matrix (Fin 3) (Fin 3) ℝ :=
  !![3, -1, 0; -1, 3, -1; 0, -1, 3]

def nonlocalCoupling (L : ℕ) : Matrix (Fin (L + 2)) (Fin (L + 2)) ℝ :=
  Matrix.of fun i j =>
    if i = j then 2
    else if (i = 0 ∧ j = Fin.last (L + 1)) ∨ (i = Fin.last (L + 1) ∧ j = 0) then -1
    else 0

def threeSiteLaplacian (ε : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1 + ε, -1, 0; -1, 2 + ε, -1; 0, -1, 1 + ε]

theorem gaussian_oscillator_sqrt_invSqrt_exp_decay
    {ι : Type u} [Fintype ι] [DecidableEq ι]
    (dm : SiteMetric ι) (V : Matrix ι ι ℝ) (hV : V.IsHermitian)
    (g M R : ℝ)
    (hg : 0 < g) (hgM : g ≤ M) (hR : 0 < R)
    (hlow : ∀ k : ι, g ≤ hV.eigenvalues k)
    (hhigh : ∀ k : ι, hV.eigenvalues k ≤ M)
    (hrange : ∀ i j : ι, R < dm.dist i j → V i j = 0) :
    let X := gaussianPosCov V
    let P := gaussianMomCov V
    X.PosDef ∧
    P.PosDef ∧
    (4 : ℝ) • (P * P) = V ∧
    X * P = (1 / 4 : ℝ) • (1 : Matrix ι ι ℝ) ∧
    P * X = (1 / 4 : ℝ) • (1 : Matrix ι ι ℝ) ∧
    (0 ≤ 1 - g / M ∧ 1 - g / M < 1) ∧
    (∀ A : Finset ι,
      (blockDiag X A).PosDef ∧
      (blockDiag P A).PosDef ∧
      blockDiag X A * blockDiag P A - (1 / 4 : ℝ) • (1 : Matrix A A ℝ) =
        -(blockOffDiag X A * (blockOffDiag P A)ᵀ)) ∧
    (∀ i j : ι,
      |X i j| ≤ (Real.sqrt (1 / g) / 2) * (1 - g / M) ^ (dm.dist i j / R) ∧
      |P i j| ≤ (Real.sqrt M / 2) * (1 - g / M) ^ (dm.dist i j / R)) := by
  sorry

theorem gaussian_oscillator_decay_witnesses_and_controls :
    (∃ hV : chain3Coupling.IsHermitian,
      (∀ k : Fin 3, (1 : ℝ) ≤ hV.eigenvalues k ∧ hV.eigenvalues k ≤ 5) ∧
      (∀ i j : Fin 3, (1 : ℝ) < (chainDist 3).dist i j → chain3Coupling i j = 0)) ∧
    (let X₃ := gaussianPosCov chain3Coupling
     let P₃ := gaussianMomCov chain3Coupling
     let A₀ : Finset (Fin 3) := {0}
     let a₀ : A₀ := ⟨0, Finset.mem_singleton_self 0⟩
     0 < X₃ 0 2 ∧ X₃ 0 2 < X₃ 0 1 ∧ X₃ 0 1 < X₃ 0 0 ∧
     P₃ 0 2 < 0 ∧ |P₃ 0 2| < |P₃ 0 1| ∧ |P₃ 0 1| < |P₃ 0 0| ∧
     (1 / 4 : ℝ) < (blockDiag X₃ A₀ * blockDiag P₃ A₀) a₀ a₀) ∧
    (∀ L : ℕ, ∃ hV : (nonlocalCoupling L).IsHermitian,
      (∀ k : Fin (L + 2), (1 : ℝ) ≤ hV.eigenvalues k ∧ hV.eigenvalues k ≤ 3) ∧
      (1 / 10 : ℝ) ≤ |gaussianPosCov (nonlocalCoupling L) 0 (Fin.last (L + 1))| ∧
      (1 / 10 : ℝ) ≤ |gaussianMomCov (nonlocalCoupling L) 0 (Fin.last (L + 1))|) ∧
    (¬ ∃ C q : ℝ, 0 ≤ q ∧ q < 1 ∧
      ∀ L : ℕ,
        |gaussianPosCov (nonlocalCoupling L) 0 (Fin.last (L + 1))| ≤
          C * q ^ ((chainDist (L + 2)).dist 0 (Fin.last (L + 1)))) ∧
    (¬ ∃ C q : ℝ, 0 ≤ q ∧ q < 1 ∧
      ∀ L : ℕ,
        |gaussianMomCov (nonlocalCoupling L) 0 (Fin.last (L + 1))| ≤
          C * q ^ ((chainDist (L + 2)).dist 0 (Fin.last (L + 1)))) ∧
    (∃ hV : (threeSiteLaplacian 0).IsHermitian,
      (∀ k : Fin 3, (0 : ℝ) ≤ hV.eigenvalues k ∧ hV.eigenvalues k ≤ 3) ∧
      (∀ i j : Fin 3, (1 : ℝ) < (chainDist 3).dist i j → threeSiteLaplacian 0 i j = 0)) ∧
    (¬ ∃ Y : Matrix (Fin 3) (Fin 3) ℝ,
      Y * gaussianMomCov (threeSiteLaplacian 0) = (1 / 4 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) ∧
    (∀ B : ℝ, ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧
      (∃ hV : (threeSiteLaplacian ε).IsHermitian,
        (∀ k : Fin 3, ε ≤ hV.eigenvalues k ∧ hV.eigenvalues k ≤ 4) ∧
        (∀ i j : Fin 3, (1 : ℝ) < (chainDist 3).dist i j → threeSiteLaplacian ε i j = 0)) ∧
      B < |gaussianPosCov (threeSiteLaplacian ε) 0 2|) := by
  sorry

end PhysProof.Physics.Quantum.GaussianOscillatorDecay
