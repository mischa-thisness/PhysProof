import PhysProof.Physics.QFT.FreeField.FreeScalarWedgeNoDensityMatrix
import PhysProof.Physics.QFT.FreeField.BoundedRegionRelativeEntropy
import PhysProof.QuantumInfo.VonNeumann

/-! Double-Cone Unbounded Mode Entropy — Flat 4D massive free scalar finite canonical Gaussian modes inside `O` reach unbounded vacuum entropy; this does not define a full von Neumann entropy of `regionVN m hm O`. -/

namespace PhysProof.Physics.QFT.FreeField.DoubleConeUnboundedModeEntropy

open Filter MeasureTheory Set Topology
open PhysProof.BoseFockSpace PhysProof.FreeScalarLocalAlgebras
open PhysProof.FreeScalarVacuumAlgebraNet
open PhysProof.Physics.QFT.FreeField.FreeScalarWedgeNoDensityMatrix
open PhysProof.Physics.QFT.FreeField.BoundedRegionRelativeEntropy
open scoped BigOperators Matrix ComplexConjugate ENNReal

noncomputable section

def openDoubleCone (x y : MinkowskiSpace) : Set MinkowskiSpace :=
  { z | x 0 < z 0 ∧ lorentzInner (z - x) (z - x) < 0 ∧
        z 0 < y 0 ∧ lorentzInner (y - z) (y - z) < 0 }

def unitOpenDoubleCone : Set MinkowskiSpace :=
  openDoubleCone ![-1, 0, 0, 0] ![1, 0, 0, 0]

def symplecticFormMatrix (N : ℕ) : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ :=
  Matrix.fromBlocks 0 (1 : Matrix (Fin N) (Fin N) ℝ) (-(1 : Matrix (Fin N) (Fin N) ℝ)) 0

def pureModeCovariance (N : ℕ) : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ :=
  (1 / 2 : ℝ) • (1 : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ)

def modeOneParticle (m : ℝ) (hm : 0 < m) {N : ℕ}
    (qTest pTest : Fin N → SchwartzSpace4) :
    Fin N ⊕ Fin N → OneParticleSpace m hm
  | Sum.inl k => massShellRestriction m hm (qTest k)
  | Sum.inr k => massShellRestriction m hm (pTest k)

def modeLinearComb (m : ℝ) (hm : 0 < m) {N : ℕ}
    (qTest pTest : Fin N → SchwartzSpace4) (ξ : Fin N ⊕ Fin N → ℝ) :
    OneParticleSpace m hm :=
  ∑ a : Fin N ⊕ Fin N, (ξ a : ℂ) • modeOneParticle m hm qTest pTest a

def modeWeylOp (m : ℝ) (hm : 0 < m) {N : ℕ}
    (qTest pTest : Fin N → SchwartzSpace4) (ξ : Fin N ⊕ Fin N → ℝ) :
    ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm :=
  ((segalUnitaryGroup (modeLinearComb m hm qTest pTest ξ)).U 1).toClm

def standardModeVec (N : ℕ) (ξ : Fin N ⊕ Fin N → ℝ) : EuclideanSpace ℂ (Fin N) :=
  ∑ k : Fin N,
    (((ξ (Sum.inl k) : ℂ) + Complex.I * (ξ (Sum.inr k) : ℂ)) / (Real.sqrt 2 : ℂ)) •
      EuclideanSpace.single k (1 : ℂ)

def standardModeWeyl (N : ℕ) (ξ : Fin N ⊕ Fin N → ℝ) :
    BoseFockSpace (EuclideanSpace ℂ (Fin N)) →L[ℂ] BoseFockSpace (EuclideanSpace ℂ (Fin N)) :=
  ((segalUnitaryGroup (standardModeVec N ξ)).U 1).toClm

def IsCanonicalModeFamily (m : ℝ) (hm : 0 < m) (O : Set MinkowskiSpace) {N : ℕ}
    (qTest pTest : Fin N → SchwartzSpace4) : Prop :=
  (∀ k : Fin N,
    HasCompactSupport (qTest k : PauliJordan.Position → ℝ) ∧
    HasCompactSupport (pTest k : PauliJordan.Position → ℝ) ∧
    Function.support (qTest k : PauliJordan.Position → ℝ) ⊆ WithLp.ofLp ⁻¹' O ∧
    Function.support (pTest k : PauliJordan.Position → ℝ) ⊆ WithLp.ofLp ⁻¹' O) ∧
  (∀ a b : Fin N ⊕ Fin N,
    (inner ℂ (modeOneParticle m hm qTest pTest a)
      (modeOneParticle m hm qTest pTest b)).im =
      (1 / 2 : ℝ) * symplecticFormMatrix N a b)

def PairwiseSpacelikeModeSupports {N : ℕ}
    (qTest pTest : Fin N → SchwartzSpace4) : Prop :=
  ∀ j k : Fin N, j ≠ k →
    ∀ x ∈ Function.support (qTest j : PauliJordan.Position → ℝ) ∪
          Function.support (pTest j : PauliJordan.Position → ℝ),
    ∀ y ∈ Function.support (qTest k : PauliJordan.Position → ℝ) ∪
          Function.support (pTest k : PauliJordan.Position → ℝ),
      0 < lorentzInner (WithLp.ofLp x - WithLp.ofLp y) (WithLp.ofLp x - WithLp.ofLp y)

def vacuumCovarianceMatrix (m : ℝ) (hm : 0 < m) {N : ℕ}
    (qTest pTest : Fin N → SchwartzSpace4) :
    Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ :=
  Matrix.of fun a b =>
    (inner ℂ (modeOneParticle m hm qTest pTest a)
      (modeOneParticle m hm qTest pTest b)).re

def symmetrizedComplexCov {N : ℕ}
    (V : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ) :
    HermitianMat (Fin N ⊕ Fin N) ℂ :=
  ⟨((1 / 2 : ℝ) • (V + Vᵀ)).map Complex.ofReal, by
    ext a b
    simp only [Matrix.conjTranspose_apply, Matrix.map_apply, Matrix.smul_apply,
      Matrix.add_apply, Matrix.transpose_apply, smul_eq_mul, Complex.star_def,
      Complex.conj_ofReal]
    rw [add_comm]⟩

def symplecticMatrix {N : ℕ}
    (V : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ) :
    HermitianMat (Fin N ⊕ Fin N) ℂ :=
  let S : HermitianMat (Fin N ⊕ Fin N) ℂ := (symmetrizedComplexCov V).cfc Real.sqrt
  let iJ : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℂ :=
    Complex.I • (symplecticFormMatrix N).map Complex.ofReal
  ⟨S.mat * iJ * S.mat, by
    have hiJ : iJᴴ = iJ := by
      ext a b
      simp only [iJ, Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.map_apply,
        smul_eq_mul, star_mul', Complex.star_def, Complex.conj_I, Complex.conj_ofReal]
      cases a <;> cases b <;>
        simp [symplecticFormMatrix, Matrix.fromBlocks, Matrix.one_apply, eq_comm]
    change (S.mat * iJ * S.mat)ᴴ = S.mat * iJ * S.mat
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, S.H.eq, hiJ, Matrix.mul_assoc]⟩

def bosonicModeEntropy (ν : ℝ) : ℝ :=
  if ν ≤ 1 / 2 then 0
  else (ν + 1 / 2) * Real.log (ν + 1 / 2) - (ν - 1 / 2) * Real.log (ν - 1 / 2)

def gaussianModeEntropy {N : ℕ}
    (V : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ a : Fin N ⊕ Fin N,
    bosonicModeEntropy |(symplecticMatrix V).H.eigenvalues a|

theorem doubleCone_vacuum_finiteMode_entropy_unbounded
    (m : ℝ) (hm : 0 < m) (x y : MinkowskiSpace)
    (hO : (openDoubleCone x y).Nonempty) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ B : ℝ,
      ∃ (N : ℕ) (qTest pTest : Fin N → SchwartzSpace4)
        (S : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ)
        (ρ : DensityOperatorOn (BoseFockSpace (EuclideanSpace ℂ (Fin N))))
        (e : HilbertBasis (Fin N → ℕ) ℂ (BoseFockSpace (EuclideanSpace ℂ (Fin N))))
        (p : (Fin N → ℕ) → ℝ),
        0 < N ∧
        IsCanonicalModeFamily m hm (openDoubleCone x y) qTest pTest ∧
        PairwiseSpacelikeModeSupports qTest pTest ∧
        (∀ a b : Fin N ⊕ Fin N,
          |vacuumCovarianceMatrix m hm qTest pTest a b| ≤ C) ∧
        (∀ ξ : Fin N ⊕ Fin N → ℝ,
          modeWeylOp m hm qTest pTest ξ ∈ regionAlgebra m hm (openDoubleCone x y) ∧
          modeWeylOp m hm qTest pTest ξ ∈ regionVN m hm (openDoubleCone x y)) ∧
        Sᵀ * symplecticFormMatrix N * S = symplecticFormMatrix N ∧
        (∀ n : Fin N → ℕ, 0 ≤ p n) ∧
        HasSum p 1 ∧
        (∀ n : Fin N → ℕ, ρ.op (e n) = (p n : ℂ) • e n) ∧
        (∀ ξ : Fin N ⊕ Fin N → ℝ,
          operatorTrace (ρ.op * standardModeWeyl N ξ) =
            inner ℂ (vacuum (OneParticleSpace m hm))
              (modeWeylOp m hm qTest pTest (S.mulVec ξ)
                (vacuum (OneParticleSpace m hm)))) ∧
        Summable (fun n : Fin N → ℕ => Real.negMulLog (p n)) ∧
        (∑' n : Fin N → ℕ, Real.negMulLog (p n)) =
          gaussianModeEntropy (vacuumCovarianceMatrix m hm qTest pTest) ∧
        B < gaussianModeEntropy (vacuumCovarianceMatrix m hm qTest pTest) := by
  sorry

theorem doubleCone_mode_entropy_witness_and_controls :
    ((0 : MinkowskiSpace) ∈ unitOpenDoubleCone) ∧
    (∃ (qTest pTest : Fin 1 → SchwartzSpace4)
      (S : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ)
      (ρ : DensityOperatorOn (BoseFockSpace (EuclideanSpace ℂ (Fin 1))))
      (e : HilbertBasis (Fin 1 → ℕ) ℂ (BoseFockSpace (EuclideanSpace ℂ (Fin 1))))
      (p : (Fin 1 → ℕ) → ℝ)
      (ν : ℝ),
      IsCanonicalModeFamily 1 one_pos unitOpenDoubleCone qTest pTest ∧
      (∀ ξ : Fin 1 ⊕ Fin 1 → ℝ,
        modeWeylOp 1 one_pos qTest pTest ξ ∈ regionAlgebra 1 one_pos unitOpenDoubleCone ∧
        modeWeylOp 1 one_pos qTest pTest ξ ∈ regionVN 1 one_pos unitOpenDoubleCone) ∧
      Sᵀ * symplecticFormMatrix 1 * S = symplecticFormMatrix 1 ∧
      (∀ n : Fin 1 → ℕ, 0 ≤ p n) ∧
      HasSum p 1 ∧
      (∀ n : Fin 1 → ℕ, ρ.op (e n) = (p n : ℂ) • e n) ∧
      (∀ ξ : Fin 1 ⊕ Fin 1 → ℝ,
        operatorTrace (ρ.op * standardModeWeyl 1 ξ) =
          inner ℂ (vacuum (OneParticleSpace 1 one_pos))
            (modeWeylOp 1 one_pos qTest pTest (S.mulVec ξ)
              (vacuum (OneParticleSpace 1 one_pos)))) ∧
      (1 / 2 : ℝ) < ν ∧
      0 < bosonicModeEntropy ν ∧
      gaussianModeEntropy (vacuumCovarianceMatrix 1 one_pos qTest pTest) =
        bosonicModeEntropy ν ∧
      (∑' n : Fin 1 → ℕ, Real.negMulLog (p n)) = bosonicModeEntropy ν) ∧
    (bosonicModeEntropy (1 / 2) = 0 ∧
      ∀ N : ℕ, gaussianModeEntropy (pureModeCovariance N) = 0) ∧
    (∀ (N : ℕ) (C : ℝ),
      ∀ V : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ,
        (∀ a b : Fin N ⊕ Fin N, |V a b| ≤ C) →
        gaussianModeEntropy V ≤ (N : ℝ) * bosonicModeEntropy (2 * (N : ℝ) * C)) := by
  sorry

end

end PhysProof.Physics.QFT.FreeField.DoubleConeUnboundedModeEntropy
