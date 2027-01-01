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

private theorem bosonicModeEntropy_of_le (ν : ℝ) (hν : ν ≤ 1 / 2) :
    bosonicModeEntropy ν = 0 := by
  unfold bosonicModeEntropy
  exact ite_eq_left hν

private theorem bosonicModeEntropy_of_gt (ν : ℝ) (hν : 1 / 2 < ν) :
    bosonicModeEntropy ν =
      (ν + 1 / 2) * Real.log (ν + 1 / 2) - (ν - 1 / 2) * Real.log (ν - 1 / 2) := by
  unfold bosonicModeEntropy
  exact ite_eq_right (not_le.mpr hν)

private theorem hasDerivAt_bosonicModeEntropy {ν : ℝ} (hν : 1 / 2 < ν) :
    HasDerivAt bosonicModeEntropy (Real.log ((ν + 1 / 2) / (ν - 1 / 2))) ν := by
  have hp : 0 < ν + 1 / 2 := by linarith
  have hm : 0 < ν - 1 / 2 := by linarith
  have h1 : HasDerivAt (fun t : ℝ => (t + 1 / 2) * Real.log (t + 1 / 2))
      (1 * Real.log (ν + 1 / 2) + (ν + 1 / 2) * (1 / (ν + 1 / 2))) ν := by
    have ha : HasDerivAt (fun t : ℝ => t + 1 / 2) 1 ν := (hasDerivAt_id ν).add_const (1 / 2)
    exact ha.mul (ha.log hp.ne')
  have h2 : HasDerivAt (fun t : ℝ => (t - 1 / 2) * Real.log (t - 1 / 2))
      (1 * Real.log (ν - 1 / 2) + (ν - 1 / 2) * (1 / (ν - 1 / 2))) ν := by
    have ha : HasDerivAt (fun t : ℝ => t - 1 / 2) 1 ν := (hasDerivAt_id ν).sub_const (1 / 2)
    exact ha.mul (ha.log hm.ne')
  have hd : HasDerivAt (fun t : ℝ => (t + 1 / 2) * Real.log (t + 1 / 2) -
      (t - 1 / 2) * Real.log (t - 1 / 2))
      (Real.log ((ν + 1 / 2) / (ν - 1 / 2))) ν := by
    refine (h1.sub h2).congr_deriv ?_
    rw [mul_one_div_cancel hp.ne', mul_one_div_cancel hm.ne', Real.log_div hp.ne' hm.ne']
    ring
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hν] with t ht
  exact bosonicModeEntropy_of_gt t ht

private theorem bosonicModeEntropy_strictMonoOn :
    StrictMonoOn bosonicModeEntropy (Set.Ici (1 / 2 : ℝ)) := by
  let g : ℝ → ℝ := fun t =>
    (t + 1 / 2) * Real.log (t + 1 / 2) - (t - 1 / 2) * Real.log (t - 1 / 2)
  have hEq : Set.EqOn bosonicModeEntropy g (Set.Ici (1 / 2 : ℝ)) := by
    intro t ht
    rcases eq_or_lt_of_le (Set.mem_Ici.mp ht) with rfl | hlt
    · simp [bosonicModeEntropy, g]
      norm_num
    · exact bosonicModeEntropy_of_gt t hlt
  have hg_cont : ContinuousOn g (Set.Ici (1 / 2 : ℝ)) := by
    have h1 : ContinuousOn (fun t : ℝ => (t + 1 / 2) * Real.log (t + 1 / 2)) (Set.Ici (1 / 2)) :=
      (continuous_id.add continuous_const).continuousOn.mul
        (Real.continuousOn_log.comp (continuous_id.add continuous_const).continuousOn
          (fun t ht => by
            simp only [Set.mem_Ici] at ht
            exact ne_of_gt (by linarith)))
    have h2 : ContinuousOn (fun t : ℝ => (t - 1 / 2) * Real.log (t - 1 / 2)) (Set.Ici (1 / 2)) := by
      have hmul : Continuous (fun u : ℝ => u * Real.log u) := Real.continuous_mul_log
      exact (hmul.comp (continuous_id.sub continuous_const)).continuousOn
    exact h1.sub h2
  apply strictMonoOn_of_deriv_pos (convex_Ici (1 / 2 : ℝ)) (hg_cont.congr hEq)
  intro t ht
  rw [interior_Ici, Set.mem_Ioi] at ht
  have hd := hasDerivAt_bosonicModeEntropy ht
  rw [hd.deriv]
  apply Real.log_pos
  rw [one_lt_div (by linarith : 0 < t - 1 / 2)]
  linarith

private theorem bosonicModeEntropy_pos_of_gt {ν : ℝ} (hν : 1 / 2 < ν) :
    0 < bosonicModeEntropy ν := by
  have h := bosonicModeEntropy_strictMonoOn (Set.self_mem_Ici) hν.le hν
  rwa [bosonicModeEntropy_of_le (1 / 2) le_rfl] at h

private theorem bosonicModeEntropy_nonneg (ν : ℝ) : 0 ≤ bosonicModeEntropy ν := by
  by_cases hν : ν ≤ 1 / 2
  · rw [bosonicModeEntropy_of_le ν hν]
  · exact (bosonicModeEntropy_pos_of_gt (lt_of_not_ge hν)).le

private theorem bosonicModeEntropy_mono : Monotone bosonicModeEntropy := by
  intro a b hab
  by_cases ha : a ≤ 1 / 2
  · rw [bosonicModeEntropy_of_le a ha]
    exact bosonicModeEntropy_nonneg b
  · have ha' : 1 / 2 < a := lt_of_not_ge ha
    exact bosonicModeEntropy_strictMonoOn.monotoneOn ha'.le (ha'.le.trans hab) hab

private theorem iJ_hermitian (N : ℕ) :
    (Complex.I • (symplecticFormMatrix N).map Complex.ofReal)ᴴ =
      Complex.I • (symplecticFormMatrix N).map Complex.ofReal := by
  ext a b
  simp only [Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.map_apply,
    smul_eq_mul, star_mul', Complex.star_def, Complex.conj_I, Complex.conj_ofReal]
  cases a <;> cases b <;>
    simp [symplecticFormMatrix, Matrix.fromBlocks, Matrix.one_apply, eq_comm]

private theorem inner_euclidean_eq_star_dot {ι : Type*} [Fintype ι]
    (x y : EuclideanSpace ℂ ι) :
    inner ℂ x y = star x.ofLp ⬝ᵥ y.ofLp := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]

private theorem norm_sq_eq_of_inner_eq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {x y : H} (h : inner ℂ x x = inner ℂ y y) :
    ‖x‖ ^ 2 = ‖y‖ ^ 2 := by
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h
  exact_mod_cast h

private theorem symplecticFormMatrix_sq (N : ℕ) :
    symplecticFormMatrix N * symplecticFormMatrix N =
      -(1 : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ) := by
  unfold symplecticFormMatrix
  rw [Matrix.fromBlocks_multiply]
  simp only [Matrix.mul_zero, add_zero, zero_add, Matrix.mul_neg,
    Matrix.mul_one, neg_zero]
  rw [← Matrix.fromBlocks_one, Matrix.fromBlocks_neg, neg_zero]

private theorem iJ_sq (N : ℕ) :
    (Complex.I • (symplecticFormMatrix N).map Complex.ofReal) *
      (Complex.I • (symplecticFormMatrix N).map Complex.ofReal) =
      (1 : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℂ) := by
  have hmap : (symplecticFormMatrix N).map Complex.ofReal *
      (symplecticFormMatrix N).map Complex.ofReal =
      (symplecticFormMatrix N * symplecticFormMatrix N).map Complex.ofReal := by
    ext a b
    simp [Matrix.mul_apply]
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Complex.I_mul_I, hmap,
    symplecticFormMatrix_sq]
  ext a b
  by_cases hab : a = b <;> simp [Matrix.one_apply, hab]

private theorem iJ_norm_mulVec (N : ℕ) (v : EuclideanSpace ℂ (Fin N ⊕ Fin N)) :
    ‖(WithLp.toLp 2 ((Complex.I • (symplecticFormMatrix N).map Complex.ofReal).mulVec v.ofLp) :
      EuclideanSpace ℂ (Fin N ⊕ Fin N))‖ = ‖v‖ := by
  let iJ : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℂ :=
    Complex.I • (symplecticFormMatrix N).map Complex.ofReal
  have hsq : ‖(WithLp.toLp 2 (iJ.mulVec v.ofLp) :
      EuclideanSpace ℂ (Fin N ⊕ Fin N))‖ ^ 2 = ‖v‖ ^ 2 := by
    apply norm_sq_eq_of_inner_eq
    simp only [inner_euclidean_eq_star_dot]
    rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, iJ_hermitian,
      iJ_sq, Matrix.vecMul_one]
  nlinarith [norm_nonneg v,
    norm_nonneg (WithLp.toLp 2 (iJ.mulVec v.ofLp) : EuclideanSpace ℂ (Fin N ⊕ Fin N))]

private theorem gaussianModeEntropy_pureModeCovariance (N : ℕ) :
    gaussianModeEntropy (pureModeCovariance N) = 0 := by
  unfold gaussianModeEntropy
  have hcov : (symmetrizedComplexCov (pureModeCovariance N)).mat =
      Matrix.diagonal (fun _ : Fin N ⊕ Fin N => ((1 / 2 : ℝ) : ℂ)) := by
    ext a b
    change (((1 / 2 : ℝ) * (pureModeCovariance N a b + pureModeCovariance N b a) : ℝ) : ℂ) =
      Matrix.diagonal (fun _ : Fin N ⊕ Fin N => ((1 / 2 : ℝ) : ℂ)) a b
    by_cases hab : a = b
    · subst hab
      simp [pureModeCovariance]
      norm_num
    · have hba : b ≠ a := Ne.symm hab
      simp [pureModeCovariance, hab, hba]
  have hsqrt : ((symmetrizedComplexCov (pureModeCovariance N)).cfc Real.sqrt).mat =
      ((Real.sqrt (1 / 2) : ℝ) : ℂ) • (1 : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℂ) := by
    have h1 := HermitianMat.cfc_eq_of_eigenvector_basis
      (symmetrizedComplexCov (pureModeCovariance N)) Real.sqrt
      (1 : Matrix.unitaryGroup (Fin N ⊕ Fin N) ℂ) (fun _ => (1 / 2 : ℝ))
      (by simp [hcov])
    rw [h1]
    ext a b
    simp [Matrix.one_apply, Matrix.smul_apply]
  have hsymp : (symplecticMatrix (pureModeCovariance N)).mat =
      ((1 / 2 : ℝ) : ℂ) • (Complex.I • (symplecticFormMatrix N).map Complex.ofReal) := by
    change ((symmetrizedComplexCov (pureModeCovariance N)).cfc Real.sqrt).mat *
      (Complex.I • (symplecticFormMatrix N).map Complex.ofReal) *
      ((symmetrizedComplexCov (pureModeCovariance N)).cfc Real.sqrt).mat = _
    rw [hsqrt, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, Matrix.mul_one, smul_smul,
      ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
  have hsymp_sq : (symplecticMatrix (pureModeCovariance N)).mat *
      (symplecticMatrix (pureModeCovariance N)).mat =
      ((1 / 4 : ℝ) : ℂ) • (1 : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℂ) := by
    rw [hsymp, Matrix.smul_mul, Matrix.mul_smul, smul_smul, iJ_sq]
    congr 1
    norm_num
  have hterm : ∀ a : Fin N ⊕ Fin N,
      bosonicModeEntropy |(symplecticMatrix (pureModeCovariance N)).H.eigenvalues a| = 0 := by
    intro a
    let M := symplecticMatrix (pureModeCovariance N)
    let v := M.H.eigenvectorBasis a
    have hv1 : M.mat.mulVec v.ofLp = (M.H.eigenvalues a : ℂ) • v.ofLp :=
      M.H.mulVec_eigenvectorBasis a
    have hv2 : (M.mat * M.mat).mulVec v.ofLp = ((M.H.eigenvalues a ^ 2 : ℝ) : ℂ) • v.ofLp := by
      rw [← Matrix.mulVec_mulVec, hv1, Matrix.mulVec_smul, hv1, smul_smul]
      push_cast
      rw [sq]
    rw [hsymp_sq, Matrix.smul_mulVec, Matrix.one_mulVec] at hv2
    have hne : v.ofLp ≠ 0 := by
      intro h0
      have hn : ‖v‖ = 1 := M.H.eigenvectorBasis.orthonormal.1 a
      have hv0 : v = 0 := WithLp.ofLp_injective 2 h0
      rw [hv0, norm_zero] at hn
      exact zero_ne_one hn
    have hscalar : ((1 / 4 : ℝ) : ℂ) = ((M.H.eigenvalues a ^ 2 : ℝ) : ℂ) :=
      smul_left_injective ℂ hne hv2
    have hsq : M.H.eigenvalues a ^ 2 = 1 / 4 := (Complex.ofReal_injective hscalar).symm
    have habs : |M.H.eigenvalues a| = 1 / 2 := by
      have h1 : |M.H.eigenvalues a| ^ 2 = (1 / 2 : ℝ) ^ 2 := by rw [sq_abs, hsq]; norm_num
      nlinarith [abs_nonneg (M.H.eigenvalues a)]
    change bosonicModeEntropy |M.H.eigenvalues a| = 0
    rw [habs, bosonicModeEntropy_of_le (1 / 2) le_rfl]
  simp [hterm]

private theorem gaussianModeEntropy_le_of_entry_bound (N : ℕ) (C : ℝ)
    (V : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ)
    (hV : ∀ a b : Fin N ⊕ Fin N, |V a b| ≤ C) :
    gaussianModeEntropy V ≤ (N : ℝ) * bosonicModeEntropy (2 * (N : ℝ) * C) := by
  by_cases hN : N = 0
  · subst hN
    simp [gaussianModeEntropy]
  have hN_pos : 0 < N := Nat.pos_of_ne_zero hN
  have hC_nn : 0 ≤ C := (abs_nonneg _).trans (hV (Sum.inl ⟨0, hN_pos⟩) (Sum.inl ⟨0, hN_pos⟩))
  let W := symmetrizedComplexCov V
  have hW_entry : ∀ a b, ‖W.mat a b‖ ≤ C := by
    intro a b
    change ‖(((1 / 2 : ℝ) * (V a b + V b a) : ℝ) : ℂ)‖ ≤ C
    rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    have hab := hV a b
    have hba := hV b a
    have htri : |V a b + V b a| ≤ |V a b| + |V b a| := abs_add_le _ _
    linarith
  have hW_eig : ∀ i : Fin N ⊕ Fin N, |W.H.eigenvalues i| ≤ 2 * (N : ℝ) * C := by
    intro i
    let u := W.H.eigenvectorBasis i
    have hu_norm : ‖u‖ = 1 := W.H.eigenvectorBasis.orthonormal.1 i
    have hu_sq : ∑ a : Fin N ⊕ Fin N, ‖u.ofLp a‖ ^ 2 = 1 := by
      have h1 : ‖u‖ ^ 2 = ∑ a : Fin N ⊕ Fin N, ‖u.ofLp a‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
      rw [hu_norm, one_pow] at h1
      exact h1.symm
    have hmu : (W.H.eigenvalues i : ℂ) =
        ∑ a : Fin N ⊕ Fin N, ∑ b : Fin N ⊕ Fin N, star (u.ofLp a) * (W.mat a b * u.ofLp b) := by
      have heig : W.mat.mulVec u.ofLp = (W.H.eigenvalues i : ℂ) • u.ofLp := by
        rw [W.H.mulVec_eigenvectorBasis i]
        ext a
        simp [u, Complex.real_smul]
      have hin : inner ℂ u (WithLp.toLp 2 (W.mat.mulVec u.ofLp)) = (W.H.eigenvalues i : ℂ) := by
        rw [heig]
        have hsm : (WithLp.toLp 2 ((W.H.eigenvalues i : ℂ) • u.ofLp) :
            EuclideanSpace ℂ (Fin N ⊕ Fin N)) = (W.H.eigenvalues i : ℂ) • u := rfl
        rw [hsm, inner_smul_right, inner_self_eq_norm_sq_to_K, hu_norm]
        simp
      rw [← hin, inner_euclidean_eq_star_dot]
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
    have hnorm : |W.H.eigenvalues i| ≤ C * (∑ a : Fin N ⊕ Fin N, ‖u.ofLp a‖) ^ 2 := by
      calc |W.H.eigenvalues i|
          = ‖(W.H.eigenvalues i : ℂ)‖ := by rw [Complex.norm_real, Real.norm_eq_abs]
        _ = ‖∑ a : Fin N ⊕ Fin N, ∑ b : Fin N ⊕ Fin N,
              star (u.ofLp a) * (W.mat a b * u.ofLp b)‖ := by
            rw [hmu]
        _ ≤ ∑ a : Fin N ⊕ Fin N, ∑ b : Fin N ⊕ Fin N, ‖star (u.ofLp a) * (W.mat a b * u.ofLp b)‖ :=
            (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => norm_sum_le _ _)
        _ ≤ ∑ a : Fin N ⊕ Fin N, ∑ b : Fin N ⊕ Fin N, C * (‖u.ofLp a‖ * ‖u.ofLp b‖) := by
            refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
            rw [norm_mul, norm_mul, norm_star]
            have h1 := mul_le_mul_of_nonneg_right (hW_entry a b) (norm_nonneg (u.ofLp b))
            have h2 := mul_le_mul_of_nonneg_left h1 (norm_nonneg (u.ofLp a))
            linarith
        _ = C * (∑ a : Fin N ⊕ Fin N, ‖u.ofLp a‖) ^ 2 := by
            simp_rw [← Finset.mul_sum, ← Finset.sum_mul, sq]
    have hcs : (∑ a : Fin N ⊕ Fin N, ‖u.ofLp a‖) ^ 2 ≤ 2 * (N : ℝ) := by
      have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin N ⊕ Fin N))
        (fun _ => (1 : ℝ)) (fun a => ‖u.ofLp a‖)
      simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_sum,
        Fintype.card_fin, nsmul_eq_mul, mul_one, hu_sq] at h
      push_cast at h
      linarith
    calc |W.H.eigenvalues i| ≤ C * (∑ a : Fin N ⊕ Fin N, ‖u.ofLp a‖) ^ 2 := hnorm
      _ ≤ C * (2 * (N : ℝ)) := mul_le_mul_of_nonneg_left hcs hC_nn
      _ = 2 * (N : ℝ) * C := by ring
  let S := W.cfc Real.sqrt
  have hS_norm_sq : ∀ v : EuclideanSpace ℂ (Fin N ⊕ Fin N),
      ‖(WithLp.toLp 2 (S.mat.mulVec v.ofLp) : EuclideanSpace ℂ (Fin N ⊕ Fin N))‖ ^ 2 ≤
        2 * (N : ℝ) * C * ‖v‖ ^ 2 := by
    intro v
    have hmat : S.mat = W.H.eigenvectorUnitary.val *
        Matrix.diagonal (fun i => (Real.sqrt (W.H.eigenvalues i) : ℂ)) *
        W.H.eigenvectorUnitary.valᴴ := W.cfc_mat_eq Real.sqrt
    let U := W.H.eigenvectorUnitary.val
    have hU_mul : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp W.H.eigenvectorUnitary.prop
    have hU_mul' : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp W.H.eigenvectorUnitary.prop
    let y : EuclideanSpace ℂ (Fin N ⊕ Fin N) := WithLp.toLp 2 (Uᴴ.mulVec v.ofLp)
    have hy_norm : ‖y‖ ^ 2 = ‖v‖ ^ 2 := by
      apply norm_sq_eq_of_inner_eq
      simp only [y, inner_euclidean_eq_star_dot]
      rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
        Matrix.conjTranspose_conjTranspose, hU_mul, Matrix.vecMul_one]
    let z : EuclideanSpace ℂ (Fin N ⊕ Fin N) :=
      WithLp.toLp 2 ((Matrix.diagonal (fun i => (Real.sqrt (W.H.eigenvalues i) : ℂ))).mulVec y.ofLp)
    have hSv_eq : (WithLp.toLp 2 (S.mat.mulVec v.ofLp) : EuclideanSpace ℂ (Fin N ⊕ Fin N)) =
        WithLp.toLp 2 (U.mulVec z.ofLp) := by
      apply WithLp.ofLp_injective 2
      simp only [z, y, hmat, U, Matrix.mulVec_mulVec, Matrix.mul_assoc]
    have hSv_norm : ‖(WithLp.toLp 2 (S.mat.mulVec v.ofLp) : EuclideanSpace ℂ (Fin N ⊕ Fin N))‖ ^ 2 =
        ‖z‖ ^ 2 := by
      rw [hSv_eq]
      apply norm_sq_eq_of_inner_eq
      simp only [inner_euclidean_eq_star_dot]
      rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
        hU_mul', Matrix.vecMul_one]
    rw [hSv_norm, EuclideanSpace.norm_sq_eq, ← hy_norm, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    simp only [z, Matrix.mulVec_diagonal, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow]
    have hsq_le : Real.sqrt (W.H.eigenvalues i) ^ 2 ≤ 2 * (N : ℝ) * C := by
      by_cases hi : 0 ≤ W.H.eigenvalues i
      · rw [Real.sq_sqrt hi]
        exact (le_abs_self _).trans (hW_eig i)
      · rw [Real.sqrt_eq_zero_of_nonpos (le_of_not_ge hi), zero_pow (by decide : 2 ≠ 0)]
        positivity
    exact mul_le_mul_of_nonneg_right hsq_le (sq_nonneg _)
  have hM_eig : ∀ a : Fin N ⊕ Fin N,
      |(symplecticMatrix V).H.eigenvalues a| ≤ 2 * (N : ℝ) * C := by
    intro a
    let M := symplecticMatrix V
    let v := M.H.eigenvectorBasis a
    have hv_norm : ‖v‖ = 1 := M.H.eigenvectorBasis.orthonormal.1 a
    let Sv : EuclideanSpace ℂ (Fin N ⊕ Fin N) := WithLp.toLp 2 (S.mat.mulVec v.ofLp)
    let iJ : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℂ :=
      Complex.I • (symplecticFormMatrix N).map Complex.ofReal
    let iJSv : EuclideanSpace ℂ (Fin N ⊕ Fin N) := WithLp.toLp 2 (iJ.mulVec Sv.ofLp)
    have heig_eq : (M.H.eigenvalues a : ℂ) = inner ℂ Sv iJSv := by
      have h1 : inner ℂ v (WithLp.toLp 2 (M.mat.mulVec v.ofLp)) = (M.H.eigenvalues a : ℂ) := by
        have hmv : M.mat.mulVec v.ofLp = (M.H.eigenvalues a : ℂ) • v.ofLp := by
          rw [M.H.mulVec_eigenvectorBasis a]
          ext b
          simp [v, Complex.real_smul]
        rw [hmv]
        have hsm : (WithLp.toLp 2 ((M.H.eigenvalues a : ℂ) • v.ofLp) :
            EuclideanSpace ℂ (Fin N ⊕ Fin N)) = (M.H.eigenvalues a : ℂ) • v := rfl
        rw [hsm, inner_smul_right, inner_self_eq_norm_sq_to_K, hv_norm]
        simp
      rw [← h1]
      simp only [inner_euclidean_eq_star_dot, Sv, iJSv]
      change star v.ofLp ⬝ᵥ (S.mat * iJ * S.mat).mulVec v.ofLp =
        star (S.mat.mulVec v.ofLp) ⬝ᵥ iJ.mulVec (S.mat.mulVec v.ofLp)
      rw [Matrix.star_mulVec, S.H.eq, Matrix.dotProduct_mulVec, Matrix.dotProduct_mulVec,
        Matrix.vecMul_vecMul, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul]
    calc |M.H.eigenvalues a|
        = ‖(M.H.eigenvalues a : ℂ)‖ := by rw [Complex.norm_real, Real.norm_eq_abs]
      _ = ‖inner ℂ Sv iJSv‖ := by rw [heig_eq]
      _ ≤ ‖Sv‖ * ‖iJSv‖ := norm_inner_le_norm Sv iJSv
      _ = ‖Sv‖ ^ 2 := by rw [iJ_norm_mulVec N Sv, sq]
      _ ≤ 2 * (N : ℝ) * C * ‖v‖ ^ 2 := hS_norm_sq v
      _ = 2 * (N : ℝ) * C := by rw [hv_norm, one_pow, mul_one]
  unfold gaussianModeEntropy
  calc (1 / 2 : ℝ) * ∑ a : Fin N ⊕ Fin N, bosonicModeEntropy |(symplecticMatrix V).H.eigenvalues a|
      ≤ (1 / 2 : ℝ) * ∑ _a : Fin N ⊕ Fin N, bosonicModeEntropy (2 * (N : ℝ) * C) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        exact Finset.sum_le_sum fun a _ => bosonicModeEntropy_mono (hM_eig a)
    _ = (N : ℝ) * bosonicModeEntropy (2 * (N : ℝ) * C) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_sum, Fintype.card_fin,
          nsmul_eq_mul]
        push_cast
        ring

private theorem count_eq_filter_card {α : Type*} [DecidableEq α] (l : List α) (k : α) :
    (Finset.univ.filter (fun i : Fin l.length => l.get i = k)).card = l.count k := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    rw [List.count_cons]
    let e : Fin (xs.length + 1) ≃ Option (Fin xs.length) := finSuccEquiv xs.length
    have hcard :
        (Finset.univ.filter (fun i : Fin (xs.length + 1) => (x :: xs).get i = k)).card =
        (Finset.univ.filter (fun o : Option (Fin xs.length) =>
          (x :: xs).get (e.symm o) = k)).card := by
      refine Finset.card_bij (fun i _ => e i) ?_ ?_ ?_
      · intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        simpa [e] using hi
      · intro i₁ _ i₂ _ h
        exact e.injective h
      · intro o ho
        refine ⟨e.symm o, ?_, e.apply_symm_apply o⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ho ⊢
        exact ho
    change (Finset.univ.filter (fun i : Fin (xs.length + 1) => (x :: xs).get i = k)).card = _
    rw [hcard]
    have hopt :
        (Finset.univ.filter (fun o : Option (Fin xs.length) =>
          (x :: xs).get (e.symm o) = k)).card =
        (if x = k then 1 else 0) +
        (Finset.univ.filter (fun j : Fin xs.length => xs.get j = k)).card := by
      have huniv : (Finset.univ : Finset (Option (Fin xs.length))) =
          insert none (Finset.univ.map ⟨some, Option.some_injective _⟩) := by
        ext o
        cases o <;> simp
      rw [huniv, Finset.filter_insert]
      have hnone_not : none ∉ (Finset.univ.map ⟨some, Option.some_injective _⟩).filter
          (fun o : Option (Fin xs.length) => (x :: xs).get (e.symm o) = k) := by
        simp
      have hmap : ((Finset.univ.map ⟨some, Option.some_injective _⟩).filter
          (fun o : Option (Fin xs.length) => (x :: xs).get (e.symm o) = k)).card =
          (Finset.univ.filter (fun j : Fin xs.length => xs.get j = k)).card := by
        rw [Finset.filter_map, Finset.card_map]
        rfl
      have he0 : (x :: xs).get (e.symm none) = x := rfl
      rw [he0]
      by_cases hxk : x = k
      · simp only [hxk, ↓reduceIte]
        rw [Finset.card_insert_of_notMem hnone_not, hmap, add_comm]
      · simp only [hxk, ↓reduceIte, zero_add]
        exact hmap
    rw [hopt, ih]
    by_cases hxk : x = k <;> simp [hxk, add_comm]

private theorem multiIndexList_count {N : ℕ} (n : Fin N → ℕ) (k : Fin N) :
    ((List.finRange N).flatMap (fun j => List.replicate (n j) j)).count k = n k := by
  rw [List.count_flatMap]
  have h1 : (List.finRange N).map (fun j => (List.replicate (n j) j).count k) =
      (List.finRange N).map (fun j => if j = k then n j else 0) := by
    apply List.map_congr_left
    intro j _
    by_cases hjk : j = k
    · subst hjk; simp
    · simp [hjk, List.count_replicate]
  change ((List.finRange N).map (fun j => (List.replicate (n j) j).count k)).sum = n k
  rw [h1]
  have hsum : ((List.finRange N).map (fun j => if j = k then n j else 0)).sum =
      ∑ j : Fin N, if j = k then n j else 0 := by
    rw [Fin.sum_univ_def]
  rw [hsum]
  simp

private theorem card_perm_comp_eq {L N : ℕ} (a : Fin L → Fin N) :
    Fintype.card {σ : Equiv.Perm (Fin L) // ∀ i, a (σ i) = a i} =
      ∏ k : Fin N, ((Finset.univ.filter (fun i : Fin L => a i = k)).card).factorial := by
  let e : {σ : Equiv.Perm (Fin L) // ∀ i, a (σ i) = a i} ≃
      (∀ k : Fin N, Equiv.Perm {i : Fin L // a i = k}) :=
    { toFun := fun ⟨σ, hσ⟩ k =>
        { toFun := fun ⟨i, hi⟩ => ⟨σ i, by rw [hσ i, hi]⟩
          invFun := fun ⟨i, hi⟩ => ⟨σ.symm i, by
            have := hσ (σ.symm i)
            rw [σ.apply_symm_apply] at this
            exact this.symm.trans hi⟩
          left_inv := fun ⟨i, _⟩ => Subtype.ext (σ.symm_apply_apply i)
          right_inv := fun ⟨i, _⟩ => Subtype.ext (σ.apply_symm_apply i) }
      invFun := fun τ =>
        ⟨{ toFun := fun i => (τ (a i) ⟨i, rfl⟩).val
           invFun := fun i => ((τ (a i)).symm ⟨i, rfl⟩).val
           left_inv := fun i => by
             dsimp only
             have hprop : a (τ (a i) ⟨i, rfl⟩).val = a i := (τ (a i) ⟨i, rfl⟩).property
             have h1 : ∀ (k₁ k₂ : Fin N) (hk : k₁ = k₂) (x : {j : Fin L // a j = k₁}),
                 ((τ k₂).symm ⟨x.val, x.property.trans hk⟩).val = ((τ k₁).symm x).val := by
               rintro k₁ _ rfl x
               rfl
             rw [h1 (a i) (a (τ (a i) ⟨i, rfl⟩).val) hprop.symm (τ (a i) ⟨i, rfl⟩)]
             exact congrArg Subtype.val ((τ (a i)).symm_apply_apply ⟨i, rfl⟩)
           right_inv := fun i => by
             dsimp only
             have hprop : a ((τ (a i)).symm ⟨i, rfl⟩).val = a i :=
               ((τ (a i)).symm ⟨i, rfl⟩).property
             have h1 : ∀ (k₁ k₂ : Fin N) (hk : k₁ = k₂) (x : {j : Fin L // a j = k₁}),
                 (τ k₂ ⟨x.val, x.property.trans hk⟩).val = (τ k₁ x).val := by
               rintro k₁ _ rfl x
               rfl
             rw [h1 (a i) (a ((τ (a i)).symm ⟨i, rfl⟩).val) hprop.symm ((τ (a i)).symm ⟨i, rfl⟩)]
             exact congrArg Subtype.val ((τ (a i)).apply_symm_apply ⟨i, rfl⟩) },
         fun i => (τ (a i) ⟨i, rfl⟩).property⟩
      left_inv := fun ⟨σ, hσ⟩ => by
        apply Subtype.ext
        ext i
        rfl
      right_inv := fun τ => by
        funext k
        ext ⟨i, hi⟩
        subst hi
        rfl }
  rw [Fintype.card_congr e, Fintype.card_pi]
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [Fintype.card_perm, Fintype.card_subtype]

private theorem exists_perm_of_count_eq {L N : ℕ} (a b : Fin L → Fin N)
    (hcnt : ∀ k : Fin N,
      (Finset.univ.filter (fun i : Fin L => a i = k)).card =
      (Finset.univ.filter (fun i : Fin L => b i = k)).card) :
    ∃ σ : Equiv.Perm (Fin L), ∀ i, a (σ i) = b i := by
  have heq : ∀ k : Fin N, {i : Fin L // b i = k} ≃ {i : Fin L // a i = k} := fun k =>
    Fintype.equivOfCardEq (by rw [Fintype.card_subtype, Fintype.card_subtype, hcnt k])
  refine ⟨{
    toFun := fun i => (heq (b i) ⟨i, rfl⟩).val
    invFun := fun i => ((heq (a i)).symm ⟨i, rfl⟩).val
    left_inv := fun i => by
      dsimp only
      have hprop : a (heq (b i) ⟨i, rfl⟩).val = b i := (heq (b i) ⟨i, rfl⟩).property
      have h1 : ∀ (k₁ k₂ : Fin N) (hk : k₁ = k₂) (x : {j : Fin L // a j = k₁}),
          ((heq k₂).symm ⟨x.val, x.property.trans hk⟩).val = ((heq k₁).symm x).val := by
        rintro k₁ _ rfl x
        rfl
      rw [h1 (b i) (a (heq (b i) ⟨i, rfl⟩).val) hprop.symm (heq (b i) ⟨i, rfl⟩)]
      exact congrArg Subtype.val ((heq (b i)).symm_apply_apply ⟨i, rfl⟩)
    right_inv := fun i => by
      dsimp only
      have hprop : b ((heq (a i)).symm ⟨i, rfl⟩).val = a i :=
        ((heq (a i)).symm ⟨i, rfl⟩).property
      have h1 : ∀ (k₁ k₂ : Fin N) (hk : k₁ = k₂) (x : {j : Fin L // b j = k₁}),
          (heq k₂ ⟨x.val, x.property.trans hk⟩).val = (heq k₁ x).val := by
        rintro k₁ _ rfl x
        rfl
      rw [h1 (a i) (b ((heq (a i)).symm ⟨i, rfl⟩).val) hprop.symm ((heq (a i)).symm ⟨i, rfl⟩)]
      exact congrArg Subtype.val ((heq (a i)).apply_symm_apply ⟨i, rfl⟩) },
    fun i => (heq (b i) ⟨i, rfl⟩).property⟩

private theorem fockNumberNormFactor_pos {N : ℕ} (n : Fin N → ℕ) :
    0 < ∏ k : Fin N, ((n k).factorial : ℝ) := by
  apply Finset.prod_pos
  intro k _
  exact Nat.cast_pos.mpr (Nat.factorial_pos (n k))

private theorem inner_pureTensor_basis {L N : ℕ} (a b : Fin L → Fin N) :
    inner ℂ
      (pureTensor (EuclideanSpace ℂ (Fin N)) L (fun i => EuclideanSpace.single (a i) (1 : ℂ)))
      (pureTensor (EuclideanSpace ℂ (Fin N)) L (fun i => EuclideanSpace.single (b i) (1 : ℂ))) =
      ((Fintype.card {σ : Equiv.Perm (Fin L) // ∀ i, a i = b (σ i)} : ℕ) : ℂ) := by
  rw [inner_pureTensor]
  have hterm (σ : Equiv.Perm (Fin L)) :
      (∏ i : Fin L, inner ℂ (EuclideanSpace.single (a i) (1 : ℂ))
        (EuclideanSpace.single (b (σ i)) (1 : ℂ))) =
      if ∀ i, a i = b (σ i) then (1 : ℂ) else 0 := by
    by_cases h : ∀ i, a i = b (σ i)
    · rw [show (if ∀ i, a i = b (σ i) then (1 : ℂ) else 0) = 1 from by simp [h]]
      apply Finset.prod_eq_one
      intro i _
      rw [h i, EuclideanSpace.inner_single_left]
      simp
    · rw [show (if ∀ i, a i = b (σ i) then (1 : ℂ) else 0) = 0 from by simp [h]]
      push Not at h
      obtain ⟨i, hi⟩ := h
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      rw [EuclideanSpace.inner_single_left]
      simp [Ne.symm hi]
  simp_rw [hterm]
  rw [Finset.sum_boole, Fintype.card_subtype]

private theorem pureFock_cast {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {L₁ L₂ : ℕ} (hL : L₁ = L₂) (v : Fin L₂ → H) :
    pureFock H L₂ v = pureFock H L₁ (fun i => v (Fin.cast hL i)) := by
  subst hL
  rfl

private theorem inner_pureFock_left {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (L : ℕ)
    (v : Fin L → H) (Ψ : BoseFockSpace H) :
    inner ℂ (pureFock H L v) Ψ = inner ℂ (pureTensor H L v) (Ψ.toFun L) := by
  have hs := lp.hasSum_inner (𝕜 := ℂ) (pureFock H L v) Ψ
  have h1 := hasSum_ite_eq L (inner ℂ (pureTensor H L v) (Ψ.toFun L))
  refine hs.unique (h1.congr_fun fun k => ?_)
  by_cases hk : k = L
  · subst hk
    simp only [↓reduceIte]
    exact congrArg (fun x => inner ℂ x (Ψ.toFun k)) (lp.single_apply_self 2 k (pureTensor H k v))
  · simp only [hk, ↓reduceIte]
    change inner ℂ ((pureFock H L v).toFun k) (Ψ.toFun k) = 0
    rw [show (pureFock H L v).toFun k = 0 from lp.single_apply_ne 2 L (pureTensor H L v) hk,
      inner_zero_left]

private theorem fockNumberVec_orthonormal (N : ℕ)
    (c : (Fin N → ℕ) → ℝ)
    (hc : ∀ n, 0 < c n)
    (hcsq : ∀ n, c n ^ 2 = ∏ k : Fin N, ((n k).factorial : ℝ))
    (v : (Fin N → ℕ) → BoseFockSpace (EuclideanSpace ℂ (Fin N)))
    (hv : ∀ n,
      let multiIndexList := (List.finRange N).flatMap (fun k => List.replicate (n k) k)
      v n = (((c n)⁻¹ : ℝ) : ℂ) •
        pureFock (EuclideanSpace ℂ (Fin N)) multiIndexList.length
          (fun i => EuclideanSpace.single (multiIndexList.get i) (1 : ℂ))) :
    Orthonormal ℂ v := by
  let multiIndexList : (Fin N → ℕ) → List (Fin N) :=
    fun n => (List.finRange N).flatMap (fun k => List.replicate (n k) k)
  rw [orthonormal_iff_ite]
  intro m n
  rw [hv m, hv n]
  rw [inner_smul_left, inner_smul_right, Complex.conj_ofReal]
  by_cases hlen : (multiIndexList m).length = (multiIndexList n).length
  · rw [pureFock_cast hlen]
    have hsingle : inner ℂ
        (pureFock (EuclideanSpace ℂ (Fin N)) (multiIndexList m).length
          (fun i => EuclideanSpace.single ((multiIndexList m).get i) (1 : ℂ)))
        (pureFock (EuclideanSpace ℂ (Fin N)) (multiIndexList m).length
          (fun i => EuclideanSpace.single ((multiIndexList n).get (Fin.cast hlen i)) (1 : ℂ))) =
        inner ℂ
        (pureTensor (EuclideanSpace ℂ (Fin N)) (multiIndexList m).length
          (fun i => EuclideanSpace.single ((multiIndexList m).get i) (1 : ℂ)))
        (pureTensor (EuclideanSpace ℂ (Fin N)) (multiIndexList m).length
          (fun i => EuclideanSpace.single ((multiIndexList n).get (Fin.cast hlen i)) (1 : ℂ))) := by
      rw [inner_pureFock_left]
      exact congrArg (inner ℂ _) (lp.single_apply_self 2 (multiIndexList m).length _)
    rw [hsingle, inner_pureTensor_basis]
    by_cases hmn : m = n
    · subst hmn
      simp only [Fin.cast_refl, id_eq, ↓reduceIte]
      have hcard : Fintype.card {σ : Equiv.Perm (Fin (multiIndexList m).length) //
          ∀ i, (multiIndexList m).get i = (multiIndexList m).get (σ i)} =
          ∏ k : Fin N, (m k).factorial := by
        have heq : {σ : Equiv.Perm (Fin (multiIndexList m).length) //
            ∀ i, (multiIndexList m).get i = (multiIndexList m).get (σ i)} ≃
            {σ : Equiv.Perm (Fin (multiIndexList m).length) //
            ∀ i, (multiIndexList m).get (σ i) = (multiIndexList m).get i} :=
          Equiv.subtypeEquivRight (fun _ => forall_congr' fun _ => eq_comm)
        rw [Fintype.card_congr heq, card_perm_comp_eq]
        refine Finset.prod_congr rfl fun k _ => ?_
        rw [count_eq_filter_card, multiIndexList_count]
      rw [hcard]
      have hpos : 0 < c m := hc m
      have hprod : ((∏ k : Fin N, (m k).factorial : ℕ) : ℝ) = c m ^ 2 := by
        rw [Nat.cast_prod, ← hcsq m]
      have hprodC : ((∏ k : Fin N, (m k).factorial : ℕ) : ℂ) =
          ((c m : ℂ) ^ 2) := by
        exact_mod_cast hprod
      rw [hprodC]
      have hne : (c m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpos.ne'
      push_cast
      field_simp [hne]
    · simp only [hmn, ↓reduceIte]
      have hempty : IsEmpty {σ : Equiv.Perm (Fin (multiIndexList m).length) //
          ∀ i, (multiIndexList m).get i = (multiIndexList n).get (Fin.cast hlen (σ i))} := by
        refine ⟨fun ⟨σ, hσ⟩ => hmn ?_⟩
        funext k
        rw [← multiIndexList_count m k, ← multiIndexList_count n k,
          ← count_eq_filter_card, ← count_eq_filter_card]
        refine Finset.card_bij (fun i _ => Fin.cast hlen (σ i)) ?_ ?_ ?_
        · intro i hi
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
          rw [← hσ i, hi]
        · intro i₁ _ i₂ _ h
          exact σ.injective (Fin.cast_injective hlen h)
        · intro j hj
          refine ⟨σ.symm (Fin.cast hlen.symm j), ?_, by simp⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
          have h1 := hσ (σ.symm (Fin.cast hlen.symm j))
          have h2 : Fin.cast hlen (σ (σ.symm (Fin.cast hlen.symm j))) = j := by
            rw [σ.apply_symm_apply]
            simp
          rw [h2] at h1
          exact h1.trans hj
      rw [Fintype.card_eq_zero]
      simp
  · have hmn : m ≠ n := fun h => hlen (congrArg (fun x => (multiIndexList x).length) h)
    simp only [hmn, ↓reduceIte]
    have h0 : inner ℂ
        (pureFock (EuclideanSpace ℂ (Fin N)) (multiIndexList m).length
          (fun i => EuclideanSpace.single ((multiIndexList m).get i) (1 : ℂ)))
        (pureFock (EuclideanSpace ℂ (Fin N)) (multiIndexList n).length
          (fun i => EuclideanSpace.single ((multiIndexList n).get i) (1 : ℂ))) = 0 := by
      rw [inner_pureFock_left]
      rw [show (pureFock (EuclideanSpace ℂ (Fin N)) (multiIndexList n).length
        (fun i => EuclideanSpace.single ((multiIndexList n).get i) (1 : ℂ))).toFun
        (multiIndexList m).length = 0 from lp.single_apply_ne 2 _ _ hlen, inner_zero_right]
    rw [h0, mul_zero, mul_zero]

private theorem pureTensor_comp_perm {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {L : ℕ}
    (σ : Equiv.Perm (Fin L)) (v : Fin L → H) :
    pureTensor H L (fun i => v (σ i)) = pureTensor H L v := by
  simp only [pureTensor_apply]
  congr 1
  exact SymmetricPower.tprod_equiv σ v

private theorem fockNumberVec_orth_eq_bot (N : ℕ)
    (c : (Fin N → ℕ) → ℝ)
    (hc : ∀ n, 0 < c n)
    (v : (Fin N → ℕ) → BoseFockSpace (EuclideanSpace ℂ (Fin N)))
    (hv : ∀ n,
      let multiIndexList := (List.finRange N).flatMap (fun k => List.replicate (n k) k)
      v n = (((c n)⁻¹ : ℝ) : ℂ) •
        pureFock (EuclideanSpace ℂ (Fin N)) multiIndexList.length
          (fun i => EuclideanSpace.single (multiIndexList.get i) (1 : ℂ))) :
    (Submodule.span ℂ (Set.range v))ᗮ = ⊥ := by
  let multiIndexList : (Fin N → ℕ) → List (Fin N) :=
    fun n => (List.finRange N).flatMap (fun k => List.replicate (n k) k)
  let W : Submodule ℂ (BoseFockSpace (EuclideanSpace ℂ (Fin N))) :=
    (Submodule.span ℂ (Set.range v)).topologicalClosure
  suffices htop : W = ⊤ by
    rw [← Submodule.orthogonal_closure]
    change Wᗮ = ⊥
    rw [htop, Submodule.top_orthogonal_eq_bot]
  have hW_closed : IsClosed (W : Set (BoseFockSpace (EuclideanSpace ℂ (Fin N)))) :=
    Submodule.isClosed_topologicalClosure _
  have hbasis_mem : ∀ L : ℕ, ∀ f : Fin L → Fin N,
      pureFock (EuclideanSpace ℂ (Fin N)) L
        (fun i => EuclideanSpace.single (f i) (1 : ℂ)) ∈ W := by
    intro L f
    let n : Fin N → ℕ := fun k => (Finset.univ.filter (fun i : Fin L => f i = k)).card
    have hlen : (multiIndexList n).length = L := by
      have h1 : (multiIndexList n).length = ∑ k : Fin N, n k := by
        dsimp only [multiIndexList]
        rw [List.length_flatMap]
        simp only [List.length_replicate]
        rw [← Fin.sum_univ_def]
      rw [h1]
      have h2 := Finset.card_eq_sum_card_fiberwise
        (f := f) (s := (Finset.univ : Finset (Fin L))) (t := (Finset.univ : Finset (Fin N)))
        (fun _ _ => Finset.mem_univ _)
      simpa only [Finset.card_univ, Fintype.card_fin] using h2.symm
    obtain ⟨σ, hσ⟩ := exists_perm_of_count_eq
      (fun i : Fin (multiIndexList n).length => (multiIndexList n).get i)
      (fun i : Fin (multiIndexList n).length => f (Fin.cast hlen i))
      (fun k => by
        rw [count_eq_filter_card, multiIndexList_count]
        dsimp only [n]
        refine Finset.card_bij (fun i _ => Fin.cast hlen.symm i) ?_ ?_ ?_
        · intro i hi
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
          simpa using hi
        · intro i₁ _ i₂ _ h
          exact Fin.cast_injective _ h
        · intro j hj
          refine ⟨Fin.cast hlen j, ?_, by simp⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
          exact hj)
    have hpure_eq :
        pureFock (EuclideanSpace ℂ (Fin N)) L
          (fun i => EuclideanSpace.single (f i) (1 : ℂ)) =
        ((c n : ℝ) : ℂ) • v n := by
      have hne : (c n : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (hc n).ne'
      rw [hv n, smul_smul, Complex.ofReal_inv, mul_inv_cancel₀ hne, one_smul, pureFock_cast hlen]
      simp only [pureFock_apply]
      congr 1
      have hcomp : (fun i : Fin (multiIndexList n).length =>
            EuclideanSpace.single (f (Fin.cast hlen i)) (1 : ℂ)) =
          (fun i => EuclideanSpace.single ((multiIndexList n).get (σ i)) (1 : ℂ)) := by
        funext i
        rw [hσ i]
      rw [hcomp]
      exact pureTensor_comp_perm σ
        (fun i => EuclideanSpace.single ((multiIndexList n).get i) (1 : ℂ))
    rw [hpure_eq]
    exact W.smul_mem _ (Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨n, rfl⟩))
  have hpure_all : ∀ L : ℕ, ∀ v : Fin L → EuclideanSpace ℂ (Fin N),
      pureFock (EuclideanSpace ℂ (Fin N)) L v ∈ W := by
    intro L v
    let S : Set (EuclideanSpace ℂ (Fin N)) :=
      Set.range (fun k : Fin N => EuclideanSpace.single k (1 : ℂ))
    have hS : Dense ((Submodule.span ℂ S) : Set (EuclideanSpace ℂ (Fin N))) := by
      have htopS : Submodule.span ℂ S = ⊤ := by
        rw [eq_top_iff]
        intro x _
        have hx : x = ∑ k : Fin N, x.ofLp k • EuclideanSpace.single k (1 : ℂ) := by
          ext k
          simp [Pi.single_apply]
        rw [hx]
        exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
      rw [htopS]
      exact dense_univ
    have hfree : ∀ s : Finset (Fin L), ∀ w : Fin L → EuclideanSpace ℂ (Fin N),
        (∀ i, i ∉ s → w i ∈ S) → pureFock (EuclideanSpace ℂ (Fin N)) L w ∈ W := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
        intro w hw
        choose f hf using fun i => hw i (by simp)
        have hweq : w = fun i => EuclideanSpace.single (f i) (1 : ℂ) := funext fun i => (hf i).symm
        rw [hweq]
        exact hbasis_mem L f
      | @insert i s _hi ih =>
        intro w hw
        let T := (pureFock (EuclideanSpace ℂ (Fin N)) L).toContinuousLinearMap w i
        let P := W.comap T.toLinearMap
        have hPclosed : IsClosed (P : Set (EuclideanSpace ℂ (Fin N))) :=
          hW_closed.preimage T.continuous
        have hPspan : Submodule.span ℂ S ≤ P := by
          apply Submodule.span_le.mpr
          intro x hx
          change pureFock (EuclideanSpace ℂ (Fin N)) L (Function.update w i x) ∈ W
          apply ih
          intro j hj
          by_cases hji : j = i
          · subst hji; simpa using hx
          · rw [Function.update_of_ne hji]
            exact hw j (by simpa only [Finset.mem_insert, not_or] using And.intro hji hj)
        have hm : w i ∈ P := closure_minimal hPspan hPclosed (hS (w i))
        change pureFock (EuclideanSpace ℂ (Fin N)) L (Function.update w i (w i)) ∈ W at hm
        simpa only [Function.update_eq_self] using hm
    exact hfree Finset.univ v (by simp)
  have hsingle_mem : ∀ L : ℕ, ∀ y : BosonNParticleSpace (EuclideanSpace ℂ (Fin N)) L,
      lp.single 2 L y ∈ W := by
    intro L y
    let T : BosonNParticleSpace (EuclideanSpace ℂ (Fin N)) L →L[ℂ]
        BoseFockSpace (EuclideanSpace ℂ (Fin N)) :=
      lp.singleContinuousLinearMap ℂ (fun i => BosonNParticleSpace (EuclideanSpace ℂ (Fin N)) i) 2 L
    refine UniformSpace.Completion.induction_on y (hW_closed.preimage T.continuous) (fun a => ?_)
    let C : BosonNParticleSpaceAlg (EuclideanSpace ℂ (Fin N)) L →L[ℂ]
        BoseFockSpace (EuclideanSpace ℂ (Fin N)) :=
      T.comp UniformSpace.Completion.toComplL
    have hspan : (Submodule.span ℂ (Set.range
        (fun v : Fin L → EuclideanSpace ℂ (Fin N) =>
          (SymmetricPower.tprod ℂ v : BosonNParticleSpaceAlg (EuclideanSpace ℂ (Fin N)) L))) :
        Submodule ℂ (BosonNParticleSpaceAlg (EuclideanSpace ℂ (Fin N)) L)) = ⊤ :=
      SymmetricPower.span_tprod_eq_top ℂ (Fin L) (EuclideanSpace ℂ (Fin N))
    have hc : Submodule.span ℂ (Set.range
        (fun v : Fin L → EuclideanSpace ℂ (Fin N) =>
          (SymmetricPower.tprod ℂ v : BosonNParticleSpaceAlg (EuclideanSpace ℂ (Fin N)) L))) ≤
        W.comap C.toLinearMap := by
      apply Submodule.span_le.mpr
      rintro _ ⟨v, rfl⟩
      exact hpure_all L v
    exact hc ((Submodule.eq_top_iff'.mp hspan) a)
  rw [eq_top_iff]
  intro Ψ _
  have hsum : HasSum (fun L : ℕ => lp.single 2 L (Ψ.toFun L)) Ψ := lp.hasSum_single (by norm_num) Ψ
  apply hW_closed.mem_of_tendsto hsum
  exact Filter.Eventually.of_forall fun s =>
    Submodule.sum_mem W fun L _ => hsingle_mem L (Ψ.toFun L)

private theorem inner_fockNumberVec_expVec (N : ℕ)
    (c : (Fin N → ℕ) → ℝ)
    (hcfac : ∀ n, c n = ∏ k : Fin N, Real.sqrt ((n k).factorial : ℝ))
    (v : (Fin N → ℕ) → BoseFockSpace (EuclideanSpace ℂ (Fin N)))
    (hv : ∀ n,
      let multiIndexList := (List.finRange N).flatMap (fun k => List.replicate (n k) k)
      v n = (((c n)⁻¹ : ℝ) : ℂ) •
        pureFock (EuclideanSpace ℂ (Fin N)) multiIndexList.length
          (fun i => EuclideanSpace.single (multiIndexList.get i) (1 : ℂ)))
    (n : Fin N → ℕ) (w : EuclideanSpace ℂ (Fin N)) :
    inner ℂ (v n) (CoherentStatesWeyl.expVec w) =
      ∏ k : Fin N, (w.ofLp k) ^ (n k) / (Real.sqrt ((n k).factorial : ℝ) : ℂ) := by
  let multiIndexList : (Fin N → ℕ) → List (Fin N) :=
    fun m => (List.finRange N).flatMap (fun k => List.replicate (m k) k)
  rw [hv n, inner_smul_left, Complex.conj_ofReal]
  let L := (multiIndexList n).length
  have hsingle : inner ℂ
      (pureFock (EuclideanSpace ℂ (Fin N)) L
        (fun i => EuclideanSpace.single ((multiIndexList n).get i) (1 : ℂ)))
      (CoherentStatesWeyl.expVec w) =
      inner ℂ
        (pureTensor (EuclideanSpace ℂ (Fin N)) L
          (fun i => EuclideanSpace.single ((multiIndexList n).get i) (1 : ℂ)))
        ((L.factorial : ℂ)⁻¹ • pureTensor (EuclideanSpace ℂ (Fin N)) L (fun _ => w)) :=
    inner_pureFock_left L _ (CoherentStatesWeyl.expVec w)
  rw [hsingle, inner_smul_right, inner_pureTensor]
  have hprod_const : ∀ σ : Equiv.Perm (Fin L),
      (∏ i : Fin L, inner ℂ (EuclideanSpace.single ((multiIndexList n).get i) (1 : ℂ)) w) =
      ∏ k : Fin N, (w.ofLp k) ^ (n k) := by
    intro _
    have h1 : (∏ i : Fin L, inner ℂ (EuclideanSpace.single ((multiIndexList n).get i) (1 : ℂ)) w) =
        ∏ i : Fin L, w.ofLp ((multiIndexList n).get i) := by
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [EuclideanSpace.inner_single_left]
      simp
    rw [h1]
    have hfib := Finset.prod_fiberwise_of_maps_to
      (s := (Finset.univ : Finset (Fin L))) (t := (Finset.univ : Finset (Fin N)))
      (g := fun i : Fin L => (multiIndexList n).get i)
      (f := fun i : Fin L => w.ofLp ((multiIndexList n).get i))
      (fun _ _ => Finset.mem_univ _)
    rw [← hfib]
    refine Finset.prod_congr rfl fun k _ => ?_
    calc (∏ i ∈ Finset.univ.filter (fun i : Fin L => (multiIndexList n).get i = k),
            w.ofLp ((multiIndexList n).get i))
        = ∏ _i ∈ Finset.univ.filter (fun i : Fin L => (multiIndexList n).get i = k),
            w.ofLp k := Finset.prod_congr rfl fun i hi => by
              rw [(Finset.mem_filter.mp hi).2]
      _ = (w.ofLp k) ^ (Finset.univ.filter (fun i : Fin L => (multiIndexList n).get i = k)).card :=
          Finset.prod_const _
      _ = (w.ofLp k) ^ (n k) := by rw [count_eq_filter_card, multiIndexList_count]
  have hsum_eq : (∑ _σ : Equiv.Perm (Fin L),
      ∏ i : Fin L, inner ℂ (EuclideanSpace.single ((multiIndexList n).get i) (1 : ℂ)) w) =
      ∑ _σ : Equiv.Perm (Fin L), ∏ k : Fin N, (w.ofLp k) ^ (n k) :=
    Finset.sum_congr rfl fun σ _ => hprod_const σ
  rw [hsum_eq]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
  have hLne : (L.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero L)
  rw [← mul_assoc (L.factorial : ℂ)⁻¹, inv_mul_cancel₀ hLne, one_mul]
  rw [hcfac n, Complex.ofReal_inv, Complex.ofReal_prod, ← Finset.prod_inv_distrib,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [div_eq_inv_mul]

private theorem exists_fockNumberBasis_expVec (N : ℕ) :
    ∃ e : HilbertBasis (Fin N → ℕ) ℂ (BoseFockSpace (EuclideanSpace ℂ (Fin N))),
      ∀ (n : Fin N → ℕ) (w : EuclideanSpace ℂ (Fin N)),
        inner ℂ (e n) (CoherentStatesWeyl.expVec w) =
          ∏ k : Fin N, (w.ofLp k) ^ (n k) / (Real.sqrt ((n k).factorial : ℝ) : ℂ) := by
  let multiIndexList : (Fin N → ℕ) → List (Fin N) :=
    fun m => (List.finRange N).flatMap (fun k => List.replicate (m k) k)
  let c : (Fin N → ℕ) → ℝ :=
    fun m => Real.sqrt (∏ k : Fin N, ((m k).factorial : ℝ))
  let v : (Fin N → ℕ) → BoseFockSpace (EuclideanSpace ℂ (Fin N)) := fun m =>
    (((c m)⁻¹ : ℝ) : ℂ) •
      pureFock (EuclideanSpace ℂ (Fin N)) (multiIndexList m).length
        (fun i => EuclideanSpace.single ((multiIndexList m).get i) (1 : ℂ))
  have hc : ∀ n, 0 < c n := fun n => Real.sqrt_pos.mpr (fockNumberNormFactor_pos n)
  have hcsq : ∀ n, c n ^ 2 = ∏ k : Fin N, ((n k).factorial : ℝ) := fun n =>
    Real.sq_sqrt (fockNumberNormFactor_pos n).le
  have hcfac : ∀ n, c n = ∏ k : Fin N, Real.sqrt ((n k).factorial : ℝ) := by
    intro n
    dsimp only [c]
    have hprod_sqrt : ∀ s : Finset (Fin N),
        Real.sqrt (∏ k ∈ s, ((n k).factorial : ℝ)) =
          ∏ k ∈ s, Real.sqrt ((n k).factorial : ℝ) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.prod_insert ha,
          Real.sqrt_mul (Nat.cast_nonneg _), ih]
    exact hprod_sqrt Finset.univ
  let e := HilbertBasis.mkOfOrthogonalEqBot
    (fockNumberVec_orthonormal N c hc hcsq v (fun _ => rfl))
    (fockNumberVec_orth_eq_bot N c hc v (fun _ => rfl))
  refine ⟨e, fun n w => ?_⟩
  simpa only [e, HilbertBasis.coe_mkOfOrthogonalEqBot] using
    inner_fockNumberVec_expVec N c hcfac v (fun _ => rfl) n w

private theorem hasSum_fin_pi_prod {α : Type*} [NormedField α] [CompleteSpace α]
    {N : ℕ} (f : Fin N → ℕ → α) (s : Fin N → α)
    (hf : ∀ k, HasSum (f k) (s k))
    (hnorm : ∀ k, Summable (fun m => ‖f k m‖)) :
    HasSum (fun n : Fin N → ℕ => ∏ k : Fin N, f k (n k)) (∏ k : Fin N, s k) ∧
    Summable (fun n : Fin N → ℕ => ‖∏ k : Fin N, f k (n k)‖) := by
  induction N with
  | zero =>
    constructor
    · have h1 : (fun _ : Fin 0 → ℕ => (1 : α)) = fun n => if n = Fin.elim0 then 1 else 0 := by
        funext n
        simp [Subsingleton.elim n Fin.elim0]
      simpa only [Finset.univ_eq_empty, Finset.prod_empty, h1] using
        hasSum_ite_eq (Fin.elim0 : Fin 0 → ℕ) (1 : α)
    · exact (hasSum_fintype _).summable
  | succ N ih =>
    obtain ⟨ihSum, ihNorm⟩ := ih (fun k => f k.succ) (fun k => s k.succ)
      (fun k => hf k.succ) (fun k => hnorm k.succ)
    let e : (Fin (N + 1) → ℕ) ≃ ℕ × (Fin N → ℕ) :=
      { toFun := fun n => (n 0, fun k => n k.succ)
        invFun := fun p => Fin.cons p.1 p.2
        left_inv := fun n => by ext i; exact Fin.cases rfl (fun _ => rfl) i
        right_inv := fun p => by ext <;> rfl }
    have hprod_norm : Summable (fun p : ℕ × (Fin N → ℕ) =>
        ‖f 0 p.1‖ * ‖∏ k : Fin N, f k.succ (p.2 k)‖) :=
      (hnorm 0).mul_of_nonneg ihNorm (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
    have hprod_sum : Summable (fun p : ℕ × (Fin N → ℕ) =>
        f 0 p.1 * ∏ k : Fin N, f k.succ (p.2 k)) := by
      refine Summable.of_norm ?_
      simpa only [norm_mul] using hprod_norm
    have hpair : HasSum (fun p : ℕ × (Fin N → ℕ) =>
        f 0 p.1 * ∏ k : Fin N, f k.succ (p.2 k)) (s 0 * ∏ k : Fin N, s k.succ) :=
      (hf 0).mul ihSum hprod_sum
    constructor
    · rw [Fin.prod_univ_succ]
      refine (e.hasSum_iff.mpr hpair).congr_fun fun n => ?_
      dsimp only [e, Function.comp_def]
      exact Fin.prod_univ_succ (fun k => f k (n k))
    · refine (e.summable_iff.mpr hprod_norm).congr fun n => ?_
      change ‖f 0 (n 0)‖ * ‖∏ k : Fin N, f k.succ (n k.succ)‖ = ‖∏ k : Fin (N + 1), f k (n k)‖
      rw [← norm_mul, ← Fin.prod_univ_succ (fun k => f k (n k))]

private theorem summable_inv_sqrt_factorial :
    Summable (fun m : ℕ =>
      if 0 < Real.sqrt (m.factorial : ℝ) then (Real.sqrt (m.factorial : ℝ))⁻¹ else 0) := by
  have heq : (fun m : ℕ =>
      if 0 < Real.sqrt (m.factorial : ℝ) then (Real.sqrt (m.factorial : ℝ))⁻¹ else 0) =
      fun m : ℕ => (Real.sqrt (m.factorial : ℝ))⁻¹ :=
    funext fun m => ite_eq_left (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.factorial_pos m)))
  rw [heq]
  have hsq := Real.summable_pow_div_factorial (4 : ℝ)
  obtain ⟨C, hC⟩ : ∃ C : ℝ, ∀ m : ℕ, (4 : ℝ) ^ m / (m.factorial : ℝ) ≤ C := by
    have ht : Tendsto (fun m : ℕ => (4 : ℝ) ^ m / (m.factorial : ℝ)) atTop (𝓝 0) :=
      hsq.tendsto_atTop_zero
    obtain ⟨M, hM⟩ := eventually_atTop.mp ((tendsto_order.mp ht).2 1 zero_lt_one)
    refine ⟨max 1 (∑ m ∈ Finset.range M, (4 : ℝ) ^ m / (m.factorial : ℝ)), fun m => ?_⟩
    by_cases hm : m < M
    · exact le_trans (Finset.single_le_sum (f := fun k => (4 : ℝ) ^ k / (k.factorial : ℝ))
        (fun k _ => by positivity) (Finset.mem_range.mpr hm)) (le_max_right _ _)
    · exact (hM m (not_lt.mp hm)).le.trans (le_max_left _ _)
  have hCnn : 0 ≤ C :=
    (by positivity : (0 : ℝ) ≤ (4 : ℝ) ^ 0 / ((0 : ℕ).factorial : ℝ)).trans (hC 0)
  refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun m => ?_)
    ((summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)).mul_left (Real.sqrt C))
  have h1 : ((Real.sqrt (m.factorial : ℝ))⁻¹) ^ 2 ≤ (Real.sqrt C * (1 / 2 : ℝ) ^ m) ^ 2 := by
    rw [inv_pow, Real.sq_sqrt (Nat.cast_nonneg _), mul_pow, Real.sq_sqrt hCnn,
      show ((1 / 2 : ℝ) ^ m) ^ 2 = ((4 : ℝ) ^ m)⁻¹ by
        rw [← pow_mul, mul_comm m 2, pow_mul, ← inv_pow]; norm_num]
    have h4pos : (0 : ℝ) < (4 : ℝ) ^ m := by positivity
    rw [← div_eq_mul_inv, le_div_iff₀ h4pos]
    calc (m.factorial : ℝ)⁻¹ * (4 : ℝ) ^ m = (4 : ℝ) ^ m / (m.factorial : ℝ) := by
          rw [div_eq_mul_inv, mul_comm]
      _ ≤ C := hC m
  nlinarith [inv_nonneg.mpr (Real.sqrt_nonneg (m.factorial : ℝ)),
    mul_nonneg (Real.sqrt_nonneg C) (pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) m)]

private theorem exists_torusAvg :
    ∃ avg : ∀ N : ℕ, ((Fin N → ℝ) → ℂ) → ℂ,
      (∀ g, avg 0 g = g Fin.elim0) ∧
      (∀ (N : ℕ) (g : (Fin (N + 1) → ℝ) → ℂ),
        avg (N + 1) g = ((2 * Real.pi : ℝ)⁻¹ : ℂ) *
          ∫ t in (0 : ℝ)..(2 * Real.pi), avg N (fun θ => g (Fin.cons t θ))) := by
  let avg : ∀ N : ℕ, ((Fin N → ℝ) → ℂ) → ℂ :=
    Nat.rec (fun g => g Fin.elim0)
      (fun _ ih g => ((2 * Real.pi : ℝ)⁻¹ : ℂ) *
        ∫ t in (0 : ℝ)..(2 * Real.pi), ih (fun θ => g (Fin.cons t θ)))
  exact ⟨avg, fun _ => rfl, fun _ _ => rfl⟩

private theorem torusAvg_const_mul_prod (avg : ∀ N : ℕ, ((Fin N → ℝ) → ℂ) → ℂ)
    (havg0 : ∀ g, avg 0 g = g Fin.elim0)
    (havgs : ∀ (N : ℕ) (g : (Fin (N + 1) → ℝ) → ℂ),
      avg (N + 1) g = ((2 * Real.pi : ℝ)⁻¹ : ℂ) *
        ∫ t in (0 : ℝ)..(2 * Real.pi), avg N (fun θ => g (Fin.cons t θ)))
    {N : ℕ} (c : ℂ) (g : Fin N → ℝ → ℂ) :
    avg N (fun θ : Fin N → ℝ => c * ∏ k : Fin N, g k (θ k)) =
      c * ∏ k : Fin N, (((2 * Real.pi : ℝ)⁻¹ : ℂ) * ∫ t in (0 : ℝ)..(2 * Real.pi), g k t) := by
  induction N generalizing c with
  | zero =>
    simp [havg0]
  | succ N ih =>
    rw [havgs]
    have hfun : (fun t : ℝ => avg N (fun θ : Fin N → ℝ =>
        c * ∏ k : Fin (N + 1), g k (Fin.cons (α := fun _ => ℝ) t θ k))) =
        fun t : ℝ => (c * g 0 t) * ∏ k : Fin N,
          (((2 * Real.pi : ℝ)⁻¹ : ℂ) * ∫ s in (0 : ℝ)..(2 * Real.pi), g k.succ s) := by
      funext t
      have hrewrite : (fun θ : Fin N → ℝ =>
            c * ∏ k : Fin (N + 1), g k (Fin.cons (α := fun _ => ℝ) t θ k)) =
          fun θ : Fin N → ℝ => (c * g 0 t) * ∏ k : Fin N, g k.succ (θ k) := by
        funext θ
        rw [Fin.prod_univ_succ, mul_assoc]
        rfl
      rw [hrewrite, ih (c * g 0 t) (fun k => g k.succ)]
    rw [hfun, intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul,
      Fin.prod_univ_succ]
    ring

private theorem intervalIntegral_exp_int_mul (k : ℤ) :
    (((2 * Real.pi : ℝ)⁻¹ : ℂ) *
      ∫ t in (0 : ℝ)..(2 * Real.pi), Complex.exp (Complex.I * (k : ℂ) * (t : ℂ))) =
      if k = 0 then 1 else 0 := by
  have hpi : (2 * (Real.pi : ℂ)) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne')
  by_cases hk : k = 0
  · subst hk
    simp only [Int.cast_zero, mul_zero, zero_mul, Complex.exp_zero,
      intervalIntegral.integral_const, sub_zero, Complex.real_smul, mul_one, ↓reduceIte]
    push_cast
    exact inv_mul_cancel₀ hpi
  · simp only [hk, ↓reduceIte]
    have hkC : (k : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hk
    have hIk : Complex.I * (k : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero hkC
    let F : ℝ → ℂ := fun t => (Complex.I * (k : ℂ))⁻¹ * Complex.exp (Complex.I * (k : ℂ) * (t : ℂ))
    have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
        HasDerivAt F (Complex.exp (Complex.I * (k : ℂ) * (t : ℂ))) t := by
      intro t _
      have h1 : HasDerivAt (fun s : ℝ => Complex.I * (k : ℂ) * (s : ℂ))
          (Complex.I * (k : ℂ)) t := by
        simpa only [Complex.ofRealCLM_apply, Complex.ofReal_one, mul_one] using
          (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul (Complex.I * (k : ℂ))
      have h2 := (h1.cexp).const_mul (Complex.I * (k : ℂ))⁻¹
      refine h2.congr_deriv ?_
      rw [← mul_assoc, mul_right_comm, inv_mul_cancel₀ hIk, one_mul]
    have hint : IntervalIntegrable (fun t : ℝ => Complex.exp (Complex.I * (k : ℂ) * (t : ℂ)))
        volume 0 (2 * Real.pi) :=
      (Complex.continuous_exp.comp
        (continuous_const.mul Complex.continuous_ofReal)).intervalIntegrable _ _
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    have hexp : Complex.exp (Complex.I * (k : ℂ) * ((2 * Real.pi : ℝ) : ℂ)) = 1 := by
      have hrew : Complex.I * (k : ℂ) * ((2 * Real.pi : ℝ) : ℂ) =
          (k : ℂ) * (2 * Real.pi * Complex.I) := by push_cast; ring
      rw [hrew]
      exact Complex.exp_int_mul_two_pi_mul_I k
    dsimp only [F]
    rw [hexp]
    simp

private theorem norm_exp_I_mul_real (r : ℝ) : ‖Complex.exp (Complex.I * (r : ℂ))‖ = 1 := by
  rw [mul_comm, Complex.norm_exp_ofReal_mul_I]

private theorem continuous_finCons_real {M : ℕ} {X : Type*} [TopologicalSpace X]
    {f : X → ℝ} {g : X → Fin M → ℝ} (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun x => Fin.cons (α := fun _ => ℝ) (f x) (g x)) :=
  continuous_pi fun i => Fin.cases hf (fun j => (continuous_apply j).comp hg) i

private theorem torusAvg_const_mul (avg : ∀ N : ℕ, ((Fin N → ℝ) → ℂ) → ℂ)
    (havg0 : ∀ g, avg 0 g = g Fin.elim0)
    (havgs : ∀ (N : ℕ) (g : (Fin (N + 1) → ℝ) → ℂ),
      avg (N + 1) g = ((2 * Real.pi : ℝ)⁻¹ : ℂ) *
        ∫ t in (0 : ℝ)..(2 * Real.pi), avg N (fun θ => g (Fin.cons t θ)))
    {M : ℕ} (c : ℂ) (g : (Fin M → ℝ) → ℂ) :
    avg M (fun θ => c * g θ) = c * avg M g := by
  induction M with
  | zero => rw [havg0, havg0]
  | succ M ihM =>
    rw [havgs, havgs]
    simp_rw [ihM, intervalIntegral.integral_const_mul]
    ring

private theorem norm_torusAvg_le (avg : ∀ N : ℕ, ((Fin N → ℝ) → ℂ) → ℂ)
    (havg0 : ∀ g, avg 0 g = g Fin.elim0)
    (havgs : ∀ (N : ℕ) (g : (Fin (N + 1) → ℝ) → ℂ),
      avg (N + 1) g = ((2 * Real.pi : ℝ)⁻¹ : ℂ) *
        ∫ t in (0 : ℝ)..(2 * Real.pi), avg N (fun θ => g (Fin.cons t θ)))
    {M : ℕ} (g : (Fin M → ℝ) → ℂ) {C : ℝ}
    (hle : ∀ θ, ‖g θ‖ ≤ C) : ‖avg M g‖ ≤ C := by
  induction M with
  | zero => rw [havg0]; exact hle Fin.elim0
  | succ M ihM =>
    rw [havgs, norm_mul, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg (mul_pos two_pos Real.pi_pos).le]
    have hle_int := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ))
      (b := 2 * Real.pi) (C := C)
      (f := fun s => avg M (fun θ => g (Fin.cons (α := fun _ => ℝ) s θ)))
      (fun s _ => ihM (fun θ => g (Fin.cons (α := fun _ => ℝ) s θ))
        (fun θ => hle (Fin.cons (α := fun _ => ℝ) s θ)))
    rw [sub_zero, abs_of_pos (mul_pos two_pos Real.pi_pos)] at hle_int
    calc (2 * Real.pi)⁻¹ * ‖∫ s in (0 : ℝ)..(2 * Real.pi),
            avg M (fun θ => g (Fin.cons (α := fun _ => ℝ) s θ))‖
        ≤ (2 * Real.pi)⁻¹ * (C * (2 * Real.pi)) :=
          mul_le_mul_of_nonneg_left hle_int (inv_nonneg.mpr (mul_pos two_pos Real.pi_pos).le)
      _ = C := by
          have hpi : (2 * Real.pi : ℝ) ≠ 0 := (mul_pos two_pos Real.pi_pos).ne'
          field_simp [hpi]

private theorem continuous_torusAvg (avg : ∀ N : ℕ, ((Fin N → ℝ) → ℂ) → ℂ)
    (havg0 : ∀ g, avg 0 g = g Fin.elim0)
    (havgs : ∀ (N : ℕ) (g : (Fin (N + 1) → ℝ) → ℂ),
      avg (N + 1) g = ((2 * Real.pi : ℝ)⁻¹ : ℂ) *
        ∫ t in (0 : ℝ)..(2 * Real.pi), avg N (fun θ => g (Fin.cons t θ)))
    {M : ℕ} {X : Type*} [TopologicalSpace X]
    (g : X → (Fin M → ℝ) → ℂ) (hg : Continuous (Function.uncurry g)) :
    Continuous (fun x => avg M (g x)) := by
  induction M generalizing X with
  | zero =>
    simp_rw [havg0]
    exact hg.comp (continuous_id.prodMk continuous_const)
  | succ M ihM =>
    simp_rw [havgs]
    apply continuous_const.mul
    have hc : Continuous (fun p : X × ℝ => avg M (fun θ : Fin M → ℝ =>
        g p.1 (Fin.cons (α := fun _ => ℝ) p.2 θ))) := by
      apply ihM (fun p : X × ℝ => fun θ => g p.1 (Fin.cons (α := fun _ => ℝ) p.2 θ))
      exact hg.comp ((continuous_fst.comp continuous_fst).prodMk
        (continuous_finCons_real (continuous_snd.comp continuous_fst) continuous_snd))
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hc 0 (2 * Real.pi)

private theorem torusAvg_tsum (avg : ∀ N : ℕ, ((Fin N → ℝ) → ℂ) → ℂ)
    (havg0 : ∀ g, avg 0 g = g Fin.elim0)
    (havgs : ∀ (N : ℕ) (g : (Fin (N + 1) → ℝ) → ℂ),
      avg (N + 1) g = ((2 * Real.pi : ℝ)⁻¹ : ℂ) *
        ∫ t in (0 : ℝ)..(2 * Real.pi), avg N (fun θ => g (Fin.cons t θ)))
    {K : ℕ} (G : ℕ → (Fin K → ℝ) → ℂ) (B : ℕ → ℝ)
    (hB : Summable B) (hG_le : ∀ n0, ∀ θ, ‖G n0 θ‖ ≤ B n0)
    (hG_cont : ∀ n0, Continuous (G n0)) :
    avg K (fun θ : Fin K → ℝ => ∑' n0 : ℕ, G n0 θ) = ∑' n0 : ℕ, avg K (G n0) := by
  induction K with
  | zero => simp_rw [havg0]
  | succ K ihK =>
    simp_rw [havgs]
    have hstep (s : ℝ) :
        avg K (fun θ : Fin K → ℝ => ∑' n0 : ℕ, G n0 (Fin.cons (α := fun _ => ℝ) s θ)) =
          ∑' n0 : ℕ, avg K (fun θ : Fin K → ℝ => G n0 (Fin.cons (α := fun _ => ℝ) s θ)) :=
      ihK (fun n0 θ => G n0 (Fin.cons (α := fun _ => ℝ) s θ))
        (fun n0 θ => hG_le n0 (Fin.cons (α := fun _ => ℝ) s θ))
        (fun n0 => (hG_cont n0).comp (continuous_finCons_real continuous_const continuous_id))
    simp_rw [hstep]
    have hBnn (n0 : ℕ) : 0 ≤ B n0 :=
      (norm_nonneg _).trans (hG_le n0 (fun _ => 0))
    have hdom := intervalIntegral.hasSum_integral_of_dominated_convergence
      (μ := volume) (a := (0 : ℝ)) (b := 2 * Real.pi)
      (F := fun n0 s => avg K (fun θ => G n0 (Fin.cons (α := fun _ => ℝ) s θ)))
      (f := fun s => ∑' n0 : ℕ, avg K (fun θ => G n0 (Fin.cons (α := fun _ => ℝ) s θ)))
      (bound := fun n0 _ => B n0)
      (fun n0 => (continuous_torusAvg avg havg0 havgs
        (fun s θ => G n0 (Fin.cons (α := fun _ => ℝ) s θ))
        ((hG_cont n0).comp
          (continuous_finCons_real continuous_fst continuous_snd))).aestronglyMeasurable)
      (fun n0 => Filter.Eventually.of_forall fun s _ =>
        norm_torusAvg_le avg havg0 havgs _ (fun θ => hG_le n0 (Fin.cons (α := fun _ => ℝ) s θ)))
      (Filter.Eventually.of_forall fun _ _ => hB)
      intervalIntegrable_const
      (Filter.Eventually.of_forall fun s _ =>
        (Summable.of_norm_bounded hB fun n0 =>
          norm_torusAvg_le avg havg0 havgs _
            (fun θ => hG_le n0 (Fin.cons (α := fun _ => ℝ) s θ))).hasSum)
    exact (hdom.mul_left (((2 * Real.pi : ℝ)⁻¹ : ℂ))).tsum_eq.symm

private theorem torusAvg_fourier_tsum (avg : ∀ N : ℕ, ((Fin N → ℝ) → ℂ) → ℂ)
    (havg0 : ∀ g, avg 0 g = g Fin.elim0)
    (havgs : ∀ (N : ℕ) (g : (Fin (N + 1) → ℝ) → ℂ),
      avg (N + 1) g = ((2 * Real.pi : ℝ)⁻¹ : ℂ) *
        ∫ t in (0 : ℝ)..(2 * Real.pi), avg N (fun θ => g (Fin.cons t θ)))
    {N : ℕ} (F : (Fin N → ℕ) → ℂ)
    (hF : Summable (fun n => ‖F n‖)) (m : Fin N → ℕ) :
    avg N (fun θ : Fin N → ℝ =>
      (∑' n : Fin N → ℕ, F n * ∏ k : Fin N, Complex.exp (Complex.I * (n k : ℂ) * (θ k : ℂ))) *
      ∏ k : Fin N, Complex.exp (-Complex.I * (m k : ℂ) * (θ k : ℂ))) = F m := by
  induction N with
  | zero =>
    simp only [havg0, Finset.univ_eq_empty, Finset.prod_empty, mul_one]
    rw [tsum_eq_single m (fun n hn => absurd (Subsingleton.elim n m) hn)]
  | succ N ih =>
    let e : (Fin (N + 1) → ℕ) ≃ ℕ × (Fin N → ℕ) :=
      { toFun := fun n => (n 0, fun k => n k.succ)
        invFun := fun p => Fin.cons (α := fun _ => ℕ) p.1 p.2
        left_inv := fun n => by ext i; exact Fin.cases rfl (fun _ => rfl) i
        right_inv := fun p => by ext <;> rfl }
    have hF' : Summable (fun p : ℕ × (Fin N → ℕ) => ‖F (Fin.cons (α := fun _ => ℕ) p.1 p.2)‖) :=
      e.symm.summable_iff.mpr hF
    have hpair_split := (summable_prod_of_nonneg
      (f := fun p : ℕ × (Fin N → ℕ) => ‖F (Fin.cons (α := fun _ => ℕ) p.1 p.2)‖)
      (fun _ => norm_nonneg _)).mp hF'
    have hslice_norm : ∀ n0 : ℕ, Summable (fun n' : Fin N → ℕ =>
        ‖F (Fin.cons (α := fun _ => ℕ) n0 n')‖) := hpair_split.1
    have houter_norm : Summable (fun n0 : ℕ =>
        ∑' n' : Fin N → ℕ, ‖F (Fin.cons (α := fun _ => ℕ) n0 n')‖) := hpair_split.2
    have hnorm_prod_exp (K : ℕ) (a : Fin K → ℕ) (φ : Fin K → ℝ) :
        ‖∏ k : Fin K, Complex.exp (Complex.I * (a k : ℂ) * (φ k : ℂ))‖ = 1 := by
      rw [norm_prod]
      apply Finset.prod_eq_one
      intro k _
      have hrew : Complex.I * (a k : ℂ) * (φ k : ℂ) =
          Complex.I * (((a k : ℝ) * φ k : ℝ) : ℂ) := by push_cast; ring
      rw [hrew, norm_exp_I_mul_real]
    have hnorm_prod_neg (K : ℕ) (a : Fin K → ℕ) (φ : Fin K → ℝ) :
        ‖∏ k : Fin K, Complex.exp (-Complex.I * (a k : ℂ) * (φ k : ℂ))‖ = 1 := by
      rw [norm_prod]
      apply Finset.prod_eq_one
      intro k _
      have hrew : -Complex.I * (a k : ℂ) * (φ k : ℂ) =
          Complex.I * ((-((a k : ℝ) * φ k) : ℝ) : ℂ) := by push_cast; ring
      rw [hrew, norm_exp_I_mul_real]
    have hrewrite (t : ℝ) (θ : Fin N → ℝ) :
        (∑' n : Fin (N + 1) → ℕ, F n * ∏ k : Fin (N + 1),
          Complex.exp (Complex.I * (n k : ℂ) * (Fin.cons (α := fun _ => ℝ) t θ k : ℂ))) *
        ∏ k : Fin (N + 1),
          Complex.exp (-Complex.I * (m k : ℂ) * (Fin.cons (α := fun _ => ℝ) t θ k : ℂ)) =
        ∑' n0 : ℕ, Complex.exp (Complex.I * (((n0 : ℤ) - (m 0 : ℤ) : ℤ) : ℂ) * (t : ℂ)) *
          ((∑' n' : Fin N → ℕ, F (Fin.cons (α := fun _ => ℕ) n0 n') *
              ∏ k : Fin N, Complex.exp (Complex.I * (n' k : ℂ) * (θ k : ℂ))) *
            ∏ k : Fin N, Complex.exp (-Complex.I * (m k.succ : ℂ) * (θ k : ℂ))) := by
      have hsum_all : Summable (fun n : Fin (N + 1) → ℕ =>
          F n * ∏ k : Fin (N + 1),
            Complex.exp (Complex.I * (n k : ℂ) * (Fin.cons (α := fun _ => ℝ) t θ k : ℂ))) :=
        Summable.of_norm (hF.congr fun n => by
          rw [norm_mul, hnorm_prod_exp (N + 1) n (Fin.cons (α := fun _ => ℝ) t θ), mul_one])
      rw [← tsum_mul_right, ← e.symm.tsum_eq]
      have hsum_pair : Summable (fun p : ℕ × (Fin N → ℕ) =>
          F (e.symm p) *
            (∏ k : Fin (N + 1),
              Complex.exp (Complex.I * (e.symm p k : ℂ) * (Fin.cons (α := fun _ => ℝ) t θ k : ℂ))) *
            ∏ k : Fin (N + 1),
              Complex.exp (-Complex.I * (m k : ℂ) * (Fin.cons (α := fun _ => ℝ) t θ k : ℂ))) :=
        e.symm.summable_iff.mpr (hsum_all.mul_right _)
      rw [hsum_pair.tsum_prod]
      refine tsum_congr fun n0 => ?_
      rw [← tsum_mul_right, ← tsum_mul_left]
      refine tsum_congr fun n' => ?_
      dsimp only [e]
      rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      have hexp0 : Complex.exp (Complex.I * (n0 : ℂ) * (t : ℂ)) *
          Complex.exp (-Complex.I * (m 0 : ℂ) * (t : ℂ)) =
          Complex.exp (Complex.I * (((n0 : ℤ) - (m 0 : ℤ) : ℤ) : ℂ) * (t : ℂ)) := by
        rw [← Complex.exp_add]
        congr 1
        push_cast
        ring
      calc F (Fin.cons (α := fun _ => ℕ) n0 n') *
            (Complex.exp (Complex.I * (n0 : ℂ) * (t : ℂ)) *
              ∏ i : Fin N, Complex.exp (Complex.I * (n' i : ℂ) * (θ i : ℂ))) *
            (Complex.exp (-Complex.I * (m 0 : ℂ) * (t : ℂ)) *
              ∏ i : Fin N, Complex.exp (-Complex.I * (m i.succ : ℂ) * (θ i : ℂ)))
          = (Complex.exp (Complex.I * (n0 : ℂ) * (t : ℂ)) *
              Complex.exp (-Complex.I * (m 0 : ℂ) * (t : ℂ))) *
            (F (Fin.cons (α := fun _ => ℕ) n0 n') *
              (∏ i : Fin N, Complex.exp (Complex.I * (n' i : ℂ) * (θ i : ℂ))) *
              ∏ i : Fin N, Complex.exp (-Complex.I * (m i.succ : ℂ) * (θ i : ℂ))) := by ring
        _ = _ := by rw [hexp0]
    have hinner_avg (t : ℝ) :
        avg N (fun θ : Fin N → ℝ =>
          (∑' n : Fin (N + 1) → ℕ, F n * ∏ k : Fin (N + 1),
            Complex.exp (Complex.I * (n k : ℂ) * (Fin.cons (α := fun _ => ℝ) t θ k : ℂ))) *
          ∏ k : Fin (N + 1),
            Complex.exp (-Complex.I * (m k : ℂ) * (Fin.cons (α := fun _ => ℝ) t θ k : ℂ))) =
        ∑' n0 : ℕ, Complex.exp (Complex.I * (((n0 : ℤ) - (m 0 : ℤ) : ℤ) : ℂ) * (t : ℂ)) *
          F (Fin.cons (α := fun _ => ℕ) n0 (fun k => m k.succ)) := by
      have hG_cont (n0 : ℕ) : Continuous (fun θ : Fin N → ℝ =>
          Complex.exp (Complex.I * (((n0 : ℤ) - (m 0 : ℤ) : ℤ) : ℂ) * (t : ℂ)) *
          ((∑' n' : Fin N → ℕ, F (Fin.cons (α := fun _ => ℕ) n0 n') *
              ∏ k : Fin N, Complex.exp (Complex.I * (n' k : ℂ) * (θ k : ℂ))) *
            ∏ k : Fin N, Complex.exp (-Complex.I * (m k.succ : ℂ) * (θ k : ℂ)))) := by
        apply continuous_const.mul
        apply Continuous.mul _ (by fun_prop)
        refine continuous_tsum (fun n' => by fun_prop) (hslice_norm n0) (fun n' θ => ?_)
        rw [norm_mul, hnorm_prod_exp N n' θ, mul_one]
      have hG_le (n0 : ℕ) (θ : Fin N → ℝ) :
          ‖Complex.exp (Complex.I * (((n0 : ℤ) - (m 0 : ℤ) : ℤ) : ℂ) * (t : ℂ)) *
          ((∑' n' : Fin N → ℕ, F (Fin.cons (α := fun _ => ℕ) n0 n') *
              ∏ k : Fin N, Complex.exp (Complex.I * (n' k : ℂ) * (θ k : ℂ))) *
            ∏ k : Fin N, Complex.exp (-Complex.I * (m k.succ : ℂ) * (θ k : ℂ)))‖ ≤
          ∑' n' : Fin N → ℕ, ‖F (Fin.cons (α := fun _ => ℕ) n0 n')‖ := by
        have h1 : ‖Complex.exp (Complex.I * (((n0 : ℤ) - (m 0 : ℤ) : ℤ) : ℂ) * (t : ℂ))‖ = 1 := by
          have hrew : Complex.I * (((n0 : ℤ) - (m 0 : ℤ) : ℤ) : ℂ) * (t : ℂ) =
              Complex.I * (((((n0 : ℤ) - (m 0 : ℤ) : ℤ) : ℝ) * t : ℝ) : ℂ) := by push_cast; ring
          rw [hrew, norm_exp_I_mul_real]
        rw [norm_mul, norm_mul, h1, one_mul, hnorm_prod_neg N (fun k => m k.succ) θ, mul_one]
        refine (norm_tsum_le_tsum_norm (by
          exact (hslice_norm n0).congr fun n' => by
            rw [norm_mul, hnorm_prod_exp N n' θ, mul_one])).trans_eq ?_
        refine tsum_congr fun n' => ?_
        rw [norm_mul, hnorm_prod_exp N n' θ, mul_one]
      rw [funext (hrewrite t), torusAvg_tsum avg havg0 havgs _ _ houter_norm hG_le hG_cont]
      refine tsum_congr fun n0 => ?_
      rw [torusAvg_const_mul avg havg0 havgs, ih (fun n' => F (Fin.cons (α := fun _ => ℕ) n0 n'))
        (hslice_norm n0) (fun k => m k.succ)]
    rw [havgs]
    simp_rw [hinner_avg]
    have hF_col : Summable (fun n0 : ℕ =>
        ‖F (Fin.cons (α := fun _ => ℕ) n0 (fun k => m k.succ))‖) :=
      hF.comp_injective (fun a b h => by
        have := congrFun h 0
        simpa using this)
    have hdom := intervalIntegral.hasSum_integral_of_dominated_convergence
      (μ := volume) (a := (0 : ℝ)) (b := 2 * Real.pi)
      (F := fun (n0 : ℕ) t => Complex.exp (Complex.I * (((n0 : ℤ) - (m 0 : ℤ) : ℤ) : ℂ) * (t : ℂ)) *
        F (Fin.cons (α := fun _ => ℕ) n0 (fun k => m k.succ)))
      (f := fun t => ∑' n0 : ℕ,
        Complex.exp (Complex.I * (((n0 : ℤ) - (m 0 : ℤ) : ℤ) : ℂ) * (t : ℂ)) *
          F (Fin.cons (α := fun _ => ℕ) n0 (fun k => m k.succ)))
      (bound := fun (n0 : ℕ) _ => ‖F (Fin.cons (α := fun _ => ℕ) n0 (fun k => m k.succ))‖)
      (fun n0 => ((Complex.continuous_exp.comp
        (continuous_const.mul Complex.continuous_ofReal)).mul
          continuous_const).aestronglyMeasurable)
      (fun n0 => Filter.Eventually.of_forall fun t _ => by
        rw [norm_mul]
        have h1 : ‖Complex.exp (Complex.I * (((n0 : ℤ) - (m 0 : ℤ) : ℤ) : ℂ) * (t : ℂ))‖ = 1 := by
          have hrew : Complex.I * (((n0 : ℤ) - (m 0 : ℤ) : ℤ) : ℂ) * (t : ℂ) =
              Complex.I * (((((n0 : ℤ) - (m 0 : ℤ) : ℤ) : ℝ) * t : ℝ) : ℂ) := by push_cast; ring
          rw [hrew, norm_exp_I_mul_real]
        rw [h1, one_mul])
      (Filter.Eventually.of_forall fun _ _ => hF_col)
      intervalIntegrable_const
      (Filter.Eventually.of_forall fun t _ =>
        (Summable.of_norm_bounded hF_col fun n0 => by
          rw [norm_mul]
          have h1 : ‖Complex.exp (Complex.I * (((n0 : ℤ) - (m 0 : ℤ) : ℤ) : ℂ) * (t : ℂ))‖ = 1 := by
            have hrew : Complex.I * (((n0 : ℤ) - (m 0 : ℤ) : ℤ) : ℂ) * (t : ℂ) =
                Complex.I * (((((n0 : ℤ) - (m 0 : ℤ) : ℤ) : ℝ) * t : ℝ) : ℂ) := by push_cast; ring
            rw [hrew, norm_exp_I_mul_real]
          rw [h1, one_mul]).hasSum)
    rw [← (hdom.mul_left (((2 * Real.pi : ℝ)⁻¹ : ℂ))).tsum_eq]
    have hterm : ∀ n0 : ℕ,
        (((2 * Real.pi : ℝ)⁻¹ : ℂ) *
          ∫ t in (0 : ℝ)..(2 * Real.pi),
            Complex.exp (Complex.I * (((n0 : ℤ) - (m 0 : ℤ) : ℤ) : ℂ) * (t : ℂ)) *
              F (Fin.cons (α := fun _ => ℕ) n0 (fun k => m k.succ))) =
        if n0 = m 0 then F (Fin.cons (α := fun _ => ℕ) (m 0) (fun k => m k.succ)) else 0 := by
      intro n0
      rw [intervalIntegral.integral_mul_const, ← mul_assoc, intervalIntegral_exp_int_mul]
      by_cases h0 : n0 = m 0
      · subst h0; simp
      · have hne : (n0 : ℤ) - (m 0 : ℤ) ≠ 0 := by omega
        simp [h0, hne]
    simp_rw [hterm]
    rw [tsum_ite_eq]
    congr 1
    ext i
    exact Fin.cases rfl (fun _ => rfl) i

private theorem intervalIntegral_laguerre_factor (α : ℂ) (m : ℕ) :
    (((2 * Real.pi : ℝ)⁻¹ : ℂ) *
      ∫ t in (0 : ℝ)..(2 * Real.pi),
        Complex.exp (-Complex.I * (m : ℂ) * (t : ℂ)) *
        Complex.exp (Complex.I * star α * Complex.exp (Complex.I * (t : ℂ))) *
        (Complex.exp (Complex.I * (t : ℂ)) + Complex.I * α) ^ m) =
      ∑ p ∈ Finset.range (m + 1),
        (m.choose p : ℂ) * (-(‖α‖ ^ 2 : ℝ) : ℂ) ^ p / (p.factorial : ℂ) := by
  have hexp_sum (t : ℝ) :
      HasSum (fun p : ℕ =>
        Complex.exp (-Complex.I * (m : ℂ) * (t : ℂ)) *
        (((Complex.I * star α) ^ p / (p.factorial : ℂ)) *
          Complex.exp (Complex.I * (p : ℂ) * (t : ℂ))) *
        (Complex.exp (Complex.I * (t : ℂ)) + Complex.I * α) ^ m)
      (Complex.exp (-Complex.I * (m : ℂ) * (t : ℂ)) *
        Complex.exp (Complex.I * star α * Complex.exp (Complex.I * (t : ℂ))) *
        (Complex.exp (Complex.I * (t : ℂ)) + Complex.I * α) ^ m) := by
    have hs : HasSum (fun p : ℕ => (Complex.I * star α * Complex.exp (Complex.I * (t : ℂ))) ^ p /
        (p.factorial : ℂ))
        (Complex.exp (Complex.I * star α * Complex.exp (Complex.I * (t : ℂ)))) := by
      rw [Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum_div]
      exact (NormedSpace.expSeries_div_summable (𝔸 := ℂ) _).hasSum
    have hs' := (hs.mul_left (Complex.exp (-Complex.I * (m : ℂ) * (t : ℂ)))).mul_right
      ((Complex.exp (Complex.I * (t : ℂ)) + Complex.I * α) ^ m)
    refine hs'.congr_fun fun p => ?_
    have h1 : (Complex.I * star α * Complex.exp (Complex.I * (t : ℂ))) ^ p =
        (Complex.I * star α) ^ p * Complex.exp (Complex.I * (p : ℂ) * (t : ℂ)) := by
      rw [mul_pow, ← Complex.exp_natCast_mul]
      congr 2
      ring
    rw [h1, mul_div_right_comm]
  have hbound : Summable (fun p : ℕ => (‖α‖ ^ p / (p.factorial : ℝ)) * (1 + ‖α‖) ^ m) :=
    (Real.summable_pow_div_factorial ‖α‖).mul_right _
  have hdom := intervalIntegral.hasSum_integral_of_dominated_convergence
    (μ := volume) (a := (0 : ℝ)) (b := 2 * Real.pi)
    (F := fun (p : ℕ) t =>
      Complex.exp (-Complex.I * (m : ℂ) * (t : ℂ)) *
      (((Complex.I * star α) ^ p / (p.factorial : ℂ)) *
        Complex.exp (Complex.I * (p : ℂ) * (t : ℂ))) *
      (Complex.exp (Complex.I * (t : ℂ)) + Complex.I * α) ^ m)
    (f := fun t =>
      Complex.exp (-Complex.I * (m : ℂ) * (t : ℂ)) *
      Complex.exp (Complex.I * star α * Complex.exp (Complex.I * (t : ℂ))) *
      (Complex.exp (Complex.I * (t : ℂ)) + Complex.I * α) ^ m)
    (bound := fun (p : ℕ) _ => (‖α‖ ^ p / (p.factorial : ℝ)) * (1 + ‖α‖) ^ m)
    (fun p => by fun_prop)
    (fun p => Filter.Eventually.of_forall fun t _ => by
      have hn1 : ‖Complex.exp (-Complex.I * (m : ℂ) * (t : ℂ))‖ = 1 := by
        have hrew : -Complex.I * (m : ℂ) * (t : ℂ) = ((-((m : ℝ) * t) : ℝ) : ℂ) * Complex.I := by
          push_cast; ring
        rw [hrew, Complex.norm_exp_ofReal_mul_I]
      have hn2 : ‖Complex.exp (Complex.I * (p : ℂ) * (t : ℂ))‖ = 1 := by
        have hrew : Complex.I * (p : ℂ) * (t : ℂ) = (((p : ℝ) * t : ℝ) : ℂ) * Complex.I := by
          push_cast; ring
        rw [hrew, Complex.norm_exp_ofReal_mul_I]
      have hn3 : ‖Complex.exp (Complex.I * (t : ℂ))‖ = 1 := by
        rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
      have hadd : ‖Complex.exp (Complex.I * (t : ℂ)) + Complex.I * α‖ ≤ 1 + ‖α‖ := by
        calc ‖Complex.exp (Complex.I * (t : ℂ)) + Complex.I * α‖
            ≤ ‖Complex.exp (Complex.I * (t : ℂ))‖ + ‖Complex.I * α‖ := norm_add_le _ _
          _ = 1 + ‖α‖ := by rw [hn3, norm_mul, Complex.norm_I, one_mul]
      rw [norm_mul, norm_mul, norm_mul, norm_div, norm_pow, norm_mul, Complex.norm_I, one_mul,
        norm_star, Complex.norm_natCast, hn1, one_mul, hn2, mul_one, norm_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hadd m) (by positivity))
    (Filter.Eventually.of_forall fun _ _ => hbound)
    intervalIntegrable_const
    (Filter.Eventually.of_forall fun t _ => hexp_sum t)
  rw [← (hdom.mul_left (((2 * Real.pi : ℝ)⁻¹ : ℂ))).tsum_eq]
  have hterm (p : ℕ) :
      (((2 * Real.pi : ℝ)⁻¹ : ℂ) *
        ∫ t in (0 : ℝ)..(2 * Real.pi),
          Complex.exp (-Complex.I * (m : ℂ) * (t : ℂ)) *
          (((Complex.I * star α) ^ p / (p.factorial : ℂ)) *
            Complex.exp (Complex.I * (p : ℂ) * (t : ℂ))) *
          (Complex.exp (Complex.I * (t : ℂ)) + Complex.I * α) ^ m) =
      if p ≤ m then (m.choose p : ℂ) * (-(‖α‖ ^ 2 : ℝ) : ℂ) ^ p / (p.factorial : ℂ) else 0 := by
    have hpow (t : ℝ) :
        Complex.exp (-Complex.I * (m : ℂ) * (t : ℂ)) *
        (((Complex.I * star α) ^ p / (p.factorial : ℂ)) *
          Complex.exp (Complex.I * (p : ℂ) * (t : ℂ))) *
        (Complex.exp (Complex.I * (t : ℂ)) + Complex.I * α) ^ m =
        ∑ q ∈ Finset.range (m + 1),
          (((Complex.I * star α) ^ p / (p.factorial : ℂ)) *
            (m.choose q : ℂ) * (Complex.I * α) ^ (m - q)) *
            Complex.exp (Complex.I * ((((p : ℤ) + (q : ℤ) - (m : ℤ)) : ℤ) : ℂ) * (t : ℂ)) := by
      rw [add_pow, Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [← Complex.exp_natCast_mul]
      have hexp : Complex.exp (-Complex.I * (m : ℂ) * (t : ℂ)) *
          Complex.exp (Complex.I * (p : ℂ) * (t : ℂ)) *
          Complex.exp ((q : ℂ) * (Complex.I * (t : ℂ))) =
          Complex.exp (Complex.I * ((((p : ℤ) + (q : ℤ) - (m : ℤ)) : ℤ) : ℂ) * (t : ℂ)) := by
        rw [← Complex.exp_add, ← Complex.exp_add]
        congr 1
        push_cast
        ring
      calc Complex.exp (-Complex.I * (m : ℂ) * (t : ℂ)) *
            (((Complex.I * star α) ^ p / (p.factorial : ℂ)) *
              Complex.exp (Complex.I * (p : ℂ) * (t : ℂ))) *
            (Complex.exp ((q : ℂ) * (Complex.I * (t : ℂ))) * (Complex.I * α) ^ (m - q) *
              (m.choose q : ℂ))
          = (((Complex.I * star α) ^ p / (p.factorial : ℂ)) * (m.choose q : ℂ) *
              (Complex.I * α) ^ (m - q)) *
            (Complex.exp (-Complex.I * (m : ℂ) * (t : ℂ)) *
              Complex.exp (Complex.I * (p : ℂ) * (t : ℂ)) *
              Complex.exp ((q : ℂ) * (Complex.I * (t : ℂ)))) := by ring
        _ = _ := by rw [hexp]
    simp_rw [hpow]
    rw [intervalIntegral.integral_finsetSum (fun q _ =>
      Continuous.intervalIntegrable (by fun_prop) _ _), Finset.mul_sum]
    have hq_term (q : ℕ) :
        (((2 * Real.pi : ℝ)⁻¹ : ℂ) *
          ∫ t in (0 : ℝ)..(2 * Real.pi),
            (((Complex.I * star α) ^ p / (p.factorial : ℂ)) * (m.choose q : ℂ) *
              (Complex.I * α) ^ (m - q)) *
              Complex.exp (Complex.I * ((((p : ℤ) + (q : ℤ) - (m : ℤ)) : ℤ) : ℂ) * (t : ℂ))) =
        if p + q = m then
          ((Complex.I * star α) ^ p / (p.factorial : ℂ)) *
            (m.choose q : ℂ) * (Complex.I * α) ^ (m - q)
        else 0 := by
      rw [intervalIntegral.integral_const_mul, mul_left_comm, intervalIntegral_exp_int_mul]
      have hiff : (p : ℤ) + (q : ℤ) - (m : ℤ) = 0 ↔ p + q = m := by omega
      by_cases h : p + q = m
      · simp only [hiff.mpr h, h, ↓reduceIte, mul_one]
      · simp only [mt hiff.mp h, h, ↓reduceIte, mul_zero]
    simp_rw [hq_term]
    by_cases hpm : p ≤ m
    · simp only [hpm, ↓reduceIte]
      rw [Finset.sum_eq_single (m - p)]
      · have hadd : p + (m - p) = m := by omega
        simp only [hadd, ↓reduceIte]
        rw [Nat.sub_sub_self hpm, Nat.choose_symm hpm]
        have hmul : (Complex.I * star α) ^ p * (Complex.I * α) ^ p = (-(‖α‖ ^ 2 : ℝ) : ℂ) ^ p := by
          rw [← mul_pow]
          congr 1
          have hst : star α * α = ((‖α‖ ^ 2 : ℝ) : ℂ) := by
            rw [Complex.star_def, Complex.conj_mul']
            push_cast
            rfl
          calc (Complex.I * star α) * (Complex.I * α) = Complex.I ^ 2 * (star α * α) := by ring
            _ = (-1) * ((‖α‖ ^ 2 : ℝ) : ℂ) := by rw [Complex.I_sq, hst]
            _ = (-(‖α‖ ^ 2 : ℝ) : ℂ) := by push_cast; ring
        calc (Complex.I * star α) ^ p / (p.factorial : ℂ) * (m.choose p : ℂ) * (Complex.I * α) ^ p
            = (m.choose p : ℂ) * ((Complex.I * star α) ^ p * (Complex.I * α) ^ p) /
                (p.factorial : ℂ) := by ring
          _ = _ := by rw [hmul]
      · intro q _ hqne
        have hne : p + q ≠ m := by omega
        simp only [hne, ↓reduceIte]
      · intro hnot
        exact absurd (Finset.mem_range.mpr (by omega)) hnot
    · simp only [hpm, ↓reduceIte]
      apply Finset.sum_eq_zero
      intro q _
      have hne : p + q ≠ m := by omega
      simp only [hne, ↓reduceIte]
  simp_rw [hterm]
  rw [tsum_eq_sum (s := Finset.range (m + 1)) (fun p hp => by
    have hnot : ¬ p ≤ m := by simp only [Finset.mem_range, not_lt] at hp; omega
    simp only [hnot, ↓reduceIte])]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hle : p ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)
  simp only [hle, ↓reduceIte]

private theorem inner_fockNumberBasis_standardModeWeyl (N : ℕ)
    (e : HilbertBasis (Fin N → ℕ) ℂ (BoseFockSpace (EuclideanSpace ℂ (Fin N))))
    (he : ∀ (n : Fin N → ℕ) (w : EuclideanSpace ℂ (Fin N)),
      inner ℂ (e n) (CoherentStatesWeyl.expVec w) =
        ∏ k : Fin N, (w.ofLp k) ^ (n k) / (Real.sqrt ((n k).factorial : ℝ) : ℂ))
    (ξ : Fin N ⊕ Fin N → ℝ) (m : Fin N → ℕ) :
    inner ℂ (e m) (standardModeWeyl N ξ (e m)) =
      ∏ k : Fin N,
        Complex.exp (-(1 / 2 : ℝ) * ‖(standardModeVec N ξ).ofLp k‖ ^ 2) *
          (∑ p ∈ Finset.range (m k + 1),
            ((m k).choose p : ℂ) * (-(‖(standardModeVec N ξ).ofLp k‖ ^ 2 : ℝ) : ℂ) ^ p /
              (p.factorial : ℂ)) := by
  let α : EuclideanSpace ℂ (Fin N) := standardModeVec N ξ
  let W : BoseFockSpace (EuclideanSpace ℂ (Fin N)) →L[ℂ]
      BoseFockSpace (EuclideanSpace ℂ (Fin N)) := standardModeWeyl N ξ
  let F : (Fin N → ℕ) → ℂ := fun n =>
    (∏ k : Fin N, ((Real.sqrt ((n k).factorial : ℝ) : ℂ))⁻¹) *
      inner ℂ (e m) (W (e n))
  have hW_norm (n : Fin N → ℕ) : ‖inner ℂ (e m) (W (e n))‖ ≤ 1 := by
    have h1 := norm_inner_le_norm (𝕜 := ℂ) (e m) (W (e n))
    have h2 : ‖W (e n)‖ = ‖e n‖ :=
      ((segalUnitaryGroup α).U 1).norm_apply _
    rw [h2, e.orthonormal.1 m, e.orthonormal.1 n, mul_one] at h1
    exact h1
  have hF_norm : Summable (fun n : Fin N → ℕ => ‖F n‖) := by
    have hinv_sum : Summable (fun k : ℕ => (Real.sqrt (k.factorial : ℝ))⁻¹) :=
      summable_inv_sqrt_factorial.congr fun k =>
        ite_eq_left (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.factorial_pos k)))
    have hprod := (hasSum_fin_pi_prod
      (fun (_ : Fin N) (k : ℕ) => (Real.sqrt (k.factorial : ℝ))⁻¹)
      (fun _ => ∑' k : ℕ, (Real.sqrt (k.factorial : ℝ))⁻¹)
      (fun _ => hinv_sum.hasSum)
      (fun _ => by
        simpa only [Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))] using
          hinv_sum)).2
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) hprod
    dsimp only [F]
    rw [norm_mul, norm_prod, Real.norm_of_nonneg (Finset.prod_nonneg fun k _ => by positivity)]
    calc (∏ k : Fin N, ‖((Real.sqrt ((n k).factorial : ℝ) : ℂ))⁻¹‖) *
            ‖inner ℂ (e m) (W (e n))‖
        ≤ (∏ k : Fin N, (Real.sqrt ((n k).factorial : ℝ))⁻¹) * 1 := by
          apply mul_le_mul _ (hW_norm n) (norm_nonneg _)
            (Finset.prod_nonneg fun k _ => by positivity)
          apply le_of_eq
          refine Finset.prod_congr rfl fun k _ => ?_
          rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      _ = _ := mul_one _
  have htheta (θ : Fin N → ℝ) :
      (∑' n : Fin N → ℕ, F n * ∏ k : Fin N, Complex.exp (Complex.I * (n k : ℂ) * (θ k : ℂ))) *
      ∏ k : Fin N, Complex.exp (-Complex.I * (m k : ℂ) * (θ k : ℂ)) =
      (Complex.exp (-(1 / 2 : ℝ) * ‖α‖ ^ 2) *
        ∏ k : Fin N, ((Real.sqrt ((m k).factorial : ℝ) : ℂ))⁻¹) *
      ∏ k : Fin N,
        Complex.exp (-Complex.I * (m k : ℂ) * (θ k : ℂ)) *
        Complex.exp (Complex.I * star (α.ofLp k) * Complex.exp (Complex.I * (θ k : ℂ))) *
        (Complex.exp (Complex.I * (θ k : ℂ)) + Complex.I * α.ofLp k) ^ (m k) := by
    let w : EuclideanSpace ℂ (Fin N) :=
      WithLp.toLp 2 (fun k => Complex.exp (Complex.I * (θ k : ℂ)))
    have hrepr : HasSum (fun n : Fin N → ℕ =>
        inner ℂ (e n) (CoherentStatesWeyl.expVec w) • e n)
        (CoherentStatesWeyl.expVec w) := by
      simpa only [e.repr_apply_apply] using e.hasSum_repr (CoherentStatesWeyl.expVec w)
    let L : BoseFockSpace (EuclideanSpace ℂ (Fin N)) →L[ℂ] ℂ :=
      (innerSL ℂ (e m)).comp W
    have hLsum := hrepr.map L L.continuous
    have hLterm (n : Fin N → ℕ) :
        L (inner ℂ (e n) (CoherentStatesWeyl.expVec w) • e n) =
        F n * ∏ k : Fin N, Complex.exp (Complex.I * (n k : ℂ) * (θ k : ℂ)) := by
      rw [map_smul, smul_eq_mul, he]
      dsimp only [F, L, ContinuousLinearMap.comp_apply, innerSL_apply_apply, w, WithLp.ofLp_toLp]
      have hp : (∏ k : Fin N, Complex.exp (Complex.I * (θ k : ℂ)) ^ (n k) /
          (Real.sqrt ((n k).factorial : ℝ) : ℂ)) =
          (∏ k : Fin N, ((Real.sqrt ((n k).factorial : ℝ) : ℂ))⁻¹) *
          ∏ k : Fin N, Complex.exp (Complex.I * (n k : ℂ) * (θ k : ℂ)) := by
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun k _ => ?_
        rw [← Complex.exp_natCast_mul, div_eq_inv_mul]
        congr 2
        ring
      rw [hp]
      ring
    have hLsum' : HasSum (fun n : Fin N → ℕ =>
        F n * ∏ k : Fin N, Complex.exp (Complex.I * (n k : ℂ) * (θ k : ℂ)))
        (L (CoherentStatesWeyl.expVec w)) :=
      hLsum.congr_fun fun n => (hLterm n).symm
    rw [hLsum'.tsum_eq]
    change inner ℂ (e m) (W (CoherentStatesWeyl.expVec w)) * _ = _
    dsimp only [W, standardModeWeyl]
    rw [CoherentStatesWeyl.segalUnitaryGroup_expVec, inner_smul_right, he]
    have hinner_αw : inner ℂ α w =
        ∑ k : Fin N, star (α.ofLp k) * Complex.exp (Complex.I * (θ k : ℂ)) := by
      rw [inner_euclidean_eq_star_dot]
      simp [dotProduct, w]
    have hαeq : standardModeVec N ξ = α := rfl
    rw [one_pow, one_div, Complex.ofReal_one, mul_one, hαeq, hinner_αw, Complex.exp_add,
      Finset.mul_sum, Complex.exp_sum]
    have hprod_rhs :
        (∏ k : Fin N, ((w + Complex.I • α).ofLp k) ^ (m k) /
          (Real.sqrt ((m k).factorial : ℝ) : ℂ)) =
        (∏ k : Fin N, ((Real.sqrt ((m k).factorial : ℝ) : ℂ))⁻¹) *
        ∏ k : Fin N, (Complex.exp (Complex.I * (θ k : ℂ)) + Complex.I * α.ofLp k) ^ (m k) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun k _ => ?_
      rw [div_eq_inv_mul]
      rfl
    rw [hprod_rhs]
    have hcombine :
        (∏ k : Fin N, Complex.exp (Complex.I *
          (star (α.ofLp k) * Complex.exp (Complex.I * (θ k : ℂ))))) *
        (∏ k : Fin N, (Complex.exp (Complex.I * (θ k : ℂ)) + Complex.I * α.ofLp k) ^ (m k)) *
        (∏ k : Fin N, Complex.exp (-Complex.I * (m k : ℂ) * (θ k : ℂ))) =
        ∏ k : Fin N,
          Complex.exp (-Complex.I * (m k : ℂ) * (θ k : ℂ)) *
          Complex.exp (Complex.I * star (α.ofLp k) * Complex.exp (Complex.I * (θ k : ℂ))) *
          (Complex.exp (Complex.I * (θ k : ℂ)) + Complex.I * α.ofLp k) ^ (m k) := by
      rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun k _ => ?_
      rw [mul_assoc Complex.I (star (α.ofLp k))]
      ring
    have hexp_norm : Complex.exp ((-(2⁻¹ * ‖α‖ ^ 2) : ℝ) : ℂ) =
        Complex.exp (-(1 / 2 : ℝ) * ‖α‖ ^ 2) := by
      congr 1; push_cast; ring
    rw [hexp_norm]
    calc Complex.exp (-(1 / 2 : ℝ) * ‖α‖ ^ 2) *
          (∏ k : Fin N, Complex.exp (Complex.I *
            (star (α.ofLp k) * Complex.exp (Complex.I * (θ k : ℂ))))) *
          ((∏ k : Fin N, ((Real.sqrt ((m k).factorial : ℝ) : ℂ))⁻¹) *
            ∏ k : Fin N, (Complex.exp (Complex.I * (θ k : ℂ)) + Complex.I * α.ofLp k) ^ (m k)) *
          ∏ k : Fin N, Complex.exp (-Complex.I * (m k : ℂ) * (θ k : ℂ))
        = (Complex.exp (-(1 / 2 : ℝ) * ‖α‖ ^ 2) *
            ∏ k : Fin N, ((Real.sqrt ((m k).factorial : ℝ) : ℂ))⁻¹) *
          ((∏ k : Fin N, Complex.exp (Complex.I *
              (star (α.ofLp k) * Complex.exp (Complex.I * (θ k : ℂ))))) *
            (∏ k : Fin N, (Complex.exp (Complex.I * (θ k : ℂ)) + Complex.I * α.ofLp k) ^ (m k)) *
            ∏ k : Fin N, Complex.exp (-Complex.I * (m k : ℂ) * (θ k : ℂ))) := by ring
      _ = _ := by rw [hcombine, one_div]
  obtain ⟨avg, havg0, havgs⟩ := exists_torusAvg
  have havg := torusAvg_fourier_tsum avg havg0 havgs F hF_norm m
  simp_rw [htheta] at havg
  rw [torusAvg_const_mul_prod avg havg0 havgs
    (c := Complex.exp (-(1 / 2 : ℝ) * ‖α‖ ^ 2) *
      ∏ k : Fin N, ((Real.sqrt ((m k).factorial : ℝ) : ℂ))⁻¹)
    (g := fun k t =>
      Complex.exp (-Complex.I * (m k : ℂ) * (t : ℂ)) *
      Complex.exp (Complex.I * star (α.ofLp k) * Complex.exp (Complex.I * (t : ℂ))) *
      (Complex.exp (Complex.I * (t : ℂ)) + Complex.I * α.ofLp k) ^ (m k))] at havg
  simp_rw [intervalIntegral_laguerre_factor] at havg
  have hfac_ne : (∏ k : Fin N, ((Real.sqrt ((m k).factorial : ℝ) : ℂ))⁻¹) ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro k _
    exact inv_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr
      (Nat.cast_pos.mpr (Nat.factorial_pos (m k)))).ne')
  have hnorm_prod : Complex.exp (-(1 / 2 : ℝ) * ‖α‖ ^ 2) =
      ∏ k : Fin N, Complex.exp (-(1 / 2 : ℝ) * ‖α.ofLp k‖ ^ 2) := by
    rw [← Complex.ofReal_pow, EuclideanSpace.norm_sq_eq, ← Complex.exp_sum]
    congr 1
    push_cast
    rw [Finset.mul_sum]
  dsimp only [F] at havg
  rw [hnorm_prod, mul_comm (∏ k : Fin N, Complex.exp (-(1 / 2 : ℝ) * ‖α.ofLp k‖ ^ 2)),
    mul_assoc, ← Finset.prod_mul_distrib] at havg
  exact mul_left_cancel₀ hfac_ne havg.symm

private theorem hasSum_antidiagonal_of_summable {α : Type*} [NormedAddCommGroup α]
    [CompleteSpace α] {g : ℕ × ℕ → α} (hg : Summable g) :
    HasSum (fun m : ℕ => ∑ p ∈ Finset.HasAntidiagonal.antidiagonal m, g p)
      (∑' q : ℕ × ℕ, g q) := by
  let e : (Σ m : ℕ, Fin (m + 1)) ≃ ℕ × ℕ :=
    { toFun := fun x => (x.2.val, x.1 - x.2.val)
      invFun := fun q => ⟨q.1 + q.2, ⟨q.1, by omega⟩⟩
      left_inv := fun ⟨m, ⟨i, hi⟩⟩ => by
        refine Sigma.ext (Nat.add_sub_of_le (Nat.lt_succ_iff.mp hi)) ?_
        dsimp only
        exact (Fin.heq_ext_iff (by omega)).mpr rfl
      right_inv := fun q => Prod.ext rfl (Nat.add_sub_cancel_left q.1 q.2) }
  have hsig : Summable (fun x : Σ m : ℕ, Fin (m + 1) => g (e x)) :=
    e.summable_iff.mpr hg
  have hslice (m : ℕ) : (∑' i : Fin (m + 1), g (e ⟨m, i⟩)) =
      ∑ p ∈ Finset.range (m + 1), g (p, m - p) := by
    rw [tsum_fintype, ← Fin.sum_univ_eq_sum_range (fun p => g (p, m - p))]
    rfl
  have hsum_anti : Summable (fun m : ℕ => ∑ p ∈ Finset.range (m + 1), g (p, m - p)) := by
    refine (hsig.sigma' (fun m => (hasSum_fintype _).summable)).congr fun m => hslice m
  have htsum_eq : (∑' m : ℕ, ∑ p ∈ Finset.range (m + 1), g (p, m - p)) =
      ∑' q : ℕ × ℕ, g q := by
    rw [← e.tsum_eq g, hsig.tsum_sigma' (fun m => (hasSum_fintype _).summable)]
    exact tsum_congr (fun m => (hslice m).symm)
  have hrange : HasSum (fun m : ℕ => ∑ p ∈ Finset.range (m + 1), g (p, m - p))
      (∑' q : ℕ × ℕ, g q) := by
    rw [← htsum_eq]
    exact hsum_anti.hasSum
  exact hrange.congr_fun fun m => Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk g m

private theorem hasSum_negBinom (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1) (p : ℕ) :
    HasSum (fun j : ℕ => (((p + j).choose p : ℕ) : ℝ) * r ^ j) ((1 - r)⁻¹ ^ (p + 1)) := by
  induction p with
  | zero =>
    simpa only [zero_add, Nat.choose_zero_right, Nat.cast_one, one_mul, pow_one] using
      hasSum_geometric_of_lt_one hr0 hr1
  | succ p ih =>
    have hgeom := hasSum_geometric_of_lt_one hr0 hr1
    have hprod_sum : Summable (fun q : ℕ × ℕ =>
        ((((p + q.1).choose p : ℕ) : ℝ) * r ^ q.1) * r ^ q.2) :=
      ih.summable.mul_of_nonneg hgeom.summable (fun _ => by positivity) (fun _ => by positivity)
    have hmul : HasSum (fun q : ℕ × ℕ =>
        ((((p + q.1).choose p : ℕ) : ℝ) * r ^ q.1) * r ^ q.2)
        ((1 - r)⁻¹ ^ (p + 1) * (1 - r)⁻¹) :=
      ih.mul hgeom hprod_sum
    have hanti := (hasSum_antidiagonal_of_summable hprod_sum).congr_fun fun m =>
      (Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk _ m).symm
    rw [hmul.tsum_eq, ← pow_succ] at hanti
    refine hanti.congr_fun fun j => ?_
    have hsum_choose : (∑ a ∈ Finset.range (j + 1), (p + a).choose p) =
        (p + 1 + j).choose (p + 1) := by
      induction j with
      | zero => simp
      | succ j ihj =>
        rw [Finset.sum_range_succ, ihj]
        have h1 : p + 1 + (j + 1) = (p + 1 + j) + 1 := by omega
        have h2 : p + (j + 1) = p + 1 + j := by omega
        rw [h1, h2, Nat.choose_succ_succ, add_comm]
    have hterm : (∑ a ∈ Finset.range (j + 1),
        ((((p + a).choose p : ℕ) : ℝ) * r ^ a) * r ^ (j - a)) =
        (∑ a ∈ Finset.range (j + 1), (((p + a).choose p : ℕ) : ℝ)) * r ^ j := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun a ha => ?_
      rw [mul_assoc, ← pow_add, Nat.add_sub_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp ha))]
    rw [hterm, ← Nat.cast_sum, hsum_choose]

private theorem hasSum_thermal_laguerre (r x : ℝ) (hr0 : 0 < r) (hr1 : r < 1) :
    HasSum (fun m : ℕ =>
      (((1 - r) * r ^ m : ℝ) : ℂ) *
        (∑ p ∈ Finset.range (m + 1), (m.choose p : ℂ) * (-(x : ℂ)) ^ p / (p.factorial : ℂ)))
      (Complex.exp ((-(r / (1 - r) * x) : ℝ) : ℂ)) := by
  have h1r : 0 < 1 - r := sub_pos.mpr hr1
  let g : ℕ × ℕ → ℂ := fun q =>
    (((1 - r) * r ^ (q.1 + q.2) : ℝ) : ℂ) *
      (((q.1 + q.2).choose q.1 : ℂ) * (-(x : ℂ)) ^ q.1 / (q.1.factorial : ℂ))
  have hg_slice_norm (p : ℕ) :
      HasSum (fun j : ℕ => ‖g (p, j)‖) ((r * |x| / (1 - r)) ^ p / (p.factorial : ℝ)) := by
    have hnb := (hasSum_negBinom r hr0.le hr1 p).mul_left
      ((1 - r) * r ^ p * (|x| ^ p / (p.factorial : ℝ)))
    have hval : ((1 - r) * r ^ p * (|x| ^ p / (p.factorial : ℝ))) * (1 - r)⁻¹ ^ (p + 1) =
        (r * |x| / (1 - r)) ^ p / (p.factorial : ℝ) := by
      rw [pow_succ, div_pow, mul_pow, inv_pow]
      field_simp [h1r.ne']
    rw [hval] at hnb
    refine hnb.congr_fun fun j => ?_
    dsimp only [g]
    rw [norm_mul, norm_div, norm_mul, norm_pow, norm_neg, Complex.norm_real, Complex.norm_real,
      Complex.norm_natCast, Complex.norm_natCast,
      Real.norm_of_nonneg (mul_nonneg h1r.le (pow_nonneg hr0.le _)),
      Real.norm_eq_abs, pow_add]
    ring
  have hg_norm_summable : Summable (fun q : ℕ × ℕ => ‖g q‖) := by
    refine (summable_prod_of_nonneg (fun _ => norm_nonneg _)).mpr
      ⟨fun p => (hg_slice_norm p).summable, ?_⟩
    have hts : (fun p : ℕ => ∑' j : ℕ, ‖g (p, j)‖) =
        fun p : ℕ => (r * |x| / (1 - r)) ^ p / (p.factorial : ℝ) :=
      funext fun p => (hg_slice_norm p).tsum_eq
    rw [hts]
    exact Real.summable_pow_div_factorial (r * |x| / (1 - r))
  have hg_summable : Summable g := Summable.of_norm hg_norm_summable
  have hsum_val : (∑' q : ℕ × ℕ, g q) = Complex.exp ((-(r / (1 - r) * x) : ℝ) : ℂ) := by
    rw [hg_summable.tsum_prod]
    have hslice (p : ℕ) : (∑' j : ℕ, g (p, j)) =
        (((-(r / (1 - r) * x) : ℝ) : ℂ) ^ p) / (p.factorial : ℂ) := by
      have hnbC := (Complex.ofRealCLM.hasSum (hasSum_negBinom r hr0.le hr1 p)).mul_left
        ((((1 - r) * r ^ p : ℝ) : ℂ) * ((-(x : ℂ)) ^ p / (p.factorial : ℂ)))
      have hnbG : HasSum (fun j : ℕ => g (p, j))
          (((((1 - r) * r ^ p : ℝ) : ℂ) * ((-(x : ℂ)) ^ p / (p.factorial : ℂ))) *
            Complex.ofRealCLM ((1 - r)⁻¹ ^ (p + 1))) := by
        refine hnbC.congr_fun fun j => ?_
        dsimp only [g, Function.comp_def, Complex.ofRealCLM_apply]
        push_cast [pow_add]
        ring
      rw [hnbG.tsum_eq]
      simp only [Complex.ofRealCLM_apply]
      have h1rC : (1 - (r : ℂ)) ≠ 0 := by exact_mod_cast h1r.ne'
      have hpow_neg : (-(r / (1 - r) * x) : ℝ) = -(r * x / (1 - r)) := by ring
      have hnegr : (-(↑r * ↑x / (1 - ↑r)) : ℂ) ^ p =
          (-1 : ℂ) ^ p * ((r : ℂ) ^ p * (x : ℂ) ^ p / (1 - (r : ℂ)) ^ p) := by
        rw [neg_pow, div_pow, mul_pow]
      rw [hpow_neg]
      push_cast
      rw [hnegr, neg_pow (x : ℂ), pow_succ, inv_pow]
      field_simp [h1rC]
    simp_rw [hslice]
    rw [Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum_div]
  have hanti := (hasSum_antidiagonal_of_summable hg_summable).congr_fun fun m =>
    (Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk _ m).symm
  rw [hsum_val] at hanti
  refine hanti.congr_fun fun m => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hpm : p ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)
  dsimp only [g]
  rw [Nat.add_sub_of_le hpm]

private theorem hasSum_nat_mul_geom (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1) :
    HasSum (fun m : ℕ => (m : ℝ) * r ^ m) (r / (1 - r) ^ 2) := by
  have h1 := (hasSum_negBinom r hr0 hr1 1).mul_left r
  have hval : r * (1 - r)⁻¹ ^ (1 + 1) = r / (1 - r) ^ 2 := by
    rw [inv_pow, div_eq_mul_inv]
  rw [hval] at h1
  have h1' : HasSum (fun m : ℕ => ((m + 1 : ℕ) : ℝ) * r ^ (m + 1)) (r / (1 - r) ^ 2) := by
    refine h1.congr_fun fun m => ?_
    have hch : (1 + m).choose 1 = m + 1 := by rw [Nat.choose_one_right, add_comm]
    rw [hch]
    push_cast
    ring
  refine (hasSum_nat_add_iff' 1).mp ?_
  simpa only [Finset.sum_range_one, Nat.cast_zero, zero_mul, sub_zero] using h1'

private theorem hasSum_geom_negMulLog (ν : ℝ) (hν : 1 / 2 < ν) :
    let r : ℝ := (ν - 1 / 2) / (ν + 1 / 2)
    HasSum (fun m : ℕ => Real.negMulLog ((1 - r) * r ^ m)) (bosonicModeEntropy ν) := by
  intro r
  have hp : 0 < ν + 1 / 2 := by linarith
  have hm : 0 < ν - 1 / 2 := by linarith
  have hr0 : 0 < r := div_pos hm hp
  have hr1 : r < 1 := (div_lt_one hp).mpr (by linarith)
  have h1r : 1 - r = 1 / (ν + 1 / 2) := by
    dsimp only [r]
    rw [eq_div_iff hp.ne', sub_mul, one_mul, div_mul_cancel₀ _ hp.ne']
    ring
  have hr_div : r / (1 - r) = ν - 1 / 2 := by
    rw [h1r]
    dsimp only [r]
    rw [div_div_div_cancel_right₀ hp.ne', div_one]
  have h1 : HasSum (fun m : ℕ => (-Real.log (1 - r)) * ((1 - r) * r ^ m)) (-Real.log (1 - r)) := by
    have hg := ((hasSum_geometric_of_lt_one hr0.le hr1).mul_left (1 - r)).mul_left
      (-Real.log (1 - r))
    rwa [mul_inv_cancel₀ (sub_pos.mpr hr1).ne', mul_one] at hg
  have h2 : HasSum (fun m : ℕ => (-Real.log r) * ((1 - r) * ((m : ℝ) * r ^ m)))
      ((-Real.log r) * (r / (1 - r))) := by
    have hg := ((hasSum_nat_mul_geom r hr0.le hr1).mul_left (1 - r)).mul_left (-Real.log r)
    have hsimp : (1 - r) * (r / (1 - r) ^ 2) = r / (1 - r) := by
      field_simp [(sub_pos.mpr hr1).ne']
    rwa [hsimp] at hg
  have hsum := h1.add h2
  have hent : -Real.log (1 - r) + -Real.log r * (r / (1 - r)) = bosonicModeEntropy ν := by
    rw [bosonicModeEntropy_of_gt ν hν, hr_div, h1r, Real.log_div one_ne_zero hp.ne', Real.log_one,
      zero_sub, neg_neg]
    dsimp only [r]
    rw [Real.log_div hm.ne' hp.ne']
    ring
  rw [hent] at hsum
  refine hsum.congr_fun fun m => ?_
  unfold Real.negMulLog
  have hpos1 : (1 - r) ≠ 0 := (sub_pos.mpr hr1).ne'
  have hpos2 : r ^ m ≠ 0 := pow_ne_zero m hr0.ne'
  rw [Real.log_mul hpos1 hpos2, Real.log_pow]
  ring

private theorem exists_diagBasisOp {K : Type} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K]
    {κ : Type} (u : HilbertBasis κ ℂ K) (w : κ → ℝ) (hw0 : ∀ k, 0 ≤ w k)
    (M : ℝ) (hM : 0 ≤ M) (hwM : ∀ k, w k ≤ M) :
    ∃ T : K →L[ℂ] K, (∀ k, T (u k) = (w k : ℂ) • u k) ∧ 0 ≤ T := by
  let mkOp : ∀ (c : κ → ℂ) (B : ℝ) (_hB : 0 ≤ B) (_hc : ∀ k, ‖c k‖ ≤ B), K →L[ℂ] K :=
    fun c B hB hc =>
      let L : lp (fun _ : κ => ℂ) 2 →ₗ[ℂ] lp (fun _ : κ => ℂ) 2 :=
        { toFun := fun x =>
            ⟨fun k => c k * x k, by
              have h2 : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
              rw [memℓp_gen_iff h2]
              have hx := (memℓp_gen_iff h2).mp (lp.memℓp x)
              simp only [ENNReal.toReal_ofNat, Real.rpow_two] at hx ⊢
              refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun k => ?_)
                (hx.mul_left (B ^ 2))
              have hle : ‖c k * x k‖ ≤ B * ‖x k‖ := by
                rw [norm_mul]
                exact mul_le_mul_of_nonneg_right (hc k) (norm_nonneg _)
              calc ‖c k * x k‖ ^ 2 ≤ (B * ‖x k‖) ^ 2 :=
                    pow_le_pow_left₀ (norm_nonneg _) hle 2
                _ = B ^ 2 * ‖x k‖ ^ 2 := mul_pow _ _ 2⟩
          map_add' := fun x y => by apply lp.ext; funext k; exact mul_add (c k) (x k) (y k)
          map_smul' := fun a x => by
            apply lp.ext; funext k; change c k * (a * x k) = a * (c k * x k); ring }
      u.repr.symm.toLinearIsometry.toContinuousLinearMap.comp
        ((L.mkContinuous B (fun x => by
            have h2 : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
            have hy_sq : ‖L x‖ ^ 2 = ∑' k : κ, ‖L x k‖ ^ 2 := by
              simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using lp.norm_rpow_eq_tsum h2 (L x)
            have hx_sq : ‖x‖ ^ 2 = ∑' k : κ, ‖x k‖ ^ 2 := by
              simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using lp.norm_rpow_eq_tsum h2 x
            have hy_sum : Summable (fun k : κ => ‖L x k‖ ^ 2) := by
              simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
                (memℓp_gen_iff h2).mp (lp.memℓp (L x))
            have hx_sum : Summable (fun k : κ => ‖x k‖ ^ 2) := by
              simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
                (memℓp_gen_iff h2).mp (lp.memℓp x)
            have hle_sq : ‖L x‖ ^ 2 ≤ (B * ‖x‖) ^ 2 := by
              rw [mul_pow, hy_sq, hx_sq, ← tsum_mul_left]
              refine hy_sum.tsum_le_tsum (fun k => ?_) (hx_sum.mul_left (B ^ 2))
              have hle : ‖L x k‖ ≤ B * ‖x k‖ := by
                change ‖c k * x k‖ ≤ B * ‖x k‖
                rw [norm_mul]
                exact mul_le_mul_of_nonneg_right (hc k) (norm_nonneg _)
              calc ‖L x k‖ ^ 2 ≤ (B * ‖x k‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hle 2
                _ = B ^ 2 * ‖x k‖ ^ 2 := mul_pow _ _ 2
            nlinarith [norm_nonneg (L x), mul_nonneg hB (norm_nonneg x)])).comp
          u.repr.toLinearIsometry.toContinuousLinearMap)
  let T := mkOp (fun k => (w k : ℂ)) M hM (fun k => by
    rw [Complex.norm_real, Real.norm_of_nonneg (hw0 k)]; exact hwM k)
  let S := mkOp (fun k => (Real.sqrt (w k) : ℂ)) (Real.sqrt M) (Real.sqrt_nonneg M) (fun k => by
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.sqrt_le_sqrt (hwM k))
  have hS_repr : ∀ (x : K) (k : κ), u.repr (S x) k = (Real.sqrt (w k) : ℂ) * u.repr x k := by
    intro x k
    change (u.repr (u.repr.symm _)) k = _
    rw [u.repr.apply_symm_apply]
    rfl
  have hT_repr : ∀ (x : K) (k : κ), u.repr (T x) k = (w k : ℂ) * u.repr x k := by
    intro x k
    change (u.repr (u.repr.symm _)) k = _
    rw [u.repr.apply_symm_apply]
    rfl
  have hT_app : ∀ k, T (u k) = (w k : ℂ) • u k := by
    intro k
    apply u.repr.injective
    apply lp.ext
    funext j
    rw [hT_repr, map_smul]
    change (w j : ℂ) * u.repr (u k) j = (w k : ℂ) * u.repr (u k) j
    rw [u.repr_apply_apply]
    by_cases hjk : j = k
    · subst hjk; rfl
    · rw [u.orthonormal.2 hjk, mul_zero, mul_zero]
  have hS_sym : star S = S := by
    rw [ContinuousLinearMap.star_eq_adjoint]
    apply ContinuousLinearMap.ext
    intro y
    apply ext_inner_left ℂ
    intro x
    rw [ContinuousLinearMap.adjoint_inner_right, ← u.repr.inner_map_map, ← u.repr.inner_map_map]
    have h1 := lp.hasSum_inner (𝕜 := ℂ) (u.repr (S x)) (u.repr y)
    have h2 := lp.hasSum_inner (𝕜 := ℂ) (u.repr x) (u.repr (S y))
    refine h1.unique (h2.congr_fun fun k => ?_)
    change inner ℂ (u.repr (S x) k) (u.repr y k) = inner ℂ (u.repr x k) (u.repr (S y) k)
    rw [hS_repr x k, hS_repr y k]
    simp only [RCLike.inner_apply, map_mul, Complex.conj_ofReal]
    ring
  have hfac : T = star S * S := by
    rw [hS_sym]
    apply ContinuousLinearMap.ext
    intro x
    apply u.repr.injective
    apply lp.ext
    funext k
    change u.repr (T x) k = u.repr (S (S x)) k
    rw [hT_repr, hS_repr, hS_repr, ← mul_assoc, ← Complex.ofReal_mul, Real.mul_self_sqrt (hw0 k)]
  exact ⟨T, hT_app, hfac ▸ star_mul_self_nonneg S⟩

private theorem thermal_density_trace_weyl (N : ℕ) (ν : Fin N → ℝ)
    (hν : ∀ k : Fin N, 1 / 2 < ν k)
    (e : HilbertBasis (Fin N → ℕ) ℂ (BoseFockSpace (EuclideanSpace ℂ (Fin N))))
    (he : ∀ (n : Fin N → ℕ) (w : EuclideanSpace ℂ (Fin N)),
      inner ℂ (e n) (CoherentStatesWeyl.expVec w) =
        ∏ k : Fin N, (w.ofLp k) ^ (n k) / (Real.sqrt ((n k).factorial : ℝ) : ℂ))
    (ρ : DensityOperatorOn (BoseFockSpace (EuclideanSpace ℂ (Fin N))))
    (hρ_apply : ∀ n : Fin N → ℕ,
      ρ.op (e n) =
        ((∏ k : Fin N, (1 - (ν k - 1 / 2) / (ν k + 1 / 2)) *
          ((ν k - 1 / 2) / (ν k + 1 / 2)) ^ (n k) : ℝ) : ℂ) • e n)
    (ξ : Fin N ⊕ Fin N → ℝ) :
    operatorTrace (ρ.op * standardModeWeyl N ξ) =
      Complex.exp ((-(1 / 2 : ℝ) * ∑ k : Fin N,
        ν k * (ξ (Sum.inl k) ^ 2 + ξ (Sum.inr k) ^ 2) : ℝ) : ℂ) := by
  let r : Fin N → ℝ := fun k => (ν k - 1 / 2) / (ν k + 1 / 2)
  have hr0 : ∀ k, 0 < r k := fun k => div_pos (by linarith [hν k]) (by linarith [hν k])
  have hr1 : ∀ k, r k < 1 := fun k => (div_lt_one (by linarith [hν k])).mpr (by linarith [hν k])
  let p : (Fin N → ℕ) → ℝ := fun n => ∏ k : Fin N, (1 - r k) * (r k) ^ (n k)
  have htc_prod := traceClass_mul_right ρ.traceClass (standardModeWeyl N ξ)
  have hts := traceClass_hasSum_operatorTrace e htc_prod
  have hterm_eq : ∀ n : Fin N → ℕ,
      inner ℂ (e n) ((ρ.op * standardModeWeyl N ξ) (e n)) =
      ∏ k : Fin N,
        (((1 - r k) * (r k) ^ (n k) : ℝ) : ℂ) *
          (Complex.exp (-(1 / 2 : ℝ) * ‖(standardModeVec N ξ).ofLp k‖ ^ 2) *
            (∑ j ∈ Finset.range (n k + 1),
              ((n k).choose j : ℂ) * (-(‖(standardModeVec N ξ).ofLp k‖ ^ 2 : ℝ) : ℂ) ^ j /
                (j.factorial : ℂ))) := by
    intro n
    have hadj : inner ℂ (e n) ((ρ.op * standardModeWeyl N ξ) (e n)) =
        (p n : ℂ) * inner ℂ (e n) (standardModeWeyl N ξ (e n)) := by
      change inner ℂ (e n) (ρ.op (standardModeWeyl N ξ (e n))) = _
      have hsym : ρ.op.adjoint = ρ.op :=
        (ContinuousLinearMap.star_eq_adjoint ρ.op).symm.trans
          (IsSelfAdjoint.of_nonneg ρ.nonneg).star_eq
      rw [← ContinuousLinearMap.adjoint_inner_left, hsym, hρ_apply n, inner_smul_left,
        Complex.conj_ofReal]
    rw [hadj, inner_fockNumberBasis_standardModeWeyl N e he]
    dsimp only [p]
    rw [Complex.ofReal_prod, ← Finset.prod_mul_distrib]
  have h1d (k : Fin N) :
      HasSum (fun m : ℕ =>
        (((1 - r k) * (r k) ^ m : ℝ) : ℂ) *
          (Complex.exp (-(1 / 2 : ℝ) * ‖(standardModeVec N ξ).ofLp k‖ ^ 2) *
            (∑ j ∈ Finset.range (m + 1),
              (m.choose j : ℂ) * (-(‖(standardModeVec N ξ).ofLp k‖ ^ 2 : ℝ) : ℂ) ^ j /
                (j.factorial : ℂ))))
        (Complex.exp ((-(1 / 2 : ℝ) *
          (ν k * (ξ (Sum.inl k) ^ 2 + ξ (Sum.inr k) ^ 2)) : ℝ) : ℂ)) := by
    have hl := (hasSum_thermal_laguerre (r k) (‖(standardModeVec N ξ).ofLp k‖ ^ 2)
      (hr0 k) (hr1 k)).mul_left (Complex.exp (-(1 / 2 : ℝ) * ‖(standardModeVec N ξ).ofLp k‖ ^ 2))
    have hαsq : ‖(standardModeVec N ξ).ofLp k‖ ^ 2 =
        (1 / 2 : ℝ) * (ξ (Sum.inl k) ^ 2 + ξ (Sum.inr k) ^ 2) := by
      have hv : (standardModeVec N ξ).ofLp k =
          ((ξ (Sum.inl k) : ℂ) + Complex.I * (ξ (Sum.inr k) : ℂ)) / (Real.sqrt 2 : ℂ) := by
        unfold standardModeVec
        simp [Pi.single_apply]
      rw [hv, norm_div, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg 2),
        div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      have hnum : ‖(ξ (Sum.inl k) : ℂ) + Complex.I * (ξ (Sum.inr k) : ℂ)‖ ^ 2 =
          ξ (Sum.inl k) ^ 2 + ξ (Sum.inr k) ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq]
        simp [Complex.normSq_apply]
        ring
      rw [hnum]
      ring
    have h12 : (1 / 2 : ℝ) + r k / (1 - r k) = ν k := by
      have hpos : 0 < ν k + 1 / 2 := by linarith [hν k]
      have h1r : 1 - r k = 1 / (ν k + 1 / 2) := by
        dsimp only [r]
        rw [eq_div_iff hpos.ne', sub_mul, one_mul, div_mul_cancel₀ _ hpos.ne']
        ring
      have hr_div : r k / (1 - r k) = ν k - 1 / 2 := by
        rw [h1r]
        dsimp only [r]
        rw [div_div_div_cancel_right₀ hpos.ne', div_one]
      linarith
    have hexp_eq :
        Complex.exp (-(1 / 2 : ℝ) * ‖(standardModeVec N ξ).ofLp k‖ ^ 2) *
          Complex.exp ((-(r k / (1 - r k) * ‖(standardModeVec N ξ).ofLp k‖ ^ 2) : ℝ) : ℂ) =
        Complex.exp ((-(1 / 2 : ℝ) *
          (ν k * (ξ (Sum.inl k) ^ 2 + ξ (Sum.inr k) ^ 2)) : ℝ) : ℂ) := by
      rw [← Complex.exp_add]
      congr 1
      have hr_eq : -(1 / 2 : ℝ) * ‖(standardModeVec N ξ).ofLp k‖ ^ 2 +
          -(r k / (1 - r k) * ‖(standardModeVec N ξ).ofLp k‖ ^ 2) =
          -(1 / 2 : ℝ) * (ν k * (ξ (Sum.inl k) ^ 2 + ξ (Sum.inr k) ^ 2)) := by
        rw [hαsq, ← h12]
        ring
      exact_mod_cast hr_eq
    rw [hexp_eq] at hl
    refine hl.congr_fun fun m => ?_
    ring
  have h1d_norm (k : Fin N) :
      Summable (fun m : ℕ =>
        ‖(((1 - r k) * (r k) ^ m : ℝ) : ℂ) *
          (Complex.exp (-(1 / 2 : ℝ) * ‖(standardModeVec N ξ).ofLp k‖ ^ 2) *
            (∑ j ∈ Finset.range (m + 1),
              (m.choose j : ℂ) * (-(‖(standardModeVec N ξ).ofLp k‖ ^ 2 : ℝ) : ℂ) ^ j /
                (j.factorial : ℂ)))‖) := by
    have hW1 : ∀ m : ℕ,
        ‖Complex.exp (-(1 / 2 : ℝ) * ‖(standardModeVec N ξ).ofLp k‖ ^ 2) *
          (∑ j ∈ Finset.range (m + 1),
            (m.choose j : ℂ) * (-(‖(standardModeVec N ξ).ofLp k‖ ^ 2 : ℝ) : ℂ) ^ j /
              (j.factorial : ℂ))‖ ≤ 1 := by
      intro m
      obtain ⟨e1, he1⟩ := exists_fockNumberBasis_expVec 1
      let ξ1 : Fin 1 ⊕ Fin 1 → ℝ := fun a =>
        match a with
        | Sum.inl _ => ξ (Sum.inl k)
        | Sum.inr _ => ξ (Sum.inr k)
      have h1m := inner_fockNumberBasis_standardModeWeyl 1 e1 he1 ξ1 (fun _ => m)
      simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.prod_singleton] at h1m
      have hα1 : (standardModeVec 1 ξ1).ofLp 0 = (standardModeVec N ξ).ofLp k := by
        unfold standardModeVec
        simp [ξ1, Pi.single_apply]
      rw [hα1] at h1m
      rw [← h1m]
      have hle := norm_inner_le_norm (𝕜 := ℂ) (e1 (fun _ => m))
        (standardModeWeyl 1 ξ1 (e1 (fun _ => m)))
      have hunit : ‖standardModeWeyl 1 ξ1 (e1 (fun _ => m))‖ =
          ‖e1 (fun _ => m)‖ :=
        ((segalUnitaryGroup (standardModeVec 1 ξ1)).U 1).norm_apply _
      rw [hunit, e1.orthonormal.1 (fun _ => m), mul_one] at hle
      exact hle
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun m => ?_)
      (((hasSum_geometric_of_lt_one (hr0 k).le (hr1 k)).mul_left (1 - r k)).summable)
    rw [norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (mul_nonneg (sub_pos.mpr (hr1 k)).le (pow_nonneg (hr0 k).le _))]
    calc (1 - r k) * r k ^ m * _ ≤ (1 - r k) * r k ^ m * 1 :=
          mul_le_mul_of_nonneg_left (hW1 m)
            (mul_nonneg (sub_pos.mpr (hr1 k)).le (pow_nonneg (hr0 k).le _))
      _ = (1 - r k) * r k ^ m := mul_one _
  have hprod := (hasSum_fin_pi_prod _ _ h1d h1d_norm).1
  have hprod_exp :
      (∏ k : Fin N, Complex.exp ((-(1 / 2 : ℝ) *
        (ν k * (ξ (Sum.inl k) ^ 2 + ξ (Sum.inr k) ^ 2)) : ℝ) : ℂ)) =
      Complex.exp ((-(1 / 2 : ℝ) *
        ∑ k : Fin N, ν k * (ξ (Sum.inl k) ^ 2 + ξ (Sum.inr k) ^ 2) : ℝ) : ℂ) := by
    rw [← Complex.exp_sum]
    congr 1
    push_cast
    rw [Finset.mul_sum]
  rw [hprod_exp] at hprod
  exact hts.unique (hprod.congr_fun hterm_eq)

private theorem thermal_density_entropy (N : ℕ) (ν r : Fin N → ℝ)
    (hν : ∀ k : Fin N, 1 / 2 < ν k)
    (hr : ∀ k : Fin N, r k = (ν k - 1 / 2) / (ν k + 1 / 2)) :
    HasSum (fun n : Fin N → ℕ =>
      Real.negMulLog (∏ k : Fin N, (1 - r k) * (r k) ^ (n k)))
      (∑ k : Fin N, bosonicModeEntropy (ν k)) := by
  have hr0 : ∀ k, 0 < r k := fun k => by
    rw [hr k]; exact div_pos (by linarith [hν k]) (by linarith [hν k])
  have hr1 : ∀ k, r k < 1 := fun k => by
    rw [hr k]; exact (div_lt_one (by linarith [hν k])).mpr (by linarith [hν k])
  let p : (Fin N → ℕ) → ℝ := fun n => ∏ k : Fin N, (1 - r k) * (r k) ^ (n k)
  have hsplit (n : Fin N → ℕ) :
      Real.negMulLog (p n) =
      ∑ k : Fin N,
        ∏ j : Fin N,
          if j = k then Real.negMulLog ((1 - r j) * (r j) ^ (n j))
          else (1 - r j) * (r j) ^ (n j) := by
    have hlog : Real.negMulLog (p n) =
        ∑ k : Fin N, -p n * Real.log ((1 - r k) * (r k) ^ (n k)) := by
      unfold Real.negMulLog
      dsimp only [p]
      rw [Real.log_prod (fun k _ =>
        mul_ne_zero (sub_pos.mpr (hr1 k)).ne' (pow_ne_zero _ (hr0 k).ne')),
        neg_mul, Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      ring
    rw [hlog]
    refine Finset.sum_congr rfl fun k _ => ?_
    dsimp only [p]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k),
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]
    simp only [↓reduceIte]
    have herase : (∏ x ∈ Finset.univ.erase k,
        if x = k then Real.negMulLog ((1 - r x) * r x ^ n x) else (1 - r x) * r x ^ n x) =
        ∏ x ∈ Finset.univ.erase k, (1 - r x) * r x ^ n x :=
      Finset.prod_congr rfl fun x hx => ite_eq_right (Finset.ne_of_mem_erase hx)
    rw [herase]
    unfold Real.negMulLog
    ring
  have hmode (k : Fin N) :
      HasSum (fun n : Fin N → ℕ =>
        ∏ j : Fin N,
          if j = k then Real.negMulLog ((1 - r j) * (r j) ^ (n j))
          else (1 - r j) * (r j) ^ (n j))
        (bosonicModeEntropy (ν k)) := by
    have h := (hasSum_fin_pi_prod
      (fun j m => if j = k then Real.negMulLog ((1 - r j) * (r j) ^ m)
        else (1 - r j) * (r j) ^ m)
      (fun j => if j = k then bosonicModeEntropy (ν j) else 1)
      (fun j => by
        by_cases hjk : j = k
        · simp only [hjk, ↓reduceIte]
          simpa only [← hr k] using hasSum_geom_negMulLog (ν k) (hν k)
        · simp only [hjk, ↓reduceIte]
          have hg := (hasSum_geometric_of_lt_one (hr0 j).le (hr1 j)).mul_left (1 - r j)
          rwa [mul_inv_cancel₀ (sub_pos.mpr (hr1 j)).ne'] at hg)
      (fun j => by
        by_cases hjk : j = k
        · simp only [hjk, ↓reduceIte]
          have h1 := (show HasSum (fun m : ℕ => Real.negMulLog ((1 - r k) * (r k) ^ m))
            (bosonicModeEntropy (ν k)) by
              simpa only [← hr k] using hasSum_geom_negMulLog (ν k) (hν k)).summable
          refine h1.congr fun m => (Real.norm_of_nonneg (Real.negMulLog_nonneg
            (mul_nonneg (sub_pos.mpr (hr1 k)).le (pow_nonneg (hr0 k).le _))
            (by
              have hle1 : (r k) ^ m ≤ 1 := pow_le_one₀ (hr0 k).le (hr1 k).le
              have hle2 : 1 - r k ≤ 1 := by linarith [hr0 k]
              nlinarith [sub_pos.mpr (hr1 k)]))).symm
        · simp only [hjk, ↓reduceIte]
          have h1 := ((hasSum_geometric_of_lt_one (hr0 j).le (hr1 j)).mul_left (1 - r j)).summable
          exact h1.congr fun m => (Real.norm_of_nonneg
            (mul_nonneg (sub_pos.mpr (hr1 j)).le (pow_nonneg (hr0 j).le _))).symm)).1
    simpa only [Finset.prod_ite_eq', Finset.mem_univ, ↓reduceIte] using h
  exact (hasSum_sum fun k _ => hmode k).congr_fun hsplit

private theorem exists_thermal_density_state (N : ℕ) (ν : Fin N → ℝ)
    (hν : ∀ k : Fin N, 1 / 2 < ν k) :
    ∃ (ρ : DensityOperatorOn (BoseFockSpace (EuclideanSpace ℂ (Fin N))))
      (e : HilbertBasis (Fin N → ℕ) ℂ (BoseFockSpace (EuclideanSpace ℂ (Fin N))))
      (p : (Fin N → ℕ) → ℝ),
      (∀ n : Fin N → ℕ, 0 ≤ p n) ∧
      HasSum p 1 ∧
      (∀ n : Fin N → ℕ, ρ.op (e n) = (p n : ℂ) • e n) ∧
      (∀ ξ : Fin N ⊕ Fin N → ℝ,
        operatorTrace (ρ.op * standardModeWeyl N ξ) =
          Complex.exp ((-(1 / 2 : ℝ) * ∑ k : Fin N,
            ν k * (ξ (Sum.inl k) ^ 2 + ξ (Sum.inr k) ^ 2) : ℝ) : ℂ)) ∧
      Summable (fun n : Fin N → ℕ => Real.negMulLog (p n)) ∧
      (∑' n : Fin N → ℕ, Real.negMulLog (p n)) = ∑ k : Fin N, bosonicModeEntropy (ν k) := by
  let r : Fin N → ℝ := fun k => (ν k - 1 / 2) / (ν k + 1 / 2)
  have hr0 : ∀ k, 0 < r k := fun k => div_pos (by linarith [hν k]) (by linarith [hν k])
  have hr1 : ∀ k, r k < 1 := fun k => (div_lt_one (by linarith [hν k])).mpr (by linarith [hν k])
  let p : (Fin N → ℕ) → ℝ := fun n => ∏ k : Fin N, (1 - r k) * (r k) ^ (n k)
  have hp0 : ∀ n, 0 ≤ p n := fun n =>
    Finset.prod_nonneg fun k _ => mul_nonneg (sub_pos.mpr (hr1 k)).le (pow_nonneg (hr0 k).le _)
  have hp1 : ∀ n, p n ≤ 1 := fun n =>
    Finset.prod_le_one₀ (fun k _ => mul_nonneg (sub_pos.mpr (hr1 k)).le (pow_nonneg (hr0 k).le _))
      (fun k _ => by
        have h1 : (r k) ^ (n k) ≤ 1 := pow_le_one₀ (hr0 k).le (hr1 k).le
        have h2 : 1 - r k ≤ 1 := by linarith [hr0 k]
        nlinarith [sub_pos.mpr (hr1 k)])
  have hp_sum : HasSum p 1 := by
    have h := (hasSum_fin_pi_prod
      (fun k m => (1 - r k) * (r k) ^ m) (fun _ => (1 : ℝ))
      (fun k => by
        have hg := (hasSum_geometric_of_lt_one (hr0 k).le (hr1 k)).mul_left (1 - r k)
        rwa [mul_inv_cancel₀ (sub_pos.mpr (hr1 k)).ne'] at hg)
      (fun k => by
        have hg := ((hasSum_geometric_of_lt_one (hr0 k).le (hr1 k)).mul_left (1 - r k)).summable
        exact hg.congr fun m => (Real.norm_of_nonneg (mul_nonneg (sub_pos.mpr (hr1 k)).le
          (pow_nonneg (hr0 k).le _))).symm)).1
    simpa only [Finset.prod_const_one] using h
  obtain ⟨e, he⟩ := exists_fockNumberBasis_expVec N
  obtain ⟨ρOp, hρ_apply, hρ_nn⟩ := exists_diagBasisOp e p hp0 1 zero_le_one hp1
  have hρ_inner_sum : HasSum (fun n => inner ℂ (e n) (ρOp (e n))) (1 : ℂ) := by
    have h1 := Complex.ofRealCLM.hasSum hp_sum
    refine h1.congr_fun fun n => ?_
    rw [hρ_apply n, inner_smul_right, inner_self_eq_norm_sq_to_K, e.orthonormal.1 n]
    simp
  have hρ_tc : PhysProof.Analysis.IsTraceClass ρOp :=
    isTraceClass_of_nonneg_hasSum_trace e hρ_nn hρ_inner_sum
  have hρ_tr : operatorTrace ρOp = 1 :=
    (traceClass_hasSum_operatorTrace e hρ_tc).unique hρ_inner_sum
  let ρ : DensityOperatorOn (BoseFockSpace (EuclideanSpace ℂ (Fin N))) :=
    { op := ρOp, nonneg := hρ_nn, traceClass := hρ_tc, trace_one := hρ_tr }
  have htrace := thermal_density_trace_weyl N ν hν e he ρ hρ_apply
  have hent_sum := thermal_density_entropy N ν r hν (fun _ => rfl)
  exact ⟨ρ, e, p, hp0, hp_sum, hρ_apply, htrace, hent_sum.summable, hent_sum.tsum_eq⟩

private theorem symplecticFormMatrix_transpose (N : ℕ) :
    (symplecticFormMatrix N)ᵀ = -symplecticFormMatrix N := by
  ext a b
  cases a <;> cases b <;>
    simp [symplecticFormMatrix, Matrix.fromBlocks, Matrix.one_apply, eq_comm]

private theorem matrix_map_ofReal_mul {ι κ μ : Type} [Fintype κ]
    (A : Matrix ι κ ℝ) (B : Matrix κ μ ℝ) :
    (A * B).map Complex.ofReal = A.map Complex.ofReal * B.map Complex.ofReal := by
  ext i j
  simp [Matrix.mul_apply]

private theorem modeWeylOp_mem_region (m : ℝ) (hm : 0 < m) (O : Set MinkowskiSpace) {N : ℕ}
    (qTest pTest : Fin N → SchwartzSpace4)
    (hq : ∀ k, Function.support (qTest k : PauliJordan.Position → ℝ) ⊆ WithLp.ofLp ⁻¹' O)
    (hp : ∀ k, Function.support (pTest k : PauliJordan.Position → ℝ) ⊆ WithLp.ofLp ⁻¹' O)
    (ξ : Fin N ⊕ Fin N → ℝ) :
    modeWeylOp m hm qTest pTest ξ ∈ regionAlgebra m hm O ∧
    modeWeylOp m hm qTest pTest ξ ∈ regionVN m hm O := by
  let t : Fin N ⊕ Fin N → SchwartzSpace4 := Sum.elim qTest pTest
  let f : SchwartzSpace4 := ∑ a : Fin N ⊕ Fin N, ξ a • t a
  have hlin : massShellRestriction m hm f = modeLinearComb m hm qTest pTest ξ := by
    have hsum : ∀ s : Finset (Fin N ⊕ Fin N),
        massShellRestriction m hm (∑ a ∈ s, ξ a • t a) =
        ∑ a ∈ s, (ξ a : ℂ) • modeOneParticle m hm qTest pTest a := by
      intro s
      refine Finset.induction_on s ?_ ?_
      · simp [massShellRestriction_zero]
      · intro a s ha ih
        rw [Finset.sum_insert ha, Finset.sum_insert ha, massShellRestriction_add, ih,
          massShellRestriction_smul]
        cases a <;> rfl
    exact hsum Finset.univ
  have hsupp : Function.support (f : PauliJordan.Position → ℝ) ⊆ WithLp.ofLp ⁻¹' O := by
    intro x hx
    by_contra hnot
    apply hx
    have hzero : ∀ s : Finset (Fin N ⊕ Fin N), (∑ a ∈ s, ξ a • t a) x = 0 := by
      intro s
      refine Finset.induction_on s ?_ ?_
      · rfl
      · intro a s ha ih
        rw [Finset.sum_insert ha]
        change (ξ a • t a) x + (∑ b ∈ s, ξ b • t b) x = 0
        rw [ih, add_zero]
        change ξ a * t a x = 0
        have hta : t a x = 0 := by
          cases a with
          | inl k =>
            by_contra hne
            exact hnot (hq k hne)
          | inr k =>
            by_contra hne
            exact hnot (hp k hne)
        rw [hta, mul_zero]
    exact hzero Finset.univ
  have halg : modeWeylOp m hm qTest pTest ξ ∈ regionAlgebra m hm O := by
    unfold modeWeylOp
    rw [← hlin]
    exact FreeScalarLocalAlgebras.generator_mem m hm (WithLp.ofLp ⁻¹' O) f hsupp 1
  exact ⟨halg,
    PhysProof.Analysis.ModularTheory.BorelSpectralBridge.le_bicommutantVN _ halg⟩

private theorem vacuum_modeWeylOp_inner (m : ℝ) (hm : 0 < m) {N : ℕ}
    (qTest pTest : Fin N → SchwartzSpace4) (ξ : Fin N ⊕ Fin N → ℝ) :
    inner ℂ (vacuum (OneParticleSpace m hm))
      (modeWeylOp m hm qTest pTest ξ (vacuum (OneParticleSpace m hm))) =
    Complex.exp ((-(1 / 2 : ℝ) *
      (ξ ⬝ᵥ (vacuumCovarianceMatrix m hm qTest pTest).mulVec ξ) : ℝ) : ℂ) := by
  let v := modeLinearComb m hm qTest pTest ξ
  change inner ℂ (vacuum (OneParticleSpace m hm))
    (((segalUnitaryGroup v).U 1).toClm (vacuum (OneParticleSpace m hm))) = _
  rw [← CoherentStatesWeyl.expVec_zero, CoherentStatesWeyl.segalUnitaryGroup_expVec,
    inner_smul_right, CoherentStatesWeyl.inner_expVec, inner_zero_right, inner_zero_left,
    Complex.exp_zero, mul_one, one_pow, mul_zero, add_zero]
  congr 1
  have hnorm_sq : ‖v‖ ^ 2 = ξ ⬝ᵥ (vacuumCovarianceMatrix m hm qTest pTest).mulVec ξ := by
    have hre : (inner ℂ v v).re = ‖v‖ ^ 2 := by
      rw [inner_self_eq_norm_sq_to_K]
      change ((‖v‖ : ℂ) ^ 2).re = ‖v‖ ^ 2
      rw [← Complex.ofReal_pow, Complex.ofReal_re]
    rw [← hre]
    dsimp only [v, modeLinearComb]
    rw [sum_inner]
    simp_rw [inner_sum, inner_smul_left, inner_smul_right, Complex.conj_ofReal]
    rw [Complex.re_sum]
    simp_rw [Complex.re_sum]
    simp only [dotProduct, Matrix.mulVec, vacuumCovarianceMatrix, Matrix.of_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    ring
  rw [hnorm_sq]
  push_cast
  ring

private theorem vacuumCovarianceMatrix_transpose (m : ℝ) (hm : 0 < m) {N : ℕ}
    (qTest pTest : Fin N → SchwartzSpace4) :
    (vacuumCovarianceMatrix m hm qTest pTest)ᵀ = vacuumCovarianceMatrix m hm qTest pTest := by
  ext a b
  simp only [Matrix.transpose_apply, vacuumCovarianceMatrix, Matrix.of_apply]
  rw [← inner_conj_symm, Complex.conj_re]

private theorem real_posDef_sqrt {N : ℕ}
    (V : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ)
    (hV_sym : Vᵀ = V)
    (hV_pos : ∀ x : Fin N ⊕ Fin N → ℝ, x ≠ 0 → 0 < x ⬝ᵥ V.mulVec x) :
    ∃ R Rinv : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ,
      Rᵀ = R ∧ Rinvᵀ = Rinv ∧ R * R = V ∧ R * Rinv = 1 ∧ Rinv * R = 1 ∧
      (symplecticMatrix V).mat = Complex.I • (R * symplecticFormMatrix N * R).map Complex.ofReal := by
  have hVh : V.IsHermitian := by
    change Vᴴ = V
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hV_sym
  have heig_pos : ∀ a : Fin N ⊕ Fin N, 0 < hVh.eigenvalues a := by
    intro a
    let u := hVh.eigenvectorBasis a
    have hu_norm : ‖u‖ = 1 := hVh.eigenvectorBasis.orthonormal.1 a
    have hu_ne : u.ofLp ≠ 0 := by
      intro h0
      have : u = 0 := WithLp.ofLp_injective 2 h0
      rw [this, norm_zero] at hu_norm
      exact zero_ne_one hu_norm
    have hmul : V.mulVec u.ofLp = hVh.eigenvalues a • u.ofLp := hVh.mulVec_eigenvectorBasis a
    have hu_dot : u.ofLp ⬝ᵥ u.ofLp = 1 := by
      have h1 : inner ℝ u u = ‖u‖ ^ 2 := by rw [real_inner_self_eq_norm_sq]
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, hu_norm, one_pow] at h1
      exact h1
    have hq : u.ofLp ⬝ᵥ V.mulVec u.ofLp = hVh.eigenvalues a := by
      rw [hmul, dotProduct_smul, smul_eq_mul, hu_dot, mul_one]
    linarith [hV_pos u.ofLp hu_ne]
  let O : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ := hVh.eigenvectorUnitary.val
  have hO1 : O * Oᵀ = 1 := by
    have h := Matrix.mem_unitaryGroup_iff.mp hVh.eigenvectorUnitary.prop
    simpa [O, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h
  have hO2 : Oᵀ * O = 1 := by
    have h := Matrix.mem_unitaryGroup_iff'.mp hVh.eigenvectorUnitary.prop
    simpa [O, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h
  have hV_spec : V = O * Matrix.diagonal hVh.eigenvalues * Oᵀ := by
    simpa [O, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial, Function.comp_def] using hVh.spectral_theorem
  let Dsqrt : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ :=
    Matrix.diagonal (fun a => Real.sqrt (hVh.eigenvalues a))
  let Dinv : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ :=
    Matrix.diagonal (fun a => (Real.sqrt (hVh.eigenvalues a))⁻¹)
  let R := O * Dsqrt * Oᵀ
  let Rinv := O * Dinv * Oᵀ
  have hR_sym : Rᵀ = R := by
    simp only [R, Dsqrt, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.diagonal_transpose, Matrix.mul_assoc]
  have hRinv_sym : Rinvᵀ = Rinv := by
    simp only [Rinv, Dinv, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.diagonal_transpose, Matrix.mul_assoc]
  have hRR : R * R = V := by
    rw [hV_spec]
    dsimp only [R, Dsqrt]
    calc (O * Matrix.diagonal (fun a => Real.sqrt (hVh.eigenvalues a)) * Oᵀ) *
          (O * Matrix.diagonal (fun a => Real.sqrt (hVh.eigenvalues a)) * Oᵀ)
        = O * (Matrix.diagonal (fun a => Real.sqrt (hVh.eigenvalues a)) * ((Oᵀ * O) *
          Matrix.diagonal (fun a => Real.sqrt (hVh.eigenvalues a)))) * Oᵀ := by
            simp only [Matrix.mul_assoc]
      _ = O * (Matrix.diagonal (fun a => Real.sqrt (hVh.eigenvalues a)) *
          Matrix.diagonal (fun a => Real.sqrt (hVh.eigenvalues a))) * Oᵀ := by
            rw [hO2, Matrix.one_mul]
      _ = O * Matrix.diagonal hVh.eigenvalues * Oᵀ := by
            rw [Matrix.diagonal_mul_diagonal]
            have h1 : (fun a => Real.sqrt (hVh.eigenvalues a) *
                Real.sqrt (hVh.eigenvalues a)) = hVh.eigenvalues :=
              funext fun a => Real.mul_self_sqrt (heig_pos a).le
            rw [h1]
  have hRRinv : R * Rinv = 1 := by
    dsimp only [R, Rinv, Dsqrt, Dinv]
    calc (O * Matrix.diagonal (fun a => Real.sqrt (hVh.eigenvalues a)) * Oᵀ) *
          (O * Matrix.diagonal (fun a => (Real.sqrt (hVh.eigenvalues a))⁻¹) * Oᵀ)
        = O * (Matrix.diagonal (fun a => Real.sqrt (hVh.eigenvalues a)) * ((Oᵀ * O) *
          Matrix.diagonal (fun a => (Real.sqrt (hVh.eigenvalues a))⁻¹))) * Oᵀ := by
            simp only [Matrix.mul_assoc]
      _ = O * (Matrix.diagonal (fun a => Real.sqrt (hVh.eigenvalues a)) *
          Matrix.diagonal (fun a => (Real.sqrt (hVh.eigenvalues a))⁻¹)) * Oᵀ := by
            rw [hO2, Matrix.one_mul]
      _ = O * 1 * Oᵀ := by
            rw [Matrix.diagonal_mul_diagonal]
            have h1 : (fun a => Real.sqrt (hVh.eigenvalues a) *
                (Real.sqrt (hVh.eigenvalues a))⁻¹) = fun _ => (1 : ℝ) :=
              funext fun a => mul_inv_cancel₀ (Real.sqrt_pos.mpr (heig_pos a)).ne'
            rw [h1, Matrix.diagonal_one]
      _ = 1 := by rw [Matrix.mul_one, hO1]
  have hRinvR : Rinv * R = 1 := mul_eq_one_comm.mp hRRinv
  have hOC_star : (O.map Complex.ofReal)ᴴ = Oᵀ.map Complex.ofReal := by
    ext a b
    simp [Matrix.conjTranspose_apply]
  have hOC_mem : O.map Complex.ofReal ∈ Matrix.unitaryGroup (Fin N ⊕ Fin N) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff]
    change O.map Complex.ofReal * (O.map Complex.ofReal)ᴴ = 1
    rw [hOC_star, ← matrix_map_ofReal_mul, hO1]
    ext a b
    by_cases hab : a = b <;> simp [Matrix.one_apply, hab]
  let OC : Matrix.unitaryGroup (Fin N ⊕ Fin N) ℂ := ⟨O.map Complex.ofReal, hOC_mem⟩
  have hcov_eq : (symmetrizedComplexCov V).mat =
      OC.val * Matrix.diagonal (fun a => (hVh.eigenvalues a : ℂ)) * OC.valᴴ := by
    have hV_symC : (symmetrizedComplexCov V).mat = V.map Complex.ofReal := by
      ext a b
      change (((1 / 2 : ℝ) * (V a b + V b a) : ℝ) : ℂ) = (V a b : ℂ)
      have hba : V b a = V a b := congr_fun (congr_fun hV_sym a) b
      rw [hba]
      congr 1
      ring
    rw [hV_symC]
    conv_lhs => rw [hV_spec]
    rw [matrix_map_ofReal_mul, matrix_map_ofReal_mul, hOC_star]
    congr 2
    ext a b
    by_cases hab : a = b <;> simp [Matrix.diagonal, hab]
  have hcfc := HermitianMat.cfc_eq_of_eigenvector_basis
    (symmetrizedComplexCov V) Real.sqrt OC hVh.eigenvalues hcov_eq
  have hcfc_R : ((symmetrizedComplexCov V).cfc Real.sqrt).mat = R.map Complex.ofReal := by
    rw [hcfc]
    dsimp only [R, Dsqrt, OC]
    rw [matrix_map_ofReal_mul, matrix_map_ofReal_mul, hOC_star]
    congr 2
    ext a b
    by_cases hab : a = b <;> simp [Matrix.diagonal, hab]
  have hM_eq : (symplecticMatrix V).mat =
      Complex.I • (R * symplecticFormMatrix N * R).map Complex.ofReal := by
    change ((symmetrizedComplexCov V).cfc Real.sqrt).mat *
      (Complex.I • (symplecticFormMatrix N).map Complex.ofReal) *
      ((symmetrizedComplexCov V).cfc Real.sqrt).mat = _
    rw [hcfc_R, Matrix.mul_smul, Matrix.smul_mul, ← matrix_map_ofReal_mul, ← matrix_map_ofReal_mul]
  exact ⟨R, Rinv, hR_sym, hRinv_sym, hRR, hRRinv, hRinvR, hM_eq⟩

private theorem symplectic_conj_eigenvector {N : ℕ}
    (V R Rinv : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ)
    (hRinvR : Rinv * R = 1)
    (hM_eq : (symplecticMatrix V).mat =
      Complex.I • (R * symplecticFormMatrix N * R).map Complex.ofReal) :
    let M := symplecticMatrix V
    (∀ a : Fin N ⊕ Fin N, M.H.eigenvalues a ≠ 0) ∧
    (∀ a : Fin N ⊕ Fin N,
      M.mat.mulVec (fun i => star ((M.H.eigenvectorBasis a).ofLp i)) =
        (-(M.H.eigenvalues a) : ℂ) • (fun i => star ((M.H.eigenvectorBasis a).ofLp i))) := by
  intro M
  let K := R * symplecticFormMatrix N * R
  have hMinv : (Complex.I • (Rinv * symplecticFormMatrix N * Rinv).map Complex.ofReal) * M.mat =
      1 := by
    rw [hM_eq, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Complex.I_mul_I,
      ← matrix_map_ofReal_mul]
    have hprod : (Rinv * symplecticFormMatrix N * Rinv) * K = -1 := by
      dsimp only [K]
      calc Rinv * symplecticFormMatrix N * Rinv * (R * symplecticFormMatrix N * R)
          = Rinv * symplecticFormMatrix N * ((Rinv * R) * symplecticFormMatrix N) * R := by
              simp only [Matrix.mul_assoc]
        _ = Rinv * (symplecticFormMatrix N * symplecticFormMatrix N) * R := by
              rw [hRinvR, Matrix.one_mul]; simp only [Matrix.mul_assoc]
        _ = Rinv * (-1) * R := by rw [symplecticFormMatrix_sq]
        _ = -(Rinv * R) := by simp
        _ = -1 := by rw [hRinvR]
    rw [hprod]
    ext a b
    by_cases hab : a = b <;> simp [Matrix.one_apply, hab]
  have heig_ne : ∀ a : Fin N ⊕ Fin N, M.H.eigenvalues a ≠ 0 := by
    intro a h0
    let u := M.H.eigenvectorBasis a
    have hu_ne : u.ofLp ≠ 0 := by
      intro hzero
      have hn : ‖u‖ = 1 := M.H.eigenvectorBasis.orthonormal.1 a
      have : u = 0 := WithLp.ofLp_injective 2 hzero
      rw [this, norm_zero] at hn
      exact zero_ne_one hn
    have hmul : M.mat.mulVec u.ofLp = 0 := by
      have h := M.H.mulVec_eigenvectorBasis a
      rw [h0, zero_smul] at h
      exact h
    have h1 : u.ofLp = 0 := by
      calc u.ofLp = (1 : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℂ).mulVec u.ofLp := by
            rw [Matrix.one_mulVec]
        _ = ((Complex.I • (Rinv * symplecticFormMatrix N * Rinv).map Complex.ofReal) *
              M.mat).mulVec u.ofLp := by rw [hMinv]
        _ = (Complex.I • (Rinv * symplecticFormMatrix N * Rinv).map Complex.ofReal).mulVec
              (M.mat.mulVec u.ofLp) := by rw [Matrix.mulVec_mulVec]
        _ = 0 := by rw [hmul, Matrix.mulVec_zero]
    exact hu_ne h1
  have hconj_eig : ∀ a : Fin N ⊕ Fin N,
      M.mat.mulVec (fun i => star ((M.H.eigenvectorBasis a).ofLp i)) =
      (-(M.H.eigenvalues a) : ℂ) • (fun i => star ((M.H.eigenvectorBasis a).ofLp i)) := by
    intro a
    ext i
    have hmul := congr_fun (M.H.mulVec_eigenvectorBasis a) i
    have hstar := congrArg (starRingEnd ℂ) hmul
    simp only [Matrix.mulVec, dotProduct, map_sum, map_mul, Pi.smul_apply, Complex.real_smul,
      Complex.conj_ofReal] at hstar ⊢
    have hM_star : ∀ j, starRingEnd ℂ (M.mat i j) = -M.mat i j := by
      intro j
      change starRingEnd ℂ ((symplecticMatrix V).mat i j) = -((symplecticMatrix V).mat i j)
      rw [hM_eq]
      simp only [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, map_mul, Complex.conj_I,
        Complex.conj_ofReal, neg_mul]
    calc ∑ j, M.mat i j * star ((M.H.eigenvectorBasis a).ofLp j)
        = -(∑ j, starRingEnd ℂ (M.mat i j) *
            starRingEnd ℂ ((M.H.eigenvectorBasis a).ofLp j)) := by
            rw [← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [hM_star j, Complex.star_def]
            ring
      _ = -(↑(M.H.eigenvalues a) * starRingEnd ℂ ((M.H.eigenvectorBasis a).ofLp i)) :=
            congrArg Neg.neg hstar
      _ = -↑(M.H.eigenvalues a) * star ((M.H.eigenvectorBasis a).ofLp i) := by
            rw [Complex.star_def]; ring
  exact ⟨heig_ne, hconj_eig⟩

private theorem symplectic_spectrum_symmetry {N : ℕ}
    (V R Rinv : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ)
    (hRinvR : Rinv * R = 1)
    (hM_eq : (symplecticMatrix V).mat =
      Complex.I • (R * symplecticFormMatrix N * R).map Complex.ofReal) :
    let M := symplecticMatrix V
    (Finset.univ.filter (fun a : Fin N ⊕ Fin N => 0 < M.H.eigenvalues a)).card = N ∧
    gaussianModeEntropy V =
      ∑ a ∈ Finset.univ.filter (fun a : Fin N ⊕ Fin N => 0 < M.H.eigenvalues a),
        bosonicModeEntropy (M.H.eigenvalues a) := by
  intro M
  obtain ⟨heig_ne, hconj_eig⟩ := symplectic_conj_eigenvector V R Rinv hRinvR hM_eq
  have hcard_le : ∀ t : ℝ,
      (Finset.univ.filter (fun a : Fin N ⊕ Fin N => M.H.eigenvalues a = t)).card ≤
      (Finset.univ.filter (fun a : Fin N ⊕ Fin N => M.H.eigenvalues a = -t)).card := by
    intro t
    let St := Finset.univ.filter (fun a : Fin N ⊕ Fin N => M.H.eigenvalues a = t)
    let Sm := Finset.univ.filter (fun a : Fin N ⊕ Fin N => M.H.eigenvalues a = -t)
    let Φ : (Sm → ℂ) →ₗ[ℂ] EuclideanSpace ℂ (Fin N ⊕ Fin N) :=
      { toFun := fun c => ∑ b : Sm, c b • M.H.eigenvectorBasis b.val
        map_add' := fun c d => by simp [add_smul, Finset.sum_add_distrib]
        map_smul' := fun r c => by simp [Finset.smul_sum, smul_smul] }
    let w : St → EuclideanSpace ℂ (Fin N ⊕ Fin N) := fun a =>
      WithLp.toLp 2 (fun i => star ((M.H.eigenvectorBasis a.val).ofLp i))
    have hw_mem : ∀ a : St, w a ∈ LinearMap.range Φ := by
      intro a
      have ha : M.H.eigenvalues a.val = t := (Finset.mem_filter.mp a.prop).2
      refine ⟨fun b => inner ℂ (M.H.eigenvectorBasis b.val) (w a), ?_⟩
      have hrepr := (M.H.eigenvectorBasis.sum_repr' (w a)).symm
      conv_rhs => rw [hrepr]
      dsimp only [Φ, LinearMap.coe_mk, AddHom.coe_mk]
      have hzero : ∀ b : Fin N ⊕ Fin N, b ∉ Sm →
          inner ℂ (M.H.eigenvectorBasis b) (w a) = 0 := by
        intro b hb
        have hne : M.H.eigenvalues b ≠ -t := by
          intro heq
          exact hb (Finset.mem_filter.mpr ⟨Finset.mem_univ b, heq⟩)
        have h1 : inner ℂ (WithLp.toLp 2 (M.mat.mulVec (M.H.eigenvectorBasis b).ofLp) :
            EuclideanSpace ℂ (Fin N ⊕ Fin N)) (w a) =
            inner ℂ (M.H.eigenvectorBasis b)
              (WithLp.toLp 2 (M.mat.mulVec (w a).ofLp) : EuclideanSpace ℂ (Fin N ⊕ Fin N)) := by
          simp only [inner_euclidean_eq_star_dot]
          rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, M.H.eq]
        have hL : M.mat.mulVec (M.H.eigenvectorBasis b).ofLp =
            (M.H.eigenvalues b : ℂ) • (M.H.eigenvectorBasis b).ofLp := by
          rw [M.H.mulVec_eigenvectorBasis b]
          ext i; simp [Complex.real_smul]
        have hR : M.mat.mulVec (w a).ofLp = ((-t : ℝ) : ℂ) • (w a).ofLp := by
          simpa only [w, ha, Complex.ofReal_neg] using hconj_eig a.val
        rw [hL, hR] at h1
        change inner ℂ ((M.H.eigenvalues b : ℂ) • M.H.eigenvectorBasis b) (w a) =
          inner ℂ (M.H.eigenvectorBasis b) (((-t : ℝ) : ℂ) • w a) at h1
        rw [inner_smul_left, inner_smul_right, Complex.conj_ofReal] at h1
        have hdiff : ((M.H.eigenvalues b : ℂ) - ((-t : ℝ) : ℂ)) *
            inner ℂ (M.H.eigenvectorBasis b) (w a) = 0 := by
          linear_combination h1
        have hneC : ((M.H.eigenvalues b : ℂ) - ((-t : ℝ) : ℂ)) ≠ 0 := by
          rw [← Complex.ofReal_sub, Complex.ofReal_ne_zero]
          exact sub_ne_zero.mpr hne
        exact (mul_eq_zero.mp hdiff).resolve_left hneC
      rw [← Finset.sum_subset (Finset.subset_univ Sm) (fun b _ hb => by rw [hzero b hb, zero_smul])]
      change (∑ b : Sm, inner ℂ (M.H.eigenvectorBasis b.val) (w a) •
        M.H.eigenvectorBasis b.val) = _
      exact Finset.sum_coe_sort Sm (fun b =>
        inner ℂ (M.H.eigenvectorBasis b) (w a) • M.H.eigenvectorBasis b)
    let w' : St → LinearMap.range Φ := fun a => ⟨w a, hw_mem a⟩
    have hw'_orth : Orthonormal ℂ w' := by
      refine orthonormal_iff_ite.mpr fun a b => ?_
      change inner ℂ (w a) (w b) = if a = b then 1 else 0
      have hstar_in : inner ℂ (w a) (w b) =
          star (inner ℂ (M.H.eigenvectorBasis a.val) (M.H.eigenvectorBasis b.val)) := by
        simp only [inner_euclidean_eq_star_dot, w, dotProduct, star_sum, star_mul',
          Pi.star_apply, star_star]
      rw [hstar_in, orthonormal_iff_ite.mp M.H.eigenvectorBasis.orthonormal]
      by_cases hab : a = b
      · subst hab; simp
      · have hval : a.val ≠ b.val := fun h => hab (Subtype.ext h)
        simp [hab, hval]
    have hli := hw'_orth.linearIndependent.fintype_card_le_finrank
    have hfin := LinearMap.finrank_range_le Φ
    rw [Module.finrank_fintype_fun_eq_card] at hfin
    simpa only [Fintype.card_coe] using hli.trans hfin
  have hcard_eq : ∀ t : ℝ,
      (Finset.univ.filter (fun a : Fin N ⊕ Fin N => M.H.eigenvalues a = t)).card =
      (Finset.univ.filter (fun a : Fin N ⊕ Fin N => M.H.eigenvalues a = -t)).card := fun t =>
    le_antisymm (hcard_le t) (by simpa only [neg_neg] using hcard_le (-t))
  let Spos := Finset.univ.filter (fun a : Fin N ⊕ Fin N => 0 < M.H.eigenvalues a)
  let Sneg := Finset.univ.filter (fun a : Fin N ⊕ Fin N => M.H.eigenvalues a < 0)
  have hdisj : Disjoint Spos Sneg := by
    rw [Finset.disjoint_filter]
    intro a _ h1 h2; linarith
  have hunion : Spos ∪ Sneg = Finset.univ := by
    ext a
    simp only [Spos, Sneg, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      iff_true]
    exact lt_or_gt_of_ne (heig_ne a).symm
  have hfib_sum : ∀ f : ℝ → ℝ,
      ∑ a ∈ Sneg, f |M.H.eigenvalues a| = ∑ a ∈ Spos, f (M.H.eigenvalues a) := by
    intro f
    let vals := Spos.image M.H.eigenvalues
    have hSpos_fib : ∑ a ∈ Spos, f (M.H.eigenvalues a) =
        ∑ t ∈ vals, ((Finset.univ.filter (fun a => M.H.eigenvalues a = t)).card : ℝ) * f t := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := M.H.eigenvalues)
        (fun a ha => Finset.mem_image_of_mem _ ha)]
      refine Finset.sum_congr rfl fun t ht => ?_
      obtain ⟨a0, ha0, rfl⟩ := Finset.mem_image.mp ht
      have ht0 : 0 < M.H.eigenvalues a0 := (Finset.mem_filter.mp ha0).2
      have hfilt : Spos.filter (fun a => M.H.eigenvalues a = M.H.eigenvalues a0) =
          Finset.univ.filter (fun a => M.H.eigenvalues a = M.H.eigenvalues a0) := by
        ext a; simp only [Spos, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun h => h.2, fun h => ⟨h.symm ▸ ht0, h⟩⟩
      rw [hfilt, Finset.sum_congr rfl (fun a ha => congrArg f (Finset.mem_filter.mp ha).2),
        Finset.sum_const, nsmul_eq_mul]
    have hSneg_fib : ∑ a ∈ Sneg, f |M.H.eigenvalues a| =
        ∑ t ∈ vals, ((Finset.univ.filter (fun a => M.H.eigenvalues a = -t)).card : ℝ) * f t := by
      have hmap_neg : ∀ a ∈ Sneg, -M.H.eigenvalues a ∈ vals := by
        intro a ha
        have hlt : M.H.eigenvalues a < 0 := (Finset.mem_filter.mp ha).2
        have hcnt :
            0 < (Finset.univ.filter (fun b => M.H.eigenvalues b = -M.H.eigenvalues a)).card := by
          rw [← hcard_eq (M.H.eigenvalues a)]
          exact Finset.card_pos.mpr ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, rfl⟩⟩
        obtain ⟨b, hb⟩ := Finset.card_pos.mp hcnt
        have hbv : M.H.eigenvalues b = -M.H.eigenvalues a := (Finset.mem_filter.mp hb).2
        exact Finset.mem_image.mpr ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ b, by linarith⟩, hbv⟩
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun a => -M.H.eigenvalues a) hmap_neg]
      refine Finset.sum_congr rfl fun t ht => ?_
      obtain ⟨a0, ha0, rfl⟩ := Finset.mem_image.mp ht
      have ht0 : 0 < M.H.eigenvalues a0 := (Finset.mem_filter.mp ha0).2
      have hfilt : Sneg.filter (fun a => -M.H.eigenvalues a = M.H.eigenvalues a0) =
          Finset.univ.filter (fun a => M.H.eigenvalues a = -M.H.eigenvalues a0) := by
        ext a; simp only [Sneg, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun h => by linarith [h.2], fun h => ⟨by linarith, by linarith⟩⟩
      rw [hfilt]
      have hterm : ∀ a ∈ Finset.univ.filter (fun a => M.H.eigenvalues a = -M.H.eigenvalues a0),
          f |M.H.eigenvalues a| = f (M.H.eigenvalues a0) := by
        intro a ha
        rw [(Finset.mem_filter.mp ha).2, abs_neg, abs_of_pos ht0]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
    rw [hSneg_fib, hSpos_fib]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [hcard_eq t]
  have hcard_pos : Spos.card = N := by
    have h1 := hfib_sum (fun _ => (1 : ℝ))
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at h1
    have hcard_eq_pn : Sneg.card = Spos.card := by exact_mod_cast h1
    have htot : Spos.card + Sneg.card = 2 * N := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_sum,
        Fintype.card_fin]
      omega
    omega
  have hent_eq : gaussianModeEntropy V = ∑ a ∈ Spos, bosonicModeEntropy (M.H.eigenvalues a) := by
    unfold gaussianModeEntropy
    change (1 / 2 : ℝ) * ∑ a : Fin N ⊕ Fin N, bosonicModeEntropy |M.H.eigenvalues a| = _
    rw [← hunion, Finset.sum_union hdisj, hfib_sum bosonicModeEntropy]
    have hpos_abs : ∑ a ∈ Spos, bosonicModeEntropy |M.H.eigenvalues a| =
        ∑ a ∈ Spos, bosonicModeEntropy (M.H.eigenvalues a) :=
      Finset.sum_congr rfl fun a ha => by
        rw [abs_of_pos (Finset.mem_filter.mp ha).2]
    rw [hpos_abs]
    ring
  exact ⟨hcard_pos, hent_eq⟩

private theorem williamson_real_basis {N : ℕ}
    (V R Rinv : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ)
    (hRinvR : Rinv * R = 1)
    (hM_eq : (symplecticMatrix V).mat =
      Complex.I • (R * symplecticFormMatrix N * R).map Complex.ofReal) :
    ∃ (ν : Fin N → ℝ) (x y : Fin N → (Fin N ⊕ Fin N → ℝ)),
      (∀ k : Fin N, 0 < ν k) ∧
      (∀ j k : Fin N,
        x j ⬝ᵥ x k = (if j = k then 1 else 0) ∧
        y j ⬝ᵥ y k = (if j = k then 1 else 0) ∧
        x j ⬝ᵥ y k = 0) ∧
      (∀ k : Fin N,
        (R * symplecticFormMatrix N * R).mulVec (x k) = ν k • y k ∧
        (R * symplecticFormMatrix N * R).mulVec (y k) = -(ν k) • x k) ∧
      gaussianModeEntropy V = ∑ k : Fin N, bosonicModeEntropy (ν k) := by
  obtain ⟨_, hconj_eig⟩ := symplectic_conj_eigenvector V R Rinv hRinvR hM_eq
  obtain ⟨hpos_card, hent_eq⟩ := symplectic_spectrum_symmetry V R Rinv hRinvR hM_eq
  let M := symplecticMatrix V
  let K := R * symplecticFormMatrix N * R
  let Spos := Finset.univ.filter (fun a : Fin N ⊕ Fin N => 0 < M.H.eigenvalues a)
  let ePos : Fin N ≃ {a : Fin N ⊕ Fin N // 0 < M.H.eigenvalues a} :=
    Fintype.equivOfCardEq (by rw [Fintype.card_fin, Fintype.card_subtype]; exact hpos_card.symm)
  let ν : Fin N → ℝ := fun k => M.H.eigenvalues (ePos k).val
  have hν_pos : ∀ k : Fin N, 0 < ν k := fun k => (ePos k).prop
  let v : Fin N → EuclideanSpace ℂ (Fin N ⊕ Fin N) := fun k => M.H.eigenvectorBasis (ePos k).val
  let x : Fin N → (Fin N ⊕ Fin N → ℝ) := fun k i => Real.sqrt 2 * ((v k).ofLp i).re
  let y : Fin N → (Fin N ⊕ Fin N → ℝ) := fun k i => Real.sqrt 2 * ((v k).ofLp i).im
  have hv_inner : ∀ j k : Fin N, inner ℂ (v j) (v k) = if j = k then 1 else 0 := by
    intro j k
    rw [orthonormal_iff_ite.mp M.H.eigenvectorBasis.orthonormal]
    by_cases hjk : j = k
    · subst hjk; simp
    · have hne : (ePos j).val ≠ (ePos k).val := fun h => hjk (ePos.injective (Subtype.ext h))
      simp [hjk, hne]
  have hv_conj_inner : ∀ j k : Fin N,
      (∑ i : Fin N ⊕ Fin N, (v j).ofLp i * (v k).ofLp i) = 0 := by
    intro j k
    let wj : EuclideanSpace ℂ (Fin N ⊕ Fin N) := WithLp.toLp 2 (fun i => star ((v j).ofLp i))
    have hconj_mul : M.mat.mulVec wj.ofLp = (-(ν j) : ℂ) • wj.ofLp := hconj_eig (ePos j).val
    have h1 : inner ℂ (WithLp.toLp 2 (M.mat.mulVec wj.ofLp) :
        EuclideanSpace ℂ (Fin N ⊕ Fin N)) (v k) =
        inner ℂ wj (WithLp.toLp 2 (M.mat.mulVec (v k).ofLp) :
          EuclideanSpace ℂ (Fin N ⊕ Fin N)) := by
      simp only [inner_euclidean_eq_star_dot]
      rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, M.H.eq]
    have hR : M.mat.mulVec (v k).ofLp = (ν k : ℂ) • (v k).ofLp := by
      rw [M.H.mulVec_eigenvectorBasis (ePos k).val]
      ext i; simp [Complex.real_smul, ν, v]
    rw [hconj_mul, hR] at h1
    change inner ℂ (((-(ν j) : ℝ) : ℂ) • wj) (v k) = inner ℂ wj ((ν k : ℂ) • v k) at h1
    rw [inner_smul_left, inner_smul_right, Complex.conj_ofReal, Complex.ofReal_neg] at h1
    have hsum_pos : ((ν j + ν k : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (by linarith [hν_pos j, hν_pos k])
    have hzero : inner ℂ wj (v k) = 0 := by
      have hmul0 : ((ν j + ν k : ℝ) : ℂ) * inner ℂ wj (v k) = 0 := by
        push_cast; linear_combination -h1
      exact (mul_eq_zero.mp hmul0).resolve_left hsum_pos
    simpa only [inner_euclidean_eq_star_dot, dotProduct, wj, Pi.star_apply, star_star] using hzero
  have hxy_orth : ∀ j k : Fin N,
      x j ⬝ᵥ x k = (if j = k then 1 else 0) ∧
      y j ⬝ᵥ y k = (if j = k then 1 else 0) ∧
      x j ⬝ᵥ y k = 0 := by
    intro j k
    have h1 := hv_inner j k
    have h2 := hv_conj_inner j k
    have h1re : ∑ i, (((v j).ofLp i).re * ((v k).ofLp i).re +
        ((v j).ofLp i).im * ((v k).ofLp i).im) = if j = k then 1 else 0 := by
      have hr := congrArg Complex.re h1
      rw [inner_euclidean_eq_star_dot, dotProduct, Complex.re_sum] at hr
      simpa only [Pi.star_apply, Complex.star_def, Complex.mul_re, Complex.conj_re,
        Complex.conj_im, neg_mul, sub_neg_eq_add, apply_ite Complex.re, Complex.one_re,
        Complex.zero_re] using hr
    have h1im : ∑ i, (((v j).ofLp i).re * ((v k).ofLp i).im -
        ((v j).ofLp i).im * ((v k).ofLp i).re) = 0 := by
      have hi := congrArg Complex.im h1
      rw [inner_euclidean_eq_star_dot, dotProduct, Complex.im_sum] at hi
      have hite : (if j = k then (1 : ℂ) else 0).im = 0 := by split_ifs <;> simp
      rw [hite] at hi
      simpa only [Pi.star_apply, Complex.star_def, Complex.mul_im, Complex.conj_re,
        Complex.conj_im, neg_mul, sub_eq_add_neg] using hi
    have h2re : ∑ i, (((v j).ofLp i).re * ((v k).ofLp i).re -
        ((v j).ofLp i).im * ((v k).ofLp i).im) = 0 := by
      have hr := congrArg Complex.re h2
      rw [Complex.re_sum, Complex.zero_re] at hr
      simpa only [Complex.mul_re] using hr
    have h2im : ∑ i, (((v j).ofLp i).re * ((v k).ofLp i).im +
        ((v j).ofLp i).im * ((v k).ofLp i).re) = 0 := by
      have hi := congrArg Complex.im h2
      rw [Complex.im_sum, Complex.zero_im] at hi
      simpa only [Complex.mul_im] using hi
    have hxx_sum : x j ⬝ᵥ x k = 2 * ∑ i, ((v j).ofLp i).re * ((v k).ofLp i).re := by
      simp only [dotProduct, x, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have h2s : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
      linear_combination ((v j).ofLp i).re * ((v k).ofLp i).re * h2s
    have hyy_sum : y j ⬝ᵥ y k = 2 * ∑ i, ((v j).ofLp i).im * ((v k).ofLp i).im := by
      simp only [dotProduct, y, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have h2s : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
      linear_combination ((v j).ofLp i).im * ((v k).ofLp i).im * h2s
    have hxy_sum : x j ⬝ᵥ y k = 2 * ∑ i, ((v j).ofLp i).re * ((v k).ofLp i).im := by
      simp only [dotProduct, x, y, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have h2s : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
      linear_combination ((v j).ofLp i).re * ((v k).ofLp i).im * h2s
    rw [Finset.sum_add_distrib] at h1re h2im
    rw [Finset.sum_sub_distrib] at h1im h2re
    exact ⟨by linarith, by linarith, by linarith⟩
  have hK_act : ∀ k : Fin N, K.mulVec (x k) = ν k • y k ∧ K.mulVec (y k) = -(ν k) • x k := by
    intro k
    have heig : ∀ i, (M.mat.mulVec (v k).ofLp) i = (ν k : ℂ) * (v k).ofLp i := fun i => by
      have h := congr_fun (M.H.mulVec_eigenvectorBasis (ePos k).val) i
      simpa only [Pi.smul_apply, Complex.real_smul] using h
    constructor
    · ext i
      have him := congrArg Complex.im (heig i)
      rw [hM_eq] at him
      simp only [Matrix.mulVec, dotProduct, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul,
        Complex.im_sum, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, one_mul, add_zero, sub_zero,
        zero_add] at him
      change ∑ l, K i l * (Real.sqrt 2 * ((v k).ofLp l).re) =
        ν k * (Real.sqrt 2 * ((v k).ofLp i).im)
      have hfac : ∑ l, K i l * (Real.sqrt 2 * ((v k).ofLp l).re) =
          Real.sqrt 2 * ∑ l, K i l * ((v k).ofLp l).re := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ => by ring
      have him' : ∑ l, K i l * ((v k).ofLp l).re = ν k * ((v k).ofLp i).im := him
      rw [hfac, him']; ring
    · ext i
      have hre := congrArg Complex.re (heig i)
      rw [hM_eq] at hre
      simp only [Matrix.mulVec, dotProduct, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul,
        Complex.re_sum, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, one_mul, zero_sub, sub_zero,
        zero_add] at hre
      change ∑ l, K i l * (Real.sqrt 2 * ((v k).ofLp l).im) =
        -(ν k) * (Real.sqrt 2 * ((v k).ofLp i).re)
      have hfac : ∑ l, K i l * (Real.sqrt 2 * ((v k).ofLp l).im) =
          Real.sqrt 2 * ∑ l, K i l * ((v k).ofLp l).im := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ => by ring
      have hneg : -(∑ l, K i l * ((v k).ofLp l).im) = ν k * ((v k).ofLp i).re := by
        change -(∑ l, (R * symplecticFormMatrix N * R) i l * ((v k).ofLp l).im) = _
        simpa only [neg_mul, Finset.sum_neg_distrib] using hre
      rw [hfac]
      linear_combination -Real.sqrt 2 * hneg
  have hS_ent : gaussianModeEntropy V = ∑ k : Fin N, bosonicModeEntropy (ν k) := by
    rw [hent_eq]
    symm
    refine Finset.sum_bij (fun (k : Fin N) _ => (ePos k).val) ?_ ?_ ?_ ?_
    · intro k _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (ePos k).prop⟩
    · intro j _ k _ h; exact ePos.injective (Subtype.ext h)
    · intro a ha
      exact ⟨ePos.symm ⟨a, (Finset.mem_filter.mp ha).2⟩, Finset.mem_univ _,
        congrArg Subtype.val (ePos.apply_symm_apply _)⟩
    · intro k _; rfl
  exact ⟨ν, x, y, hν_pos, hxy_orth, hK_act, hS_ent⟩

private theorem williamson_diagonalization {N : ℕ}
    (V : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ)
    (hV_sym : Vᵀ = V)
    (hV_pos : ∀ x : Fin N ⊕ Fin N → ℝ, x ≠ 0 → 0 < x ⬝ᵥ V.mulVec x) :
    ∃ (S : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ) (ν : Fin N → ℝ),
      (∀ k : Fin N, 0 < ν k) ∧
      Sᵀ * symplecticFormMatrix N * S = symplecticFormMatrix N ∧
      Sᵀ * V * S = Matrix.fromBlocks (Matrix.diagonal ν) 0 0 (Matrix.diagonal ν) ∧
      gaussianModeEntropy V = ∑ k : Fin N, bosonicModeEntropy (ν k) := by
  obtain ⟨R, Rinv, _, hRinv_sym, hRR, hRRinv, hRinvR, hM_eq⟩ :=
    real_posDef_sqrt V hV_sym hV_pos
  obtain ⟨ν, x, y, hν_pos, hxy_orth, hK_act, hS_ent⟩ :=
    williamson_real_basis V R Rinv hRinvR hM_eq
  let J := symplecticFormMatrix N
  let K := R * J * R
  let Q : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ :=
    Matrix.of fun i a => Sum.elim (fun k => y k i) (fun k => x k i) a
  have hQtQ : Qᵀ * Q = 1 := by
    ext a b
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Q, Matrix.of_apply, Matrix.one_apply]
    cases a with
    | inl j =>
      cases b with
      | inl k => simpa [dotProduct] using (hxy_orth j k).2.1
      | inr k =>
        have h0 := (hxy_orth k j).2.2
        simpa [dotProduct, mul_comm] using h0
    | inr j =>
      cases b with
      | inl k => simpa [dotProduct] using (hxy_orth j k).2.2
      | inr k => simpa [dotProduct] using (hxy_orth j k).1
  have hQQt : Q * Qᵀ = 1 := mul_eq_one_comm.mp hQtQ
  let Dν : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ :=
    Matrix.fromBlocks (Matrix.diagonal ν) 0 0 (Matrix.diagonal ν)
  let Dinv : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ :=
    Matrix.fromBlocks (Matrix.diagonal (fun k => (ν k)⁻¹)) 0 0 (Matrix.diagonal (fun k => (ν k)⁻¹))
  let Dsqrt : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ :=
    Matrix.fromBlocks (Matrix.diagonal (fun k => Real.sqrt (ν k))) 0 0
      (Matrix.diagonal (fun k => Real.sqrt (ν k)))
  have hQtKQ : Qᵀ * K * Q = Dν * J := by
    have hKQ : K * Q = Matrix.of fun i b =>
        Sum.elim (fun k => (-(ν k) • x k) i) (fun k => (ν k • y k) i) b := by
      ext i b
      cases b with
      | inl k =>
        change (K.mulVec (y k)) i = _
        rw [(hK_act k).2]; rfl
      | inr k =>
        change (K.mulVec (x k)) i = _
        rw [(hK_act k).1]; rfl
    rw [Matrix.mul_assoc, hKQ]
    ext a b
    dsimp only [Dν, J, symplecticFormMatrix]
    rw [Matrix.fromBlocks_multiply]
    simp only [Matrix.mul_zero, add_zero, zero_add, Matrix.mul_one, Matrix.mul_neg]
    cases a with
    | inl j =>
      cases b with
      | inl k =>
        change y j ⬝ᵥ (-(ν k) • x k) = 0
        rw [dotProduct_smul, smul_eq_mul, dotProduct_comm, (hxy_orth k j).2.2, mul_zero]
      | inr k =>
        change y j ⬝ᵥ (ν k • y k) = Matrix.diagonal ν j k
        rw [dotProduct_smul, smul_eq_mul, (hxy_orth j k).2.1, Matrix.diagonal_apply]
        by_cases hjk : j = k <;> simp [hjk]
    | inr j =>
      cases b with
      | inl k =>
        change x j ⬝ᵥ (-(ν k) • x k) = -(Matrix.diagonal ν j k)
        rw [dotProduct_smul, smul_eq_mul, (hxy_orth j k).1, Matrix.diagonal_apply]
        by_cases hjk : j = k <;> simp [hjk]
      | inr k =>
        change x j ⬝ᵥ (ν k • y k) = 0
        rw [dotProduct_smul, smul_eq_mul, (hxy_orth j k).2.2, mul_zero]
  have hprod_inv : (Dν * J) * (Qᵀ * Rinv * J * Rinv * Q) = -1 := by
    rw [← hQtKQ]
    calc Qᵀ * K * Q * (Qᵀ * Rinv * J * Rinv * Q)
        = Qᵀ * R * J * (R * (Q * Qᵀ) * Rinv) * J * Rinv * Q := by
            dsimp only [K]; simp only [Matrix.mul_assoc]
      _ = Qᵀ * R * (J * J) * Rinv * Q := by
            rw [hQQt, Matrix.mul_one, hRRinv, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = Qᵀ * R * (-1) * Rinv * Q := by rw [symplecticFormMatrix_sq]
      _ = -(Qᵀ * (R * Rinv) * Q) := by simp only [Matrix.mul_neg, Matrix.neg_mul,
            Matrix.mul_one, Matrix.mul_assoc]
      _ = -1 := by rw [hRRinv, Matrix.mul_one, hQtQ]
  have hDinv_Dν : Dinv * Dν = 1 := by
    dsimp only [Dinv, Dν]
    rw [Matrix.fromBlocks_multiply]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.diagonal_mul_diagonal]
    have h1 : (fun k => (ν k)⁻¹ * ν k) = fun _ => (1 : ℝ) :=
      funext fun k => inv_mul_cancel₀ (hν_pos k).ne'
    rw [h1, Matrix.diagonal_one, Matrix.fromBlocks_one]
  have hQtRJ : Qᵀ * Rinv * J * Rinv * Q = J * Dinv := by
    have hmul := congrArg (fun X => (J * Dinv) * X) hprod_inv
    have hL : (J * Dinv) * ((Dν * J) * (Qᵀ * Rinv * J * Rinv * Q)) =
        -(Qᵀ * Rinv * J * Rinv * Q) := by
      calc (J * Dinv) * ((Dν * J) * (Qᵀ * Rinv * J * Rinv * Q))
          = (J * (Dinv * Dν) * J) * (Qᵀ * Rinv * J * Rinv * Q) := by
              simp only [Matrix.mul_assoc]
        _ = (-1) * (Qᵀ * Rinv * J * Rinv * Q) := by
              rw [hDinv_Dν, Matrix.mul_one, symplecticFormMatrix_sq]
        _ = -(Qᵀ * Rinv * J * Rinv * Q) := by simp
    rw [hL, Matrix.mul_neg, Matrix.mul_one] at hmul
    exact neg_inj.mp hmul
  have hDsqrt_sym : Dsqrtᵀ = Dsqrt := by
    dsimp only [Dsqrt]
    rw [Matrix.fromBlocks_transpose, Matrix.transpose_zero, Matrix.diagonal_transpose]
  have hDsqrt_sq : Dsqrt * Dsqrt = Dν := by
    dsimp only [Dsqrt, Dν]
    rw [Matrix.fromBlocks_multiply]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.diagonal_mul_diagonal]
    have h1 : (fun k => Real.sqrt (ν k) * Real.sqrt (ν k)) = ν :=
      funext fun k => Real.mul_self_sqrt (hν_pos k).le
    rw [h1]
  have hDsqrt_commJ : Dsqrt * J = J * Dsqrt := by
    dsimp only [Dsqrt, J, symplecticFormMatrix]
    rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.mul_one,
      Matrix.one_mul, Matrix.mul_neg, Matrix.neg_mul, neg_zero]
  have hDsqrt_inv : Dsqrt * Dinv * Dsqrt = 1 := by
    dsimp only [Dsqrt, Dinv]
    rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.diagonal_mul_diagonal]
    have h1 : (fun k => Real.sqrt (ν k) * (ν k)⁻¹ * Real.sqrt (ν k)) = fun _ => (1 : ℝ) := by
      funext k
      have hsq : Real.sqrt (ν k) * Real.sqrt (ν k) = ν k := Real.mul_self_sqrt (hν_pos k).le
      calc Real.sqrt (ν k) * (ν k)⁻¹ * Real.sqrt (ν k)
          = (Real.sqrt (ν k) * Real.sqrt (ν k)) * (ν k)⁻¹ := by ring
        _ = 1 := by rw [hsq, mul_inv_cancel₀ (hν_pos k).ne']
    rw [h1, Matrix.diagonal_one, Matrix.fromBlocks_one]
  let S := Rinv * Q * Dsqrt
  have hSt : Sᵀ = Dsqrt * Qᵀ * Rinv := by
    dsimp only [S]
    rw [Matrix.transpose_mul, Matrix.transpose_mul, hDsqrt_sym, hRinv_sym, Matrix.mul_assoc]
  have hS_symp : Sᵀ * J * S = J := by
    rw [hSt]
    dsimp only [S]
    calc Dsqrt * Qᵀ * Rinv * J * (Rinv * Q * Dsqrt)
        = Dsqrt * (Qᵀ * Rinv * J * Rinv * Q) * Dsqrt := by simp only [Matrix.mul_assoc]
      _ = Dsqrt * (J * Dinv) * Dsqrt := by rw [hQtRJ]
      _ = (Dsqrt * J) * Dinv * Dsqrt := by simp only [Matrix.mul_assoc]
      _ = J * (Dsqrt * Dinv * Dsqrt) := by rw [hDsqrt_commJ]; simp only [Matrix.mul_assoc]
      _ = J := by rw [hDsqrt_inv, Matrix.mul_one]
  have hS_diag : Sᵀ * V * S = Dν := by
    rw [hSt, ← hRR]
    dsimp only [S]
    calc Dsqrt * Qᵀ * Rinv * (R * R) * (Rinv * Q * Dsqrt)
        = Dsqrt * Qᵀ * ((Rinv * R) * (R * Rinv)) * Q * Dsqrt := by simp only [Matrix.mul_assoc]
      _ = Dsqrt * (Qᵀ * Q) * Dsqrt := by
            rw [hRinvR, hRRinv, Matrix.mul_one, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = Dν := by rw [hQtQ, Matrix.mul_one, hDsqrt_sq]
  exact ⟨S, ν, hν_pos, hS_symp, hS_diag, hS_ent⟩

private theorem mulVec_dotProduct_mulVec {ι κ : Type} [Fintype ι] [Fintype κ]
    (A : Matrix ι κ ℝ) (M : Matrix ι ι ℝ) (x y : κ → ℝ) :
    (A.mulVec x) ⬝ᵥ M.mulVec (A.mulVec y) = x ⬝ᵥ (Aᵀ * M * A).mulVec y := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.vecMul_transpose, Matrix.vecMul_vecMul,
    ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]

private theorem symplectic_eigenvalue_lower_bound {N : ℕ}
    (V D0 : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ)
    (hD0 : D0ᵀ * symplecticFormMatrix N * D0 = symplecticFormMatrix N)
    (ν1 : ℝ) (hν1 : 0 < ν1)
    (hlow : ∀ z : Fin N ⊕ Fin N → ℝ, ν1 * (z ⬝ᵥ z) ≤ z ⬝ᵥ (D0ᵀ * V * D0).mulVec z) :
    (∀ x : Fin N ⊕ Fin N → ℝ, x ≠ 0 → 0 < x ⬝ᵥ V.mulVec x) ∧
    (∀ (S : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ) (ν : Fin N → ℝ),
      Sᵀ * symplecticFormMatrix N * S = symplecticFormMatrix N →
      Sᵀ * V * S = Matrix.fromBlocks (Matrix.diagonal ν) 0 0 (Matrix.diagonal ν) →
      ∀ k : Fin N, ν1 ≤ ν k) := by
  let J := symplecticFormMatrix N
  let D0inv := -J * D0ᵀ * J
  have hD0inv_l : D0inv * D0 = 1 := by
    dsimp only [D0inv]
    calc -J * D0ᵀ * J * D0 = -(J * (D0ᵀ * J * D0)) := by simp [Matrix.mul_assoc]
      _ = -(J * J) := by rw [hD0]
      _ = 1 := by rw [symplecticFormMatrix_sq]; simp
  have hD0inv_r : D0 * D0inv = 1 := mul_eq_one_comm.mp hD0inv_l
  have hpos : ∀ x : Fin N ⊕ Fin N → ℝ, x ≠ 0 → 0 < x ⬝ᵥ V.mulVec x := by
    intro x hx
    let z := D0inv.mulVec x
    have hDz : D0.mulVec z = x := by
      dsimp only [z]
      rw [Matrix.mulVec_mulVec, hD0inv_r, Matrix.one_mulVec]
    have hz_ne : z ≠ 0 := by
      intro h0
      rw [h0, Matrix.mulVec_zero] at hDz
      exact hx hDz.symm
    have hz_dot : 0 < z ⬝ᵥ z := by
      obtain ⟨i, hi⟩ : ∃ i, z i ≠ 0 := Function.ne_iff.mp hz_ne
      exact Finset.sum_pos' (fun j _ => mul_self_nonneg (z j))
        ⟨i, Finset.mem_univ i, mul_self_pos.mpr hi⟩
    have hquad : x ⬝ᵥ V.mulVec x = z ⬝ᵥ (D0ᵀ * V * D0).mulVec z := by
      rw [← hDz, mulVec_dotProduct_mulVec]
    rw [hquad]
    exact lt_of_lt_of_le (mul_pos hν1 hz_dot) (hlow z)
  refine ⟨hpos, fun S ν hS_symp hS_diag k => ?_⟩
  let T := D0inv * S
  have hDT : D0 * T = S := by
    dsimp only [T]
    rw [← Matrix.mul_assoc, hD0inv_r, Matrix.one_mul]
  have hT_symp : Tᵀ * J * T = J := by
    calc Tᵀ * J * T = Tᵀ * (D0ᵀ * J * D0) * T := by rw [hD0]
      _ = (D0 * T)ᵀ * J * (D0 * T) := by
            rw [Matrix.transpose_mul D0 T]; simp only [Matrix.mul_assoc]
      _ = Sᵀ * J * S := by rw [hDT]
      _ = J := hS_symp
  have hT_diag : Tᵀ * (D0ᵀ * V * D0) * T =
      Matrix.fromBlocks (Matrix.diagonal ν) 0 0 (Matrix.diagonal ν) := by
    calc Tᵀ * (D0ᵀ * V * D0) * T
        = (D0 * T)ᵀ * V * (D0 * T) := by
            rw [Matrix.transpose_mul D0 T]; simp only [Matrix.mul_assoc]
      _ = Sᵀ * V * S := by rw [hDT]
      _ = Matrix.fromBlocks (Matrix.diagonal ν) 0 0 (Matrix.diagonal ν) := hS_diag
  let eqk : Fin N ⊕ Fin N → ℝ := Pi.single (Sum.inl k) 1
  let epk : Fin N ⊕ Fin N → ℝ := Pi.single (Sum.inr k) 1
  let q := T.mulVec eqk
  let p := T.mulVec epk
  have hq_quad : q ⬝ᵥ (D0ᵀ * V * D0).mulVec q = ν k := by
    rw [mulVec_dotProduct_mulVec, hT_diag]
    simp [eqk, dotProduct, Matrix.mulVec, Pi.single_apply]
  have hp_quad : p ⬝ᵥ (D0ᵀ * V * D0).mulVec p = ν k := by
    rw [mulVec_dotProduct_mulVec, hT_diag]
    simp [epk, dotProduct, Matrix.mulVec, Pi.single_apply]
  have hqp_symp : q ⬝ᵥ J.mulVec p = 1 := by
    rw [mulVec_dotProduct_mulVec, hT_symp]
    simp [eqk, epk, J, symplecticFormMatrix, dotProduct, Matrix.mulVec, Pi.single_apply]
  have hJp_norm : J.mulVec p ⬝ᵥ J.mulVec p = p ⬝ᵥ p := by
    have h1 := mulVec_dotProduct_mulVec J (1 : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ) p p
    rw [Matrix.one_mulVec, Matrix.mul_one, symplecticFormMatrix_transpose, Matrix.neg_mul,
      symplecticFormMatrix_sq, neg_neg, Matrix.one_mulVec] at h1
    exact h1
  have hcs : (q ⬝ᵥ J.mulVec p) ^ 2 ≤ (q ⬝ᵥ q) * (J.mulVec p ⬝ᵥ J.mulVec p) := by
    simpa only [dotProduct, ← sq] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ q (J.mulVec p)
  rw [hqp_symp, one_pow, hJp_norm] at hcs
  have hq_le : ν1 * (q ⬝ᵥ q) ≤ ν k := hq_quad ▸ hlow q
  have hp_le : ν1 * (p ⬝ᵥ p) ≤ ν k := hp_quad ▸ hlow p
  have hqq0 : 0 ≤ q ⬝ᵥ q := Finset.sum_nonneg fun i _ => mul_self_nonneg (q i)
  have hpp0 : 0 ≤ p ⬝ᵥ p := Finset.sum_nonneg fun i _ => mul_self_nonneg (p i)
  have hνk0 : 0 ≤ ν k := le_trans (mul_nonneg hν1.le hqq0) hq_le
  have hsq : ν1 ^ 2 ≤ (ν k) ^ 2 := by
    calc ν1 ^ 2 = ν1 ^ 2 * 1 := (mul_one _).symm
      _ ≤ ν1 ^ 2 * ((q ⬝ᵥ q) * (p ⬝ᵥ p)) := mul_le_mul_of_nonneg_left hcs (sq_nonneg ν1)
      _ = (ν1 * (q ⬝ᵥ q)) * (ν1 * (p ⬝ᵥ p)) := by ring
      _ ≤ ν k * ν k := mul_le_mul hq_le hp_le (mul_nonneg hν1.le hpp0) hνk0
      _ = (ν k) ^ 2 := (sq _).symm
  nlinarith

private theorem lorentzInner_self_apply (u : MinkowskiSpace) :
    lorentzInner u u = -(u 0) ^ 2 + (u 1) ^ 2 + (u 2) ^ 2 + (u 3) ^ 2 := by
  simp [lorentzInner, minkowskiMetric, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  ring

private theorem openDoubleCone_isOpen (x y : MinkowskiSpace) :
    IsOpen (openDoubleCone x y) := by
  have h1 : IsOpen {z : MinkowskiSpace | x 0 < z 0} :=
    isOpen_lt continuous_const (continuous_apply 0)
  have h2 : IsOpen {z : MinkowskiSpace | lorentzInner (z - x) (z - x) < 0} := by
    have hc : Continuous (fun z : MinkowskiSpace => lorentzInner (z - x) (z - x)) := by
      simp_rw [lorentzInner_self_apply]
      fun_prop
    exact isOpen_lt hc continuous_const
  have h3 : IsOpen {z : MinkowskiSpace | z 0 < y 0} :=
    isOpen_lt (continuous_apply 0) continuous_const
  have h4 : IsOpen {z : MinkowskiSpace | lorentzInner (y - z) (y - z) < 0} := by
    have hc : Continuous (fun z : MinkowskiSpace => lorentzInner (y - z) (y - z)) := by
      simp_rw [lorentzInner_self_apply]
      fun_prop
    exact isOpen_lt hc continuous_const
  exact h1.inter (h2.inter (h3.inter h4))

private theorem zero_mem_unitOpenDoubleCone :
    (0 : MinkowskiSpace) ∈ unitOpenDoubleCone := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp
  · rw [lorentzInner_self_apply]; simp
  · simp
  · rw [lorentzInner_self_apply]; simp

private theorem uvBaseFourier_zero_ne (b : ContDiffBump (0 : PauliJordan.Position))
    (φ : SchwartzSpace4) (hφ : ∀ x, φ x = b x) :
    FourierTransform.fourierInv (toComplexSchwartz φ) 0 ≠ 0 := by
  have hre : 0 < (FourierTransform.fourierInv (toComplexSchwartz φ) 0).re := by
    have hval : FourierTransform.fourierInv (toComplexSchwartz φ) 0 =
        ((∫ x : PauliJordan.Position, b x : ℝ) : ℂ) := by
      rw [congrFun (SchwartzMap.fourierInv_coe (toComplexSchwartz φ)) 0,
        Real.fourierInv_eq']
      calc ∫ v : PauliJordan.Position,
            Complex.exp ((2 * Real.pi * inner ℝ v 0 : ℝ) * Complex.I) •
              toComplexSchwartz φ v
          = ∫ x : PauliJordan.Position, ((b x : ℝ) : ℂ) := by
              refine integral_congr_ae (Eventually.of_forall fun x => ?_)
              change Complex.exp ((2 * Real.pi * inner ℝ x 0 : ℝ) * Complex.I) *
                  (φ x : ℂ) = (b x : ℂ)
              rw [hφ x, inner_zero_right, mul_zero, Complex.ofReal_zero, zero_mul,
                Complex.exp_zero, one_mul]
        _ = ((∫ x : PauliJordan.Position, b x : ℝ) : ℂ) := integral_complex_ofReal
    rw [hval, Complex.ofReal_re]
    refine b.continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero (x := 0)
      b.hasCompactSupport (fun x => b.nonneg (x := x)) ?_
    have h0 : b 0 = 1 :=
      b.one_of_mem_closedBall (by simp [Metric.mem_closedBall, b.rIn_pos.le])
    rw [h0]
    exact one_ne_zero
  intro h0
  rw [h0, Complex.zero_re] at hre
  exact lt_irrefl 0 hre

private theorem uvBaseFourier_sq_decay (φ : SchwartzSpace4) :
    ∃ M0 : ℝ, 0 ≤ M0 ∧ ∀ ξ : PauliJordan.Position,
      ‖FourierTransform.fourierInv (toComplexSchwartz φ) ξ‖ ^ 2 ≤ M0 / (1 + ‖ξ‖ ^ 2) ^ 4 := by
  let F := FourierTransform.fourierInv (toComplexSchwartz φ)
  obtain ⟨C0, hC0⟩ := F.decay' 0 0
  obtain ⟨C4, hC4⟩ := F.decay' 4 0
  have hC0' : ∀ ξ, ‖F ξ‖ ≤ C0 := fun ξ => by
    have h := hC0 ξ
    rw [pow_zero, one_mul, norm_iteratedFDeriv_zero] at h
    exact h
  have hC4' : ∀ ξ, ‖ξ‖ ^ 4 * ‖F ξ‖ ≤ C4 := fun ξ => by
    have h := hC4 ξ
    rw [norm_iteratedFDeriv_zero] at h
    exact h
  have hC0_nn : 0 ≤ C0 := le_trans (norm_nonneg _) (hC0' 0)
  have hC4_nn : 0 ≤ C4 := le_trans (by positivity) (hC4' 0)
  refine ⟨(2 * (C0 + C4)) ^ 2, sq_nonneg _, fun ξ => ?_⟩
  have hpoly : (1 + ‖ξ‖ ^ 2) ^ 2 ≤ 2 * (1 + ‖ξ‖ ^ 4) := by
    nlinarith [sq_nonneg (‖ξ‖ ^ 2 - 1)]
  have h1 : (1 + ‖ξ‖ ^ 2) ^ 2 * ‖F ξ‖ ≤ 2 * (C0 + C4) := by
    calc (1 + ‖ξ‖ ^ 2) ^ 2 * ‖F ξ‖
        ≤ 2 * (1 + ‖ξ‖ ^ 4) * ‖F ξ‖ :=
            mul_le_mul_of_nonneg_right hpoly (norm_nonneg _)
      _ = 2 * ‖F ξ‖ + 2 * (‖ξ‖ ^ 4 * ‖F ξ‖) := by ring
      _ ≤ 2 * C0 + 2 * C4 := by linarith [hC0' ξ, hC4' ξ]
      _ = 2 * (C0 + C4) := by ring
  have h2 : ((1 + ‖ξ‖ ^ 2) ^ 2 * ‖F ξ‖) ^ 2 ≤ (2 * (C0 + C4)) ^ 2 :=
    pow_le_pow_left₀ (by positivity) h1 2
  have hden : 0 < (1 + ‖ξ‖ ^ 2) ^ 4 := by positivity
  rw [le_div_iff₀ hden]
  calc ‖F ξ‖ ^ 2 * (1 + ‖ξ‖ ^ 2) ^ 4
      = ((1 + ‖ξ‖ ^ 2) ^ 2 * ‖F ξ‖) ^ 2 := by ring
    _ ≤ (2 * (C0 + C4)) ^ 2 := h2

private theorem uvBumpFn_support_subset (b : ContDiffBump (0 : PauliJordan.Position))
    (hbOut : b.rOut = 1 / 2) (r : ℝ) (hr : 0 < r) (c : PauliJordan.Position) :
    Function.support (fun x => r⁻¹ ^ 3 * b (r⁻¹ • (x - c))) ⊆ Metric.ball c (r / 2) := by
  intro x hx
  have hb : r⁻¹ • (x - c) ∈ Function.support b := (mul_ne_zero_iff.mp hx).2
  rw [b.support_eq, Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr hr)] at hb
  rw [Metric.mem_ball, dist_eq_norm]
  have hmul := mul_lt_mul_of_pos_left hb hr
  rw [← mul_assoc, mul_inv_cancel₀ hr.ne', one_mul, hbOut] at hmul
  linarith

private theorem uvBumpFn_hasCompactSupport (b : ContDiffBump (0 : PauliJordan.Position))
    (hbOut : b.rOut = 1 / 2) (r : ℝ) (hr : 0 < r) (c : PauliJordan.Position) :
    HasCompactSupport (fun x => r⁻¹ ^ 3 * b (r⁻¹ • (x - c))) :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall c (r / 2))
    ((uvBumpFn_support_subset b hbOut r hr c).trans Metric.ball_subset_closedBall)

private theorem uvBumpFn_contDiff (b : ContDiffBump (0 : PauliJordan.Position))
    (s : ℝ) (c : PauliJordan.Position) {n : ℕ∞} :
    ContDiff ℝ n (fun x => s ^ 3 * b (s • (x - c))) := by
  have haff : ContDiff ℝ n (fun x : PauliJordan.Position => s • (x - c)) :=
    (contDiff_id.sub contDiff_const).const_smul s
  have hcomp : ContDiff ℝ n (fun x : PauliJordan.Position => b (s • (x - c))) :=
    b.contDiff.comp haff
  exact contDiff_const.mul hcomp

private theorem exists_uvTestFunctions :
    ∃ (b : ContDiffBump (0 : PauliJordan.Position))
      (φ : SchwartzSpace4)
      (u ut : ∀ (r : ℝ), 0 < r → PauliJordan.Position → SchwartzSpace4),
      b.rOut = 1 / 2 ∧
      (∀ x, φ x = b x) ∧
      (∀ (r : ℝ) (hr : 0 < r) (c x : PauliJordan.Position),
        u r hr c x = r⁻¹ ^ 3 * b (r⁻¹ • (x - c))) ∧
      (∀ (r : ℝ) (hr : 0 < r) (c : PauliJordan.Position),
        Function.support (u r hr c : PauliJordan.Position → ℝ) ⊆ Metric.ball c (r / 2)) ∧
      (∀ (r : ℝ) (hr : 0 < r) (c : PauliJordan.Position),
        HasCompactSupport (u r hr c : PauliJordan.Position → ℝ)) ∧
      (∀ (r : ℝ) (hr : 0 < r) (c : PauliJordan.Position),
        ut r hr c = -(r • PauliJordan.coordinateDeriv 0 (u r hr c))) := by
  let b : ContDiffBump (0 : PauliJordan.Position) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  have hbOut : b.rOut = 1 / 2 := rfl
  let φ : SchwartzSpace4 := b.hasCompactSupport.toSchwartzMap b.contDiff
  let u : ∀ (r : ℝ), 0 < r → PauliJordan.Position → SchwartzSpace4 := fun r hr c =>
    (uvBumpFn_hasCompactSupport b hbOut r hr c).toSchwartzMap (uvBumpFn_contDiff b r⁻¹ c)
  let ut : ∀ (r : ℝ), 0 < r → PauliJordan.Position → SchwartzSpace4 := fun r hr c =>
    -(r • PauliJordan.coordinateDeriv 0 (u r hr c))
  exact ⟨b, φ, u, ut, hbOut, fun _ => rfl, fun _ _ _ _ => rfl,
    fun r hr c => uvBumpFn_support_subset b hbOut r hr c,
    fun r hr c => uvBumpFn_hasCompactSupport b hbOut r hr c,
    fun _ _ _ => rfl⟩

private theorem uvTimeDeriv_support_subset
    (u ut : ∀ (r : ℝ), 0 < r → PauliJordan.Position → SchwartzSpace4)
    (hu_supp : ∀ (r : ℝ) (hr : 0 < r) (c : PauliJordan.Position),
      Function.support (u r hr c : PauliJordan.Position → ℝ) ⊆ Metric.ball c (r / 2))
    (hut : ∀ (r : ℝ) (hr : 0 < r) (c : PauliJordan.Position),
      ut r hr c = -(r • PauliJordan.coordinateDeriv 0 (u r hr c)))
    (r : ℝ) (hr : 0 < r) (c : PauliJordan.Position) :
    Function.support (ut r hr c : PauliJordan.Position → ℝ) ⊆
      Metric.closedBall c (r / 2) := by
  intro x hx
  by_contra hnot
  apply hx
  have hopen : IsOpen (Metric.closedBall c (r / 2))ᶜ := Metric.isClosed_closedBall.isOpen_compl
  have hev : (u r hr c : PauliJordan.Position → ℝ) =ᶠ[𝓝 x] 0 := by
    filter_upwards [hopen.mem_nhds hnot] with y hy
    by_contra hne
    exact hy (Metric.ball_subset_closedBall (hu_supp r hr c hne))
  have hfd : fderiv ℝ (u r hr c : PauliJordan.Position → ℝ) x = 0 :=
    ((hasFDerivAt_const (0 : ℝ) x).congr_of_eventuallyEq hev).fderiv
  rw [hut r hr c]
  change -(r * fderiv ℝ (u r hr c : PauliJordan.Position → ℝ) x
    (EuclideanSpace.single 0 (1 : ℝ))) = 0
  simp [hfd]

private theorem uvTimeDeriv_hasCompactSupport
    (u ut : ∀ (r : ℝ), 0 < r → PauliJordan.Position → SchwartzSpace4)
    (hu_supp : ∀ (r : ℝ) (hr : 0 < r) (c : PauliJordan.Position),
      Function.support (u r hr c : PauliJordan.Position → ℝ) ⊆ Metric.ball c (r / 2))
    (hut : ∀ (r : ℝ) (hr : 0 < r) (c : PauliJordan.Position),
      ut r hr c = -(r • PauliJordan.coordinateDeriv 0 (u r hr c)))
    (r : ℝ) (hr : 0 < r) (c : PauliJordan.Position) :
    HasCompactSupport (ut r hr c : PauliJordan.Position → ℝ) :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall c (r / 2))
    (uvTimeDeriv_support_subset u ut hu_supp hut r hr c)

private theorem spacelike_of_equalTime_balls {c1 c2 x y : PauliJordan.Position} {r : ℝ}
    (hc0 : c1 0 = c2 0) (hsep : 4 * r ≤ |c1 1 - c2 1|)
    (hx : x ∈ Metric.ball c1 r) (hy : y ∈ Metric.ball c2 r) :
    0 < lorentzInner (WithLp.ofLp x - WithLp.ofLp y) (WithLp.ofLp x - WithLp.ofLp y) := by
  have hx0 : |x 0 - c1 0| < r := by
    have hxn : ‖x - c1‖ < r := by rwa [Metric.mem_ball, dist_eq_norm] at hx
    simpa only [Real.norm_eq_abs, PiLp.sub_apply] using
      (PiLp.norm_apply_le (x - c1) (0 : Fin 4)).trans_lt hxn
  have hy0 : |y 0 - c2 0| < r := by
    have hyn : ‖y - c2‖ < r := by rwa [Metric.mem_ball, dist_eq_norm] at hy
    simpa only [Real.norm_eq_abs, PiLp.sub_apply] using
      (PiLp.norm_apply_le (y - c2) (0 : Fin 4)).trans_lt hyn
  have hx1 : |x 1 - c1 1| < r := by
    have hxn : ‖x - c1‖ < r := by rwa [Metric.mem_ball, dist_eq_norm] at hx
    simpa only [Real.norm_eq_abs, PiLp.sub_apply] using
      (PiLp.norm_apply_le (x - c1) (1 : Fin 4)).trans_lt hxn
  have hy1 : |y 1 - c2 1| < r := by
    have hyn : ‖y - c2‖ < r := by rwa [Metric.mem_ball, dist_eq_norm] at hy
    simpa only [Real.norm_eq_abs, PiLp.sub_apply] using
      (PiLp.norm_apply_le (y - c2) (1 : Fin 4)).trans_lt hyn
  have hdt : |x 0 - y 0| < 2 * r := by
    have hsplit : x 0 - y 0 = (x 0 - c1 0) - (y 0 - c2 0) := by linarith
    rw [hsplit]
    calc |(x 0 - c1 0) - (y 0 - c2 0)| ≤ |x 0 - c1 0| + |y 0 - c2 0| := abs_sub _ _
      _ < 2 * r := by linarith
  have hdx : 2 * r < |x 1 - y 1| := by
    have hsplit : c1 1 - c2 1 = (x 1 - y 1) - (x 1 - c1 1) + (y 1 - c2 1) := by ring
    have htri : |c1 1 - c2 1| ≤ |x 1 - y 1| + |x 1 - c1 1| + |y 1 - c2 1| := by
      rw [hsplit]
      calc |(x 1 - y 1) - (x 1 - c1 1) + (y 1 - c2 1)|
          ≤ |(x 1 - y 1) - (x 1 - c1 1)| + |y 1 - c2 1| := abs_add_le _ _
        _ ≤ (|x 1 - y 1| + |x 1 - c1 1|) + |y 1 - c2 1| := by
              linarith [abs_sub (x 1 - y 1) (x 1 - c1 1)]
    linarith
  have hsq : (x 0 - y 0) ^ 2 < (x 1 - y 1) ^ 2 := by
    have h1 : |x 0 - y 0| ^ 2 < |x 1 - y 1| ^ 2 :=
      pow_lt_pow_left₀ (lt_trans hdt hdx) (abs_nonneg _) (by norm_num)
    simpa only [sq_abs] using h1
  rw [lorentzInner_self_apply]
  change -(x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 + (x 2 - y 2) ^ 2 + (x 3 - y 3) ^ 2 > 0
  nlinarith [sq_nonneg (x 2 - y 2), sq_nonneg (x 3 - y 3)]

private theorem fourierInv_uvBump (b : ContDiffBump (0 : PauliJordan.Position))
    (φ : SchwartzSpace4)
    (u : ∀ (r : ℝ), 0 < r → PauliJordan.Position → SchwartzSpace4)
    (hφ : ∀ x, φ x = b x)
    (hu_app : ∀ (r : ℝ) (hr : 0 < r) (c x : PauliJordan.Position),
      u r hr c x = r⁻¹ ^ 3 * b (r⁻¹ • (x - c)))
    (r : ℝ) (hr : 0 < r) (c ξ : PauliJordan.Position) :
    FourierTransform.fourierInv (toComplexSchwartz (u r hr c)) ξ =
      (r : ℂ) * Complex.exp ((2 * Real.pi * inner ℝ c ξ : ℝ) * Complex.I) *
        FourierTransform.fourierInv (toComplexSchwartz φ) (r • ξ) := by
  rw [congrFun (SchwartzMap.fourierInv_coe (toComplexSchwartz (u r hr c))) ξ,
    congrFun (SchwartzMap.fourierInv_coe (toComplexSchwartz φ)) (r • ξ),
    Real.fourierInv_eq', Real.fourierInv_eq']
  have hshift :
      (∫ x : PauliJordan.Position,
        Complex.exp ((2 * Real.pi * inner ℝ x ξ : ℝ) * Complex.I) •
          toComplexSchwartz (u r hr c) x) =
      ∫ y : PauliJordan.Position,
        Complex.exp ((2 * Real.pi * inner ℝ (y + c) ξ : ℝ) * Complex.I) •
          toComplexSchwartz (u r hr c) (y + c) :=
    (integral_add_right_eq_self _ c).symm
  rw [hshift]
  have hrew :
      (fun y : PauliJordan.Position =>
        Complex.exp ((2 * Real.pi * inner ℝ (y + c) ξ : ℝ) * Complex.I) •
          toComplexSchwartz (u r hr c) (y + c)) =
      fun y : PauliJordan.Position =>
        ((r⁻¹ ^ 3 : ℝ) : ℂ) * Complex.exp ((2 * Real.pi * inner ℝ c ξ : ℝ) * Complex.I) *
          (Complex.exp ((2 * Real.pi * inner ℝ (r⁻¹ • y) (r • ξ) : ℝ) * Complex.I) •
            toComplexSchwartz φ (r⁻¹ • y)) := by
    funext y
    change Complex.exp ((2 * Real.pi * inner ℝ (y + c) ξ : ℝ) * Complex.I) *
        ((u r hr c (y + c) : ℝ) : ℂ) =
      ((r⁻¹ ^ 3 : ℝ) : ℂ) * Complex.exp ((2 * Real.pi * inner ℝ c ξ : ℝ) * Complex.I) *
        (Complex.exp ((2 * Real.pi * inner ℝ (r⁻¹ • y) (r • ξ) : ℝ) * Complex.I) *
          (φ (r⁻¹ • y) : ℂ))
    rw [hu_app r hr c (y + c), hφ (r⁻¹ • y), add_sub_cancel_right, inner_add_left,
      inner_smul_left, inner_smul_right, conj_trivial]
    have hrr : r⁻¹ * (r * inner ℝ y ξ) = inner ℝ y ξ := by field_simp [hr.ne']
    rw [hrr]
    have hexp : Complex.exp ((2 * Real.pi * (inner ℝ y ξ + inner ℝ c ξ) : ℝ) * Complex.I) =
        Complex.exp ((2 * Real.pi * inner ℝ c ξ : ℝ) * Complex.I) *
          Complex.exp ((2 * Real.pi * inner ℝ y ξ : ℝ) * Complex.I) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    rw [hexp, Complex.ofReal_mul (r⁻¹ ^ 3)]
    ring
  rw [hrew, integral_const_mul,
    Measure.integral_comp_smul (volume : Measure PauliJordan.Position)
      (fun w : PauliJordan.Position =>
        Complex.exp ((2 * Real.pi * inner ℝ w (r • ξ) : ℝ) * Complex.I) •
          toComplexSchwartz φ w) r⁻¹]
  have hnorm4 : |(r⁻¹ ^ 4)⁻¹| = r ^ 4 := by
    rw [inv_pow, inv_inv, abs_of_pos (pow_pos hr 4)]
  rw [finrank_euclideanSpace, Fintype.card_fin, hnorm4, Complex.real_smul]
  have hr4 : ((r⁻¹ ^ 3 : ℝ) : ℂ) * ((r ^ 4 : ℝ) : ℂ) = (r : ℂ) := by
    rw [← Complex.ofReal_mul]
    congr 1
    field_simp [hr.ne']
  let Ival : ℂ := ∫ w : PauliJordan.Position,
    Complex.exp ((2 * Real.pi * inner ℝ w (r • ξ) : ℝ) * Complex.I) •
      toComplexSchwartz φ w
  change ((r⁻¹ ^ 3 : ℝ) : ℂ) * Complex.exp ((2 * Real.pi * inner ℝ c ξ : ℝ) * Complex.I) *
      (((r ^ 4 : ℝ) : ℂ) * Ival) =
    (r : ℂ) * Complex.exp ((2 * Real.pi * inner ℝ c ξ : ℝ) * Complex.I) * Ival
  calc ((r⁻¹ ^ 3 : ℝ) : ℂ) * Complex.exp ((2 * Real.pi * inner ℝ c ξ : ℝ) * Complex.I) *
        (((r ^ 4 : ℝ) : ℂ) * Ival)
      = (((r⁻¹ ^ 3 : ℝ) : ℂ) * ((r ^ 4 : ℝ) : ℂ)) *
          Complex.exp ((2 * Real.pi * inner ℝ c ξ : ℝ) * Complex.I) * Ival := by ring
    _ = (r : ℂ) * Complex.exp ((2 * Real.pi * inner ℝ c ξ : ℝ) * Complex.I) * Ival := by
          rw [hr4]

private theorem restrictionFn_uvBump (b : ContDiffBump (0 : PauliJordan.Position))
    (φ : SchwartzSpace4)
    (u : ∀ (r : ℝ), 0 < r → PauliJordan.Position → SchwartzSpace4)
    (hφ : ∀ x, φ x = b x)
    (hu_app : ∀ (r : ℝ) (hr : 0 < r) (c x : PauliJordan.Position),
      u r hr c x = r⁻¹ ^ 3 * b (r⁻¹ • (x - c)))
    (m : ℝ) (hm : 0 < m) (r : ℝ) (hr : 0 < r)
    (c : PauliJordan.Position) (p : PauliJordan.Momentum) :
    massShellRestrictionFn m hm (u r hr c) p =
      (r : ℂ) * Complex.exp ((2 * Real.pi * inner ℝ c (massShellEmbed m hm p) : ℝ) * Complex.I) *
        FourierTransform.fourierInv (toComplexSchwartz φ) (r • massShellEmbed m hm p) :=
  fourierInv_uvBump b φ u hφ hu_app r hr c (massShellEmbed m hm p)

private theorem restrictionFn_uvTimeDeriv
    (u ut : ∀ (r : ℝ), 0 < r → PauliJordan.Position → SchwartzSpace4)
    (hut : ∀ (r : ℝ) (hr : 0 < r) (c : PauliJordan.Position),
      ut r hr c = -(r • PauliJordan.coordinateDeriv 0 (u r hr c)))
    (m : ℝ) (hm : 0 < m) (r : ℝ) (hr : 0 < r)
    (c : PauliJordan.Position) (p : PauliJordan.Momentum) :
    massShellRestrictionFn m hm (ut r hr c) p =
      (2 * (Real.pi : ℂ) * Complex.I) * ((r * onShellEnergy m hm p : ℝ) : ℂ) *
        massShellRestrictionFn m hm (u r hr c) p := by
  rw [hut r hr c, massShellRestrictionFn_neg, massShellRestrictionFn_smul]
  simp only [Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
  rw [PauliJordan.restriction_coordinateDeriv]
  change -((r : ℂ) * (-(2 * (Real.pi : ℂ) * Complex.I) * (onShellEnergy m hm p : ℂ) *
    massShellRestrictionFn m hm (u r hr c) p)) = _
  push_cast
  ring

private theorem massShellVec_continuous :
    Continuous (fun p : ℝ × PauliJordan.Momentum =>
      (WithLp.toLp 2 (fun i : Fin 4 =>
        Fin.cases (Real.sqrt (‖p.2‖ ^ 2 + p.1 ^ 2)) (fun j => p.2 j) i) :
        PauliJordan.Position)) := by
  rw [continuous_induced_rng]
  apply continuous_pi
  intro i
  fin_cases i
  · change Continuous (fun p : ℝ × PauliJordan.Momentum => Real.sqrt (‖p.2‖ ^ 2 + p.1 ^ 2))
    fun_prop
  · change Continuous (fun p : ℝ × PauliJordan.Momentum => p.2.ofLp 0)
    exact (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 0).comp continuous_snd
  · change Continuous (fun p : ℝ × PauliJordan.Momentum => p.2.ofLp 1)
    exact (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 1).comp continuous_snd
  · change Continuous (fun p : ℝ × PauliJordan.Momentum => p.2.ofLp 2)
    exact (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 2).comp continuous_snd

private theorem massShellVec_norm_ge (μ : ℝ) (q : PauliJordan.Momentum) :
    ‖q‖ ≤ ‖(WithLp.toLp 2 (fun i : Fin 4 =>
      Fin.cases (Real.sqrt (‖q‖ ^ 2 + μ ^ 2)) (fun j => q j) i) : PauliJordan.Position)‖ := by
  let v : PauliJordan.Position := WithLp.toLp 2 (fun i : Fin 4 =>
    Fin.cases (Real.sqrt (‖q‖ ^ 2 + μ ^ 2)) (fun j => q j) i)
  suffices h : ‖q‖ ^ 2 ≤ ‖v‖ ^ 2 by
    nlinarith [norm_nonneg q, norm_nonneg v]
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, Fin.sum_univ_four]
  change ‖q.ofLp 0‖ ^ 2 + ‖q.ofLp 1‖ ^ 2 + ‖q.ofLp 2‖ ^ 2 ≤
    ‖Real.sqrt (‖q‖ ^ 2 + μ ^ 2)‖ ^ 2 + ‖q.ofLp 0‖ ^ 2 + ‖q.ofLp 1‖ ^ 2 + ‖q.ofLp 2‖ ^ 2
  linarith [sq_nonneg ‖Real.sqrt (‖q‖ ^ 2 + μ ^ 2)‖]

private theorem scale_onShellEnergy (m : ℝ) (hm : 0 < m) (r : ℝ) (hr : 0 < r)
    (q : PauliJordan.Momentum) :
    r * onShellEnergy m hm (r⁻¹ • q) = Real.sqrt (‖q‖ ^ 2 + (r * m) ^ 2) := by
  unfold onShellEnergy
  have h1 : r * Real.sqrt (‖r⁻¹ • q‖ ^ 2 + m ^ 2) =
      Real.sqrt (r ^ 2 * (‖r⁻¹ • q‖ ^ 2 + m ^ 2)) := by
    rw [Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq hr.le]
  rw [h1]
  congr 1
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr)]
  field_simp [hr.ne']

private theorem scale_massShellEmbed (m : ℝ) (hm : 0 < m) (r : ℝ) (hr : 0 < r)
    (q : PauliJordan.Momentum) :
    r • massShellEmbed m hm (r⁻¹ • q) =
      WithLp.toLp 2 (fun i : Fin 4 =>
        Fin.cases (Real.sqrt (‖q‖ ^ 2 + (r * m) ^ 2)) (fun j => q j) i) := by
  ext i
  fin_cases i
  · change r * onShellEnergy m hm (r⁻¹ • q) = Real.sqrt (‖q‖ ^ 2 + (r * m) ^ 2)
    exact scale_onShellEnergy m hm r hr q
  · change r * (r⁻¹ * q.ofLp 0) = q.ofLp 0
    rw [← mul_assoc, mul_inv_cancel₀ hr.ne', one_mul]
  · change r * (r⁻¹ * q.ofLp 1) = q.ofLp 1
    rw [← mul_assoc, mul_inv_cancel₀ hr.ne', one_mul]
  · change r * (r⁻¹ * q.ofLp 2) = q.ofLp 2
    rw [← mul_assoc, mul_inv_cancel₀ hr.ne', one_mul]

private theorem massShell_inner_uv_formulas (b : ContDiffBump (0 : PauliJordan.Position))
    (φ : SchwartzSpace4)
    (u ut : ∀ (r : ℝ), 0 < r → PauliJordan.Position → SchwartzSpace4)
    (hφ : ∀ x, φ x = b x)
    (hu_app : ∀ (r : ℝ) (hr : 0 < r) (c x : PauliJordan.Position),
      u r hr c x = r⁻¹ ^ 3 * b (r⁻¹ • (x - c)))
    (hut : ∀ (r : ℝ) (hr : 0 < r) (c : PauliJordan.Position),
      ut r hr c = -(r • PauliJordan.coordinateDeriv 0 (u r hr c)))
    (m : ℝ) (hm : 0 < m) (r : ℝ) (hr : 0 < r)
    (c1 c2 : PauliJordan.Position) (hc0 : c1 0 = c2 0) :
    let Δ : PauliJordan.Momentum := WithLp.toLp 2 (fun i : Fin 3 => c2 i.succ - c1 i.succ)
    let ph : PauliJordan.Momentum → ℂ := fun q =>
      Complex.exp ((2 * Real.pi * inner ℝ q (r⁻¹ • Δ) : ℝ) * Complex.I)
    let Fsq : PauliJordan.Momentum → ℝ := fun q =>
      ‖FourierTransform.fourierInv (toComplexSchwartz φ) (WithLp.toLp 2 (fun i : Fin 4 =>
        Fin.cases (Real.sqrt (‖q‖ ^ 2 + (r * m) ^ 2)) (fun j => q j) i))‖ ^ 2
    let ωr : PauliJordan.Momentum → ℝ := fun q => Real.sqrt (‖q‖ ^ 2 + (r * m) ^ 2)
    (inner ℂ (massShellRestriction m hm (u r hr c1))
      (massShellRestriction m hm (u r hr c2)) =
      ∫ q : PauliJordan.Momentum,
        ph q * (((if 0 < ωr q then 1 / (2 * ωr q) else 0) * Fsq q : ℝ) : ℂ)) ∧
    (inner ℂ (massShellRestriction m hm (ut r hr c1))
      (massShellRestriction m hm (ut r hr c2)) =
      ∫ q : PauliJordan.Momentum, ph q * ((2 * Real.pi ^ 2 * ωr q * Fsq q : ℝ) : ℂ)) ∧
    (inner ℂ (massShellRestriction m hm (u r hr c1))
      (massShellRestriction m hm (ut r hr c2)) =
      ∫ q : PauliJordan.Momentum, ph q * (Complex.I * ((Real.pi * Fsq q : ℝ) : ℂ))) := by
  intro Δ ph Fsq ωr
  let F := FourierTransform.fourierInv (toComplexSchwartz φ)
  have hmeas_dens : Measurable (fun p : PauliJordan.Momentum =>
      ENNReal.ofReal (1 / (2 * onShellEnergy m hm p))) :=
    (measurable_const.div (measurable_const.mul
      (onShellEnergy_contDiff m hm).continuous.measurable)).ennreal_ofReal
  have hfin_dens : ∀ᵐ p : PauliJordan.Momentum ∂volume,
      ENNReal.ofReal (1 / (2 * onShellEnergy m hm p)) < ⊤ :=
    Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  have hscale_int : ∀ H : PauliJordan.Momentum → ℂ,
      ∫ p, H p ∂massShellMeasure m hm =
      ∫ q : PauliJordan.Momentum,
        ((r⁻¹ ^ 3 * (1 / (2 * onShellEnergy m hm (r⁻¹ • q))) : ℝ) : ℂ) * H (r⁻¹ • q) := by
    intro H
    unfold massShellMeasure
    rw [integral_withDensity_eq_integral_toReal_smul hmeas_dens hfin_dens]
    have hcomp := Measure.integral_comp_smul (volume : Measure PauliJordan.Momentum)
      (fun p : PauliJordan.Momentum =>
        (ENNReal.ofReal (1 / (2 * onShellEnergy m hm p))).toReal • H p) r⁻¹
    have hinv : ∫ p : PauliJordan.Momentum,
        (ENNReal.ofReal (1 / (2 * onShellEnergy m hm p))).toReal • H p =
        ((r⁻¹ ^ 3 : ℝ) : ℂ) * ∫ q : PauliJordan.Momentum,
          (ENNReal.ofReal (1 / (2 * onShellEnergy m hm (r⁻¹ • q)))).toReal • H (r⁻¹ • q) := by
      have hnorm3 : |(r⁻¹ ^ 3)⁻¹| = r ^ 3 := by
        rw [inv_pow, inv_inv, abs_of_pos (pow_pos hr 3)]
      rw [finrank_euclideanSpace, Fintype.card_fin, hnorm3] at hcomp
      have hmul := congrArg (fun z : ℂ => ((r⁻¹ ^ 3 : ℝ) : ℂ) * z) hcomp
      rw [Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul] at hmul
      have h1 : r⁻¹ ^ 3 * r ^ 3 = 1 := by field_simp [hr.ne']
      rw [h1, Complex.ofReal_one, one_mul] at hmul
      exact hmul.symm
    rw [hinv, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun q => ?_)
    dsimp only
    rw [ENNReal.toReal_ofReal (massShellDensity_pos m hm _).le, Complex.real_smul,
      Complex.ofReal_mul, mul_assoc]
  have hphase_eq (q : PauliJordan.Momentum) :
      starRingEnd ℂ (Complex.exp ((2 * Real.pi *
        inner ℝ c1 (massShellEmbed m hm (r⁻¹ • q)) : ℝ) * Complex.I)) *
      Complex.exp ((2 * Real.pi *
        inner ℝ c2 (massShellEmbed m hm (r⁻¹ • q)) : ℝ) * Complex.I) = ph q := by
    rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I, ← Complex.exp_add]
    congr 1
    have hdiff : inner ℝ c2 (massShellEmbed m hm (r⁻¹ • q)) -
        inner ℝ c1 (massShellEmbed m hm (r⁻¹ • q)) = inner ℝ q (r⁻¹ • Δ) := by
      rw [← inner_sub_left, PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_four,
        Fin.sum_univ_three]
      simp only [RCLike.inner_apply, conj_trivial, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
        Δ]
      change (massShellEmbed m hm (r⁻¹ • q) 0) * (c2 0 - c1 0) +
        (r⁻¹ * q.ofLp 0) * (c2 1 - c1 1) +
        (r⁻¹ * q.ofLp 1) * (c2 2 - c1 2) +
        (r⁻¹ * q.ofLp 2) * (c2 3 - c1 3) =
        (r⁻¹ * (c2 1 - c1 1)) * q.ofLp 0 +
        (r⁻¹ * (c2 2 - c1 2)) * q.ofLp 1 +
        (r⁻¹ * (c2 3 - c1 3)) * q.ofLp 2
      rw [hc0, sub_self, mul_zero, zero_add]
      ring
    calc ((2 * Real.pi * inner ℝ c1 (massShellEmbed m hm (r⁻¹ • q)) : ℝ) : ℂ) * -Complex.I +
          ((2 * Real.pi * inner ℝ c2 (massShellEmbed m hm (r⁻¹ • q)) : ℝ) : ℂ) * Complex.I
        = ((2 * Real.pi * (inner ℝ c2 (massShellEmbed m hm (r⁻¹ • q)) -
            inner ℝ c1 (massShellEmbed m hm (r⁻¹ • q))) : ℝ) : ℂ) * Complex.I := by
            push_cast; ring
      _ = ((2 * Real.pi * inner ℝ q (r⁻¹ • Δ) : ℝ) : ℂ) * Complex.I := by rw [hdiff]
  have hFsq_eq (q : PauliJordan.Momentum) :
      starRingEnd ℂ (F (r • massShellEmbed m hm (r⁻¹ • q))) *
      F (r • massShellEmbed m hm (r⁻¹ • q)) = (Fsq q : ℂ) := by
    rw [scale_massShellEmbed m hm r hr q, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hω_eq (q : PauliJordan.Momentum) :
      onShellEnergy m hm (r⁻¹ • q) = r⁻¹ * ωr q := by
    have h := scale_onShellEnergy m hm r hr q
    dsimp only [ωr]
    rw [← h, ← mul_assoc, inv_mul_cancel₀ hr.ne', one_mul]
  have hω_pos (q : PauliJordan.Momentum) : 0 < ωr q :=
    Real.sqrt_pos.mpr (by positivity)
  refine ⟨?_, ?_, ?_⟩
  · rw [PauliJordan.restriction_inner_eq_integral, hscale_int]
    refine integral_congr_ae (Eventually.of_forall fun q => ?_)
    simp only [restrictionFn_uvBump b φ u hφ hu_app, map_mul, Complex.conj_ofReal]
    have hcomb :
        ((r⁻¹ ^ 3 * (1 / (2 * onShellEnergy m hm (r⁻¹ • q))) : ℝ) : ℂ) *
          ((r : ℂ) * starRingEnd ℂ (Complex.exp ((2 * Real.pi *
            inner ℝ c1 (massShellEmbed m hm (r⁻¹ • q)) : ℝ) * Complex.I)) *
            starRingEnd ℂ (F (r • massShellEmbed m hm (r⁻¹ • q))) *
          ((r : ℂ) * Complex.exp ((2 * Real.pi *
            inner ℝ c2 (massShellEmbed m hm (r⁻¹ • q)) : ℝ) * Complex.I) *
            F (r • massShellEmbed m hm (r⁻¹ • q)))) =
        (starRingEnd ℂ (Complex.exp ((2 * Real.pi *
            inner ℝ c1 (massShellEmbed m hm (r⁻¹ • q)) : ℝ) * Complex.I)) *
          Complex.exp ((2 * Real.pi *
            inner ℝ c2 (massShellEmbed m hm (r⁻¹ • q)) : ℝ) * Complex.I)) *
        (((r⁻¹ ^ 3 * (1 / (2 * onShellEnergy m hm (r⁻¹ • q))) * (r * r) : ℝ) : ℂ) *
          (starRingEnd ℂ (F (r • massShellEmbed m hm (r⁻¹ • q))) *
            F (r • massShellEmbed m hm (r⁻¹ • q)))) := by
      push_cast; ring
    rw [hcomb, hphase_eq q, hFsq_eq q, hω_eq q, ← Complex.ofReal_mul, ite_eq_left (hω_pos q)]
    congr 2
    have hne : ωr q ≠ 0 := (hω_pos q).ne'
    field_simp [hr.ne', hne]
  · rw [PauliJordan.restriction_inner_eq_integral, hscale_int]
    refine integral_congr_ae (Eventually.of_forall fun q => ?_)
    simp only [restrictionFn_uvTimeDeriv u ut hut, restrictionFn_uvBump b φ u hφ hu_app,
      map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat]
    set E1 : ℂ := starRingEnd ℂ (Complex.exp ((2 * Real.pi *
      inner ℝ c1 (massShellEmbed m hm (r⁻¹ • q)) : ℝ) * Complex.I))
    set E2 : ℂ := Complex.exp ((2 * Real.pi *
      inner ℝ c2 (massShellEmbed m hm (r⁻¹ • q)) : ℝ) * Complex.I)
    set F1 : ℂ := starRingEnd ℂ (F (r • massShellEmbed m hm (r⁻¹ • q)))
    set F2 : ℂ := F (r • massShellEmbed m hm (r⁻¹ • q))
    have hcomb :
        ((r⁻¹ ^ 3 * (1 / (2 * onShellEnergy m hm (r⁻¹ • q))) : ℝ) : ℂ) *
          (2 * (Real.pi : ℂ) * -Complex.I * ((r * onShellEnergy m hm (r⁻¹ • q) : ℝ) : ℂ) *
            ((r : ℂ) * E1 * F1) *
          (2 * (Real.pi : ℂ) * Complex.I * ((r * onShellEnergy m hm (r⁻¹ • q) : ℝ) : ℂ) *
            ((r : ℂ) * E2 * F2))) =
        (E1 * E2) *
        (((r⁻¹ ^ 3 * (1 / (2 * onShellEnergy m hm (r⁻¹ • q))) *
            (4 * Real.pi ^ 2 * (r * onShellEnergy m hm (r⁻¹ • q)) ^ 2 * r ^ 2) : ℝ) : ℂ) *
          (F1 * F2)) := by
      have hI : (-Complex.I) * Complex.I = 1 := by rw [neg_mul, Complex.I_mul_I, neg_neg]
      push_cast
      simp only [one_div]
      linear_combination (4 * (Real.pi : ℂ) ^ 2 * (r : ℂ) ^ 2 *
        (onShellEnergy m hm (r⁻¹ • q) : ℂ) ^ 2 * (r : ℂ) ^ 2 *
        ((r⁻¹ : ℂ) ^ 3 * (2 * (onShellEnergy m hm (r⁻¹ • q) : ℂ))⁻¹) * E1 * E2 * F1 * F2) * hI
    rw [hcomb, hphase_eq q, hFsq_eq q, hω_eq q, ← Complex.ofReal_mul]
    congr 2
    have hne : ωr q ≠ 0 := (hω_pos q).ne'
    field_simp [hr.ne', hne]
    ring
  · rw [PauliJordan.restriction_inner_eq_integral, hscale_int]
    refine integral_congr_ae (Eventually.of_forall fun q => ?_)
    simp only [restrictionFn_uvTimeDeriv u ut hut, restrictionFn_uvBump b φ u hφ hu_app,
      map_mul, Complex.conj_ofReal]
    have hcomb :
        ((r⁻¹ ^ 3 * (1 / (2 * onShellEnergy m hm (r⁻¹ • q))) : ℝ) : ℂ) *
          ((r : ℂ) * starRingEnd ℂ (Complex.exp ((2 * Real.pi *
            inner ℝ c1 (massShellEmbed m hm (r⁻¹ • q)) : ℝ) * Complex.I)) *
            starRingEnd ℂ (F (r • massShellEmbed m hm (r⁻¹ • q))) *
          (2 * (Real.pi : ℂ) * Complex.I * ((r * onShellEnergy m hm (r⁻¹ • q) : ℝ) : ℂ) *
            ((r : ℂ) * Complex.exp ((2 * Real.pi *
              inner ℝ c2 (massShellEmbed m hm (r⁻¹ • q)) : ℝ) * Complex.I) *
              F (r • massShellEmbed m hm (r⁻¹ • q))))) =
        (starRingEnd ℂ (Complex.exp ((2 * Real.pi *
            inner ℝ c1 (massShellEmbed m hm (r⁻¹ • q)) : ℝ) * Complex.I)) *
          Complex.exp ((2 * Real.pi *
            inner ℝ c2 (massShellEmbed m hm (r⁻¹ • q)) : ℝ) * Complex.I)) *
        (Complex.I * (((r⁻¹ ^ 3 * (1 / (2 * onShellEnergy m hm (r⁻¹ • q))) *
            (2 * Real.pi * (r * onShellEnergy m hm (r⁻¹ • q)) * r ^ 2) : ℝ) : ℂ) *
          (starRingEnd ℂ (F (r • massShellEmbed m hm (r⁻¹ • q))) *
            F (r • massShellEmbed m hm (r⁻¹ • q))))) := by
      push_cast; ring
    rw [hcomb, hphase_eq q, hFsq_eq q, hω_eq q, ← Complex.ofReal_mul]
    congr 3
    have hne : ωr q ≠ 0 := (hω_pos q).ne'
    field_simp [hr.ne', hne]

private theorem integrable_uv_dominator {g : PauliJordan.Momentum → ℝ}
    (hg : ∀ q : PauliJordan.Momentum, 0 < ‖q‖ →
      g q = (‖q‖⁻¹ + 1 + ‖q‖) / (1 + ‖q‖ ^ 2) ^ 4) :
    Integrable g volume := by
  let f : PauliJordan.Momentum → ℝ := fun q => (‖q‖⁻¹ + 1 + ‖q‖) / (1 + ‖q‖ ^ 2) ^ 4
  have hf_nn : ∀ q, 0 ≤ f q := fun q => by dsimp only [f]; positivity
  have hf_meas : AEStronglyMeasurable f volume := by
    dsimp only [f]
    exact (((continuous_norm.measurable.inv.add measurable_const).add
      continuous_norm.measurable).div
      ((measurable_const.add
        (continuous_norm.measurable.pow_const 2)).pow_const 4)).aestronglyMeasurable
  have hball_fin : volume (Metric.ball (0 : PauliJordan.Momentum) 1) < ⊤ :=
    measure_ball_lt_top
  have hball_scale : ∀ s : ℝ, 0 < s →
      volume (Metric.ball (0 : PauliJordan.Momentum) s) =
        ENNReal.ofReal (s ^ 3) * volume (Metric.ball (0 : PauliJordan.Momentum) 1) := by
    intro s hs
    have h := Measure.addHaar_ball_mul_of_pos volume (0 : PauliJordan.Momentum) hs 1
    rwa [mul_one, finrank_euclideanSpace_fin] at h
  have hint_in : ∫⁻ q in Metric.ball (0 : PauliJordan.Momentum) 1, ENNReal.ofReal (f q) < ⊤ := by
    let A : ℕ → Set PauliJordan.Momentum := fun n =>
      {q | (2 : ℝ)⁻¹ ^ (n + 1) ≤ ‖q‖ ∧ ‖q‖ < (2 : ℝ)⁻¹ ^ n}
    have hsub : Metric.ball (0 : PauliJordan.Momentum) 1 \ {0} ⊆ ⋃ n : ℕ, A n := by
      intro q hq
      have hq1 : ‖q‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hq.1
      have hq0 : 0 < ‖q‖ := norm_pos_iff.mpr (Set.mem_singleton_iff.not.mp hq.2)
      have hex : ∃ k : ℕ, (2 : ℝ)⁻¹ ^ k ≤ ‖q‖ := by
        have ht : Tendsto (fun k : ℕ => ((2 : ℝ)⁻¹) ^ k) atTop (𝓝 0) :=
          tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
        exact ((ht.eventually (gt_mem_nhds hq0)).exists).imp fun _ h => h.le
      classical
      let m := Nat.find hex
      have hm : (2 : ℝ)⁻¹ ^ m ≤ ‖q‖ := Nat.find_spec hex
      have hm_pos : 0 < m := by
        by_contra h0
        have hm0 : m = 0 := Nat.eq_zero_of_not_pos h0
        rw [hm0, pow_zero] at hm
        linarith
      refine Set.mem_iUnion.mpr ⟨m - 1, ?_, ?_⟩
      · rwa [Nat.sub_add_cancel hm_pos]
      · exact lt_of_not_ge (Nat.find_min hex (Nat.sub_lt hm_pos Nat.zero_lt_one))
    have hzero : volume ({0} : Set PauliJordan.Momentum) = 0 := measure_singleton 0
    have hdiff : ∫⁻ q in Metric.ball (0 : PauliJordan.Momentum) 1, ENNReal.ofReal (f q) =
        ∫⁻ q in Metric.ball (0 : PauliJordan.Momentum) 1 \ {0}, ENNReal.ofReal (f q) := by
      symm
      exact setLIntegral_congr (ae_eq_set.mpr ⟨by simp, by
        rw [Set.sdiff_sdiff_right_self]
        exact measure_mono_null Set.inter_subset_right hzero⟩)
    rw [hdiff]
    calc ∫⁻ q in Metric.ball (0 : PauliJordan.Momentum) 1 \ {0}, ENNReal.ofReal (f q)
        ≤ ∫⁻ q in ⋃ n : ℕ, A n, ENNReal.ofReal (f q) := lintegral_mono_set hsub
      _ ≤ ∑' n : ℕ, ∫⁻ q in A n, ENNReal.ofReal (f q) := lintegral_iUnion_le A _
      _ ≤ ∑' n : ℕ, ENNReal.ofReal (4 * (1 / 4 : ℝ) ^ n) *
            volume (Metric.ball (0 : PauliJordan.Momentum) 1) := by
          refine tsum_le_tsum fun n => ?_
          have hbound : ∀ q ∈ A n, ENNReal.ofReal (f q) ≤ ENNReal.ofReal (4 * (2 : ℝ) ^ n) := by
            intro q hq
            apply ENNReal.ofReal_le_ofReal
            have hinv : ‖q‖⁻¹ ≤ (2 : ℝ) ^ (n + 1) := by
              rw [inv_le_comm₀ (lt_of_lt_of_le (by positivity) hq.1) (by positivity)]
              simpa only [inv_pow] using hq.1
            have hq_le1 : ‖q‖ ≤ 1 := le_trans hq.2.le (pow_le_one₀ (by norm_num) (by norm_num))
            have hden1 : (1 : ℝ) ≤ (1 + ‖q‖ ^ 2) ^ 4 :=
              one_le_pow₀ (by linarith [sq_nonneg ‖q‖])
            have h2n : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
            dsimp only [f]
            calc (‖q‖⁻¹ + 1 + ‖q‖) / (1 + ‖q‖ ^ 2) ^ 4
                ≤ (‖q‖⁻¹ + 1 + ‖q‖) / 1 :=
                    div_le_div_of_nonneg_left (by positivity) zero_lt_one hden1
              _ = ‖q‖⁻¹ + 1 + ‖q‖ := div_one _
              _ ≤ 2 ^ (n + 1) + 1 + 1 := by linarith
              _ = 2 * (2 : ℝ) ^ n + 2 := by rw [pow_succ]; ring
              _ ≤ 4 * (2 : ℝ) ^ n := by linarith
          calc ∫⁻ q in A n, ENNReal.ofReal (f q)
              ≤ ∫⁻ _ in A n, ENNReal.ofReal (4 * (2 : ℝ) ^ n) := setLIntegral_mono' (by
                  exact measurableSet_le measurable_const continuous_norm.measurable |>.inter
                    (measurableSet_lt continuous_norm.measurable measurable_const)) hbound
            _ = ENNReal.ofReal (4 * (2 : ℝ) ^ n) * volume (A n) := setLIntegral_const _ _
            _ ≤ ENNReal.ofReal (4 * (2 : ℝ) ^ n) *
                  volume (Metric.ball (0 : PauliJordan.Momentum) ((2 : ℝ)⁻¹ ^ n)) := by
                gcongr
                intro q hq
                simpa [Metric.mem_ball, dist_zero_right] using hq.2
            _ = ENNReal.ofReal (4 * (1 / 4 : ℝ) ^ n) *
                  volume (Metric.ball (0 : PauliJordan.Momentum) 1) := by
                rw [hball_scale ((2 : ℝ)⁻¹ ^ n) (by positivity), ← mul_assoc,
                  ← ENNReal.ofReal_mul (by positivity)]
                congr 2
                rw [← pow_mul, inv_pow, one_div, inv_pow]
                have h2eq : (4 : ℝ) ^ n = (2 : ℝ) ^ (2 * n) := by
                  rw [pow_mul]; norm_num
                rw [h2eq]
                have h23 : (2 : ℝ) ^ (n * 3) = (2 : ℝ) ^ n * (2 : ℝ) ^ (2 * n) := by
                  rw [← pow_add]; congr 1; omega
                rw [h23]
                field_simp
      _ = (∑' n : ℕ, ENNReal.ofReal (4 * (1 / 4 : ℝ) ^ n)) *
            volume (Metric.ball (0 : PauliJordan.Momentum) 1) := ENNReal.tsum_mul_right
      _ < ⊤ := by
          refine ENNReal.mul_lt_top ?_ hball_fin
          have hs : Summable (fun n : ℕ => 4 * (1 / 4 : ℝ) ^ n) :=
            (hasSum_geometric_of_lt_one (by norm_num) (by norm_num)).summable.mul_left 4
          rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hs]
          exact ENNReal.ofReal_lt_top
  have hint_out :
      ∫⁻ q in (Metric.ball (0 : PauliJordan.Momentum) 1)ᶜ, ENNReal.ofReal (f q) < ⊤ := by
    let B : ℕ → Set PauliJordan.Momentum := fun n =>
      {q | (2 : ℝ) ^ n ≤ ‖q‖ ∧ ‖q‖ < (2 : ℝ) ^ (n + 1)}
    have hsub : (Metric.ball (0 : PauliJordan.Momentum) 1)ᶜ ⊆ ⋃ n : ℕ, B n := by
      intro q hq
      have hq1 : 1 ≤ ‖q‖ := by simpa [Metric.mem_ball, dist_zero_right] using hq
      have hex : ∃ k : ℕ, ‖q‖ < (2 : ℝ) ^ k :=
        pow_unbounded_of_one_lt ‖q‖ (by norm_num : (1 : ℝ) < 2)
      classical
      let m := Nat.find hex
      have hm : ‖q‖ < (2 : ℝ) ^ m := Nat.find_spec hex
      have hm_pos : 0 < m := by
        by_contra h0
        have hm0 : m = 0 := Nat.eq_zero_of_not_pos h0
        rw [hm0, pow_zero] at hm
        linarith
      refine Set.mem_iUnion.mpr ⟨m - 1, ?_, ?_⟩
      · exact le_of_not_gt (Nat.find_min hex (Nat.sub_lt hm_pos Nat.zero_lt_one))
      · rwa [Nat.sub_add_cancel hm_pos]
    calc ∫⁻ q in (Metric.ball (0 : PauliJordan.Momentum) 1)ᶜ, ENNReal.ofReal (f q)
        ≤ ∫⁻ q in ⋃ n : ℕ, B n, ENNReal.ofReal (f q) := lintegral_mono_set hsub
      _ ≤ ∑' n : ℕ, ∫⁻ q in B n, ENNReal.ofReal (f q) := lintegral_iUnion_le B _
      _ ≤ ∑' n : ℕ, ENNReal.ofReal (48 * (1 / 16 : ℝ) ^ n) *
            volume (Metric.ball (0 : PauliJordan.Momentum) 1) := by
          refine tsum_le_tsum fun n => ?_
          have hbound : ∀ q ∈ B n,
              ENNReal.ofReal (f q) ≤ ENNReal.ofReal (6 * (2 : ℝ) ^ n / ((2 : ℝ) ^ (8 * n))) := by
            intro q hq
            apply ENNReal.ofReal_le_ofReal
            have h1q : (1 : ℝ) ≤ ‖q‖ := le_trans (one_le_pow₀ (by norm_num)) hq.1
            have hinv : ‖q‖⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h1q
            have h2n : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
            have hnum : ‖q‖⁻¹ + 1 + ‖q‖ ≤ 6 * (2 : ℝ) ^ n := by
              have hq2 : ‖q‖ ≤ 2 * (2 : ℝ) ^ n := by rw [← pow_succ']; exact hq.2.le
              linarith
            have hden : (2 : ℝ) ^ (8 * n) ≤ (1 + ‖q‖ ^ 2) ^ 4 := by
              have h2sq : ((2 : ℝ) ^ n) ^ 2 ≤ 1 + ‖q‖ ^ 2 := by
                have := pow_le_pow_left₀ (by positivity) hq.1 2
                linarith
              calc (2 : ℝ) ^ (8 * n) = (((2 : ℝ) ^ n) ^ 2) ^ 4 := by
                    rw [← pow_mul, ← pow_mul]; congr 1; omega
                _ ≤ (1 + ‖q‖ ^ 2) ^ 4 := pow_le_pow_left₀ (by positivity) h2sq 4
            dsimp only [f]
            exact div_le_div₀ (by positivity) hnum (by positivity) hden
          calc ∫⁻ q in B n, ENNReal.ofReal (f q)
              ≤ ∫⁻ _ in B n, ENNReal.ofReal (6 * (2 : ℝ) ^ n / (2 : ℝ) ^ (8 * n)) :=
                setLIntegral_mono' (measurableSet_le measurable_const continuous_norm.measurable
                  |>.inter (measurableSet_lt continuous_norm.measurable measurable_const)) hbound
            _ = ENNReal.ofReal (6 * (2 : ℝ) ^ n / (2 : ℝ) ^ (8 * n)) * volume (B n) :=
                setLIntegral_const _ _
            _ ≤ ENNReal.ofReal (6 * (2 : ℝ) ^ n / (2 : ℝ) ^ (8 * n)) *
                  volume (Metric.ball (0 : PauliJordan.Momentum) ((2 : ℝ) ^ (n + 1))) := by
                gcongr
                intro q hq
                simpa [Metric.mem_ball, dist_zero_right] using hq.2
            _ = ENNReal.ofReal (48 * (1 / 16 : ℝ) ^ n) *
                  volume (Metric.ball (0 : PauliJordan.Momentum) 1) := by
                rw [hball_scale ((2 : ℝ) ^ (n + 1)) (by positivity), ← mul_assoc,
                  ← ENNReal.ofReal_mul (by positivity)]
                congr 2
                rw [← pow_mul, one_div, inv_pow]
                have h16 : (16 : ℝ) ^ n = (2 : ℝ) ^ (4 * n) := by rw [pow_mul]; norm_num
                rw [h16]
                have h8 : (2 : ℝ) ^ (8 * n) = (2 : ℝ) ^ (4 * n) * (2 : ℝ) ^ (4 * n) := by
                  rw [← pow_add]; congr 1; omega
                have h3 : (2 : ℝ) ^ ((n + 1) * 3) = 8 * (2 : ℝ) ^ (3 * n) := by
                  rw [show (n + 1) * 3 = 3 + 3 * n by omega, pow_add]; norm_num
                have h4 : (2 : ℝ) ^ n * (2 : ℝ) ^ (3 * n) = (2 : ℝ) ^ (4 * n) := by
                  rw [← pow_add]; congr 1; omega
                rw [h3, h8]
                field_simp
                linear_combination 48 * h4
      _ = (∑' n : ℕ, ENNReal.ofReal (48 * (1 / 16 : ℝ) ^ n)) *
            volume (Metric.ball (0 : PauliJordan.Momentum) 1) := ENNReal.tsum_mul_right
      _ < ⊤ := by
          refine ENNReal.mul_lt_top ?_ hball_fin
          have hs : Summable (fun n : ℕ => 48 * (1 / 16 : ℝ) ^ n) :=
            (hasSum_geometric_of_lt_one (by norm_num) (by norm_num)).summable.mul_left 48
          rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hs]
          exact ENNReal.ofReal_lt_top
  have hf_int : Integrable f volume := by
    refine ⟨hf_meas, ?_⟩
    rw [HasFiniteIntegral]
    have heq : (∫⁻ q, ‖f q‖ₑ) = ∫⁻ q, ENNReal.ofReal (f q) := by
      refine lintegral_congr fun q => ?_
      rw [Real.eNorm_eq_ofReal (hf_nn q)]
    rw [heq, ← lintegral_add_compl _ Metric.isOpen_ball.measurableSet]
    exact ENNReal.add_lt_top.mpr ⟨hint_in, hint_out⟩
  refine hf_int.congr ?_
  have hne : ∀ᵐ q : PauliJordan.Momentum ∂volume, q ≠ 0 := by
    rw [ae_iff]
    simp
  filter_upwards [hne] with q hq
  exact (hg q (norm_pos_iff.mpr hq)).symm

private theorem uvLimits_integrable (φ : SchwartzSpace4) :
    let F := FourierTransform.fourierInv (toComplexSchwartz φ)
    let mv : PauliJordan.Momentum → PauliJordan.Position := fun q =>
      WithLp.toLp 2 (fun i : Fin 4 => Fin.cases (Real.sqrt (‖q‖ ^ 2 + 0 ^ 2)) (fun j => q j) i)
    Integrable (fun q : PauliJordan.Momentum =>
      (if 0 < ‖q‖ then 1 / (2 * ‖q‖) else 0) * ‖F (mv q)‖ ^ 2) volume ∧
    Integrable (fun q : PauliJordan.Momentum =>
      (2 * Real.pi ^ 2 * ‖q‖) * ‖F (mv q)‖ ^ 2) volume ∧
    Integrable (fun q : PauliJordan.Momentum => Real.pi * ‖F (mv q)‖ ^ 2) volume := by
  intro F mv
  obtain ⟨M0, hM0, hdec⟩ := uvBaseFourier_sq_decay φ
  have hF_le : ∀ q : PauliJordan.Momentum,
      ‖F (mv q)‖ ^ 2 ≤ M0 / (1 + ‖q‖ ^ 2) ^ 4 := by
    intro q
    calc ‖F (mv q)‖ ^ 2
        ≤ M0 / (1 + ‖mv q‖ ^ 2) ^ 4 := hdec _
      _ ≤ M0 / (1 + ‖q‖ ^ 2) ^ 4 := by
          gcongr
          exact massShellVec_norm_ge 0 q
  have hF_cont : Continuous (fun q : PauliJordan.Momentum => ‖F (mv q)‖ ^ 2) :=
    (F.continuous.comp (massShellVec_continuous.comp
      (continuous_const.prodMk continuous_id))).norm.pow 2
  have hdom : Integrable (fun q : PauliJordan.Momentum =>
      (‖q‖⁻¹ + 1 + ‖q‖) / (1 + ‖q‖ ^ 2) ^ 4) volume :=
    integrable_uv_dominator (fun _ _ => rfl)
  refine ⟨?_, ?_, ?_⟩
  · have hite : (fun q : PauliJordan.Momentum =>
        (if 0 < ‖q‖ then 1 / (2 * ‖q‖) else 0) * ‖F (mv q)‖ ^ 2) =
        fun q : PauliJordan.Momentum => (1 / (2 * ‖q‖)) * ‖F (mv q)‖ ^ 2 := by
      funext q
      by_cases hq : 0 < ‖q‖
      · simp [hq]
      · have h0 : ‖q‖ = 0 := le_antisymm (not_lt.mp hq) (norm_nonneg q)
        simp [hq, h0]
    rw [hite]
    refine (hdom.const_mul M0).mono'
      ((measurable_const.div (measurable_const.mul continuous_norm.measurable)).mul
        hF_cont.measurable).aestronglyMeasurable
      (Eventually.of_forall fun q => ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    have h1 : 1 / (2 * ‖q‖) ≤ ‖q‖⁻¹ + 1 + ‖q‖ := by
      have h0 : 0 ≤ ‖q‖⁻¹ := inv_nonneg.mpr (norm_nonneg q)
      have hq0 : 0 ≤ ‖q‖ := norm_nonneg q
      rw [one_div, mul_inv]
      linarith
    calc (1 / (2 * ‖q‖)) * ‖F (mv q)‖ ^ 2
        ≤ (‖q‖⁻¹ + 1 + ‖q‖) * (M0 / (1 + ‖q‖ ^ 2) ^ 4) :=
            mul_le_mul h1 (hF_le q) (sq_nonneg _) (by positivity)
      _ = M0 * ((‖q‖⁻¹ + 1 + ‖q‖) / (1 + ‖q‖ ^ 2) ^ 4) := by ring
  · refine (hdom.const_mul (2 * Real.pi ^ 2 * M0)).mono'
      ((continuous_const.mul continuous_norm).mul hF_cont).aestronglyMeasurable
      (Eventually.of_forall fun q => ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    have h1 : ‖q‖ ≤ ‖q‖⁻¹ + 1 + ‖q‖ := by linarith [inv_nonneg.mpr (norm_nonneg q)]
    calc (2 * Real.pi ^ 2 * ‖q‖) * ‖F (mv q)‖ ^ 2
        ≤ (2 * Real.pi ^ 2 * (‖q‖⁻¹ + 1 + ‖q‖)) * (M0 / (1 + ‖q‖ ^ 2) ^ 4) :=
            mul_le_mul (by gcongr) (hF_le q) (sq_nonneg _) (by positivity)
      _ = 2 * Real.pi ^ 2 * M0 * ((‖q‖⁻¹ + 1 + ‖q‖) / (1 + ‖q‖ ^ 2) ^ 4) := by ring
  · refine (hdom.const_mul (Real.pi * M0)).mono'
      (continuous_const.mul hF_cont).aestronglyMeasurable
      (Eventually.of_forall fun q => ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    have h1 : (1 : ℝ) ≤ ‖q‖⁻¹ + 1 + ‖q‖ := by
      linarith [inv_nonneg.mpr (norm_nonneg q), norm_nonneg q]
    calc Real.pi * ‖F (mv q)‖ ^ 2
        ≤ Real.pi * (‖q‖⁻¹ + 1 + ‖q‖) * (M0 / (1 + ‖q‖ ^ 2) ^ 4) := by
            have h2 := mul_le_mul_of_nonneg_left (hF_le q) Real.pi_pos.le
            have h3 : M0 / (1 + ‖q‖ ^ 2) ^ 4 ≤ (‖q‖⁻¹ + 1 + ‖q‖) * (M0 / (1 + ‖q‖ ^ 2) ^ 4) :=
              le_mul_of_one_le_left (by positivity) h1
            nlinarith [Real.pi_pos]
      _ = Real.pi * M0 * ((‖q‖⁻¹ + 1 + ‖q‖) / (1 + ‖q‖ ^ 2) ^ 4) := by ring

private theorem integral_pos_of_nonneg_continuousAt_pos {g : PauliJordan.Momentum → ℝ}
    (hg_int : Integrable g volume) (hg_nn : ∀ q, 0 ≤ g q)
    {q0 : PauliJordan.Momentum} (hg_cont : ContinuousAt g q0) (hg_pos : 0 < g q0) :
    0 < ∫ q, g q := by
  have hev : ∀ᶠ q in 𝓝 q0, g q0 / 2 < g q :=
    hg_cont.eventually (Ioi_mem_nhds (by linarith))
  obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff.mp hev
  have hvol_pos : 0 < (volume (Metric.ball q0 ρ)).toReal :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume q0 hρ).ne' measure_ball_lt_top.ne
  have hset : (g q0 / 2) * (volume (Metric.ball q0 ρ)).toReal ≤
      ∫ q in Metric.ball q0 ρ, g q := by
    have hconst : ∫ _ in Metric.ball q0 ρ, (g q0 / 2 : ℝ) =
        (g q0 / 2) * (volume (Metric.ball q0 ρ)).toReal := by
      rw [setIntegral_const, Measure.real, smul_eq_mul, mul_comm]
    rw [← hconst]
    refine setIntegral_mono_on (integrableOn_const (by exact measure_ball_lt_top.ne))
      hg_int.integrableOn Metric.isOpen_ball.measurableSet fun q hq => (hball hq).le
  have htot : ∫ q in Metric.ball q0 ρ, g q ≤ ∫ q, g q :=
    setIntegral_le_integral hg_int (Eventually.of_forall hg_nn)
  exact lt_of_lt_of_le (mul_pos (by linarith) hvol_pos) (hset.trans htot)

private theorem norm_euclidean_single {d : ℕ} (i : Fin d) (a : ℝ) :
    ‖(EuclideanSpace.single i a : EuclideanSpace ℝ (Fin d))‖ = |a| := by
  have hsq : ‖(EuclideanSpace.single i a : EuclideanSpace ℝ (Fin d))‖ ^ 2 = |a| ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Finset.sum_eq_single i]
    · simp [EuclideanSpace.single]
    · intro j _ hji; simp [EuclideanSpace.single, hji]
    · intro h; exact absurd (Finset.mem_univ i) h
  nlinarith [norm_nonneg (EuclideanSpace.single i a : EuclideanSpace ℝ (Fin d)), abs_nonneg a]

private theorem uvLimits_pos_and_strict_cs (b : ContDiffBump (0 : PauliJordan.Position))
    (φ : SchwartzSpace4) (hφ : ∀ x, φ x = b x) :
    let F := FourierTransform.fourierInv (toComplexSchwartz φ)
    let mv : PauliJordan.Momentum → PauliJordan.Position := fun q =>
      WithLp.toLp 2 (fun i : Fin 4 => Fin.cases (Real.sqrt (‖q‖ ^ 2 + 0 ^ 2)) (fun j => q j) i)
    let Iff : ℝ := ∫ q : PauliJordan.Momentum,
      (if 0 < ‖q‖ then 1 / (2 * ‖q‖) else 0) * ‖F (mv q)‖ ^ 2
    let Igg : ℝ := ∫ q : PauliJordan.Momentum, (2 * Real.pi ^ 2 * ‖q‖) * ‖F (mv q)‖ ^ 2
    let I0 : ℝ := ∫ q : PauliJordan.Momentum, Real.pi * ‖F (mv q)‖ ^ 2
    0 < Iff ∧ 0 < Igg ∧ 0 < I0 ∧ I0 ^ 2 < Iff * Igg := by
  intro F mv Iff Igg I0
  obtain ⟨hiff_int, higg_int, hi0_int⟩ := uvLimits_integrable φ
  have hite : (fun q : PauliJordan.Momentum =>
      (if 0 < ‖q‖ then 1 / (2 * ‖q‖) else 0) * ‖F (mv q)‖ ^ 2) =
      fun q : PauliJordan.Momentum => (1 / (2 * ‖q‖)) * ‖F (mv q)‖ ^ 2 := by
    funext q
    by_cases hq : 0 < ‖q‖
    · simp [hq]
    · have h0 : ‖q‖ = 0 := le_antisymm (not_lt.mp hq) (norm_nonneg q)
      simp [hq, h0]
  have hIff_eq : Iff = ∫ q : PauliJordan.Momentum, (1 / (2 * ‖q‖)) * ‖F (mv q)‖ ^ 2 := by
    dsimp only [Iff]; rw [hite]
  rw [hite] at hiff_int
  have hF_cont : Continuous (fun q : PauliJordan.Momentum => ‖F (mv q)‖ ^ 2) :=
    (F.continuous.comp (massShellVec_continuous.comp
      (continuous_const.prodMk continuous_id))).norm.pow 2
  have hF0_pos : 0 < ‖F (mv 0)‖ ^ 2 := by
    have h0 : mv 0 = 0 := by
      ext i
      fin_cases i
      · simp [mv]
      · rfl
      · rfl
      · rfl
    rw [h0]
    exact sq_pos_of_pos (norm_pos_iff.mpr (uvBaseFourier_zero_ne b φ hφ))
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp
    (hF_cont.continuousAt.eventually (Ioi_mem_nhds hF0_pos))
  have hq_pos : ∀ s : ℝ, 0 < s → s < δ →
      let q0 : PauliJordan.Momentum := EuclideanSpace.single 0 s
      ‖q0‖ = s ∧ 0 < ‖F (mv q0)‖ ^ 2 := by
    intro s hs hsd q0
    have hnorm : ‖q0‖ = s := by
      rw [norm_euclidean_single, abs_of_pos hs]
    refine ⟨hnorm, hball (by simpa [Metric.mem_ball, dist_zero_right, hnorm] using hsd)⟩
  have hiff_pos : 0 < Iff := by
    rw [hIff_eq]
    obtain ⟨hn, hFp⟩ := hq_pos (δ / 2) (by linarith) (by linarith)
    let q0 : PauliJordan.Momentum := EuclideanSpace.single 0 (δ / 2)
    have hq0_ne : ‖q0‖ ≠ 0 := by rw [hn]; linarith
    refine integral_pos_of_nonneg_continuousAt_pos (q0 := q0) hiff_int
      (fun _ => by positivity) ?_ ?_
    · exact ((continuousAt_const.div (continuousAt_const.mul continuous_norm.continuousAt)
        (mul_ne_zero two_ne_zero hq0_ne)).mul hF_cont.continuousAt)
    · exact mul_pos (by rw [hn]; positivity) hFp
  have higg_pos : 0 < Igg := by
    obtain ⟨hn, hFp⟩ := hq_pos (δ / 2) (by linarith) (by linarith)
    let q0 : PauliJordan.Momentum := EuclideanSpace.single 0 (δ / 2)
    refine integral_pos_of_nonneg_continuousAt_pos (q0 := q0) higg_int
      (fun _ => by positivity) ?_ ?_
    · exact ((continuous_const.mul continuous_norm).mul hF_cont).continuousAt
    · exact mul_pos (by rw [hn]; positivity) hFp
  have hi0_pos : 0 < I0 := by
    obtain ⟨_, hFp⟩ := hq_pos (δ / 2) (by linarith) (by linarith)
    let q0 : PauliJordan.Momentum := EuclideanSpace.single 0 (δ / 2)
    refine integral_pos_of_nonneg_continuousAt_pos (q0 := q0) hi0_int (fun _ => by positivity)
      (continuous_const.mul hF_cont).continuousAt (mul_pos Real.pi_pos hFp)
  let t : ℝ := I0 / Iff
  let g : PauliJordan.Momentum → ℝ := fun q =>
    (t / Real.sqrt (2 * ‖q‖) - Real.pi * Real.sqrt (2 * ‖q‖)) ^ 2 * ‖F (mv q)‖ ^ 2
  have hg_ae : g =ᵐ[volume] fun q =>
      t ^ 2 * ((1 / (2 * ‖q‖)) * ‖F (mv q)‖ ^ 2) -
      2 * t * (Real.pi * ‖F (mv q)‖ ^ 2) +
      (2 * Real.pi ^ 2 * ‖q‖) * ‖F (mv q)‖ ^ 2 := by
    have hne : ∀ᵐ q : PauliJordan.Momentum ∂volume, q ≠ 0 := by
      rw [ae_iff]
      simp
    filter_upwards [hne] with q hq
    have h2q : 0 < 2 * ‖q‖ := mul_pos two_pos (norm_pos_iff.mpr hq)
    have hsq : Real.sqrt (2 * ‖q‖) ^ 2 = 2 * ‖q‖ := Real.sq_sqrt h2q.le
    have hsr_ne : Real.sqrt (2 * ‖q‖) ≠ 0 := (Real.sqrt_pos.mpr h2q).ne'
    dsimp only [g]
    have hquad : (t / Real.sqrt (2 * ‖q‖) - Real.pi * Real.sqrt (2 * ‖q‖)) ^ 2 =
        t ^ 2 * (1 / (2 * ‖q‖)) - 2 * t * Real.pi + 2 * Real.pi ^ 2 * ‖q‖ := by
      rw [sub_sq, div_pow, mul_pow, hsq]
      have hcross : 2 * (t / Real.sqrt (2 * ‖q‖)) * (Real.pi * Real.sqrt (2 * ‖q‖)) =
          2 * t * Real.pi := by
        field_simp [hsr_ne]
      rw [hcross]
      ring
    rw [hquad]
    ring
  have hlin_int : Integrable (fun q =>
      t ^ 2 * ((1 / (2 * ‖q‖)) * ‖F (mv q)‖ ^ 2) -
      2 * t * (Real.pi * ‖F (mv q)‖ ^ 2) +
      (2 * Real.pi ^ 2 * ‖q‖) * ‖F (mv q)‖ ^ 2) volume :=
    ((hiff_int.const_mul (t ^ 2)).sub (hi0_int.const_mul (2 * t))).add higg_int
  have hg_int : Integrable g volume := hlin_int.congr hg_ae.symm
  have hg_pos : 0 < ∫ q, g q := by
    let s : ℝ := if δ / 2 = t / (2 * Real.pi) then δ / 4 else δ / 2
    have hs_pos : 0 < s := by dsimp only [s]; split_ifs <;> linarith
    have hs_lt : s < δ := by dsimp only [s]; split_ifs <;> linarith
    have hs_ne : 2 * Real.pi * s ≠ t := by
      dsimp only [s]
      split_ifs with heq
      · intro h
        have : δ / 4 = t / (2 * Real.pi) := by
          rw [eq_div_iff (mul_pos two_pos Real.pi_pos).ne']; linarith
        linarith
      · intro h
        apply heq
        rw [eq_div_iff (mul_pos two_pos Real.pi_pos).ne']; linarith
    obtain ⟨hn, hFp⟩ := hq_pos s hs_pos hs_lt
    let q0 : PauliJordan.Momentum := EuclideanSpace.single 0 s
    have hq0_pos : 0 < 2 * ‖q0‖ := by rw [hn]; positivity
    have hdiff_ne : t / Real.sqrt (2 * ‖q0‖) - Real.pi * Real.sqrt (2 * ‖q0‖) ≠ 0 := by
      intro h0
      have hsr_ne : Real.sqrt (2 * ‖q0‖) ≠ 0 := (Real.sqrt_pos.mpr hq0_pos).ne'
      have hmul := congrArg (fun z => z * Real.sqrt (2 * ‖q0‖)) h0
      simp only [zero_mul, sub_mul, div_mul_cancel₀ _ hsr_ne, mul_assoc,
        Real.mul_self_sqrt hq0_pos.le] at hmul
      rw [hn] at hmul
      exact hs_ne (by linarith)
    refine integral_pos_of_nonneg_continuousAt_pos (q0 := q0) hg_int
      (fun _ => by positivity) ?_ ?_
    · have hsr_c : ContinuousAt (fun q : PauliJordan.Momentum => Real.sqrt (2 * ‖q‖)) q0 :=
        (Real.continuous_sqrt.comp (continuous_const.mul continuous_norm)).continuousAt
      exact (((continuousAt_const.div hsr_c (Real.sqrt_pos.mpr hq0_pos).ne').sub
        (continuousAt_const.mul hsr_c)).pow 2).mul hF_cont.continuousAt
    · exact mul_pos (sq_pos_of_ne_zero hdiff_ne) hFp
  have hg_val : ∫ q, g q = t ^ 2 * Iff - 2 * t * I0 + Igg := by
    have hsub_int : Integrable (fun q : PauliJordan.Momentum =>
        t ^ 2 * ((1 / (2 * ‖q‖)) * ‖F (mv q)‖ ^ 2) -
        2 * t * (Real.pi * ‖F (mv q)‖ ^ 2)) volume :=
      (hiff_int.const_mul (t ^ 2)).sub (hi0_int.const_mul (2 * t))
    rw [hIff_eq, integral_congr_ae hg_ae, integral_add hsub_int higg_int,
      integral_sub (hiff_int.const_mul (t ^ 2)) (hi0_int.const_mul (2 * t)),
      integral_const_mul, integral_const_mul]
  rw [hg_val] at hg_pos
  have hcs : I0 ^ 2 < Iff * Igg := by
    have hmul := mul_pos hiff_pos hg_pos
    have hid : Iff * (t ^ 2 * Iff - 2 * t * I0 + Igg) = Iff * Igg - I0 ^ 2 := by
      dsimp only [t]
      field_simp [hiff_pos.ne']
      ring
    linarith
  exact ⟨hiff_pos, higg_pos, hi0_pos, hcs⟩

private theorem tendsto_phased_uv_integral {w : ℝ → PauliJordan.Momentum → ℂ}
    {w0 : PauliJordan.Momentum → ℂ} {D : PauliJordan.Momentum → ℝ}
    (hD : Integrable D volume)
    (hw_meas : ∀ᶠ r in 𝓝[>] (0 : ℝ), AEStronglyMeasurable (w r) volume)
    (hw_bound : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ᵐ q ∂volume, ‖w r q‖ ≤ D q)
    (hw_lim : ∀ᵐ q ∂volume, Tendsto (fun r => w r q) (𝓝[>] (0 : ℝ)) (𝓝 (w0 q)))
    (Δ : PauliJordan.Momentum) (hΔ : Δ ≠ 0) :
    Tendsto (fun r : ℝ =>
      if 0 < r then
        ∫ q : PauliJordan.Momentum,
          Complex.exp ((2 * Real.pi * inner ℝ q (r⁻¹ • Δ) : ℝ) * Complex.I) * w r q
      else 0)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  obtain ⟨s, hs, hs_sub⟩ := (eventually_nhdsWithin_iff.mp (hw_meas.and hw_bound)).exists_mem
  have hseq : ∀ n : ℕ, ∃ r : ℝ, r ∈ s ∧ 0 < r ∧ r < (1 : ℝ) / (n + 1) := by
    intro n
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hs
    refine ⟨min (δ / 2) (1 / (2 * (n + 1 : ℝ))), hball ?_, by positivity, ?_⟩
    · simp only [Metric.mem_ball, dist_zero_right, Real.norm_of_nonneg (by positivity :
        0 ≤ min (δ / 2) (1 / (2 * (n + 1 : ℝ))))]
      exact (min_le_left _ _).trans_lt (by linarith)
    · exact (min_le_right _ _).trans_lt (by
        rw [div_lt_div_iff₀ (by positivity) (by positivity)]; linarith)
  choose rn hrn_s hrn_pos hrn_lt using hseq
  have hrn_t : Tendsto rn atTop (𝓝[>] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
      (Eventually.of_forall hrn_pos)
    refine squeeze_zero (fun n => (hrn_pos n).le) (fun n => (hrn_lt n).le)
      tendsto_one_div_add_atTop_nhds_zero_nat
  have hw0_meas : AEStronglyMeasurable w0 volume :=
    aestronglyMeasurable_of_tendsto_ae atTop
      (fun n => (hs_sub (rn n) (hrn_s n) (hrn_pos n)).1)
      (hw_lim.mono fun q hq => hq.comp hrn_t)
  have hw0_bound : ∀ᵐ q ∂volume, ‖w0 q‖ ≤ D q := by
    have hall : ∀ᵐ q ∂volume, ∀ n : ℕ, ‖w (rn n) q‖ ≤ D q :=
      ae_all_iff.mpr fun n => (hs_sub (rn n) (hrn_s n) (hrn_pos n)).2
    filter_upwards [hw_lim, hall] with q hql hqb
    exact le_of_tendsto ((hql.comp hrn_t).norm) (Eventually.of_forall hqb)
  have hw0_int : Integrable w0 volume := hD.mono' hw0_meas hw0_bound
  have hdiff_tendsto :
      Tendsto (fun r : ℝ => ∫ q : PauliJordan.Momentum, ‖w r q - w0 q‖)
        (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    rw [show (𝓝 (0 : ℝ)) = 𝓝 (∫ _ : PauliJordan.Momentum, (0 : ℝ)) by rw [integral_zero]]
    refine tendsto_integral_filter_of_dominated_convergence (fun q => 2 * D q) ?_ ?_
      (hD.const_mul 2) ?_
    · filter_upwards [hw_meas] with r hr
      exact (hr.sub hw0_meas).norm
    · filter_upwards [hw_bound] with r hr
      filter_upwards [hr, hw0_bound] with q hqr hq0
      rw [Real.norm_of_nonneg (norm_nonneg _)]
      calc ‖w r q - w0 q‖ ≤ ‖w r q‖ + ‖w0 q‖ := norm_sub_le _ _
        _ ≤ D q + D q := add_le_add hqr hq0
        _ = 2 * D q := by ring
    · filter_upwards [hw_lim] with q hq
      simpa only [sub_self, norm_zero] using (hq.sub (tendsto_const_nhds (x := w0 q))).norm
  have hRL :
      Tendsto (fun r : ℝ =>
        ∫ q : PauliJordan.Momentum,
          Complex.exp ((2 * Real.pi * inner ℝ q (r⁻¹ • Δ) : ℝ) * Complex.I) * w0 q)
        (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hbase := (tendsto_integral_exp_inner_smul_cocompact w0).comp
      (Homeomorph.neg PauliJordan.Momentum).isClosedEmbedding.tendsto_cocompact
    have hnorm_top : Tendsto (fun r : ℝ => ‖r⁻¹ • Δ‖) (𝓝[>] (0 : ℝ)) atTop := by
      have hinv : Tendsto (fun r : ℝ => r⁻¹) (𝓝[>] (0 : ℝ)) atTop := tendsto_inv_nhdsGT_zero
      have hmul : Tendsto (fun r : ℝ => r⁻¹ * ‖Δ‖) (𝓝[>] (0 : ℝ)) atTop :=
        hinv.atTop_mul_const (norm_pos_iff.mpr hΔ)
      refine hmul.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with r hr
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr)]
    have hcocomp : Tendsto (fun r : ℝ => r⁻¹ • Δ) (𝓝[>] (0 : ℝ))
        (cocompact PauliJordan.Momentum) := by
      rw [Filter.hasBasis_cocompact.tendsto_right_iff]
      intro K hK
      obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : PauliJordan.Momentum)
      filter_upwards [hnorm_top.eventually (Filter.eventually_gt_atTop R)] with r hr hmem
      exact not_lt_of_ge (by simpa [Metric.mem_closedBall, dist_zero_right] using hR hmem) hr
    exact (hbase.comp hcocomp).congr fun r => by
      refine integral_congr_ae (Eventually.of_forall fun q => ?_)
      simp only [show (Homeomorph.neg PauliJordan.Momentum) (r⁻¹ • Δ) = -(r⁻¹ • Δ) from rfl,
        Circle.smul_def, Real.fourierChar_apply, inner_neg_right, neg_neg, smul_eq_mul]
  have hnorm_diff :
      Tendsto (fun r : ℝ =>
        (∫ q : PauliJordan.Momentum,
          Complex.exp ((2 * Real.pi * inner ℝ q (r⁻¹ • Δ) : ℝ) * Complex.I) * w r q) -
        (∫ q : PauliJordan.Momentum,
          Complex.exp ((2 * Real.pi * inner ℝ q (r⁻¹ • Δ) : ℝ) * Complex.I) * w0 q))
        (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hdiff_tendsto
    filter_upwards [hw_meas, hw_bound] with r hr_m hr_b
    have hph_c : Continuous (fun q : PauliJordan.Momentum =>
        Complex.exp ((2 * Real.pi * inner ℝ q (r⁻¹ • Δ) : ℝ) * Complex.I)) := by fun_prop
    have hph_norm : ∀ q, ‖Complex.exp ((2 * Real.pi * inner ℝ q (r⁻¹ • Δ) : ℝ) * Complex.I)‖ = 1 :=
      fun q => by
        rw [mul_comm, Complex.norm_exp_I_mul_ofReal]
    have hwr_int : Integrable (fun q =>
        Complex.exp ((2 * Real.pi * inner ℝ q (r⁻¹ • Δ) : ℝ) * Complex.I) * w r q) volume :=
      (hD.mono' hr_m hr_b).bdd_mul hph_c.aestronglyMeasurable
        (Eventually.of_forall fun q => (hph_norm q).le)
    have hw0_ph_int : Integrable (fun q =>
        Complex.exp ((2 * Real.pi * inner ℝ q (r⁻¹ • Δ) : ℝ) * Complex.I) * w0 q) volume :=
      hw0_int.bdd_mul hph_c.aestronglyMeasurable
        (Eventually.of_forall fun q => (hph_norm q).le)
    rw [← integral_sub hwr_int hw0_ph_int]
    calc ‖∫ q, (Complex.exp ((2 * Real.pi * inner ℝ q (r⁻¹ • Δ) : ℝ) * Complex.I) * w r q -
          Complex.exp ((2 * Real.pi * inner ℝ q (r⁻¹ • Δ) : ℝ) * Complex.I) * w0 q)‖
        ≤ ∫ q, ‖Complex.exp ((2 * Real.pi * inner ℝ q (r⁻¹ • Δ) : ℝ) * Complex.I) * w r q -
          Complex.exp ((2 * Real.pi * inner ℝ q (r⁻¹ • Δ) : ℝ) * Complex.I) * w0 q‖ :=
            norm_integral_le_integral_norm _
      _ = ∫ q, ‖w r q - w0 q‖ := by
            refine integral_congr_ae (Eventually.of_forall fun q => ?_)
            dsimp only
            rw [← mul_sub, norm_mul, hph_norm q, one_mul]
  have hmain : Tendsto (fun r : ℝ =>
      ∫ q : PauliJordan.Momentum,
        Complex.exp ((2 * Real.pi * inner ℝ q (r⁻¹ • Δ) : ℝ) * Complex.I) * w r q)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa only [sub_add_cancel, zero_add] using hnorm_diff.add hRL
  refine hmain.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  exact (ite_eq_left hr).symm

private theorem uv_diagonal_limits (b : ContDiffBump (0 : PauliJordan.Position))
    (φ : SchwartzSpace4)
    (u ut : ∀ (r : ℝ), 0 < r → PauliJordan.Position → SchwartzSpace4)
    (hφ : ∀ x, φ x = b x)
    (hu_app : ∀ (r : ℝ) (hr : 0 < r) (c x : PauliJordan.Position),
      u r hr c x = r⁻¹ ^ 3 * b (r⁻¹ • (x - c)))
    (hut : ∀ (r : ℝ) (hr : 0 < r) (c : PauliJordan.Position),
      ut r hr c = -(r • PauliJordan.coordinateDeriv 0 (u r hr c)))
    (m : ℝ) (hm : 0 < m) (c : PauliJordan.Position) :
    let F := FourierTransform.fourierInv (toComplexSchwartz φ)
    let mv : PauliJordan.Momentum → PauliJordan.Position := fun q =>
      WithLp.toLp 2 (fun i : Fin 4 => Fin.cases (Real.sqrt (‖q‖ ^ 2 + 0 ^ 2)) (fun j => q j) i)
    let Iff : ℝ := ∫ q : PauliJordan.Momentum,
      (if 0 < ‖q‖ then 1 / (2 * ‖q‖) else 0) * ‖F (mv q)‖ ^ 2
    let Igg : ℝ := ∫ q : PauliJordan.Momentum, (2 * Real.pi ^ 2 * ‖q‖) * ‖F (mv q)‖ ^ 2
    let I0 : ℝ := ∫ q : PauliJordan.Momentum, Real.pi * ‖F (mv q)‖ ^ 2
    Tendsto (fun r : ℝ =>
      if hr : 0 < r then
        (inner ℂ (massShellRestriction m hm (u r hr c))
          (massShellRestriction m hm (u r hr c))).re
      else 0) (𝓝[>] (0 : ℝ)) (𝓝 Iff) ∧
    Tendsto (fun r : ℝ =>
      if hr : 0 < r then
        (inner ℂ (massShellRestriction m hm (ut r hr c))
          (massShellRestriction m hm (ut r hr c))).re
      else 0) (𝓝[>] (0 : ℝ)) (𝓝 Igg) ∧
    Tendsto (fun r : ℝ =>
      if hr : 0 < r then
        (inner ℂ (massShellRestriction m hm (u r hr c))
          (massShellRestriction m hm (ut r hr c))).im
      else 0) (𝓝[>] (0 : ℝ)) (𝓝 I0) ∧
    (∀ (r : ℝ) (hr : 0 < r),
      (inner ℂ (massShellRestriction m hm (u r hr c))
        (massShellRestriction m hm (ut r hr c))).re = 0) := by
  intro F mv Iff Igg I0
  let mvOf : ℝ → PauliJordan.Momentum → PauliJordan.Position := fun μ q =>
    WithLp.toLp 2 (fun i : Fin 4 => Fin.cases (Real.sqrt (‖q‖ ^ 2 + μ ^ 2)) (fun j => q j) i)
  obtain ⟨M0, hM0, hdec⟩ := uvBaseFourier_sq_decay φ
  have hF_le : ∀ (r : ℝ) (q : PauliJordan.Momentum),
      ‖F (mvOf (r * m) q)‖ ^ 2 ≤ M0 / (1 + ‖q‖ ^ 2) ^ 4 := fun r q =>
    (hdec _).trans (by gcongr; exact massShellVec_norm_ge (r * m) q)
  have hF_cont : ∀ r : ℝ, Continuous (fun q : PauliJordan.Momentum =>
      ‖F (mvOf (r * m) q)‖ ^ 2) := fun r =>
    (F.continuous.comp (massShellVec_continuous.comp
      (continuous_const.prodMk continuous_id))).norm.pow 2
  have hF_lim : ∀ q : PauliJordan.Momentum,
      Tendsto (fun r : ℝ => ‖F (mvOf (r * m) q)‖ ^ 2)
        (𝓝[>] (0 : ℝ)) (𝓝 (‖F (mv q)‖ ^ 2)) := by
    intro q
    have hc : Continuous (fun r : ℝ => ‖F (mvOf (r * m) q)‖ ^ 2) :=
      (F.continuous.comp (massShellVec_continuous.comp
        ((continuous_id.mul continuous_const).prodMk continuous_const))).norm.pow 2
    have h0 : ‖F (mvOf (0 * m) q)‖ ^ 2 = ‖F (mv q)‖ ^ 2 := by
      simp only [mvOf, mv, zero_mul]
    rw [← h0]
    exact (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  have hne0 : ∀ᵐ q : PauliJordan.Momentum ∂volume, q ≠ 0 := by
    rw [ae_iff]
    simp
  have hω_lim : ∀ q : PauliJordan.Momentum,
      Tendsto (fun r : ℝ => Real.sqrt (‖q‖ ^ 2 + (r * m) ^ 2))
        (𝓝[>] (0 : ℝ)) (𝓝 ‖q‖) := by
    intro q
    have hc : Continuous (fun r : ℝ => Real.sqrt (‖q‖ ^ 2 + (r * m) ^ 2)) := by fun_prop
    have h0 : Real.sqrt (‖q‖ ^ 2 + (0 * m) ^ 2) = ‖q‖ := by
      simp [Real.sqrt_sq (norm_nonneg q)]
    rw [show 𝓝 ‖q‖ = 𝓝 (Real.sqrt (‖q‖ ^ 2 + (0 * m) ^ 2)) by rw [h0]]
    exact (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  have hdiag_vals : ∀ (r : ℝ) (hr : 0 < r),
      (inner ℂ (massShellRestriction m hm (u r hr c))
        (massShellRestriction m hm (u r hr c))).re =
        ∫ q : PauliJordan.Momentum,
          (1 / (2 * Real.sqrt (‖q‖ ^ 2 + (r * m) ^ 2))) * ‖F (mvOf (r * m) q)‖ ^ 2 ∧
      (inner ℂ (massShellRestriction m hm (ut r hr c))
        (massShellRestriction m hm (ut r hr c))).re =
        ∫ q : PauliJordan.Momentum,
          (2 * Real.pi ^ 2 * Real.sqrt (‖q‖ ^ 2 + (r * m) ^ 2)) * ‖F (mvOf (r * m) q)‖ ^ 2 ∧
      (inner ℂ (massShellRestriction m hm (u r hr c))
        (massShellRestriction m hm (ut r hr c))).im =
        ∫ q : PauliJordan.Momentum, Real.pi * ‖F (mvOf (r * m) q)‖ ^ 2 ∧
      (inner ℂ (massShellRestriction m hm (u r hr c))
        (massShellRestriction m hm (ut r hr c))).re = 0 := by
    intro r hr
    obtain ⟨hff, hgg, hfg⟩ := massShell_inner_uv_formulas b φ u ut hφ hu_app hut m hm r hr c c rfl
    have hph1 : ∀ q : PauliJordan.Momentum,
        Complex.exp ((2 * Real.pi * inner ℝ q
          (r⁻¹ • WithLp.toLp 2 (fun i : Fin 3 => c i.succ - c i.succ)) : ℝ) * Complex.I) = 1 := by
      intro q
      have hz :
          WithLp.toLp 2 (fun i : Fin 3 => c i.succ - c i.succ) = (0 : PauliJordan.Momentum) := by
        ext i; simp
      rw [hz, smul_zero, inner_zero_right, mul_zero, Complex.ofReal_zero, zero_mul,
        Complex.exp_zero]
    have hω_pos : ∀ q : PauliJordan.Momentum, 0 < Real.sqrt (‖q‖ ^ 2 + (r * m) ^ 2) := fun q =>
      Real.sqrt_pos.mpr (by positivity)
    simp_rw [hph1, one_mul, ite_eq_left (hω_pos _)] at hff
    simp_rw [hph1, one_mul] at hgg hfg
    rw [integral_complex_ofReal] at hff hgg
    rw [integral_const_mul, integral_complex_ofReal] at hfg
    exact ⟨by rw [hff, Complex.ofReal_re], by rw [hgg, Complex.ofReal_re],
      by rw [hfg]; simp [F, mvOf], by rw [hfg]; simp⟩
  have hdom : Integrable (fun q : PauliJordan.Momentum =>
      (‖q‖⁻¹ + 1 + ‖q‖) / (1 + ‖q‖ ^ 2) ^ 4) volume :=
    integrable_uv_dominator (fun _ _ => rfl)
  have hIff_eq : Iff = ∫ q : PauliJordan.Momentum, (1 / (2 * ‖q‖)) * ‖F (mv q)‖ ^ 2 := by
    dsimp only [Iff]
    congr 1
    funext q
    by_cases hq : 0 < ‖q‖
    · simp [hq]
    · have h0 : ‖q‖ = 0 := le_antisymm (not_lt.mp hq) (norm_nonneg q)
      simp [hq, h0]
  have h1 : Tendsto (fun r : ℝ =>
      ∫ q : PauliJordan.Momentum,
        (1 / (2 * Real.sqrt (‖q‖ ^ 2 + (r * m) ^ 2))) *
          ‖F (mvOf (r * m) q)‖ ^ 2) (𝓝[>] (0 : ℝ)) (𝓝 Iff) := by
    rw [hIff_eq]
    refine tendsto_integral_filter_of_dominated_convergence
      (fun q => M0 * ((‖q‖⁻¹ + 1 + ‖q‖) / (1 + ‖q‖ ^ 2) ^ 4)) ?_ ?_
      (hdom.const_mul M0) ?_
    · filter_upwards [self_mem_nhdsWithin] with r hr
      exact ((measurable_const.div (measurable_const.mul
        ((continuous_norm.pow 2 |>.add continuous_const).sqrt.measurable))).mul
        (hF_cont r).measurable).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with r hr
      filter_upwards [hne0] with q hq
      rw [Real.norm_of_nonneg (by positivity)]
      have hω_ge : ‖q‖ ≤ Real.sqrt (‖q‖ ^ 2 + (r * m) ^ 2) :=
        calc ‖q‖ = Real.sqrt (‖q‖ ^ 2) := (Real.sqrt_sq (norm_nonneg q)).symm
          _ ≤ Real.sqrt (‖q‖ ^ 2 + (r * m) ^ 2) :=
              Real.sqrt_le_sqrt (by linarith [sq_nonneg (r * m)])
      have hinv : 1 / (2 * Real.sqrt (‖q‖ ^ 2 + (r * m) ^ 2)) ≤ ‖q‖⁻¹ + 1 + ‖q‖ := by
        have hq0 : 0 < ‖q‖ := norm_pos_iff.mpr hq
        have h1 : 1 / (2 * Real.sqrt (‖q‖ ^ 2 + (r * m) ^ 2)) ≤ 1 / (2 * ‖q‖) :=
          one_div_le_one_div_of_le (by positivity) (by linarith)
        have h2 : 1 / (2 * ‖q‖) ≤ ‖q‖⁻¹ := by
          rw [one_div, mul_inv]; linarith [inv_pos.mpr hq0]
        linarith
      calc _ ≤ (‖q‖⁻¹ + 1 + ‖q‖) * (M0 / (1 + ‖q‖ ^ 2) ^ 4) :=
            mul_le_mul hinv (hF_le r q) (sq_nonneg _) (by positivity)
        _ = M0 * ((‖q‖⁻¹ + 1 + ‖q‖) / (1 + ‖q‖ ^ 2) ^ 4) := by ring
    · filter_upwards [hne0] with q hq
      have hq0 : 0 < ‖q‖ := norm_pos_iff.mpr hq
      exact ((tendsto_const_nhds.div (tendsto_const_nhds.mul (hω_lim q))
        (mul_ne_zero two_ne_zero hq0.ne')).mul (hF_lim q))
  have h2 : Tendsto (fun r : ℝ =>
      ∫ q : PauliJordan.Momentum,
        (2 * Real.pi ^ 2 * Real.sqrt (‖q‖ ^ 2 + (r * m) ^ 2)) *
          ‖F (mvOf (r * m) q)‖ ^ 2) (𝓝[>] (0 : ℝ)) (𝓝 Igg) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun q => 2 * Real.pi ^ 2 * M0 * ((‖q‖⁻¹ + 1 + ‖q‖) / (1 + ‖q‖ ^ 2) ^ 4)) ?_ ?_
      (hdom.const_mul (2 * Real.pi ^ 2 * M0)) ?_
    · filter_upwards [self_mem_nhdsWithin] with r hr
      exact ((continuous_const.mul ((continuous_norm.pow 2 |>.add continuous_const).sqrt)).mul
        (hF_cont r)).aestronglyMeasurable
    · filter_upwards [Ioo_mem_nhdsGT (inv_pos.mpr hm)] with r hr
      filter_upwards with q
      rw [Real.norm_of_nonneg (by positivity)]
      have hrm : r * m ≤ 1 := by
        have := mul_le_mul_of_nonneg_right hr.2.le hm.le
        rwa [inv_mul_cancel₀ hm.ne'] at this
      have hω_le : Real.sqrt (‖q‖ ^ 2 + (r * m) ^ 2) ≤ ‖q‖ + 1 := by
        refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
        nlinarith [norm_nonneg q, mul_pos hr.1 hm]
      have hle : Real.sqrt (‖q‖ ^ 2 + (r * m) ^ 2) ≤ ‖q‖⁻¹ + 1 + ‖q‖ := by
        linarith [inv_nonneg.mpr (norm_nonneg q)]
      calc _ ≤ (2 * Real.pi ^ 2 * (‖q‖⁻¹ + 1 + ‖q‖)) * (M0 / (1 + ‖q‖ ^ 2) ^ 4) :=
            mul_le_mul (by gcongr) (hF_le r q) (sq_nonneg _) (by positivity)
        _ = 2 * Real.pi ^ 2 * M0 * ((‖q‖⁻¹ + 1 + ‖q‖) / (1 + ‖q‖ ^ 2) ^ 4) := by ring
    · filter_upwards with q
      exact ((tendsto_const_nhds.mul (hω_lim q)).mul (hF_lim q))
  have h3 : Tendsto (fun r : ℝ =>
      ∫ q : PauliJordan.Momentum, Real.pi * ‖F (mvOf (r * m) q)‖ ^ 2)
      (𝓝[>] (0 : ℝ)) (𝓝 I0) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun q => Real.pi * M0 * ((‖q‖⁻¹ + 1 + ‖q‖) / (1 + ‖q‖ ^ 2) ^ 4)) ?_ ?_
      (hdom.const_mul (Real.pi * M0)) ?_
    · filter_upwards [self_mem_nhdsWithin] with r _
      exact (continuous_const.mul (hF_cont r)).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with r _
      filter_upwards with q
      rw [Real.norm_of_nonneg (by positivity)]
      have h1q : (1 : ℝ) ≤ ‖q‖⁻¹ + 1 + ‖q‖ := by
        linarith [inv_nonneg.mpr (norm_nonneg q), norm_nonneg q]
      have h3' := mul_le_mul_of_nonneg_left (hF_le r q) Real.pi_pos.le
      have h4' : M0 / (1 + ‖q‖ ^ 2) ^ 4 ≤ (‖q‖⁻¹ + 1 + ‖q‖) * (M0 / (1 + ‖q‖ ^ 2) ^ 4) :=
        le_mul_of_one_le_left (by positivity) h1q
      calc Real.pi * ‖F (mvOf (r * m) q)‖ ^ 2
          ≤ Real.pi * ((‖q‖⁻¹ + 1 + ‖q‖) * (M0 / (1 + ‖q‖ ^ 2) ^ 4)) := by nlinarith [Real.pi_pos]
        _ = Real.pi * M0 * ((‖q‖⁻¹ + 1 + ‖q‖) / (1 + ‖q‖ ^ 2) ^ 4) := by ring
    · filter_upwards with q
      exact tendsto_const_nhds.mul (hF_lim q)
  refine ⟨h1.congr' ?_, h2.congr' ?_, h3.congr' ?_, fun r hr => (hdiag_vals r hr).2.2.2⟩
  · filter_upwards [self_mem_nhdsWithin] with r hr
    have hr' : 0 < r := hr
    rw [dite_eq_left hr']; exact (hdiag_vals r hr').1.symm
  · filter_upwards [self_mem_nhdsWithin] with r hr
    have hr' : 0 < r := hr
    rw [dite_eq_left hr']; exact (hdiag_vals r hr').2.1.symm
  · filter_upwards [self_mem_nhdsWithin] with r hr
    have hr' : 0 < r := hr
    rw [dite_eq_left hr']; exact (hdiag_vals r hr').2.2.1.symm

private theorem uv_offdiag_fg_limit (b : ContDiffBump (0 : PauliJordan.Position))
    (φ : SchwartzSpace4)
    (u ut : ∀ (r : ℝ), 0 < r → PauliJordan.Position → SchwartzSpace4)
    (hφ : ∀ x, φ x = b x)
    (hu_app : ∀ (r : ℝ) (hr : 0 < r) (c x : PauliJordan.Position),
      u r hr c x = r⁻¹ ^ 3 * b (r⁻¹ • (x - c)))
    (hut : ∀ (r : ℝ) (hr : 0 < r) (c : PauliJordan.Position),
      ut r hr c = -(r • PauliJordan.coordinateDeriv 0 (u r hr c)))
    (m : ℝ) (hm : 0 < m)
    (c1 c2 : PauliJordan.Position) (hc0 : c1 0 = c2 0) (hne : c1 ≠ c2) :
    Tendsto (fun r : ℝ =>
      if hr : 0 < r then
        inner ℂ (massShellRestriction m hm (u r hr c1))
          (massShellRestriction m hm (ut r hr c2))
      else 0) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  let F := FourierTransform.fourierInv (toComplexSchwartz φ)
  let mvOf : ℝ → PauliJordan.Momentum → PauliJordan.Position := fun μ q =>
    WithLp.toLp 2 (fun i : Fin 4 => Fin.cases (Real.sqrt (‖q‖ ^ 2 + μ ^ 2)) (fun j => q j) i)
  let Δ : PauliJordan.Momentum := WithLp.toLp 2 (fun i : Fin 3 => c2 i.succ - c1 i.succ)
  have hΔ : Δ ≠ 0 := by
    intro h0
    apply hne
    ext i
    fin_cases i
    · exact hc0
    · have := congr_fun (congrArg WithLp.ofLp h0) 0; simp [Δ] at this
      change c1.ofLp 1 = c2.ofLp 1; linarith
    · have := congr_fun (congrArg WithLp.ofLp h0) 1; simp [Δ] at this
      change c1.ofLp 2 = c2.ofLp 2; linarith
    · have := congr_fun (congrArg WithLp.ofLp h0) 2; simp [Δ] at this
      change c1.ofLp 3 = c2.ofLp 3; linarith
  obtain ⟨M0, _, hdec⟩ := uvBaseFourier_sq_decay φ
  have hF_le : ∀ (r : ℝ) (q : PauliJordan.Momentum),
      ‖F (mvOf (r * m) q)‖ ^ 2 ≤ M0 / (1 + ‖q‖ ^ 2) ^ 4 := fun r q =>
    (hdec _).trans (by gcongr; exact massShellVec_norm_ge (r * m) q)
  have hF_cont : ∀ r : ℝ, Continuous (fun q : PauliJordan.Momentum =>
      ‖F (mvOf (r * m) q)‖ ^ 2) := fun r =>
    (F.continuous.comp (massShellVec_continuous.comp
      (continuous_const.prodMk continuous_id))).norm.pow 2
  have hF_lim : ∀ q : PauliJordan.Momentum,
      Tendsto (fun r : ℝ => ‖F (mvOf (r * m) q)‖ ^ 2)
        (𝓝[>] (0 : ℝ)) (𝓝 (‖F (mvOf 0 q)‖ ^ 2)) := fun q => by
    have hc : Continuous (fun r : ℝ => ‖F (mvOf (r * m) q)‖ ^ 2) :=
      (F.continuous.comp (massShellVec_continuous.comp
        ((continuous_id.mul continuous_const).prodMk continuous_const))).norm.pow 2
    have h0 : ‖F (mvOf (0 * m) q)‖ ^ 2 = ‖F (mvOf 0 q)‖ ^ 2 := by rw [zero_mul]
    rw [← h0]
    exact (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  have hdom : Integrable (fun q : PauliJordan.Momentum =>
      (‖q‖⁻¹ + 1 + ‖q‖) / (1 + ‖q‖ ^ 2) ^ 4) volume :=
    integrable_uv_dominator (fun _ _ => rfl)
  have h3 : Tendsto (fun r : ℝ =>
      if 0 < r then
        ∫ q : PauliJordan.Momentum,
          Complex.exp ((2 * Real.pi * inner ℝ q (r⁻¹ • Δ) : ℝ) * Complex.I) *
            (Complex.I * ((Real.pi * ‖F (mvOf (r * m) q)‖ ^ 2 : ℝ) : ℂ))
      else 0)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    refine tendsto_phased_uv_integral
      (w0 := fun q => Complex.I * ((Real.pi * ‖F (mvOf 0 q)‖ ^ 2 : ℝ) : ℂ))
      (hdom.const_mul (Real.pi * M0))
      ?_ ?_ ?_ Δ hΔ
    · filter_upwards [self_mem_nhdsWithin] with r _
      exact (continuous_const.mul
        (Complex.continuous_ofReal.comp (continuous_const.mul (hF_cont r)))).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with r _
      filter_upwards with q
      rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      have h1q : (1 : ℝ) ≤ ‖q‖⁻¹ + 1 + ‖q‖ := by
        linarith [inv_nonneg.mpr (norm_nonneg q), norm_nonneg q]
      have h3' := mul_le_mul_of_nonneg_left (hF_le r q) Real.pi_pos.le
      have h4' : M0 / (1 + ‖q‖ ^ 2) ^ 4 ≤ (‖q‖⁻¹ + 1 + ‖q‖) * (M0 / (1 + ‖q‖ ^ 2) ^ 4) :=
        le_mul_of_one_le_left (by positivity) h1q
      calc Real.pi * ‖F (mvOf (r * m) q)‖ ^ 2
          ≤ Real.pi * ((‖q‖⁻¹ + 1 + ‖q‖) * (M0 / (1 + ‖q‖ ^ 2) ^ 4)) := by nlinarith [Real.pi_pos]
        _ = Real.pi * M0 * ((‖q‖⁻¹ + 1 + ‖q‖) / (1 + ‖q‖ ^ 2) ^ 4) := by ring
    · filter_upwards with q
      exact tendsto_const_nhds.mul
        (Complex.continuous_ofReal.continuousAt.tendsto.comp (tendsto_const_nhds.mul (hF_lim q)))
  exact h3.congr' (by
    filter_upwards [self_mem_nhdsWithin] with r hr
    have hr' : 0 < r := hr
    rw [ite_eq_left hr', dite_eq_left hr']
    exact (massShell_inner_uv_formulas b φ u ut hφ hu_app hut m hm r hr' c1 c2 hc0).2.2.symm)

private theorem uv_offdiag_limits (b : ContDiffBump (0 : PauliJordan.Position))
    (φ : SchwartzSpace4)
    (u ut : ∀ (r : ℝ), 0 < r → PauliJordan.Position → SchwartzSpace4)
    (hφ : ∀ x, φ x = b x)
    (hu_app : ∀ (r : ℝ) (hr : 0 < r) (c x : PauliJordan.Position),
      u r hr c x = r⁻¹ ^ 3 * b (r⁻¹ • (x - c)))
    (hut : ∀ (r : ℝ) (hr : 0 < r) (c : PauliJordan.Position),
      ut r hr c = -(r • PauliJordan.coordinateDeriv 0 (u r hr c)))
    (m : ℝ) (hm : 0 < m)
    (c1 c2 : PauliJordan.Position) (hc0 : c1 0 = c2 0) (hne : c1 ≠ c2) :
    Tendsto (fun r : ℝ =>
      if hr : 0 < r then
        inner ℂ (massShellRestriction m hm (u r hr c1))
          (massShellRestriction m hm (u r hr c2))
      else 0) (𝓝[>] (0 : ℝ)) (𝓝 0) ∧
    Tendsto (fun r : ℝ =>
      if hr : 0 < r then
        inner ℂ (massShellRestriction m hm (ut r hr c1))
          (massShellRestriction m hm (ut r hr c2))
      else 0) (𝓝[>] (0 : ℝ)) (𝓝 0) ∧
    Tendsto (fun r : ℝ =>
      if hr : 0 < r then
        inner ℂ (massShellRestriction m hm (u r hr c1))
          (massShellRestriction m hm (ut r hr c2))
      else 0) (𝓝[>] (0 : ℝ)) (𝓝 0) ∧
    Tendsto (fun r : ℝ =>
      if hr : 0 < r then
        inner ℂ (massShellRestriction m hm (ut r hr c1))
          (massShellRestriction m hm (u r hr c2))
      else 0) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  let F := FourierTransform.fourierInv (toComplexSchwartz φ)
  let mvOf : ℝ → PauliJordan.Momentum → PauliJordan.Position := fun μ q =>
    WithLp.toLp 2 (fun i : Fin 4 => Fin.cases (Real.sqrt (‖q‖ ^ 2 + μ ^ 2)) (fun j => q j) i)
  let Δ : PauliJordan.Momentum := WithLp.toLp 2 (fun i : Fin 3 => c2 i.succ - c1 i.succ)
  have hΔ : Δ ≠ 0 := by
    intro h0
    apply hne
    ext i
    fin_cases i
    · exact hc0
    · have := congr_fun (congrArg WithLp.ofLp h0) 0; simp [Δ] at this
      change c1.ofLp 1 = c2.ofLp 1; linarith
    · have := congr_fun (congrArg WithLp.ofLp h0) 1; simp [Δ] at this
      change c1.ofLp 2 = c2.ofLp 2; linarith
    · have := congr_fun (congrArg WithLp.ofLp h0) 2; simp [Δ] at this
      change c1.ofLp 3 = c2.ofLp 3; linarith
  obtain ⟨M0, _, hdec⟩ := uvBaseFourier_sq_decay φ
  have hF_le : ∀ (r : ℝ) (q : PauliJordan.Momentum),
      ‖F (mvOf (r * m) q)‖ ^ 2 ≤ M0 / (1 + ‖q‖ ^ 2) ^ 4 := fun r q =>
    (hdec _).trans (by gcongr; exact massShellVec_norm_ge (r * m) q)
  have hF_cont : ∀ r : ℝ, Continuous (fun q : PauliJordan.Momentum =>
      ‖F (mvOf (r * m) q)‖ ^ 2) := fun r =>
    (F.continuous.comp (massShellVec_continuous.comp
      (continuous_const.prodMk continuous_id))).norm.pow 2
  have hF_lim : ∀ q : PauliJordan.Momentum,
      Tendsto (fun r : ℝ => ‖F (mvOf (r * m) q)‖ ^ 2)
        (𝓝[>] (0 : ℝ)) (𝓝 (‖F (mvOf 0 q)‖ ^ 2)) := fun q => by
    have hc : Continuous (fun r : ℝ => ‖F (mvOf (r * m) q)‖ ^ 2) :=
      (F.continuous.comp (massShellVec_continuous.comp
        ((continuous_id.mul continuous_const).prodMk continuous_const))).norm.pow 2
    have h0 : ‖F (mvOf (0 * m) q)‖ ^ 2 = ‖F (mvOf 0 q)‖ ^ 2 := by rw [zero_mul]
    rw [← h0]
    exact (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  have hω_lim : ∀ q : PauliJordan.Momentum,
      Tendsto (fun r : ℝ => Real.sqrt (‖q‖ ^ 2 + (r * m) ^ 2))
        (𝓝[>] (0 : ℝ)) (𝓝 ‖q‖) := fun q => by
    have hc : Continuous (fun r : ℝ => Real.sqrt (‖q‖ ^ 2 + (r * m) ^ 2)) := by fun_prop
    have h0 : Real.sqrt (‖q‖ ^ 2 + (0 * m) ^ 2) = ‖q‖ := by simp [Real.sqrt_sq (norm_nonneg q)]
    rw [show 𝓝 ‖q‖ = 𝓝 (Real.sqrt (‖q‖ ^ 2 + (0 * m) ^ 2)) by rw [h0]]
    exact (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  have hne0 : ∀ᵐ q : PauliJordan.Momentum ∂volume, q ≠ 0 := by
    rw [ae_iff]
    simp
  have hdom : Integrable (fun q : PauliJordan.Momentum =>
      (‖q‖⁻¹ + 1 + ‖q‖) / (1 + ‖q‖ ^ 2) ^ 4) volume :=
    integrable_uv_dominator (fun _ _ => rfl)
  have h1 : Tendsto (fun r : ℝ =>
      if 0 < r then
        ∫ q : PauliJordan.Momentum,
          Complex.exp ((2 * Real.pi * inner ℝ q (r⁻¹ • Δ) : ℝ) * Complex.I) *
            (((1 / (2 * Real.sqrt (‖q‖ ^ 2 + (r * m) ^ 2))) *
              ‖F (mvOf (r * m) q)‖ ^ 2 : ℝ) : ℂ)
      else 0)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    refine tendsto_phased_uv_integral
      (w0 := fun q => (((1 / (2 * ‖q‖)) * ‖F (mvOf 0 q)‖ ^ 2 : ℝ) : ℂ))
      (hdom.const_mul M0) ?_ ?_ ?_ Δ hΔ
    · filter_upwards [self_mem_nhdsWithin] with r _
      exact (Complex.continuous_ofReal.measurable.comp
        ((measurable_const.div (measurable_const.mul
          ((continuous_norm.pow 2 |>.add continuous_const).sqrt.measurable))).mul
          (hF_cont r).measurable)).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with r hr
      filter_upwards [hne0] with q hq
      rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      have hω_ge : ‖q‖ ≤ Real.sqrt (‖q‖ ^ 2 + (r * m) ^ 2) :=
        calc ‖q‖ = Real.sqrt (‖q‖ ^ 2) := (Real.sqrt_sq (norm_nonneg q)).symm
          _ ≤ Real.sqrt (‖q‖ ^ 2 + (r * m) ^ 2) :=
              Real.sqrt_le_sqrt (by linarith [sq_nonneg (r * m)])
      have hinv : 1 / (2 * Real.sqrt (‖q‖ ^ 2 + (r * m) ^ 2)) ≤ ‖q‖⁻¹ + 1 + ‖q‖ := by
        have hq0 : 0 < ‖q‖ := norm_pos_iff.mpr hq
        have h1' : 1 / (2 * Real.sqrt (‖q‖ ^ 2 + (r * m) ^ 2)) ≤ 1 / (2 * ‖q‖) :=
          one_div_le_one_div_of_le (by positivity) (by linarith)
        have h2' : 1 / (2 * ‖q‖) ≤ ‖q‖⁻¹ := by
          rw [one_div, mul_inv]; linarith [inv_pos.mpr hq0]
        linarith
      calc _ ≤ (‖q‖⁻¹ + 1 + ‖q‖) * (M0 / (1 + ‖q‖ ^ 2) ^ 4) :=
            mul_le_mul hinv (hF_le r q) (sq_nonneg _) (by positivity)
        _ = M0 * ((‖q‖⁻¹ + 1 + ‖q‖) / (1 + ‖q‖ ^ 2) ^ 4) := by ring
    · filter_upwards [hne0] with q hq
      have hq0 : 0 < ‖q‖ := norm_pos_iff.mpr hq
      exact Complex.continuous_ofReal.continuousAt.tendsto.comp
        ((tendsto_const_nhds.div (tendsto_const_nhds.mul (hω_lim q))
          (mul_ne_zero two_ne_zero hq0.ne')).mul (hF_lim q))
  have h2 : Tendsto (fun r : ℝ =>
      if 0 < r then
        ∫ q : PauliJordan.Momentum,
          Complex.exp ((2 * Real.pi * inner ℝ q (r⁻¹ • Δ) : ℝ) * Complex.I) *
            (((2 * Real.pi ^ 2 * Real.sqrt (‖q‖ ^ 2 + (r * m) ^ 2)) *
              ‖F (mvOf (r * m) q)‖ ^ 2 : ℝ) : ℂ)
      else 0)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    refine tendsto_phased_uv_integral
      (w0 := fun q => (((2 * Real.pi ^ 2 * ‖q‖) * ‖F (mvOf 0 q)‖ ^ 2 : ℝ) : ℂ))
      (hdom.const_mul (2 * Real.pi ^ 2 * M0))
      ?_ ?_ ?_ Δ hΔ
    · filter_upwards [self_mem_nhdsWithin] with r _
      exact (Complex.continuous_ofReal.comp
        ((continuous_const.mul ((continuous_norm.pow 2 |>.add continuous_const).sqrt)).mul
          (hF_cont r))).aestronglyMeasurable
    · filter_upwards [Ioo_mem_nhdsGT (inv_pos.mpr hm)] with r hr
      filter_upwards with q
      rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      have hrm : r * m ≤ 1 := by
        have := mul_le_mul_of_nonneg_right hr.2.le hm.le
        rwa [inv_mul_cancel₀ hm.ne'] at this
      have hω_le : Real.sqrt (‖q‖ ^ 2 + (r * m) ^ 2) ≤ ‖q‖ + 1 :=
        Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith [norm_nonneg q, mul_pos hr.1 hm]⟩
      have hle : Real.sqrt (‖q‖ ^ 2 + (r * m) ^ 2) ≤ ‖q‖⁻¹ + 1 + ‖q‖ := by
        linarith [inv_nonneg.mpr (norm_nonneg q)]
      calc _ ≤ (2 * Real.pi ^ 2 * (‖q‖⁻¹ + 1 + ‖q‖)) * (M0 / (1 + ‖q‖ ^ 2) ^ 4) :=
            mul_le_mul (by gcongr) (hF_le r q) (sq_nonneg _) (by positivity)
        _ = 2 * Real.pi ^ 2 * M0 * ((‖q‖⁻¹ + 1 + ‖q‖) / (1 + ‖q‖ ^ 2) ^ 4) := by ring
    · filter_upwards with q
      exact Complex.continuous_ofReal.continuousAt.tendsto.comp
        ((tendsto_const_nhds.mul (hω_lim q)).mul (hF_lim q))
  refine ⟨h1.congr' ?_, h2.congr' ?_, uv_offdiag_fg_limit b φ u ut hφ hu_app hut m hm c1 c2 hc0 hne,
    ?_⟩
  · filter_upwards [self_mem_nhdsWithin] with r hr
    have hr' : 0 < r := hr
    rw [ite_eq_left hr', dite_eq_left hr',
      (massShell_inner_uv_formulas b φ u ut hφ hu_app hut m hm r hr' c1 c2 hc0).1]
    refine integral_congr_ae (Eventually.of_forall fun q => ?_)
    dsimp only
    rw [ite_eq_left (Real.sqrt_pos.mpr (by positivity : 0 < ‖q‖ ^ 2 + (r * m) ^ 2))]
  · filter_upwards [self_mem_nhdsWithin] with r hr
    have hr' : 0 < r := hr
    rw [ite_eq_left hr', dite_eq_left hr']
    exact (massShell_inner_uv_formulas b φ u ut hφ hu_app hut m hm r hr' c1 c2 hc0).2.1.symm
  · have hconj : Tendsto (fun r : ℝ => starRingEnd ℂ (if hr : 0 < r then
        inner ℂ (massShellRestriction m hm (u r hr c2))
          (massShellRestriction m hm (ut r hr c1)) else 0)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      simpa only [Function.comp_def, map_zero] using
        (Complex.continuous_conj.continuousAt (x := (0 : ℂ))).tendsto.comp
          (uv_offdiag_fg_limit b φ u ut hφ hu_app hut m hm c2 c1 hc0.symm hne.symm)
    refine hconj.congr fun r => ?_
    split_ifs with hr
    · exact inner_conj_symm _ _
    · simp

private theorem uvConstants_spec (Iff Igg I0 : ℝ)
    (hff : 0 < Iff) (hgg : 0 < Igg) (hi0 : 0 < I0) (hcs : I0 ^ 2 < Iff * Igg) :
    let A0 := Iff / (2 * I0)
    let B0 := Igg / (2 * I0)
    let ν0 := Real.sqrt ((Iff / (2 * I0)) * (Igg / (2 * I0)))
    let ν1 := (ν0 + 1 / 2) / 2
    let C := max A0 B0 + 1
    0 < A0 ∧ 0 < B0 ∧ 1 / 2 < ν1 ∧ ν1 < ν0 ∧ 0 ≤ C := by
  intro A0 B0 ν0 ν1 C
  have hA : 0 < A0 := div_pos hff (by positivity)
  have hB : 0 < B0 := div_pos hgg (by positivity)
  have h4AB : 1 / 4 < A0 * B0 := by
    dsimp only [A0, B0]
    have hden : 0 < 4 * I0 ^ 2 := by positivity
    rw [div_mul_div_comm, show 2 * I0 * (2 * I0) = 4 * I0 ^ 2 by ring,
      div_lt_div_iff₀ (by norm_num) hden]
    nlinarith
  have hν0 : 1 / 2 < ν0 := by
    dsimp only [ν0]
    rw [show (1 / 2 : ℝ) = Real.sqrt (1 / 4) by norm_num]
    exact Real.sqrt_lt_sqrt (by norm_num) h4AB
  exact ⟨hA, hB, by dsimp only [ν1]; linarith, by dsimp only [ν1]; linarith,
    by dsimp only [C]; linarith [le_max_left A0 B0]⟩

private theorem exists_uvSqueezeMatrix (A0 B0 : ℝ) (hA0 : 0 < A0) (hB0 : 0 < B0) (N : ℕ) :
    ∃ D0 : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ,
      D0ᵀ * symplecticFormMatrix N * D0 = symplecticFormMatrix N ∧
      D0ᵀ *
        Matrix.fromBlocks (A0 • (1 : Matrix (Fin N) (Fin N) ℝ)) 0 0
          (B0 • (1 : Matrix (Fin N) (Fin N) ℝ)) * D0 =
        Real.sqrt (A0 * B0) • (1 : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ) := by
  let α : ℝ := Real.sqrt (Real.sqrt (B0 / A0))
  let D0 : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ :=
    Matrix.fromBlocks (α • (1 : Matrix (Fin N) (Fin N) ℝ)) 0 0
      (α⁻¹ • (1 : Matrix (Fin N) (Fin N) ℝ))
  have hα_pos : 0 < α := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (div_pos hB0 hA0))
  have hD0_sym : D0ᵀ = D0 := by
    dsimp only [D0]
    rw [Matrix.fromBlocks_transpose, Matrix.transpose_zero, Matrix.transpose_smul,
      Matrix.transpose_smul, Matrix.transpose_one]
  refine ⟨D0, ?_, ?_⟩
  · rw [hD0_sym]
    dsimp only [D0, symplecticFormMatrix]
    rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_neg, Matrix.neg_mul,
      smul_neg, neg_smul, smul_smul, smul_zero, neg_zero,
      mul_inv_cancel₀ hα_pos.ne', inv_mul_cancel₀ hα_pos.ne', one_smul]
  · rw [hD0_sym]
    dsimp only [D0]
    rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul, smul_smul, smul_zero]
    have h1 : α * (A0 * α) = Real.sqrt (A0 * B0) := by
      have hsq : α * α = Real.sqrt (B0 / A0) := Real.mul_self_sqrt (Real.sqrt_nonneg _)
      calc α * (A0 * α) = (α * α) * A0 := by ring
        _ = Real.sqrt (B0 / A0) * Real.sqrt (A0 ^ 2) := by
            rw [hsq, Real.sqrt_sq hA0.le]
        _ = Real.sqrt ((B0 / A0) * A0 ^ 2) := (Real.sqrt_mul (by positivity) _).symm
        _ = Real.sqrt (A0 * B0) := by congr 1; field_simp [hA0.ne']
    have h2 : α⁻¹ * (B0 * α⁻¹) = Real.sqrt (A0 * B0) := by
      have hsq : α * α = Real.sqrt (B0 / A0) := Real.mul_self_sqrt (Real.sqrt_nonneg _)
      have hsq' : α⁻¹ * α⁻¹ = Real.sqrt (A0 / B0) := by
        rw [← mul_inv, hsq, ← Real.sqrt_inv, inv_div]
      calc α⁻¹ * (B0 * α⁻¹) = (α⁻¹ * α⁻¹) * B0 := by ring
        _ = Real.sqrt (A0 / B0) * Real.sqrt (B0 ^ 2) := by
            rw [hsq', Real.sqrt_sq hB0.le]
        _ = Real.sqrt ((A0 / B0) * B0 ^ 2) := (Real.sqrt_mul (by positivity) _).symm
        _ = Real.sqrt (A0 * B0) := by congr 1; field_simp [hB0.ne']
    change Matrix.fromBlocks ((α * (A0 * α)) • 1) 0 0 ((α⁻¹ * (B0 * α⁻¹)) • 1) = _
    rw [h1, h2, ← Matrix.fromBlocks_one, Matrix.fromBlocks_smul, smul_zero]

private theorem uv_cov_family_tendsto (b : ContDiffBump (0 : PauliJordan.Position))
    (φ : SchwartzSpace4)
    (u ut : ∀ (r : ℝ), 0 < r → PauliJordan.Position → SchwartzSpace4)
    (hφ : ∀ x, φ x = b x)
    (hu_app : ∀ (r : ℝ) (hr : 0 < r) (c x : PauliJordan.Position),
      u r hr c x = r⁻¹ ^ 3 * b (r⁻¹ • (x - c)))
    (hut : ∀ (r : ℝ) (hr : 0 < r) (c : PauliJordan.Position),
      ut r hr c = -(r • PauliJordan.coordinateDeriv 0 (u r hr c)))
    (m : ℝ) (hm : 0 < m) (N : ℕ) (hN : 0 < N)
    (c : Fin N → PauliJordan.Position)
    (hc0 : ∀ j k : Fin N, c j 0 = c k 0)
    (hc_ne : ∀ j k : Fin N, j ≠ k → c j ≠ c k)
    (Iff Igg I0 : ℝ) (hi0_pos : 0 < I0)
    (hIff : Iff = ∫ q : PauliJordan.Momentum,
      (if 0 < ‖q‖ then 1 / (2 * ‖q‖) else 0) *
        ‖FourierTransform.fourierInv (toComplexSchwartz φ) (WithLp.toLp 2 (fun i : Fin 4 =>
          Fin.cases (Real.sqrt (‖q‖ ^ 2 + 0 ^ 2)) (fun j => q j) i))‖ ^ 2)
    (hIgg : Igg = ∫ q : PauliJordan.Momentum,
      (2 * Real.pi ^ 2 * ‖q‖) *
        ‖FourierTransform.fourierInv (toComplexSchwartz φ) (WithLp.toLp 2 (fun i : Fin 4 =>
          Fin.cases (Real.sqrt (‖q‖ ^ 2 + 0 ^ 2)) (fun j => q j) i))‖ ^ 2)
    (hI0 : I0 = ∫ q : PauliJordan.Momentum,
      Real.pi *
        ‖FourierTransform.fourierInv (toComplexSchwartz φ) (WithLp.toLp 2 (fun i : Fin 4 =>
          Fin.cases (Real.sqrt (‖q‖ ^ 2 + 0 ^ 2)) (fun j => q j) i))‖ ^ 2)
    (lam : ℝ → ℝ)
    (hlam : ∀ (r : ℝ) (hr : 0 < r),
      lam r = (Real.sqrt (2 * (inner ℂ (massShellRestriction m hm (u r hr (c ⟨0, hN⟩)))
        (massShellRestriction m hm (ut r hr (c ⟨0, hN⟩)))).im))⁻¹) :
    let Vfam : ℝ → Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ := fun r =>
      if hr : 0 < r then
        vacuumCovarianceMatrix m hm (fun k => lam r • u r hr (c k))
          (fun k => lam r • ut r hr (c k))
      else 0
    let Vlim : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ :=
      Matrix.fromBlocks ((Iff / (2 * I0)) • (1 : Matrix (Fin N) (Fin N) ℝ)) 0 0
        ((Igg / (2 * I0)) • (1 : Matrix (Fin N) (Fin N) ℝ))
    ∀ a b' : Fin N ⊕ Fin N,
      Tendsto (fun r => Vfam r a b') (𝓝[>] (0 : ℝ)) (𝓝 (Vlim a b')) := by
  intro Vfam Vlim a b'
  let im0 : ℝ → ℝ := fun r =>
    if hr : 0 < r then
      (inner ℂ (massShellRestriction m hm (u r hr (c ⟨0, hN⟩)))
        (massShellRestriction m hm (ut r hr (c ⟨0, hN⟩)))).im
    else 0
  have him0_t : Tendsto im0 (𝓝[>] (0 : ℝ)) (𝓝 I0) := by
    rw [hI0]
    exact (uv_diagonal_limits b φ u ut hφ hu_app hut m hm (c ⟨0, hN⟩)).2.2.1
  have hlam2 : Tendsto (fun r => (lam r) ^ 2)
      (𝓝[>] (0 : ℝ)) (𝓝 (1 / (2 * I0))) := by
    have h1 : Tendsto (fun r => (2 * im0 r)⁻¹) (𝓝[>] (0 : ℝ)) (𝓝 (1 / (2 * I0))) := by
      simpa only [one_div] using (tendsto_const_nhds.mul him0_t).inv₀ (by positivity)
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin, him0_t.eventually (Ioi_mem_nhds hi0_pos)] with r hr him
    have hr' : 0 < r := hr
    rw [hlam r hr', inv_pow]
    have him' : 0 < (inner ℂ (massShellRestriction m hm (u r hr' (c ⟨0, hN⟩)))
        (massShellRestriction m hm (ut r hr' (c ⟨0, hN⟩)))).im := by
      simpa only [im0, dite_eq_left hr'] using him
    simp only [im0, dite_eq_left hr']
    rw [Real.sq_sqrt (by linarith [him'])]
  have hscale_re : ∀ (s : ℝ) (f g : SchwartzSpace4),
      (inner ℂ (massShellRestriction m hm (s • f)) (massShellRestriction m hm (s • g))).re =
      s ^ 2 * (inner ℂ (massShellRestriction m hm f) (massShellRestriction m hm g)).re := by
    intro s f g
    rw [massShellRestriction_smul, massShellRestriction_smul, inner_smul_left, inner_smul_right,
      Complex.conj_ofReal]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    ring
  cases a with
  | inl j =>
    cases b' with
    | inl k =>
      by_cases hjk : j = k
      · subst hjk
        have hdiag := (uv_diagonal_limits b φ u ut hφ hu_app hut m hm (c j)).1
        rw [← hIff] at hdiag
        have ht := hlam2.mul hdiag
        have hval : 1 / (2 * I0) * Iff = Vlim (Sum.inl j) (Sum.inl j) := by
          simp [Vlim]; ring
        rw [hval] at ht
        refine ht.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with r hr
        have hr' : 0 < r := hr
        simp only [Vfam, dite_eq_left hr', vacuumCovarianceMatrix, Matrix.of_apply, modeOneParticle]
        exact (hscale_re _ _ _).symm
      · have ht := hlam2.mul
          (Complex.continuous_re.continuousAt.tendsto.comp
            (uv_offdiag_limits b φ u ut hφ hu_app hut m hm (c j) (c k) (hc0 j k)
              (hc_ne j k hjk)).1)
        have hval : 1 / (2 * I0) * (0 : ℂ).re = Vlim (Sum.inl j) (Sum.inl k) := by
          simp [Vlim, hjk]
        rw [hval] at ht
        refine ht.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with r hr
        have hr' : 0 < r := hr
        simp only [Vfam, dite_eq_left hr', vacuumCovarianceMatrix, Matrix.of_apply,
          modeOneParticle, Function.comp_def]
        exact (hscale_re _ _ _).symm
    | inr k =>
      by_cases hjk : j = k
      · subst hjk
        have hval : (0 : ℝ) = Vlim (Sum.inl j) (Sum.inr j) := by simp [Vlim]
        rw [← hval]
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with r hr
        have hr' : 0 < r := hr
        simp only [Vfam, dite_eq_left hr', vacuumCovarianceMatrix, Matrix.of_apply, modeOneParticle]
        rw [hscale_re, (uv_diagonal_limits b φ u ut hφ hu_app hut m hm (c j)).2.2.2 r hr', mul_zero]
      · have ht := hlam2.mul
          (Complex.continuous_re.continuousAt.tendsto.comp
            (uv_offdiag_limits b φ u ut hφ hu_app hut m hm (c j) (c k) (hc0 j k)
              (hc_ne j k hjk)).2.2.1)
        have hval : 1 / (2 * I0) * (0 : ℂ).re = Vlim (Sum.inl j) (Sum.inr k) := by simp [Vlim]
        rw [hval] at ht
        refine ht.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with r hr
        have hr' : 0 < r := hr
        simp only [Vfam, dite_eq_left hr', vacuumCovarianceMatrix, Matrix.of_apply,
          modeOneParticle, Function.comp_def]
        exact (hscale_re _ _ _).symm
  | inr j =>
    cases b' with
    | inl k =>
      by_cases hjk : j = k
      · subst hjk
        have hval : (0 : ℝ) = Vlim (Sum.inr j) (Sum.inl j) := by simp [Vlim]
        rw [← hval]
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with r hr
        have hr' : 0 < r := hr
        simp only [Vfam, dite_eq_left hr', vacuumCovarianceMatrix, Matrix.of_apply, modeOneParticle]
        rw [hscale_re, ← inner_conj_symm, Complex.conj_re,
          (uv_diagonal_limits b φ u ut hφ hu_app hut m hm (c j)).2.2.2 r hr', mul_zero]
      · have ht := hlam2.mul
          (Complex.continuous_re.continuousAt.tendsto.comp
            (uv_offdiag_limits b φ u ut hφ hu_app hut m hm (c j) (c k) (hc0 j k)
              (hc_ne j k hjk)).2.2.2)
        have hval : 1 / (2 * I0) * (0 : ℂ).re = Vlim (Sum.inr j) (Sum.inl k) := by simp [Vlim]
        rw [hval] at ht
        refine ht.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with r hr
        have hr' : 0 < r := hr
        simp only [Vfam, dite_eq_left hr', vacuumCovarianceMatrix, Matrix.of_apply,
          modeOneParticle, Function.comp_def]
        exact (hscale_re _ _ _).symm
    | inr k =>
      by_cases hjk : j = k
      · subst hjk
        have hdiag := (uv_diagonal_limits b φ u ut hφ hu_app hut m hm (c j)).2.1
        rw [← hIgg] at hdiag
        have ht := hlam2.mul hdiag
        have hval : 1 / (2 * I0) * Igg = Vlim (Sum.inr j) (Sum.inr j) := by
          simp [Vlim]; ring
        rw [hval] at ht
        refine ht.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with r hr
        have hr' : 0 < r := hr
        simp only [Vfam, dite_eq_left hr', vacuumCovarianceMatrix, Matrix.of_apply, modeOneParticle]
        exact (hscale_re _ _ _).symm
      · have ht := hlam2.mul
          (Complex.continuous_re.continuousAt.tendsto.comp
            (uv_offdiag_limits b φ u ut hφ hu_app hut m hm (c j) (c k) (hc0 j k)
              (hc_ne j k hjk)).2.1)
        have hval : 1 / (2 * I0) * (0 : ℂ).re = Vlim (Sum.inr j) (Sum.inr k) := by
          simp [Vlim, hjk]
        rw [hval] at ht
        refine ht.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with r hr
        have hr' : 0 < r := hr
        simp only [Vfam, dite_eq_left hr', vacuumCovarianceMatrix, Matrix.of_apply,
          modeOneParticle, Function.comp_def]
        exact (hscale_re _ _ _).symm

private theorem uv_mode_canonical_and_spacelike
    (b : ContDiffBump (0 : PauliJordan.Position))
    (φ : SchwartzSpace4)
    (u ut : ∀ (r : ℝ), 0 < r → PauliJordan.Position → SchwartzSpace4)
    (hφ : ∀ x, φ x = b x)
    (hu_app : ∀ (r : ℝ) (hr : 0 < r) (c x : PauliJordan.Position),
      u r hr c x = r⁻¹ ^ 3 * b (r⁻¹ • (x - c)))
    (hu_supp : ∀ (r : ℝ) (hr : 0 < r) (c : PauliJordan.Position),
      Function.support (u r hr c : PauliJordan.Position → ℝ) ⊆ Metric.ball c (r / 2))
    (hu_cs : ∀ (r : ℝ) (hr : 0 < r) (c : PauliJordan.Position),
      HasCompactSupport (u r hr c : PauliJordan.Position → ℝ))
    (hut : ∀ (r : ℝ) (hr : 0 < r) (c : PauliJordan.Position),
      ut r hr c = -(r • PauliJordan.coordinateDeriv 0 (u r hr c)))
    (m : ℝ) (hm : 0 < m)
    (O : Set MinkowskiSpace) (N : ℕ) (hN : 0 < N)
    (c : Fin N → PauliJordan.Position) (r : ℝ) (hr : 0 < r)
    (hc0 : ∀ j k : Fin N, c j 0 = c k 0)
    (hsep : ∀ j k : Fin N, j ≠ k → 4 * r ≤ |c j 1 - c k 1|)
    (hballO : ∀ k : Fin N, Metric.ball (c k) r ⊆ WithLp.ofLp ⁻¹' O)
    (lam : ℝ)
    (hlam : lam ^ 2 * (inner ℂ (massShellRestriction m hm (u r hr (c ⟨0, hN⟩)))
      (massShellRestriction m hm (ut r hr (c ⟨0, hN⟩)))).im = 1 / 2) :
    let qTest : Fin N → SchwartzSpace4 := fun k => lam • u r hr (c k)
    let pTest : Fin N → SchwartzSpace4 := fun k => lam • ut r hr (c k)
    IsCanonicalModeFamily m hm O qTest pTest ∧
    PairwiseSpacelikeModeSupports qTest pTest ∧
    (∀ ξ : Fin N ⊕ Fin N → ℝ,
      modeWeylOp m hm qTest pTest ξ ∈ regionAlgebra m hm O ∧
      modeWeylOp m hm qTest pTest ξ ∈ regionVN m hm O) := by
  intro qTest pTest
  let im0r := (inner ℂ (massShellRestriction m hm (u r hr (c ⟨0, hN⟩)))
    (massShellRestriction m hm (ut r hr (c ⟨0, hN⟩)))).im
  have hsupp_ball : ∀ k : Fin N,
      Function.support (qTest k : PauliJordan.Position → ℝ) ⊆ Metric.ball (c k) r ∧
      Function.support (pTest k : PauliJordan.Position → ℝ) ⊆ Metric.ball (c k) r := by
    intro k
    constructor
    · intro z hz
      have h1 : z ∈ Function.support (u r hr (c k) : PauliJordan.Position → ℝ) :=
        (mul_ne_zero_iff.mp hz).2
      exact (Metric.ball_subset_ball (by linarith : r / 2 ≤ r)) (hu_supp r hr (c k) h1)
    · intro z hz
      have h1 : z ∈ Function.support (ut r hr (c k) : PauliJordan.Position → ℝ) :=
        (mul_ne_zero_iff.mp hz).2
      exact (Metric.closedBall_subset_ball (by linarith : r / 2 < r))
        (uvTimeDeriv_support_subset u ut hu_supp hut r hr (c k) h1)
  have hspacelike : PairwiseSpacelikeModeSupports qTest pTest := by
    intro j k hjk z hz w hw
    have hz_b : z ∈ Metric.ball (c j) r :=
      hz.elim (fun h => (hsupp_ball j).1 h) (fun h => (hsupp_ball j).2 h)
    have hw_b : w ∈ Metric.ball (c k) r :=
      hw.elim (fun h => (hsupp_ball k).1 h) (fun h => (hsupp_ball k).2 h)
    exact spacelike_of_equalTime_balls (hc0 j k) (hsep j k hjk) hz_b hw_b
  have him_diag : ∀ k : Fin N,
      (inner ℂ (massShellRestriction m hm (u r hr (c k)))
        (massShellRestriction m hm (ut r hr (c k)))).im = im0r := by
    intro k
    have h1 := (massShell_inner_uv_formulas b φ u ut hφ hu_app hut m hm r hr (c k) (c k) rfl).2.2
    have h2 := (massShell_inner_uv_formulas b φ u ut hφ hu_app hut m hm r hr
      (c ⟨0, hN⟩) (c ⟨0, hN⟩) rfl).2.2
    have hz : ∀ v : PauliJordan.Position,
        WithLp.toLp 2 (fun i : Fin 3 => v i.succ - v i.succ) = (0 : PauliJordan.Momentum) := by
      intro v; ext i; simp
    simp only [hz, smul_zero, inner_zero_right, mul_zero, Complex.ofReal_zero, zero_mul,
      Complex.exp_zero, one_mul] at h1 h2
    dsimp only [im0r]
    rw [h1, h2]
  have hcanon : IsCanonicalModeFamily m hm O qTest pTest := by
    refine ⟨fun k => ⟨(hu_cs r hr (c k)).smul_left,
      (uvTimeDeriv_hasCompactSupport u ut hu_supp hut r hr (c k)).smul_left,
      (hsupp_ball k).1.trans (hballO k), (hsupp_ball k).2.trans (hballO k)⟩, ?_⟩
    intro a b'
    have him_smul : ∀ (f g : SchwartzSpace4),
        (inner ℂ (massShellRestriction m hm (lam • f))
          (massShellRestriction m hm (lam • g))).im =
        lam ^ 2 * (inner ℂ (massShellRestriction m hm f) (massShellRestriction m hm g)).im := by
      intro f g
      rw [massShellRestriction_smul, massShellRestriction_smul, inner_smul_left, inner_smul_right,
        Complex.conj_ofReal]
      simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
      ring
    cases a with
    | inl j =>
      cases b' with
      | inl k =>
        simp only [symplecticFormMatrix, Matrix.fromBlocks_apply₁₁, Matrix.zero_apply, mul_zero]
        by_cases hjk : j = k
        · subst hjk
          change (inner ℂ (massShellRestriction m hm (qTest j))
            (massShellRestriction m hm (qTest j))).im = 0
          rw [inner_self_eq_norm_sq_to_K]
          change ((‖massShellRestriction m hm (qTest j)‖ : ℂ) ^ 2).im = 0
          rw [← Complex.ofReal_pow, Complex.ofReal_im]
        · exact PauliJordan.im_massShell_inner_eq_zero_of_spacelike m hm (qTest j) (qTest k)
            fun z w hz hw => hspacelike j k hjk z (Or.inl hz) w (Or.inl hw)
      | inr k =>
        simp only [symplecticFormMatrix, Matrix.fromBlocks_apply₁₂, Matrix.one_apply]
        by_cases hjk : j = k
        · subst hjk
          simp only [↓reduceIte, mul_one]
          change (inner ℂ (massShellRestriction m hm (lam • u r hr (c j)))
            (massShellRestriction m hm (lam • ut r hr (c j)))).im = 1 / 2
          rw [him_smul, him_diag j]
          exact hlam
        · simp only [hjk, ↓reduceIte, mul_zero]
          exact PauliJordan.im_massShell_inner_eq_zero_of_spacelike m hm (qTest j) (pTest k)
            fun z w hz hw => hspacelike j k hjk z (Or.inl hz) w (Or.inr hw)
    | inr j =>
      cases b' with
      | inl k =>
        simp only [symplecticFormMatrix, Matrix.fromBlocks_apply₂₁, Matrix.neg_apply,
          Matrix.one_apply]
        by_cases hjk : j = k
        · subst hjk
          simp only [↓reduceIte, mul_neg, mul_one]
          change (inner ℂ (massShellRestriction m hm (lam • ut r hr (c j)))
            (massShellRestriction m hm (lam • u r hr (c j)))).im = -(1 / 2)
          rw [← inner_conj_symm, Complex.conj_im, him_smul, him_diag j]
          linarith [hlam]
        · simp only [hjk, ↓reduceIte, neg_zero, mul_zero]
          exact PauliJordan.im_massShell_inner_eq_zero_of_spacelike m hm (pTest j) (qTest k)
            fun z w hz hw => hspacelike j k hjk z (Or.inr hz) w (Or.inl hw)
      | inr k =>
        simp only [symplecticFormMatrix, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, mul_zero]
        by_cases hjk : j = k
        · subst hjk
          change (inner ℂ (massShellRestriction m hm (pTest j))
            (massShellRestriction m hm (pTest j))).im = 0
          rw [inner_self_eq_norm_sq_to_K]
          change ((‖massShellRestriction m hm (pTest j)‖ : ℂ) ^ 2).im = 0
          rw [← Complex.ofReal_pow, Complex.ofReal_im]
        · exact PauliJordan.im_massShell_inner_eq_zero_of_spacelike m hm (pTest j) (pTest k)
            fun z w hz hw => hspacelike j k hjk z (Or.inr hz) w (Or.inr hw)
  exact ⟨hcanon, hspacelike, fun ξ => modeWeylOp_mem_region m hm O qTest pTest
    (fun k => (hsupp_ball k).1.trans (hballO k))
    (fun k => (hsupp_ball k).2.trans (hballO k)) ξ⟩

private theorem doubleCone_fixedN_thermal_witness
    (b : ContDiffBump (0 : PauliJordan.Position))
    (φ : SchwartzSpace4)
    (u ut : ∀ (r : ℝ), 0 < r → PauliJordan.Position → SchwartzSpace4)
    (hφ : ∀ x, φ x = b x)
    (hu_app : ∀ (r : ℝ) (hr : 0 < r) (c x : PauliJordan.Position),
      u r hr c x = r⁻¹ ^ 3 * b (r⁻¹ • (x - c)))
    (hu_supp : ∀ (r : ℝ) (hr : 0 < r) (c : PauliJordan.Position),
      Function.support (u r hr c : PauliJordan.Position → ℝ) ⊆ Metric.ball c (r / 2))
    (hu_cs : ∀ (r : ℝ) (hr : 0 < r) (c : PauliJordan.Position),
      HasCompactSupport (u r hr c : PauliJordan.Position → ℝ))
    (hut : ∀ (r : ℝ) (hr : 0 < r) (c : PauliJordan.Position),
      ut r hr c = -(r • PauliJordan.coordinateDeriv 0 (u r hr c)))
    (m : ℝ) (hm : 0 < m) (x y : MinkowskiSpace)
    (hO : (openDoubleCone x y).Nonempty) (N : ℕ) (hN : 0 < N)
    (Iff Igg I0 : ℝ)
    (hIff : Iff = ∫ q : PauliJordan.Momentum,
      (if 0 < ‖q‖ then 1 / (2 * ‖q‖) else 0) *
        ‖FourierTransform.fourierInv (toComplexSchwartz φ) (WithLp.toLp 2 (fun i : Fin 4 =>
          Fin.cases (Real.sqrt (‖q‖ ^ 2 + 0 ^ 2)) (fun j => q j) i))‖ ^ 2)
    (hIgg : Igg = ∫ q : PauliJordan.Momentum,
      (2 * Real.pi ^ 2 * ‖q‖) *
        ‖FourierTransform.fourierInv (toComplexSchwartz φ) (WithLp.toLp 2 (fun i : Fin 4 =>
          Fin.cases (Real.sqrt (‖q‖ ^ 2 + 0 ^ 2)) (fun j => q j) i))‖ ^ 2)
    (hI0 : I0 = ∫ q : PauliJordan.Momentum,
      Real.pi *
        ‖FourierTransform.fourierInv (toComplexSchwartz φ) (WithLp.toLp 2 (fun i : Fin 4 =>
          Fin.cases (Real.sqrt (‖q‖ ^ 2 + 0 ^ 2)) (fun j => q j) i))‖ ^ 2)
    (hff : 0 < Iff) (hgg : 0 < Igg) (hi0_pos : 0 < I0) (hcs : I0 ^ 2 < Iff * Igg) :
    let A0 := Iff / (2 * I0)
    let B0 := Igg / (2 * I0)
    let ν0 := Real.sqrt ((Iff / (2 * I0)) * (Igg / (2 * I0)))
    let ν1 := (ν0 + 1 / 2) / 2
    let C := max A0 B0 + 1
    ∃ (qTest pTest : Fin N → SchwartzSpace4)
      (S : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ)
      (ρ : DensityOperatorOn (BoseFockSpace (EuclideanSpace ℂ (Fin N))))
      (e : HilbertBasis (Fin N → ℕ) ℂ (BoseFockSpace (EuclideanSpace ℂ (Fin N))))
      (p : (Fin N → ℕ) → ℝ)
      (ν : Fin N → ℝ),
      IsCanonicalModeFamily m hm (openDoubleCone x y) qTest pTest ∧
      PairwiseSpacelikeModeSupports qTest pTest ∧
      (∀ a b' : Fin N ⊕ Fin N,
        |vacuumCovarianceMatrix m hm qTest pTest a b'| ≤ C) ∧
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
      (∀ k : Fin N, ν1 ≤ ν k) ∧
      gaussianModeEntropy (vacuumCovarianceMatrix m hm qTest pTest) =
        ∑ k : Fin N, bosonicModeEntropy (ν k) ∧
      (∑' n : Fin N → ℕ, Real.negMulLog (p n)) =
        gaussianModeEntropy (vacuumCovarianceMatrix m hm qTest pTest) := by
  intro A0 B0 ν0 ν1 C
  have ⟨hA0, hB0, hν1_gt, hν1_lt, _⟩ :
      0 < A0 ∧ 0 < B0 ∧ 1 / 2 < ν1 ∧ ν1 < ν0 ∧ 0 ≤ C :=
    uvConstants_spec Iff Igg I0 hff hgg hi0_pos hcs
  obtain ⟨z0, hz0⟩ := hO
  let c0 : PauliJordan.Position := WithLp.toLp 2 z0
  have hO_pre : IsOpen (WithLp.ofLp ⁻¹' openDoubleCone x y : Set PauliJordan.Position) :=
    (openDoubleCone_isOpen x y).preimage
      (continuous_pi fun i => PiLp.continuous_apply 2 (fun _ : Fin 4 => ℝ) i)
  obtain ⟨R, hR, hballO⟩ := Metric.isOpen_iff.mp hO_pre c0 hz0
  let c : Fin N → PauliJordan.Position := fun k =>
    c0 + (((k.val : ℝ) * R) / (4 * (N : ℝ))) • EuclideanSpace.single (1 : Fin 4) (1 : ℝ)
  have hc0 : ∀ k : Fin N, c k 0 = c0 0 := fun k => by
    simp [c, PiLp.add_apply, PiLp.smul_apply, EuclideanSpace.single]
  have hc_dist : ∀ k : Fin N, dist (c k) c0 < R / 4 := fun k => by
    rw [dist_eq_norm]
    simp only [c, add_sub_cancel_left, norm_smul, norm_euclidean_single, abs_one, mul_one,
      Real.norm_of_nonneg (by positivity : 0 ≤ (k.val : ℝ) * R / (4 * (N : ℝ)))]
    have hk : (k.val : ℝ) < (N : ℝ) := Nat.cast_lt.mpr k.isLt
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have hc_sep : ∀ j k : Fin N, j ≠ k → R / (4 * (N : ℝ)) ≤ |c j 1 - c k 1| := by
    intro j k hjk
    have hdiff : c j 1 - c k 1 = ((j.val : ℝ) - (k.val : ℝ)) * (R / (4 * (N : ℝ))) := by
      simp [c, PiLp.add_apply, PiLp.smul_apply, EuclideanSpace.single]
      ring
    rw [hdiff, abs_mul, abs_of_pos (by positivity : 0 < R / (4 * (N : ℝ)))]
    have hge1 : (1 : ℝ) ≤ |(j.val : ℝ) - (k.val : ℝ)| := by
      have hne : j.val ≠ k.val := fun h => hjk (Fin.ext h)
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have h1 : (j.val : ℝ) + 1 ≤ (k.val : ℝ) := by exact_mod_cast hlt
        rw [abs_of_neg (by linarith)]; linarith
      · have h1 : (k.val : ℝ) + 1 ≤ (j.val : ℝ) := by exact_mod_cast hgt
        rw [abs_of_pos (by linarith)]; linarith
    exact le_mul_of_one_le_left (by positivity) hge1
  have hc_ne : ∀ j k : Fin N, j ≠ k → c j ≠ c k := fun j k hjk heq => by
    have hsep := hc_sep j k hjk
    rw [heq, sub_self, abs_zero] at hsep
    linarith [show (0 : ℝ) < R / (4 * (N : ℝ)) by positivity]
  let im0 : ℝ → ℝ := fun r =>
    if hr : 0 < r then
      (inner ℂ (massShellRestriction m hm (u r hr (c ⟨0, hN⟩)))
        (massShellRestriction m hm (ut r hr (c ⟨0, hN⟩)))).im
    else 0
  let lamFam : ℝ → ℝ := fun r => (Real.sqrt (2 * im0 r))⁻¹
  let Vfam : ℝ → Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ := fun r =>
    if hr : 0 < r then
      vacuumCovarianceMatrix m hm (fun k => lamFam r • u r hr (c k))
        (fun k => lamFam r • ut r hr (c k))
    else 0
  let Vlim : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ :=
    Matrix.fromBlocks (A0 • (1 : Matrix (Fin N) (Fin N) ℝ)) 0 0
      (B0 • (1 : Matrix (Fin N) (Fin N) ℝ))
  have him0_t : Tendsto im0 (𝓝[>] (0 : ℝ)) (𝓝 I0) := by
    rw [hI0]
    exact (uv_diagonal_limits b φ u ut hφ hu_app hut m hm (c ⟨0, hN⟩)).2.2.1
  have hV_tendsto : ∀ a b' : Fin N ⊕ Fin N,
      Tendsto (fun r => Vfam r a b') (𝓝[>] (0 : ℝ)) (𝓝 (Vlim a b')) :=
    uv_cov_family_tendsto b φ u ut hφ hu_app hut m hm N hN c (fun j k => by rw [hc0, hc0]) hc_ne
      Iff Igg I0 hi0_pos hIff hIgg hI0 lamFam (fun r hr => by simp only [lamFam, im0, dite_eq_left hr])
  obtain ⟨D0, hD0_symp, hD0_Vlim⟩ := exists_uvSqueezeMatrix A0 B0 hA0 hB0 N
  have hsum_t : ∀ {ι : Type} [DecidableEq ι] (s : Finset ι) (f : ι → ℝ → ℝ) (l : ι → ℝ),
      (∀ i ∈ s, Tendsto (f i) (𝓝[>] (0 : ℝ)) (𝓝 (l i))) →
      Tendsto (fun r => ∑ i ∈ s, f i r) (𝓝[>] (0 : ℝ)) (𝓝 (∑ i ∈ s, l i)) := by
    intro ι _ s f l
    refine Finset.induction_on s (fun _ => by simp) fun i s hi ih hf => ?_
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))
  have hW_tendsto : ∀ a b' : Fin N ⊕ Fin N,
      Tendsto (fun r => (D0ᵀ * Vfam r * D0) a b') (𝓝[>] (0 : ℝ))
        (𝓝 ((ν0 • (1 : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ)) a b')) := by
    intro a b'
    rw [← hD0_Vlim]
    simp only [Matrix.mul_apply]
    refine hsum_t Finset.univ _ _ fun i _ => ?_
    exact (hsum_t Finset.univ _ _ fun j _ =>
      tendsto_const_nhds.mul (hV_tendsto j i)).mul tendsto_const_nhds
  let ε : ℝ := (ν0 - ν1) / (2 * (N : ℝ))
  have hε : 0 < ε := div_pos (sub_pos.mpr hν1_lt) (by positivity)
  have hev_all : ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ),
      r < R / (16 * (N : ℝ)) ∧ 0 < im0 r ∧
      (∀ a b' : Fin N ⊕ Fin N, |Vfam r a b'| ≤ C) ∧
      (∀ a b' : Fin N ⊕ Fin N,
        |(D0ᵀ * Vfam r * D0) a b' -
          (ν0 • (1 : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ)) a b'| ≤ ε) := by
    have h1 : ∀ᶠ r in 𝓝[>] (0 : ℝ), r < R / (16 * (N : ℝ)) :=
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by positivity : 0 < R / (16 * (N : ℝ))))
    have h2 : ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < im0 r := him0_t.eventually (Ioi_mem_nhds hi0_pos)
    have h3 : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ a b' : Fin N ⊕ Fin N, |Vfam r a b'| ≤ C := by
      rw [eventually_all]; intro a; rw [eventually_all]; intro b'
      have hlim_lt : |Vlim a b'| < C := by
        dsimp only [C]
        cases a <;> cases b' <;> simp only [Vlim, Matrix.fromBlocks_apply₁₁,
          Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
          Matrix.zero_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
        · split_ifs
          · rw [mul_one, abs_of_pos hA0]; linarith [le_max_left A0 B0]
          · rw [mul_zero, abs_zero]; linarith [le_max_left A0 B0]
        · rw [abs_zero]; linarith [le_max_left A0 B0]
        · rw [abs_zero]; linarith [le_max_left A0 B0]
        · split_ifs
          · rw [mul_one, abs_of_pos hB0]; linarith [le_max_right A0 B0]
          · rw [mul_zero, abs_zero]; linarith [le_max_left A0 B0]
      exact ((hV_tendsto a b').abs.eventually (Iio_mem_nhds hlim_lt)).mono fun _ h => h.le
    have h4 : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ a b' : Fin N ⊕ Fin N,
        |(D0ᵀ * Vfam r * D0) a b' -
          (ν0 • (1 : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ)) a b'| ≤ ε := by
      rw [eventually_all]; intro a; rw [eventually_all]; intro b'
      have ht := ((hW_tendsto a b').sub
        (tendsto_const_nhds (x :=
          (ν0 • (1 : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ)) a b'))).abs
      rw [sub_self, abs_zero] at ht
      exact (ht.eventually (Iio_mem_nhds hε)).mono fun _ h => h.le
    filter_upwards [h1, h2, h3, h4] with r hr1 hr2 hr3 hr4
    exact ⟨hr1, hr2, hr3, hr4⟩
  obtain ⟨r, hr, hr_lt, him_pos, hC_bound, hW_close⟩ :
      ∃ r : ℝ, 0 < r ∧ r < R / (16 * (N : ℝ)) ∧ 0 < im0 r ∧
        (∀ a b' : Fin N ⊕ Fin N, |Vfam r a b'| ≤ C) ∧
        (∀ a b' : Fin N ⊕ Fin N,
          |(D0ᵀ * Vfam r * D0) a b' -
            (ν0 • (1 : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ)) a b'| ≤ ε) := by
    obtain ⟨s, hs, hsub_ev⟩ := (eventually_nhdsWithin_iff.mp hev_all).exists_mem
    obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhds_iff.mp hs
    have hmem : δ / 2 ∈ s := hsub (by
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_pos (by linarith)]
      linarith)
    exact ⟨δ / 2, by linarith, hsub_ev (δ / 2) hmem (Set.mem_Ioi.mpr (by linarith))⟩
  have him_pos' : 0 < (inner ℂ (massShellRestriction m hm (u r hr (c ⟨0, hN⟩)))
      (massShellRestriction m hm (ut r hr (c ⟨0, hN⟩)))).im := by
    simpa only [im0, dite_eq_left hr] using him_pos
  have hball_in_O : ∀ k : Fin N, Metric.ball (c k) r ⊆ WithLp.ofLp ⁻¹' openDoubleCone x y := by
    intro k z hz
    apply hballO
    rw [Metric.mem_ball] at hz ⊢
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    have h4r : r < R / 4 := by
      have : R / (16 * (N : ℝ)) ≤ R / 4 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
      linarith
    calc dist z c0 ≤ dist z (c k) + dist (c k) c0 := dist_triangle z (c k) c0
      _ < R / 4 + R / 4 := add_lt_add (lt_trans hz h4r) (hc_dist k)
      _ < R := by linarith
  have h4r_sep : ∀ j k : Fin N, j ≠ k → 4 * r ≤ |c j 1 - c k 1| := fun j k hjk => by
    have h1 : 4 * r < R / (4 * (N : ℝ)) := by
      have := mul_lt_mul_of_pos_left hr_lt (by norm_num : (0 : ℝ) < 4)
      have heq : 4 * (R / (16 * (N : ℝ))) = R / (4 * (N : ℝ)) := by ring
      linarith
    linarith [hc_sep j k hjk]
  let lam := lamFam r
  have hlam_eq : lam ^ 2 * (inner ℂ (massShellRestriction m hm (u r hr (c ⟨0, hN⟩)))
      (massShellRestriction m hm (ut r hr (c ⟨0, hN⟩)))).im = 1 / 2 := by
    simp only [lam, lamFam, im0, dite_eq_left hr]
    rw [inv_pow, Real.sq_sqrt (by linarith [him_pos'])]
    field_simp [him_pos'.ne']
  obtain ⟨hcanon, hspacelike, hmem⟩ := uv_mode_canonical_and_spacelike b φ u ut hφ hu_app hu_supp
    hu_cs hut m hm (openDoubleCone x y) N hN c r hr (fun j k => by rw [hc0, hc0])
    h4r_sep hball_in_O lam hlam_eq
  let qTest : Fin N → SchwartzSpace4 := fun k => lam • u r hr (c k)
  let pTest : Fin N → SchwartzSpace4 := fun k => lam • ut r hr (c k)
  have hV_eq : vacuumCovarianceMatrix m hm qTest pTest = Vfam r := by
    simp only [Vfam, dite_eq_left hr, qTest, pTest, lam]
  have hlow : ∀ z : Fin N ⊕ Fin N → ℝ,
      ν1 * (z ⬝ᵥ z) ≤ z ⬝ᵥ (D0ᵀ * vacuumCovarianceMatrix m hm qTest pTest * D0).mulVec z := by
    intro z
    rw [hV_eq]
    let E := D0ᵀ * Vfam r * D0 - ν0 • (1 : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ)
    have hsplit : z ⬝ᵥ (D0ᵀ * Vfam r * D0).mulVec z =
        ν0 * (z ⬝ᵥ z) + z ⬝ᵥ E.mulVec z := by
      have hde : D0ᵀ * Vfam r * D0 =
          ν0 • (1 : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ) + E := by dsimp only [E]; abel
      rw [hde, Matrix.add_mulVec, dotProduct_add, Matrix.smul_mulVec, Matrix.one_mulVec,
        dotProduct_smul, smul_eq_mul]
    have hcs_z : (∑ a : Fin N ⊕ Fin N, |z a|) ^ 2 ≤ (2 * (N : ℝ)) * (z ⬝ᵥ z) := by
      have h1 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin N ⊕ Fin N))
        (fun _ => (1 : ℝ)) (fun a => |z a|)
      simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_sum,
        Fintype.card_fin, nsmul_eq_mul, mul_one, sq_abs] at h1
      have hcard : ((N + N : ℕ) : ℝ) = 2 * (N : ℝ) := by push_cast; ring
      have hdot : (∑ a : Fin N ⊕ Fin N, z a ^ 2) = z ⬝ᵥ z := by simp only [dotProduct, sq]
      rw [hcard, hdot] at h1; exact h1
    have hE_abs : |z ⬝ᵥ E.mulVec z| ≤ (ν0 - ν1) * (z ⬝ᵥ z) := by
      calc |z ⬝ᵥ E.mulVec z|
          = |∑ a, ∑ b', z a * (E a b' * z b')| := by
              simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
        _ ≤ ∑ a, |∑ b', z a * (E a b' * z b')| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ a, ∑ b', |z a * (E a b' * z b')| :=
              Finset.sum_le_sum fun a _ => Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ a, ∑ b', ε * (|z a| * |z b'|) := by
              refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b' _ => ?_
              rw [abs_mul, abs_mul]
              calc |z a| * (|E a b'| * |z b'|) = |E a b'| * (|z a| * |z b'|) := by ring
                _ ≤ ε * (|z a| * |z b'|) := mul_le_mul_of_nonneg_right (hW_close a b') (by positivity)
        _ = ε * (∑ a, |z a|) ^ 2 := by simp_rw [sq, Finset.sum_mul, Finset.mul_sum]
        _ ≤ ε * ((2 * (N : ℝ)) * (z ⬝ᵥ z)) := mul_le_mul_of_nonneg_left hcs_z hε.le
        _ = (ν0 - ν1) * (z ⬝ᵥ z) := by
              dsimp only [ε]; field_simp [(Nat.cast_pos.mpr hN).ne']
    rw [hsplit]; linarith [(abs_le.mp hE_abs).1]
  obtain ⟨hV_pos, hν_lb⟩ := symplectic_eigenvalue_lower_bound
    (vacuumCovarianceMatrix m hm qTest pTest) D0 hD0_symp ν1
    (lt_trans (by norm_num : (0 : ℝ) < 1 / 2) hν1_gt) hlow
  obtain ⟨S, ν, _, hS_symp, hS_diag, hS_ent⟩ := williamson_diagonalization
    (vacuumCovarianceMatrix m hm qTest pTest) (vacuumCovarianceMatrix_transpose m hm qTest pTest)
    hV_pos
  have hν_ge : ∀ k : Fin N, ν1 ≤ ν k := hν_lb S ν hS_symp hS_diag
  obtain ⟨ρ, e, p, hp0, hp1, hρ_app, hρ_tr, hp_sum, hp_ent⟩ :=
    exists_thermal_density_state N ν fun k => lt_of_lt_of_le hν1_gt (hν_ge k)
  have htr_match : ∀ ξ : Fin N ⊕ Fin N → ℝ,
      operatorTrace (ρ.op * standardModeWeyl N ξ) =
        inner ℂ (vacuum (OneParticleSpace m hm))
          (modeWeylOp m hm qTest pTest (S.mulVec ξ) (vacuum (OneParticleSpace m hm))) := by
    intro ξ
    rw [hρ_tr ξ, vacuum_modeWeylOp_inner, mulVec_dotProduct_mulVec, hS_diag]
    congr 3
    simp only [dotProduct, Matrix.mulVec, Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁,
      Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
      Matrix.zero_apply, zero_mul, Finset.sum_const_zero, add_zero, zero_add,
      Matrix.diagonal_apply, ite_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => by ring
  exact ⟨qTest, pTest, S, ρ, e, p, ν, hcanon, hspacelike,
    fun a b' => hV_eq.symm ▸ hC_bound a b', hmem, hS_symp, hp0, hp1, hρ_app, htr_match, hp_sum,
    hν_ge, hS_ent, hp_ent.trans hS_ent.symm⟩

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
  obtain ⟨b, φ, u, ut, _, hφ, hu_app, hu_supp, hu_cs, hut⟩ := exists_uvTestFunctions
  let F := FourierTransform.fourierInv (toComplexSchwartz φ)
  let mv : PauliJordan.Momentum → PauliJordan.Position := fun q =>
    WithLp.toLp 2 (fun i : Fin 4 => Fin.cases (Real.sqrt (‖q‖ ^ 2 + 0 ^ 2)) (fun j => q j) i)
  let Iff : ℝ := ∫ q : PauliJordan.Momentum,
    (if 0 < ‖q‖ then 1 / (2 * ‖q‖) else 0) * ‖F (mv q)‖ ^ 2
  let Igg : ℝ := ∫ q : PauliJordan.Momentum, (2 * Real.pi ^ 2 * ‖q‖) * ‖F (mv q)‖ ^ 2
  let I0 : ℝ := ∫ q : PauliJordan.Momentum, Real.pi * ‖F (mv q)‖ ^ 2
  let A0 := Iff / (2 * I0)
  let B0 := Igg / (2 * I0)
  let ν0 := Real.sqrt (A0 * B0)
  let ν1 := (ν0 + 1 / 2) / 2
  let C := max A0 B0 + 1
  have ⟨hff, hgg, hi0, hcs⟩ : 0 < Iff ∧ 0 < Igg ∧ 0 < I0 ∧ I0 ^ 2 < Iff * Igg :=
    uvLimits_pos_and_strict_cs b φ hφ
  have ⟨_, _, hν1_gt, _, hC_nn⟩ : 0 < A0 ∧ 0 < B0 ∧ 1 / 2 < ν1 ∧ ν1 < ν0 ∧ 0 ≤ C :=
    uvConstants_spec Iff Igg I0 hff hgg hi0 hcs
  refine ⟨C, hC_nn, fun B => ?_⟩
  have hS1_pos : 0 < bosonicModeEntropy ν1 := bosonicModeEntropy_pos_of_gt hν1_gt
  let N : ℕ := Nat.floor (max 0 B / bosonicModeEntropy ν1) + 1
  have hN : 0 < N := Nat.succ_pos _
  obtain ⟨qTest, pTest, S, ρ, e, p, ν, hcanon, hsp, hC, hmem, hS, hp0, hp1, hρ, htr, hsum, hν_ge,
    hSent, hp_ent⟩ := doubleCone_fixedN_thermal_witness b φ u ut hφ hu_app hu_supp hu_cs hut
      m hm x y hO N hN Iff Igg I0 rfl rfl rfl hff hgg hi0 hcs
  have hgtB : B < gaussianModeEntropy (vacuumCovarianceMatrix m hm qTest pTest) := by
    rw [hSent]
    have hge : (N : ℝ) * bosonicModeEntropy ν1 ≤ ∑ k : Fin N, bosonicModeEntropy (ν k) := by
      calc (N : ℝ) * bosonicModeEntropy ν1
          = ∑ _ : Fin N, bosonicModeEntropy ν1 := by
              simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ k : Fin N, bosonicModeEntropy (ν k) :=
              Finset.sum_le_sum fun k _ => bosonicModeEntropy_mono (hν_ge k)
    have hNgt : max 0 B / bosonicModeEntropy ν1 < (N : ℝ) := by
      dsimp only [N]
      push_cast
      exact Nat.lt_floor_add_one _
    have hmul := (div_lt_iff₀ hS1_pos).mp hNgt
    linarith [le_max_right (0 : ℝ) B]
  exact ⟨N, qTest, pTest, S, ρ, e, p, hN, hcanon, hsp, hC, hmem, hS, hp0, hp1, hρ, htr, hsum,
    hp_ent, hgtB⟩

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
  obtain ⟨b, φ, u, ut, _, hφ, hu_app, hu_supp, hu_cs, hut⟩ := exists_uvTestFunctions
  let F := FourierTransform.fourierInv (toComplexSchwartz φ)
  let mv : PauliJordan.Momentum → PauliJordan.Position := fun q =>
    WithLp.toLp 2 (fun i : Fin 4 => Fin.cases (Real.sqrt (‖q‖ ^ 2 + 0 ^ 2)) (fun j => q j) i)
  let Iff : ℝ := ∫ q : PauliJordan.Momentum,
    (if 0 < ‖q‖ then 1 / (2 * ‖q‖) else 0) * ‖F (mv q)‖ ^ 2
  let Igg : ℝ := ∫ q : PauliJordan.Momentum, (2 * Real.pi ^ 2 * ‖q‖) * ‖F (mv q)‖ ^ 2
  let I0 : ℝ := ∫ q : PauliJordan.Momentum, Real.pi * ‖F (mv q)‖ ^ 2
  let A0 := Iff / (2 * I0)
  let B0 := Igg / (2 * I0)
  let ν0 := Real.sqrt (A0 * B0)
  let ν1 := (ν0 + 1 / 2) / 2
  have ⟨hff, hgg, hi0, hcs⟩ : 0 < Iff ∧ 0 < Igg ∧ 0 < I0 ∧ I0 ^ 2 < Iff * Igg :=
    uvLimits_pos_and_strict_cs b φ hφ
  have ⟨_, _, hν1_gt, _, _⟩ :
      0 < A0 ∧ 0 < B0 ∧ 1 / 2 < ν1 ∧ ν1 < ν0 ∧ 0 ≤ max A0 B0 + 1 :=
    uvConstants_spec Iff Igg I0 hff hgg hi0 hcs
  obtain ⟨qTest, pTest, S, ρ, e, p, νv, hcanon, _, _, hmem, hS, hp0, hp1, hρ, htr, _, hν_ge,
    hSent, hp_ent⟩ := doubleCone_fixedN_thermal_witness b φ u ut hφ hu_app hu_supp hu_cs hut
      1 one_pos ![-1, 0, 0, 0] ![1, 0, 0, 0] ⟨0, zero_mem_unitOpenDoubleCone⟩ 1 Nat.one_pos
      Iff Igg I0 rfl rfl rfl hff hgg hi0 hcs
  have hν_gt : (1 / 2 : ℝ) < νv 0 := lt_of_lt_of_le hν1_gt (hν_ge 0)
  have hSent1 : gaussianModeEntropy (vacuumCovarianceMatrix 1 one_pos qTest pTest) =
      bosonicModeEntropy (νv 0) := by
    simpa only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton] using hSent
  refine ⟨zero_mem_unitOpenDoubleCone,
    ⟨qTest, pTest, S, ρ, e, p, νv 0, hcanon, hmem, hS, hp0, hp1, hρ, htr, hν_gt,
      bosonicModeEntropy_pos_of_gt hν_gt, hSent1, hp_ent.trans hSent1⟩,
    ⟨bosonicModeEntropy_of_le (1 / 2) le_rfl, gaussianModeEntropy_pureModeCovariance⟩,
    gaussianModeEntropy_le_of_entry_bound⟩

assert_pure_kernel doubleCone_vacuum_finiteMode_entropy_unbounded
assert_pure_kernel doubleCone_mode_entropy_witness_and_controls

assert_statement_coupled doubleCone_vacuum_finiteMode_entropy_unbounded
  [openDoubleCone, IsCanonicalModeFamily, PairwiseSpacelikeModeSupports,
   vacuumCovarianceMatrix, modeWeylOp, regionAlgebra, regionVN,
   symplecticFormMatrix, standardModeWeyl, gaussianModeEntropy]
assert_statement_coupled doubleCone_mode_entropy_witness_and_controls
  [unitOpenDoubleCone, IsCanonicalModeFamily, modeWeylOp, regionAlgebra, regionVN,
   symplecticFormMatrix, standardModeWeyl, bosonicModeEntropy,
   gaussianModeEntropy, pureModeCovariance]

end

end PhysProof.Physics.QFT.FreeField.DoubleConeUnboundedModeEntropy
