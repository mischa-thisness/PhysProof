/-
Copyright (c) 2026 PhysProof Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhysProof.Foundations.QuantumDarwinism.FiniteQuantumPOVMOrthogonalization

/- @dashboard
id: finite_quantum_pgm_decoding
label: Actual finite Pretty Good Measurement decoding
phase: 6
difficulty: very-hard
blocks:
blockedBy: finite_quantum_povm_orthogonalization
desc: Singular-safe Pretty Good Measurement bounds readout error directly by the Holevo deficit.
relevance: Removes externally supplied POVMs from finite quantum record orthogonalization.
ref: Hausladen and Wootters (1994); Barnum and Knill (2002); Holevo–Gram square-root identity
integrity: 100
findings: 0
contagion: 0
---
The Pretty Good Measurement is constructed on arbitrary finite ensembles, including singular
mean states, noncommuting records, and zero-prior labels, with the kernel complement assigned
to an explicit default outcome. Its exact weighted success equals the squared Frobenius mass
of the diagonal label blocks of the Gram state's square root, yielding a direct Holevo-deficit
decoding inequality and an enlarged-space cq orthogonalization bound without any supplied POVM.
Original opaque Quantum Darwinism interfaces and axioms remain unchanged.
-/

/-!
# Singular-safe Pretty Good Measurement and Holevo-deficit decoding

Given any finite ensemble `(p, ρ)` with mean state `ρbar = ensembleMean p ρ`, the
Moore–Penrose inverse square root `invSqrt ρbar.M` constructs a normalized label POVM
`pgmPOVM p ρ` even when `ρbar` is singular or `p` has zero weights.

## Main results
* `invSqrt_nonneg`, `invSqrt_conj_self`: spectral inverse square root properties on PSD matrices.
* `gramState_sqrt_eq`: exact identity `(gramState p ρ).M.sqrt.mat = (Kᴴ * R * K)ᵀ` via
  uniqueness of the positive square root.
* `pgm_weightedSuccess_eq_gramSqrt_blocks`: exact weighted success equals the sum of squared
  Frobenius norms of the diagonal label blocks of `(gramState p ρ).M.sqrt`.
* `pgm_error_le_holevoDeficit`:
  `1 - weightedSuccess p ρ (pgmPOVM p ρ) ≤ Hₛ p - holevoInformation p ρ`.
* `holevo_pair_trace_bound`: division-free pairwise trace-distance separation bounded by the
  Holevo deficit.
* `pgm_orthogonalRecord_cq_distance`: enlarged-space cq orthogonalization distance bounded by
  `Real.sqrt (Hₛ p - holevoInformation p ρ)` without any externally supplied POVM.
* `pgm_perfect_iff_holevo_saturation`: `pgmPOVM` achieves success `1` iff Holevo information
  saturates the pointer entropy `Hₛ p`.

## Controls
* `pgm_blockRecord_control`: mixed singular orthogonal records (`weightedSuccess = 1`).
* `pgm_inactiveRecords_control`: singular/zero-prior ensemble with overlapping inactive record.
* `orientation_pgm_control`: noncommuting exact-rational pure qubit ensemble (`orientationRecords`)
  with exact `weightedSuccess = 9/10`, exact `holevoInformation = Real.binEntropy (1/5)`, and
  strictly nontrivial bound `Real.sqrt (3 * (Hₛ - holevoInformation)) < 1`.
-/

set_option autoImplicit false
noncomputable section
open scoped BigOperators RealInnerProductSpace Matrix ComplexOrder MatrixOrder Kronecker

namespace PhysProof.QuantumDarwinism.FiniteQuantumPGMDecoding
open HermitianMat
open FiniteQuantumPOVMOrthogonalization FiniteQuantumPOVMDecoding FiniteQuantumPOVMInformation
open FiniteQuantumHolevoSaturation FiniteQuantumPerfectRecords FiniteQuantumRecordDiscrimination
open SpectrumBroadcastQuantumApproximation SpectrumBroadcastQuantumCriterion
open SpectrumBroadcastPointerDephasing SpectrumBroadcastInformationLoss
open FiniteQuantumProjectiveDiscord
open FiniteQuantumRecordNondisturbance (cqState)
open SpectrumBroadcastDiagonalCriterion (fairWeights fairWeights_apply)

variable {ι d : Type*} [Fintype ι] [DecidableEq ι] [Fintype d] [DecidableEq d]

/-- Spectral Moore–Penrose inverse square root, mapping zero eigenvalues to zero. -/
def invSqrt (A : HermitianMat d ℂ) : HermitianMat d ℂ :=
  A.cfc (fun x => if x = 0 then 0 else (Real.sqrt x)⁻¹)

theorem invSqrt_nonneg (A : HermitianMat d ℂ) (hA : 0 ≤ A) : 0 ≤ invSqrt A :=
  cfc_nonneg_of_nonneg hA fun x _ => by
    split_ifs
    · exact le_rfl
    · positivity

theorem invSqrt_conj_self (A : HermitianMat d ℂ) (hA : 0 ≤ A) :
    A.conj (invSqrt A).mat = A.supportProj := by
  have h : (A.cfc id).conj (A.cfc (fun x => if x = 0 then 0 else (Real.sqrt x)⁻¹)).mat =
      A.cfc (id * (fun x => if x = 0 then 0 else (Real.sqrt x)⁻¹) ^ 2) :=
    cfc_conj A id (fun x => if x = 0 then 0 else (Real.sqrt x)⁻¹)
  rw [cfc_id] at h
  rw [invSqrt, h, supportProj_eq_cfc]
  apply cfc_congr_of_nonneg hA
  intro x hx
  simp only [Pi.mul_apply, Pi.pow_apply, id_eq]
  by_cases hx0 : x = 0
  · simp [hx0]
  · simp only [hx0, ite_false]
    rw [inv_pow, Real.sq_sqrt hx, mul_inv_cancel₀ hx0]

theorem ensembleMean_HermitianMat (p : ProbDistribution ι) (ρ : ι → MState d) :
    (ensembleMean p ρ).M = ∑ i, (p i : ℝ) • (ρ i).M := by
  apply HermitianMat.ext
  rw [HermitianMat.mat_finset_sum]
  ext x y
  rw [MState.mat_M, ensembleMean_apply, Matrix.sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  change (p i : ℂ) * (ρ i).m x y = (p i : ℝ) • (ρ i).m x y
  simp [Complex.real_smul]

/-- Singular-safe Pretty Good Measurement (square-root measurement) for an arbitrary finite
ensemble, assigning the kernel complement of the mean state to an explicit default outcome. -/
def pgmPOVM (p : ProbDistribution ι) (ρ : ι → MState d) : POVM ι d where
  mats i :=
    let ρbar := ensembleMean p ρ
    let R := invSqrt ρbar.M
    let i0 := Classical.choice p.nonempty
    (p i : ℝ) • ((ρ i).M.conj R.mat) + if i = i0 then 1 - ρbar.M.supportProj else 0
  nonneg i := by
    apply add_nonneg
    · exact smul_nonneg (p i).2.1 (HermitianMat.conj_nonneg _ (ρ i).nonneg)
    · split_ifs
      · exact sub_nonneg.mpr (supportProjection_effect _).2
      · exact le_rfl
  normalized := by
    let ρbar := ensembleMean p ρ
    let R := invSqrt ρbar.M
    let i0 := Classical.choice p.nonempty
    change ∑ i : ι, ((p i : ℝ) • ((ρ i).M.conj R.mat) +
      if i = i0 then 1 - ρbar.M.supportProj else 0) = 1
    rw [Finset.sum_add_distrib]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    have hsum : ∑ i : ι, (p i : ℝ) • ((ρ i).M.conj R.mat) = ρbar.M.conj R.mat := by
      calc
        ∑ i : ι, (p i : ℝ) • ((ρ i).M.conj R.mat)
            = ∑ i : ι, (HermitianMat.conjLinear ℝ R.mat) ((p i : ℝ) • (ρ i).M) := by
              apply Finset.sum_congr rfl
              intro i _
              rw [map_smul, HermitianMat.conjLinear_apply]
        _ = (HermitianMat.conjLinear ℝ R.mat) (∑ i : ι, (p i : ℝ) • (ρ i).M) := by
              rw [← map_sum]
        _ = ρbar.M.conj R.mat := by
              rw [← ensembleMean_HermitianMat p ρ, HermitianMat.conjLinear_apply]
    rw [hsum, invSqrt_conj_self ρbar.M ρbar.nonneg, add_sub_cancel]

/-- The kernel-complement completion term carries zero weighted expectation on every state. -/
theorem pgm_complement_inner_zero (p : ProbDistribution ι) (ρ : ι → MState d) (i : ι) :
    (p i : ℝ) * ⟪1 - (ensembleMean p ρ).M.supportProj, (ρ i).M⟫ = 0 := by
  let ρbar := ensembleMean p ρ
  let C : HermitianMat d ℂ := 1 - ρbar.M.supportProj
  have hC : 0 ≤ C := sub_nonneg.mpr (supportProjection_effect _).2
  have hsum : ∑ j : ι, (p j : ℝ) * ⟪C, (ρ j).M⟫ = 0 := by
    calc
      ∑ j : ι, (p j : ℝ) * ⟪C, (ρ j).M⟫
          = ∑ j : ι, ⟪C, (p j : ℝ) • (ρ j).M⟫ := by
            apply Finset.sum_congr rfl
            intro j _
            exact (HermitianMat.inner_smul_right C (ρ j).M (p j : ℝ)).symm
      _ = ⟪C, ∑ j : ι, (p j : ℝ) • (ρ j).M⟫ := by
            change ∑ j : ι, (HermitianMat.innerₗ C) ((p j : ℝ) • (ρ j).M) =
              (HermitianMat.innerₗ C) (∑ j : ι, (p j : ℝ) • (ρ j).M)
            exact (map_sum (HermitianMat.innerₗ C) _ _).symm
      _ = ⟪C, ρbar.M⟫ := by
            rw [← ensembleMean_HermitianMat p ρ]
      _ = ⟪ρbar.M, 1 - ρbar.M.supportProj⟫ := HermitianMat.inner_comm C ρbar.M
      _ = 0 := by
            rw [HermitianMat.inner_sub_left, inner_one, inner_supportProj_self, sub_self]
  exact (Finset.sum_eq_zero_iff_of_nonneg (fun j _ =>
    mul_nonneg (p j).2.1 (HermitianMat.inner_ge_zero hC (ρ j).nonneg))).mp
    hsum i (Finset.mem_univ i)

theorem pgm_weightedSuccess_eq_sum_conj (p : ProbDistribution ι) (ρ : ι → MState d) :
    weightedSuccess p ρ (pgmPOVM p ρ) =
      ∑ i, (p i : ℝ) ^ 2 * ⟪(ρ i).M.conj (invSqrt (ensembleMean p ρ).M).mat, (ρ i).M⟫ := by
  let ρbar := ensembleMean p ρ
  let R := invSqrt ρbar.M
  let i0 := Classical.choice p.nonempty
  unfold weightedSuccess
  apply Finset.sum_congr rfl
  intro i _
  change (p i : ℝ) * ⟪(p i : ℝ) • ((ρ i).M.conj R.mat) +
    (if i = i0 then 1 - ρbar.M.supportProj else 0), (ρ i).M⟫ = _
  rw [HermitianMat.inner_add_left, HermitianMat.inner_smul_left, mul_add]
  have hcomp : (p i : ℝ) * ⟪if i = i0 then 1 - ρbar.M.supportProj else 0, (ρ i).M⟫ = 0 := by
    split_ifs
    · exact pgm_complement_inner_zero p ρ i
    · simp
  rw [hcomp, add_zero]
  ring

/-- A complex matrix whose Gram product `Q * Qᴴ` vanishes is identically zero. -/
theorem matrix_eq_zero_of_mul_conjTranspose_eq_zero {m n : Type*} [Fintype n]
    (Q : Matrix m n ℂ) (hQ : Q * Qᴴ = 0) : Q = 0 := by
  ext x z
  have hdiag : (Q * Qᴴ) x x = 0 := by rw [hQ]; rfl
  have hre := congrArg Complex.re hdiag
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.zero_re, Complex.re_sum] at hre
  have hterm (y : n) : (Q x y * star (Q x y)).re = ‖Q x y‖ ^ 2 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  simp_rw [hterm] at hre
  have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun y _ => sq_nonneg ‖Q x y‖)).mp
    hre z (Finset.mem_univ z)
  exact norm_eq_zero.mp (eq_zero_of_pow_eq_zero hz)

/-- The support projector of the mean state fixes the ensemble purification amplitude matrix. -/
theorem supportProj_mul_ensemblePurification_ketMatrix
    (p : ProbDistribution ι) (ρ : ι → MState d) :
    (ensembleMean p ρ).M.supportProj.mat * ketMatrix (ensemblePurification p ρ) =
      ketMatrix (ensemblePurification p ρ) := by
  let ρbar := ensembleMean p ρ
  let P := ρbar.M.supportProj
  let K := ketMatrix (ensemblePurification p ρ)
  have hKK : K * Kᴴ = ρbar.m := by
    rw [← pure_traceRight_matrix, ensemblePurification_marginal]
  have hQ0 : ((1 - P.mat) * K) * ((1 - P.mat) * K)ᴴ = 0 := by
    have h1P : (1 - P.mat)ᴴ = 1 - P.mat := by
      simp [Matrix.conjTranspose_sub, P.H.eq]
    have hPρ : P.mat * ρbar.m = ρbar.m := supportProjection_mul_self ρbar.M
    calc
      ((1 - P.mat) * K) * ((1 - P.mat) * K)ᴴ
          = (1 - P.mat) * (K * Kᴴ) * (1 - P.mat)ᴴ := by
            rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
      _ = ((1 - P.mat) * ρbar.m) * (1 - P.mat) := by rw [hKK, h1P]
      _ = 0 := by
            rw [sub_mul, one_mul, hPρ, sub_self, Matrix.zero_mul]
  have hQ := matrix_eq_zero_of_mul_conjTranspose_eq_zero ((1 - P.mat) * K) hQ0
  rw [Matrix.sub_mul, Matrix.one_mul, sub_eq_zero] at hQ
  exact hQ.symm

/-- Exact Gram square-root identity: `(gramState p ρ).M.sqrt.mat = (Kᴴ * R * K)ᵀ`. -/
theorem gramState_sqrt_eq (p : ProbDistribution ι) (ρ : ι → MState d) :
    (gramState p ρ).M.sqrt.mat =
      ((ketMatrix (ensemblePurification p ρ))ᴴ * (invSqrt (ensembleMean p ρ).M).mat *
        ketMatrix (ensemblePurification p ρ)).transpose := by
  let ρbar := ensembleMean p ρ
  let P := ρbar.M.supportProj
  let R := invSqrt ρbar.M
  let K := ketMatrix (ensemblePurification p ρ)
  let S : Matrix (ι × d) (ι × d) ℂ := (Kᴴ * R.mat * K).transpose
  have hKK : K * Kᴴ = ρbar.m := by
    rw [← pure_traceRight_matrix, ensemblePurification_marginal]
  have hPK : P.mat * K = K := supportProj_mul_ensemblePurification_ketMatrix p ρ
  have hRρR : R.mat * ρbar.m * R.mat = P.mat := by
    have h := congrArg HermitianMat.mat (invSqrt_conj_self ρbar.M ρbar.nonneg)
    have hR : R.matᴴ = R.mat := R.H.eq
    change R.mat * ρbar.m * R.matᴴ = P.mat at h
    rwa [hR] at h
  have hSS : S * S = (gramState p ρ).m := by
    change (Kᴴ * R.mat * K).transpose * (Kᴴ * R.mat * K).transpose = _
    rw [← Matrix.transpose_mul]
    have hmid : (Kᴴ * R.mat * K) * (Kᴴ * R.mat * K) = Kᴴ * K := by
      calc
        (Kᴴ * R.mat * K) * (Kᴴ * R.mat * K)
            = Kᴴ * (R.mat * (K * Kᴴ) * R.mat) * K := by simp only [Matrix.mul_assoc]
        _ = Kᴴ * (P.mat * K) := by rw [hKK, hRρR]; simp only [Matrix.mul_assoc]
        _ = Kᴴ * K := by rw [hPK]
    rw [hmid]
    exact (pure_traceLeft_matrix (ensemblePurification p ρ)).symm
  have hS_psd : S.PosSemidef := by
    let M : Matrix d (ι × d) ℂ := R.sqrt.mat * K
    let N : Matrix d (ι × d) ℂ := M.map (starRingEnd ℂ)
    have hMM : Mᴴ * M = Kᴴ * R.mat * K := by
      dsimp only [M]
      rw [Matrix.conjTranspose_mul, R.sqrt.H.eq]
      calc
        Kᴴ * R.sqrt.mat * (R.sqrt.mat * K)
            = Kᴴ * (R.sqrt.mat * R.sqrt.mat) * K := by simp only [Matrix.mul_assoc]
        _ = Kᴴ * R.mat * K := by rw [HermitianMat.sqrt_sq (invSqrt_nonneg ρbar.M ρbar.nonneg)]
    have hSN : S = Nᴴ * N := by
      change (Kᴴ * R.mat * K).transpose = Nᴴ * N
      rw [← hMM]
      ext a b
      simp only [Matrix.transpose_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
        N, Matrix.map_apply, Complex.star_def, starRingEnd_self_apply]
      apply Finset.sum_congr rfl
      intro x _
      exact mul_comm _ _
    rw [hSN]
    exact Matrix.posSemidef_conjTranspose_mul_self N
  have h1 : CFC.sqrt (gramState p ρ).m = S :=
    CFC.sqrt_unique hSS (Matrix.nonneg_iff_posSemidef.mpr hS_psd)
  have h2 : CFC.sqrt (gramState p ρ).m = (gramState p ρ).M.sqrt.mat :=
    CFC.sqrt_unique (HermitianMat.sqrt_sq (gramState p ρ).nonneg)
      (Matrix.nonneg_iff_posSemidef.mpr
        (HermitianMat.zero_le_iff.mp (HermitianMat.sqrt_nonneg (gramState p ρ).M)))
  exact h2.symm.trans h1

/-- Exact PGM weighted success equals the total squared Frobenius norm of the diagonal label
blocks of the square root of the complementary Gram state. -/
theorem pgm_weightedSuccess_eq_gramSqrt_blocks (p : ProbDistribution ι) (ρ : ι → MState d) :
    weightedSuccess p ρ (pgmPOVM p ρ) =
      ∑ i, ∑ k, ∑ l, ‖(gramState p ρ).M.sqrt.mat (i, k) (i, l)‖ ^ 2 := by
  let ρbar := ensembleMean p ρ
  let R := invSqrt ρbar.M
  let K := ketMatrix (ensemblePurification p ρ)
  rw [pgm_weightedSuccess_eq_sum_conj]
  apply Finset.sum_congr rfl
  intro i _
  let Ki : Matrix d d ℂ := fun x k => K x (i, k)
  let Bi : Matrix d d ℂ := Kiᴴ * R.mat * Ki
  have hKi : Ki * Kiᴴ = (p i : ℂ) • (ρ i).m := by
    ext x y
    rw [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul]
    change (∑ k : d, ((Real.sqrt (p i : ℝ) : ℂ) * (ρ i).purify (x, k)) *
      (starRingEnd ℂ) ((Real.sqrt (p i : ℝ) : ℂ) * (ρ i).purify (y, k))) = _
    simp_rw [weighted_outer, ← Finset.mul_sum, purify_row_pair]
  have hBiH : Biᴴ = Bi := by
    dsimp only [Bi]
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, R.H.eq,
      Matrix.mul_assoc]
  have hblock (k l : d) : (gramState p ρ).M.sqrt.mat (i, k) (i, l) = Bi l k := by
    rw [gramState_sqrt_eq]
    rfl
  have hnorm : ∑ k, ∑ l, ‖(gramState p ρ).M.sqrt.mat (i, k) (i, l)‖ ^ 2 =
      (Biᴴ * Bi).trace.re := by
    simp_rw [hblock]
    rw [Finset.sum_comm]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Complex.re_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro l _
    apply Finset.sum_congr rfl
    intro k _
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  have htr : (Biᴴ * Bi).trace =
      ((p i : ℂ) ^ 2) * (((ρ i).M.conj R.mat).mat * (ρ i).m).trace := by
    rw [hBiH]
    dsimp only [Bi]
    calc
      ((Kiᴴ * R.mat * Ki) * (Kiᴴ * R.mat * Ki)).trace
          = (Kiᴴ * (R.mat * (Ki * Kiᴴ) * R.mat * Ki)).trace := by
            simp only [Matrix.mul_assoc]
      _ = ((R.mat * (Ki * Kiᴴ) * R.mat * Ki) * Kiᴴ).trace :=
            Matrix.trace_mul_comm _ _
      _ = ((R.mat * (Ki * Kiᴴ) * R.mat) * (Ki * Kiᴴ)).trace := by
            simp only [Matrix.mul_assoc]
      _ = ((R.mat * ((p i : ℂ) • (ρ i).m) * R.mat) * ((p i : ℂ) • (ρ i).m)).trace := by
            rw [hKi]
      _ = ((p i : ℂ) ^ 2) * (((ρ i).M.conj R.mat).mat * (ρ i).m).trace := by
            simp only [HermitianMat.conj_apply_mat, R.H.eq, MState.mat_M,
              Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
            ring
  rw [hnorm, htr, HermitianMat.inner_eq_re_trace]
  change (p i : ℝ) ^ 2 * (((ρ i).M.conj R.mat).mat * (ρ i).m).trace.re =
    ((p i : ℂ) ^ 2 * (((ρ i).M.conj R.mat).mat * (ρ i).m).trace).re
  rw [← Complex.ofReal_pow, Complex.re_ofReal_mul]

/-- Quantum Holevo-deficit decoding inequality: the Pretty Good Measurement error is bounded
directly by the missing Holevo information `Hₛ p - holevoInformation p ρ` in natural logs. -/
theorem pgm_error_le_holevoDeficit (p : ProbDistribution ι) (ρ : ι → MState d) :
    1 - weightedSuccess p ρ (pgmPOVM p ρ) ≤ Hₛ p - holevoInformation p ρ := by
  let G := gramState p ρ
  let D := MState.ofClassical (spectralPrior p ρ)
  let c : ℝ := ⟪G.M.sqrt, D.M.sqrt⟫
  have hDsqrt : D.M.sqrt =
      HermitianMat.diagonal ℂ (fun z => Real.sqrt (spectralPrior p ρ z : ℝ)) := by
    change (HermitianMat.diagonal ℂ (fun z => (spectralPrior p ρ z : ℝ))).cfc Real.sqrt = _
    rw [HermitianMat.cfc_diagonal]
    rfl
  have hc_eq : c = ∑ z : ι × d, (G.M.sqrt.mat z z).re * Real.sqrt (spectralPrior p ρ z : ℝ) := by
    dsimp only [c]
    rw [inner_eq_re_trace, hDsqrt]
    change (G.M.sqrt.mat * (HermitianMat.diagonal ℂ
      (fun z => Real.sqrt (spectralPrior p ρ z : ℝ))).mat).trace.re = _
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, HermitianMat.diagonal_mat,
      Matrix.diagonal_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
      Complex.re_sum]
    apply Finset.sum_congr rfl
    intro z _
    simp [Complex.mul_re]
  have hcs : c ^ 2 ≤
      (∑ z : ι × d, (G.M.sqrt.mat z z).re ^ 2) *
      (∑ z : ι × d, Real.sqrt (spectralPrior p ρ z : ℝ) ^ 2) := by
    rw [hc_eq]
    exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun z => (G.M.sqrt.mat z z).re) (fun z => Real.sqrt (spectralPrior p ρ z : ℝ))
  have hprior : ∑ z : ι × d, Real.sqrt (spectralPrior p ρ z : ℝ) ^ 2 = 1 := by
    simp_rw [Real.sq_sqrt Prob.zero_le_coe]
    exact (spectralPrior p ρ).normalized
  have hdiag_norm (z : ι × d) : (G.M.sqrt.mat z z).re ^ 2 = ‖G.M.sqrt.mat z z‖ ^ 2 := by
    have him : (G.M.sqrt.mat z z).im = 0 := G.M.sqrt.complex_im_eq_zero z
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, him, mul_zero, add_zero, sq]
  have hcs_le : c ^ 2 ≤ weightedSuccess p ρ (pgmPOVM p ρ) := by
    rw [hprior, mul_one] at hcs
    simp_rw [hdiag_norm] at hcs
    rw [Fintype.sum_prod_type] at hcs
    rw [pgm_weightedSuccess_eq_gramSqrt_blocks]
    exact hcs.trans (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun k _ =>
      Finset.single_le_sum (fun l _ => sq_nonneg ‖G.M.sqrt.mat (i, k) (i, l)‖) (Finset.mem_univ k))
  have hhell : ‖G.M.sqrt - D.M.sqrt‖ ^ 2 = 2 * (1 - c) := by
    rw [norm_sub_sq_real, norm_sqrt_state G, norm_sqrt_state D]
    change 1 - 2 * c + 1 = 2 * (1 - c)
    ring
  have hrel := sqrt_distance_le_relative_inner G D
    (diagonal_kernel_le G (spectralPrior p ρ) (gramState_diagonal p ρ))
  rw [diagonal_relative_inner G (spectralPrior p ρ) (gramState_diagonal p ρ),
    spectralPrior_entropy, gramState_entropy, hhell] at hrel
  have hquad : 0 ≤ (1 - c) ^ 2 := sq_nonneg (1 - c)
  unfold holevoInformation
  linarith

/-- Division-free pairwise trace-distance separation bounded by the ensemble Holevo deficit. -/
theorem holevo_pair_trace_bound (p : ProbDistribution ι) (ρ : ι → MState d)
    (i j : ι) (hij : i ≠ j) :
    min (p i : ℝ) (p j : ℝ) * (1 - TrDistance (ρ i) (ρ j)) ≤
      Hₛ p - holevoInformation p ρ := by
  let Γ := pgmPOVM p ρ
  let a := fun k => 1 - (Γ.measure (ρ k) k : ℝ)
  have ha : ∀ k, 0 ≤ a k := fun k => sub_nonneg.mpr (Γ.measure (ρ k) k).2.2
  have hp : 0 ≤ min (p i : ℝ) (p j : ℝ) := le_min (p i).2.1 (p j).2.1
  have hpair := mul_le_mul_of_nonneg_left (pair_trace_defect_le_errors ρ Γ i j hij) hp
  have hi := mul_le_mul_of_nonneg_right (min_le_left (p i : ℝ) (p j : ℝ)) (ha i)
  have hj := mul_le_mul_of_nonneg_right (min_le_right (p i : ℝ) (p j : ℝ)) (ha j)
  have hsum := Finset.sum_le_univ_sum_of_nonneg (s := {i, j})
    (f := fun k => (p k : ℝ) * a k) (fun k => mul_nonneg (p k).2.1 (ha k))
  rw [Finset.sum_pair hij, ← weightedError_eq_sum] at hsum
  have he := pgm_error_le_holevoDeficit p ρ
  change 1 - weightedSuccess p ρ Γ ≤ _ at he
  change min (p i : ℝ) (p j : ℝ) * (1 - TrDistance (ρ i) (ρ j)) ≤
    min (p i : ℝ) (p j : ℝ) * (a i + a j) at hpair
  nlinarith

/-- Weighted gentle orthogonalization bound for the canonical PGM dilation. -/
theorem pgm_orthogonalRecord_weighted_distance (p : ProbDistribution ι) (ρ : ι → MState d) :
    ∑ i, (p i : ℝ) * TrDistance (povmEmbedded (pgmPOVM p ρ) (ρ i))
      (orthogonalRecord (pgmPOVM p ρ) ρ i) ≤ Real.sqrt (Hₛ p - holevoInformation p ρ) :=
  (orthogonalRecord_weighted_distance p ρ (pgmPOVM p ρ)).trans
    (Real.sqrt_le_sqrt (pgm_error_le_holevoDeficit p ρ))

/-- Full enlarged-space cq orthogonalization bound using only the canonical PGM, with no
externally supplied measurement. -/
theorem pgm_orthogonalRecord_cq_distance (p : ProbDistribution ι) (ρ : ι → MState d) :
    TrDistance (cqState p (fun i => povmEmbedded (pgmPOVM p ρ) (ρ i)))
      (cqState p (orthogonalRecord (pgmPOVM p ρ) ρ)) ≤
        Real.sqrt (Hₛ p - holevoInformation p ρ) :=
  (traceDistance_cq_le p _ _).trans (pgm_orthogonalRecord_weighted_distance p ρ)

/-- The canonical Pretty Good Measurement achieves perfect decoding iff Holevo information
saturates the pointer entropy. -/
theorem pgm_perfect_iff_holevo_saturation (p : ProbDistribution ι) (ρ : ι → MState d) :
    weightedSuccess p ρ (pgmPOVM p ρ) = 1 ↔ holevoInformation p ρ = Hₛ p := by
  constructor
  · intro h
    rw [← cq_mutualInfo_eq_holevo]
    exact (cq_saturation_iff_perfect_readout p ρ).mpr ⟨pgmPOVM p ρ, h⟩
  · intro h
    have hb := pgm_error_le_holevoDeficit p ρ
    have hn := (weightedError_bounds p ρ (pgmPOVM p ρ)).1
    linarith

/-! ### Concrete non-vacuous controls -/

/-- Exact mixed orthogonal control: `pgmPOVM` attains success `1` and exact enlarged cq equality
on three genuinely mixed, singular records. -/
theorem pgm_blockRecord_control :
    weightedSuccess (ProbDistribution.uniform : ProbDistribution (Fin 3)) blockRecord
      (pgmPOVM ProbDistribution.uniform blockRecord) = 1 ∧
    holevoInformation (ProbDistribution.uniform : ProbDistribution (Fin 3)) blockRecord =
      Hₛ (ProbDistribution.uniform : ProbDistribution (Fin 3)) ∧
    (∀ i, (blockRecord i).m * (blockRecord i).m ≠ (blockRecord i).m) ∧
    cqState (ProbDistribution.uniform : ProbDistribution (Fin 3))
      (fun i => povmEmbedded (pgmPOVM ProbDistribution.uniform blockRecord) (blockRecord i)) =
      cqState ProbDistribution.uniform
        (orthogonalRecord (pgmPOVM ProbDistribution.uniform blockRecord) blockRecord) := by
  have hχ : holevoInformation (ProbDistribution.uniform : ProbDistribution (Fin 3)) blockRecord =
      Hₛ (ProbDistribution.uniform : ProbDistribution (Fin 3)) := by
    rw [← cq_mutualInfo_eq_holevo]
    exact (cq_mutualInfo_eq_pointerEntropy_iff _ _).mpr fun i j hij _ _ =>
      blockRecord_orthogonal i j hij
  have hw : weightedSuccess (ProbDistribution.uniform : ProbDistribution (Fin 3)) blockRecord
      (pgmPOVM ProbDistribution.uniform blockRecord) = 1 :=
    (pgm_perfect_iff_holevo_saturation _ _).mpr hχ
  exact ⟨hw, hχ, blockRecord_mixed, zeroError_cq _ _ _ hw⟩

/-- Singular/zero-prior control: an overlapping inactive record does not spoil exact PGM
decoding or enlarged-space orthogonalization. -/
theorem pgm_inactiveRecords_control :
    inactivePrior 2 = 0 ∧
    (inactiveRecords 0).m * (inactiveRecords 2).m ≠ 0 ∧
    weightedSuccess inactivePrior inactiveRecords (pgmPOVM inactivePrior inactiveRecords) = 1 ∧
    holevoInformation inactivePrior inactiveRecords = Hₛ inactivePrior ∧
    cqState inactivePrior
      (fun i => povmEmbedded (pgmPOVM inactivePrior inactiveRecords) (inactiveRecords i)) =
      cqState inactivePrior
        (orthogonalRecord (pgmPOVM inactivePrior inactiveRecords) inactiveRecords) := by
  have hχ : holevoInformation inactivePrior inactiveRecords = Hₛ inactivePrior := by
    rw [← cq_mutualInfo_eq_holevo]
    exact inactive_saturation_control.1
  have hw : weightedSuccess inactivePrior inactiveRecords
      (pgmPOVM inactivePrior inactiveRecords) = 1 :=
    (pgm_perfect_iff_holevo_saturation _ _).mpr hχ
  exact ⟨inactive_saturation_control.2.1, inactive_saturation_control.2.2,
    hw, hχ, zeroError_cq _ _ _ hw⟩

/-- Explicit unitary diagonalizing the mean state of `orientationRecords`. -/
def orientationMeanUnitary : Matrix.unitaryGroup (Fin 2) ℂ :=
  ⟨((Real.sqrt 5 : ℂ)⁻¹) • !![(2 : ℂ), -1; 1, 2], by
    have hs : (Real.sqrt 5 : ℂ)⁻¹ * (Real.sqrt 5 : ℂ)⁻¹ = (5 : ℂ)⁻¹ := by
      rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
      norm_num
    constructor
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply,
          Complex.conj_ofReal, map_ofNat]
      · linear_combination 5 * hs
      · ring
      · ring
      · linear_combination 5 * hs
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply,
          Complex.conj_ofReal, map_ofNat]
      · linear_combination 5 * hs
      · ring
      · ring
      · linear_combination 5 * hs⟩

theorem orientationRecords_matrix :
    (orientationRecords 0).m = !![(1 : ℂ), 0; 0, 0] ∧
    (orientationRecords 1).m = !![(9 / 25 : ℂ), 12 / 25; 12 / 25, 16 / 25] := by
  constructor
  · ext i j
    simp only [orientationRecords, Matrix.cons_val_zero, basisRecord,
      SpectrumBroadcastIndependenceBoundary.classical_apply]
    fin_cases i <;> fin_cases j <;> norm_num [ProbDistribution.constant]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [orientationRecords, MState.pure_apply, coherentPointerKet, Ket.apply, map_ofNat]

theorem orientation_mean_matrix :
    (ensembleMean fairWeights orientationRecords).m =
      !![(17 / 25 : ℂ), 6 / 25; 6 / 25, 8 / 25] := by
  ext i j
  rw [ensembleMean_apply]
  simp only [Fin.sum_univ_two, orientationRecords_matrix.1, orientationRecords_matrix.2]
  have hf (k : Fin 2) : (fairWeights k : ℂ) = 1 / 2 := by
    rw [fairWeights_apply]; norm_num
  fin_cases i <;> fin_cases j <;> norm_num [hf]

theorem orientation_mean_diag :
    ensembleMean fairWeights orientationRecords =
      (MState.ofClassical (ProbDistribution.coin ⟨4 / 5, by constructor <;> norm_num⟩)).U_conj
        orientationMeanUnitary := by
  have hs : (Real.sqrt 5 : ℂ)⁻¹ * (Real.sqrt 5 : ℂ)⁻¹ = (5 : ℂ)⁻¹ := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
    norm_num
  apply MState.ext_m
  rw [orientation_mean_matrix]
  change _ = orientationMeanUnitary.val *
    (HermitianMat.diagonal ℂ (fun i : Fin 2 =>
      (ProbDistribution.coin ⟨4 / 5, by constructor <;> norm_num⟩ i : ℝ))).mat *
    orientationMeanUnitary.val.conjTranspose
  rw [HermitianMat.diagonal_mat]
  ext i j
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, Matrix.conjTranspose_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;>
    simp [orientationMeanUnitary, ProbDistribution.coin, Complex.conj_ofReal, map_ofNat]
  · linear_combination -(17 / 5 : ℂ) * hs
  · linear_combination -(6 / 5 : ℂ) * hs
  · linear_combination -(6 / 5 : ℂ) * hs
  · linear_combination -(8 / 5 : ℂ) * hs

theorem orientation_invSqrt_matrix :
    (invSqrt (ensembleMean fairWeights orientationRecords).M).mat =
      ((2 * Real.sqrt 5 : ℂ)⁻¹) • !![(6 : ℂ), -2; -2, 9] := by
  let D : HermitianMat (Fin 2) ℂ :=
    HermitianMat.diagonal ℂ (fun i : Fin 2 =>
      (ProbDistribution.coin ⟨4 / 5, by constructor <;> norm_num⟩ i : ℝ))
  have hM : (ensembleMean fairWeights orientationRecords).M = D.conj orientationMeanUnitary.val :=
    congrArg MState.M orientation_mean_diag
  have hcfc : invSqrt (ensembleMean fairWeights orientationRecords).M =
      (invSqrt D).conj orientationMeanUnitary.val := by
    rw [invSqrt, invSqrt, hM, HermitianMat.cfc_conj_unitary]
  have hD : invSqrt D =
      HermitianMat.diagonal ℂ ![(Real.sqrt (4 / 5))⁻¹, (Real.sqrt (1 / 5))⁻¹] := by
    rw [invSqrt, HermitianMat.cfc_diagonal]
    congr 1
    funext i
    fin_cases i <;> norm_num [ProbDistribution.coin]
  have hs0 : (Real.sqrt 5 : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 5)).ne'
  rw [hcfc, hD]
  change orientationMeanUnitary.val *
    (HermitianMat.diagonal ℂ ![(Real.sqrt (4 / 5))⁻¹, (Real.sqrt (1 / 5))⁻¹]).mat *
    orientationMeanUnitary.val.conjTranspose = _
  rw [HermitianMat.diagonal_mat]
  ext i j
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, Matrix.conjTranspose_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;>
    simp [orientationMeanUnitary, Complex.conj_ofReal] <;>
    field_simp [hs0] <;> norm_num

/-- Noncommuting exact-rational control on `orientationRecords`: PGM achieves exact success `9/10`,
exact Holevo information `Real.binEntropy (1/5)`, strictly positive deficit, and a strictly
nontrivial three-fragment-scale bound `Real.sqrt (3 * (Hₛ - holevoInformation)) < 1`. -/
theorem orientation_pgm_control :
    (orientationRecords 0).m * (orientationRecords 1).m ≠
      (orientationRecords 1).m * (orientationRecords 0).m ∧
    weightedSuccess fairWeights orientationRecords (pgmPOVM fairWeights orientationRecords) =
      9 / 10 ∧
    holevoInformation fairWeights orientationRecords = Real.binEntropy (1 / 5) ∧
    0 < Hₛ fairWeights - holevoInformation fairWeights orientationRecords ∧
    Real.sqrt (3 * (Hₛ fairWeights - holevoInformation fairWeights orientationRecords)) < 1 ∧
    TrDistance
      (cqState fairWeights (fun i =>
        povmEmbedded (pgmPOVM fairWeights orientationRecords) (orientationRecords i)))
      (cqState fairWeights (orthogonalRecord (pgmPOVM fairWeights orientationRecords)
        orientationRecords)) ≤
      Real.sqrt (Hₛ fairWeights - holevoInformation fairWeights orientationRecords) := by
  have hnc : (orientationRecords 0).m * (orientationRecords 1).m ≠
      (orientationRecords 1).m * (orientationRecords 0).m := by
    intro h
    have he := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 1) h
    rw [orientationRecords_matrix.1, orientationRecords_matrix.2] at he
    norm_num [Matrix.mul_apply, Fin.sum_univ_two] at he
  have hsucc : weightedSuccess fairWeights orientationRecords
      (pgmPOVM fairWeights orientationRecords) = 9 / 10 := by
    have hs5 : (Real.sqrt 5 : ℂ)⁻¹ * (Real.sqrt 5 : ℂ)⁻¹ = (5 : ℂ)⁻¹ := by
      rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
      norm_num
    have h0 : ⟪(orientationRecords 0).M.conj
        (invSqrt (ensembleMean fairWeights orientationRecords).M).mat,
        (orientationRecords 0).M⟫ = 9 / 5 := by
      rw [HermitianMat.inner_eq_re_trace]
      change ((invSqrt (ensembleMean fairWeights orientationRecords).M).mat *
        (orientationRecords 0).m *
        (invSqrt (ensembleMean fairWeights orientationRecords).M).mat.conjTranspose *
        (orientationRecords 0).m).trace.re = 9 / 5
      rw [HermitianMat.conjTranspose_mat, orientation_invSqrt_matrix, orientationRecords_matrix.1]
      have htr : (((2 * Real.sqrt 5 : ℂ)⁻¹ • !![(6 : ℂ), -2; -2, 9]) *
          !![(1 : ℂ), 0; 0, 0] *
          ((2 * Real.sqrt 5 : ℂ)⁻¹ • !![(6 : ℂ), -2; -2, 9]) *
          !![(1 : ℂ), 0; 0, 0]).trace = 9 / 5 := by
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_two,
          Matrix.smul_apply, smul_eq_mul, Matrix.of_apply, Matrix.cons_val',
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_inv]
        linear_combination 9 * hs5
      rw [htr]
      norm_num
    have h1 : ⟪(orientationRecords 1).M.conj
        (invSqrt (ensembleMean fairWeights orientationRecords).M).mat,
        (orientationRecords 1).M⟫ = 9 / 5 := by
      rw [HermitianMat.inner_eq_re_trace]
      change ((invSqrt (ensembleMean fairWeights orientationRecords).M).mat *
        (orientationRecords 1).m *
        (invSqrt (ensembleMean fairWeights orientationRecords).M).mat.conjTranspose *
        (orientationRecords 1).m).trace.re = 9 / 5
      rw [HermitianMat.conjTranspose_mat, orientation_invSqrt_matrix, orientationRecords_matrix.2]
      have htr : (((2 * Real.sqrt 5 : ℂ)⁻¹ • !![(6 : ℂ), -2; -2, 9]) *
          !![(9 / 25 : ℂ), 12 / 25; 12 / 25, 16 / 25] *
          ((2 * Real.sqrt 5 : ℂ)⁻¹ • !![(6 : ℂ), -2; -2, 9]) *
          !![(9 / 25 : ℂ), 12 / 25; 12 / 25, 16 / 25]).trace = 9 / 5 := by
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_two,
          Matrix.smul_apply, smul_eq_mul, Matrix.of_apply, Matrix.cons_val',
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_inv]
        linear_combination 9 * hs5
      rw [htr]
      norm_num
    rw [pgm_weightedSuccess_eq_sum_conj, Fin.sum_univ_two, fairWeights_apply, fairWeights_apply,
      h0, h1]
    norm_num
  have hχ : holevoInformation fairWeights orientationRecords = Real.binEntropy (1 / 5) := by
    rw [holevoInformation]
    simp only [orientation_records_entropy, mul_zero, Finset.sum_const_zero, sub_zero]
    rw [orientation_mean_diag]
    simp only [Sᵥₙ, MState.U_conj_spectrum_eq]
    change Sᵥₙ (MState.ofClassical (ProbDistribution.coin ⟨4 / 5, by constructor <;> norm_num⟩)) = _
    rw [Sᵥₙ_ofClassical, Hₛ_coin]
    change Real.binEntropy (4 / 5 : ℝ) = Real.binEntropy (1 / 5 : ℝ)
    rw [show (4 / 5 : ℝ) = 1 - 1 / 5 by norm_num, Real.binEntropy_one_sub]
  have hH : Hₛ fairWeights = Real.log 2 := by
    simp [fairWeights, Hₛ_uniform]
  have hpos : 0 < Hₛ fairWeights - holevoInformation fairWeights orientationRecords := by
    have hb := pgm_error_le_holevoDeficit fairWeights orientationRecords
    rw [hsucc] at hb
    linarith
  have hlt :
      Real.sqrt (3 * (Hₛ fairWeights - holevoInformation fairWeights orientationRecords)) < 1 := by
    rw [hH, hχ]
    have hbin : Real.binEntropy (1 / 5 : ℝ) = Real.log 5 - (8 / 5 : ℝ) * Real.log 2 := by
      have h15 : Real.log ((1 / 5 : ℝ)⁻¹) = Real.log 5 := by
        norm_num
      have h45 : Real.log ((4 / 5 : ℝ)⁻¹) = Real.log 5 - 2 * Real.log 2 := by
        rw [show (4 / 5 : ℝ)⁻¹ = 5 / 4 by norm_num, Real.log_div (by norm_num) (by norm_num),
          show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
        norm_num
      rw [Real.binEntropy, show (1 : ℝ) - 1 / 5 = 4 / 5 by norm_num, h15, h45]
      ring
    have hpow : 34 * Real.log (2 : ℝ) < 15 * Real.log (5 : ℝ) := by
      have hlog := Real.log_lt_log (by norm_num : (0 : ℝ) < (2 : ℝ) ^ 34)
        (by norm_num : (2 : ℝ) ^ 34 < (5 : ℝ) ^ 15)
      rw [Real.log_pow, Real.log_pow] at hlog
      norm_num at hlog
      exact hlog
    have hlog2 : Real.log (2 : ℝ) < 1 := by
      have h := Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 2) (by norm_num)
      linarith
    have h3lt : 3 * (Real.log 2 - Real.binEntropy (1 / 5 : ℝ)) < 1 := by
      rw [hbin]
      linarith
    exact (Real.sqrt_lt' (by norm_num : (0 : ℝ) < 1)).mpr (by simpa using h3lt)
  exact ⟨hnc, hsucc, hχ, hpos, hlt,
    pgm_orthogonalRecord_cq_distance fairWeights orientationRecords⟩

#check invSqrt
#check pgmPOVM
#check pgm_weightedSuccess_eq_gramSqrt_blocks
#check pgm_error_le_holevoDeficit
#check holevo_pair_trace_bound
#check pgm_orthogonalRecord_cq_distance
#check pgm_perfect_iff_holevo_saturation

assert_pure_kernel invSqrt
assert_pure_kernel invSqrt_nonneg
assert_pure_kernel invSqrt_conj_self
assert_pure_kernel ensembleMean_HermitianMat
assert_pure_kernel pgmPOVM
assert_pure_kernel pgm_complement_inner_zero
assert_pure_kernel pgm_weightedSuccess_eq_sum_conj
assert_pure_kernel matrix_eq_zero_of_mul_conjTranspose_eq_zero
assert_pure_kernel supportProj_mul_ensemblePurification_ketMatrix
assert_pure_kernel gramState_sqrt_eq
assert_pure_kernel pgm_weightedSuccess_eq_gramSqrt_blocks
assert_pure_kernel pgm_error_le_holevoDeficit
assert_pure_kernel holevo_pair_trace_bound
assert_pure_kernel pgm_orthogonalRecord_weighted_distance
assert_pure_kernel pgm_orthogonalRecord_cq_distance
assert_pure_kernel pgm_perfect_iff_holevo_saturation
assert_pure_kernel pgm_blockRecord_control
assert_pure_kernel pgm_inactiveRecords_control
assert_pure_kernel orientationMeanUnitary
assert_pure_kernel orientationRecords_matrix
assert_pure_kernel orientation_mean_matrix
assert_pure_kernel orientation_mean_diag
assert_pure_kernel orientation_invSqrt_matrix
assert_pure_kernel orientation_pgm_control

#print axioms invSqrt_conj_self
#print axioms pgmPOVM
#print axioms gramState_sqrt_eq
#print axioms pgm_weightedSuccess_eq_gramSqrt_blocks
#print axioms pgm_error_le_holevoDeficit
#print axioms holevo_pair_trace_bound
#print axioms pgm_orthogonalRecord_cq_distance
#print axioms pgm_perfect_iff_holevo_saturation
#print axioms pgm_blockRecord_control
#print axioms pgm_inactiveRecords_control
#print axioms orientation_pgm_control

end PhysProof.QuantumDarwinism.FiniteQuantumPGMDecoding
