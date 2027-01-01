import PhysProof.Physics.Quantum.GaussianOscillatorDecay

/-! 1D Harmonic Lattice Area Law — Uniform N- and |A|-independent area law for the Williamson symplectic entropy of finite 1D gapped local harmonic lattices (no Fock-state bridge, d >= 2, or interacting/continuum QFT omitted). -/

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

private lemma log_one_add_le_sqrt {x : ℝ} (hx : 0 ≤ x) :
    Real.log (1 + x) ≤ Real.sqrt x := by
  set u : ℝ := Real.sqrt x
  have hu : 0 ≤ u := Real.sqrt_nonneg x
  have hsq : u ^ 2 = x := Real.sq_sqrt hx
  have hexp : ∑ i ∈ Finset.range 4, u ^ i / (i.factorial : ℝ) ≤ Real.exp u :=
    Real.sum_le_exp_of_nonneg hu 4
  have hsum4 : ∑ i ∈ Finset.range 4, u ^ i / (i.factorial : ℝ) =
      1 + u + u ^ 2 / 2 + u ^ 3 / 6 := by
    simp [Finset.sum_range_succ, Nat.factorial]
  rw [hsum4] at hexp
  have hdiff : (1 + u + u ^ 2 / 2 + u ^ 3 / 6) - (1 + u ^ 2) =
      u * ((u - 3 / 2) ^ 2 + 15 / 4) / 6 := by ring
  have hpoly : 1 + u ^ 2 ≤ 1 + u + u ^ 2 / 2 + u ^ 3 / 6 := by
    have hnn : 0 ≤ u * ((u - 3 / 2) ^ 2 + 15 / 4) / 6 := by positivity
    linarith
  have hle : 1 + x ≤ Real.exp u := by linarith
  have hlog := Real.log_le_log (by linarith : (0 : ℝ) < 1 + x) hle
  simpa [Real.log_exp] using hlog

private lemma log_le_bosonicModeEntropy {ν : ℝ} (hν : (1 / 2 : ℝ) ≤ ν) :
    Real.log (ν + 1 / 2) ≤ bosonicModeEntropy ν := by
  set t : ℝ := ν - 1 / 2 with ht_def
  have ht : 0 ≤ t := by linarith
  have hplus : ν + 1 / 2 = t + 1 := by linarith
  have hminus : ν - 1 / 2 = t := rfl
  unfold bosonicModeEntropy
  rw [hplus, hminus]
  rcases eq_or_lt_of_le ht with ht0 | htp
  · rw [← ht0]; simp
  · have hmono : Real.log t ≤ Real.log (t + 1) := Real.log_le_log htp (by linarith)
    have : 0 ≤ t * (Real.log (t + 1) - Real.log t) := mul_nonneg ht (sub_nonneg.mpr hmono)
    linarith

private lemma bosonicModeEntropy_eq_zero_iff {ν : ℝ} (hν : (1 / 2 : ℝ) ≤ ν) :
    bosonicModeEntropy ν = 0 ↔ ν = 1 / 2 := by
  have hlog := log_le_bosonicModeEntropy hν
  constructor
  · intro hz
    have hle : Real.log (ν + 1 / 2) ≤ Real.log 1 := by
      rw [Real.log_one]; linarith
    have hle1 : ν + 1 / 2 ≤ 1 :=
      (Real.log_le_log_iff (by linarith) zero_lt_one).mp hle
    linarith
  · intro heq
    rw [heq]
    unfold bosonicModeEntropy
    norm_num

private lemma bosonicModeEntropy_bounds {ν s : ℝ} (hν : (1 / 2 : ℝ) ≤ ν) (hs : 0 ≤ s)
    (hsq : s ^ 2 = ν ^ 2 - 1 / 4) :
    0 ≤ bosonicModeEntropy ν ∧
    Real.log (ν + 1 / 2) ≤ bosonicModeEntropy ν ∧
    bosonicModeEntropy ν ≤ 2 * s := by
  set t : ℝ := ν - 1 / 2 with ht_def
  have ht : 0 ≤ t := by linarith
  have hplus : ν + 1 / 2 = t + 1 := by linarith
  have hminus : ν - 1 / 2 = t := rfl
  have hsq_sub : ν ^ 2 - 1 / 4 = t * (t + 1) := by rw [ht_def]; ring
  have hlog : Real.log (ν + 1 / 2) ≤ bosonicModeEntropy ν := log_le_bosonicModeEntropy hν
  have hnn : 0 ≤ bosonicModeEntropy ν := (Real.log_nonneg (by linarith)).trans hlog
  have hs_eq : s = Real.sqrt (t * (t + 1)) := by
    rw [← hsq_sub, ← hsq, Real.sqrt_sq hs]
  have hupper : bosonicModeEntropy ν ≤ 2 * s := by
    rw [hs_eq]
    unfold bosonicModeEntropy
    rw [hplus, hminus]
    rcases eq_or_lt_of_le ht with ht0 | htp
    · rw [← ht0]; simp
    · have hdiv : Real.log (t + 1) - Real.log t = Real.log (1 + t⁻¹) := by
        rw [← Real.log_div (by linarith : t + 1 ≠ 0) htp.ne']
        congr 1
        field_simp [htp.ne']
      have hdecomp : (t + 1) * Real.log (t + 1) - t * Real.log t =
          Real.log (1 + t) + t * Real.log (1 + t⁻¹) := by
        rw [← hdiv, add_comm (1 : ℝ) t]
        ring
      rw [hdecomp]
      have h1 : Real.log (1 + t) ≤ Real.sqrt t := log_one_add_le_sqrt ht
      have h2 : Real.log (1 + t⁻¹) ≤ Real.sqrt t⁻¹ :=
        log_one_add_le_sqrt (inv_nonneg.mpr ht)
      have htsqrt : t * Real.sqrt t⁻¹ = Real.sqrt t := by
        rw [Real.sqrt_inv]
        have hs' : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr htp).ne'
        have hmul : Real.sqrt t * Real.sqrt t = t := Real.mul_self_sqrt ht
        calc t * (Real.sqrt t)⁻¹ = (Real.sqrt t * Real.sqrt t) * (Real.sqrt t)⁻¹ := by rw [hmul]
          _ = Real.sqrt t := by field_simp [hs']
      have h3 : t * Real.log (1 + t⁻¹) ≤ Real.sqrt t := by
        calc t * Real.log (1 + t⁻¹) ≤ t * Real.sqrt t⁻¹ := mul_le_mul_of_nonneg_left h2 ht
          _ = Real.sqrt t := htsqrt
      have h4 : Real.sqrt t ≤ Real.sqrt (t * (t + 1)) :=
        Real.sqrt_le_sqrt (by nlinarith)
      linarith
  exact ⟨hnn, hlog, hupper⟩

private lemma isHermitian_transpose_eq {ι : Type u}
    {A : Matrix ι ι ℝ} (hA : A.IsHermitian) : Aᵀ = A := by
  simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hA

private lemma cfc_isHermitian_real {ι : Type u} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (f : ℝ → ℝ) : (cfc f A).IsHermitian :=
  (cfc_predicate f A : IsSelfAdjoint (cfc f A)).isHermitian

private lemma cfc_mul_cfc_real {ι : Type u} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (f g : ℝ → ℝ) :
    cfc f A * cfc g A = cfc (fun t => f t * g t) A :=
  (cfc_mul f g A (A.finite_real_spectrum.continuousOn f)
    (A.finite_real_spectrum.continuousOn g)).symm

private lemma cfc_eq_smul_one_of_const {ι : Type u} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.IsHermitian) {f : ℝ → ℝ} {c : ℝ}
    (hf : ∀ k : ι, f (hA.eigenvalues k) = c) :
    cfc f A = c • (1 : Matrix ι ι ℝ) := by
  have hcongr : cfc f A = cfc (fun _ : ℝ => c) A := by
    refine cfc_congr fun t ht => ?_
    obtain ⟨k, rfl⟩ := hA.spectrum_real_eq_range_eigenvalues ▸ ht
    exact hf k
  rw [hcongr, cfc_const c A hA.isSelfAdjoint, Algebra.algebraMap_eq_smul_one]

private lemma cfc_real_eq_mul_diagonal_mul_transpose {ι : Type u} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.IsHermitian) (f : ℝ → ℝ) :
    cfc f A =
      (hA.eigenvectorUnitary : Matrix ι ι ℝ) *
        Matrix.diagonal (fun k => f (hA.eigenvalues k)) *
        (hA.eigenvectorUnitary : Matrix ι ι ℝ)ᵀ := by
  rw [hA.cfc_eq f, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply]
  simp only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
  rfl

private lemma dotProduct_mulVec_eq_transpose {m n : Type*} [Fintype m] [Fintype n]
    (M : Matrix m n ℝ) (v : m → ℝ) (w : n → ℝ) :
    v ⬝ᵥ (M *ᵥ w) = (Mᵀ *ᵥ v) ⬝ᵥ w := by
  simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

private lemma dotProduct_mulVec_cfc_eq {ι : Type u} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.IsHermitian) (f : ℝ → ℝ) (v : ι → ℝ) :
    v ⬝ᵥ (cfc f A *ᵥ v) =
      ∑ k : ι, f (hA.eigenvalues k) *
        (((hA.eigenvectorUnitary : Matrix ι ι ℝ)ᵀ *ᵥ v) k) ^ 2 := by
  set U : Matrix ι ι ℝ := (hA.eigenvectorUnitary : Matrix ι ι ℝ)
  rw [cfc_real_eq_mul_diagonal_mul_transpose hA f]
  have h1 : v ⬝ᵥ ((U * Matrix.diagonal (fun k => f (hA.eigenvalues k)) * Uᵀ) *ᵥ v) =
      (Uᵀ *ᵥ v) ⬝ᵥ (Matrix.diagonal (fun k => f (hA.eigenvalues k)) *ᵥ (Uᵀ *ᵥ v)) := by
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      dotProduct_mulVec_eq_transpose]
  rw [h1]
  simp only [dotProduct, Matrix.mulVec_diagonal]
  refine Finset.sum_congr rfl fun k _ => by ring

private lemma sum_sq_eigenvectorUnitary_transpose_mulVec {ι : Type u} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.IsHermitian) (v : ι → ℝ) :
    ∑ k : ι, (((hA.eigenvectorUnitary : Matrix ι ι ℝ)ᵀ *ᵥ v) k) ^ 2 = v ⬝ᵥ v := by
  have h := dotProduct_mulVec_cfc_eq hA (fun _ => (1 : ℝ)) v
  have h1 : cfc (fun _ : ℝ => (1 : ℝ)) A = 1 := by
    simpa using cfc_eq_smul_one_of_const hA (f := fun _ => (1 : ℝ)) (c := 1) (fun _ => rfl)
  rw [h1, Matrix.one_mulVec] at h
  simpa using h.symm

private lemma dotProduct_mulVec_cfc_bounds {ι : Type u} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.IsHermitian) {f : ℝ → ℝ} {lo hi : ℝ}
    (hlo : ∀ k : ι, lo ≤ f (hA.eigenvalues k))
    (hhi : ∀ k : ι, f (hA.eigenvalues k) ≤ hi) (v : ι → ℝ) :
    lo * (v ⬝ᵥ v) ≤ v ⬝ᵥ (cfc f A *ᵥ v) ∧ v ⬝ᵥ (cfc f A *ᵥ v) ≤ hi * (v ⬝ᵥ v) := by
  rw [dotProduct_mulVec_cfc_eq hA f v, ← sum_sq_eigenvectorUnitary_transpose_mulVec hA v,
    Finset.mul_sum, Finset.mul_sum]
  constructor
  · exact Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_right (hlo k) (sq_nonneg _)
  · exact Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_right (hhi k) (sq_nonneg _)

private lemma dotProduct_mulVec_bounds {ι : Type u} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.IsHermitian) {lo hi : ℝ}
    (hlo : ∀ k : ι, lo ≤ hA.eigenvalues k)
    (hhi : ∀ k : ι, hA.eigenvalues k ≤ hi) (v : ι → ℝ) :
    lo * (v ⬝ᵥ v) ≤ v ⬝ᵥ (A *ᵥ v) ∧ v ⬝ᵥ (A *ᵥ v) ≤ hi * (v ⬝ᵥ v) := by
  have h := dotProduct_mulVec_cfc_bounds hA (f := id) hlo hhi v
  simpa [cfc_id' ℝ A hA.isSelfAdjoint] using h

private lemma eigenvectorBasis_dotProduct_eq_ite {ι : Type u} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.IsHermitian) (i j : ι) :
    (hA.eigenvectorBasis i).ofLp ⬝ᵥ (hA.eigenvectorBasis j).ofLp = if i = j then 1 else 0 := by
  have h := orthonormal_iff_ite.mp hA.eigenvectorBasis.orthonormal i j
  rw [EuclideanSpace.inner_eq_star_dotProduct] at h
  simpa [dotProduct_comm] using h

private lemma eigenvalues_bounds_of_dotProduct_mulVec {ι : Type u} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.IsHermitian) {lo hi : ℝ}
    (hbounds : ∀ v : ι → ℝ, lo * (v ⬝ᵥ v) ≤ v ⬝ᵥ (A *ᵥ v) ∧ v ⬝ᵥ (A *ᵥ v) ≤ hi * (v ⬝ᵥ v))
    (k : ι) :
    lo ≤ hA.eigenvalues k ∧ hA.eigenvalues k ≤ hi := by
  set v : ι → ℝ := (hA.eigenvectorBasis k).ofLp
  have hv1 : v ⬝ᵥ v = 1 := by
    simpa using eigenvectorBasis_dotProduct_eq_ite hA k k
  have hv_eig : A *ᵥ v = hA.eigenvalues k • v := hA.mulVec_eigenvectorBasis k
  have hq : v ⬝ᵥ (A *ᵥ v) = hA.eigenvalues k := by
    rw [hv_eig, dotProduct_smul, hv1, smul_eq_mul, mul_one]
  have hb := hbounds v
  rw [hv1, hq, mul_one, mul_one] at hb
  exact hb

private lemma blockDiag_isHermitian {ι : Type u}
    {M : Matrix ι ι ℝ} (hM : M.IsHermitian) (A : Finset ι) :
    (blockDiag M A).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, blockDiag, Matrix.submatrix_apply]
  exact congrFun₂ hM i.val j.val

private lemma blockDiag_eigenvalues_bounds {ι : Type u} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : M.IsHermitian) {lo hi : ℝ}
    (hlo : ∀ k : ι, lo ≤ hM.eigenvalues k)
    (hhi : ∀ k : ι, hM.eigenvalues k ≤ hi) (A : Finset ι) (k : A) :
    lo ≤ (blockDiag_isHermitian hM A).eigenvalues k ∧
      (blockDiag_isHermitian hM A).eigenvalues k ≤ hi := by
  refine eigenvalues_bounds_of_dotProduct_mulVec (blockDiag_isHermitian hM A) (fun u => ?_) k
  let e : ι → ℝ := fun i => if h : i ∈ A then u ⟨i, h⟩ else 0
  have hquad : ∀ N : Matrix ι ι ℝ, u ⬝ᵥ (blockDiag N A *ᵥ u) = e ⬝ᵥ (N *ᵥ e) := fun N => by
    simp only [dotProduct, Matrix.mulVec, blockDiag, Matrix.submatrix_apply, e]
    have hinner : ∀ x : ι,
        (∑ y : ι, N x y * (if h : y ∈ A then u ⟨y, h⟩ else 0)) =
          ∑ y : A, N x y.val * u y := fun x => by
      have hsplit : (∑ y : ι, N x y * (if h : y ∈ A then u ⟨y, h⟩ else 0)) =
          ∑ y ∈ A, N x y * (if h : y ∈ A then u ⟨y, h⟩ else 0) := by
        rw [← Finset.sum_add_sum_compl A]
        have hzero : ∑ y ∈ Aᶜ, N x y * (if h : y ∈ A then u ⟨y, h⟩ else 0) = 0 :=
          Finset.sum_eq_zero fun y hy => by simp [Finset.mem_compl.mp hy]
        rw [hzero, add_zero]
      rw [hsplit, ← Finset.sum_coe_sort A]
      exact Finset.sum_congr rfl fun y _ => by simp [y.property]
    simp_rw [hinner]
    have houter : (∑ x : ι, (if h : x ∈ A then u ⟨x, h⟩ else 0) * ∑ y : A, N x y.val * u y) =
        ∑ x ∈ A, (if h : x ∈ A then u ⟨x, h⟩ else 0) * ∑ y : A, N x y.val * u y := by
      rw [← Finset.sum_add_sum_compl A]
      have hzero : ∑ x ∈ Aᶜ,
          (if h : x ∈ A then u ⟨x, h⟩ else 0) * ∑ y : A, N x y.val * u y = 0 :=
        Finset.sum_eq_zero fun x hx => by simp [Finset.mem_compl.mp hx]
      rw [hzero, add_zero]
    rw [houter, ← Finset.sum_coe_sort A]
    exact Finset.sum_congr rfl fun x _ => by simp [x.property]
  have hnorm : e ⬝ᵥ e = u ⬝ᵥ u := by
    have h := hquad (1 : Matrix ι ι ℝ)
    have h1 : blockDiag (1 : Matrix ι ι ℝ) A = 1 := by
      ext i j
      by_cases hij : i = j
      · subst hij; simp [blockDiag]
      · have hne : i.val ≠ j.val := fun heq => hij (Subtype.ext heq)
        simp [blockDiag, hij, hne]
    rw [h1, Matrix.one_mulVec, Matrix.one_mulVec] at h
    exact h.symm
  rw [hquad M, ← hnorm]
  exact dotProduct_mulVec_bounds hM hlo hhi e

private lemma blockDiag_mul_eq {ι : Type u} [Fintype ι] [DecidableEq ι]
    (M N : Matrix ι ι ℝ) (hN : N.IsHermitian) (A : Finset ι) :
    blockDiag (M * N) A =
      blockDiag M A * blockDiag N A + blockOffDiag M A * (blockOffDiag N A)ᵀ := by
  ext x y
  simp only [blockDiag, blockOffDiag, Matrix.add_apply, Matrix.mul_apply, Matrix.submatrix_apply,
    Matrix.transpose_apply]
  rw [← Finset.sum_add_sum_compl A (fun z => M x.val z * N z y.val)]
  congr 1
  · exact (Finset.sum_coe_sort A (fun z => M x.val z * N z y.val)).symm
  · rw [← Finset.sum_coe_sort (Aᶜ) (fun z => M x.val z * N z y.val)]
    refine Finset.sum_congr rfl fun z _ => ?_
    have hsym : N z.val y.val = N y.val z.val := congrFun₂ (isHermitian_transpose_eq hN).symm z.val y.val
    rw [hsym]

private lemma blockOffDiag_mul_eq {ι : Type u} [Fintype ι] [DecidableEq ι]
    (M N : Matrix ι ι ℝ) (A : Finset ι) :
    blockOffDiag (M * N) A =
      blockDiag M A * blockOffDiag N A + blockOffDiag M A * blockDiag N Aᶜ := by
  ext x y
  simp only [blockDiag, blockOffDiag, Matrix.add_apply, Matrix.mul_apply, Matrix.submatrix_apply]
  rw [← Finset.sum_add_sum_compl A (fun z => M x.val z * N z y.val)]
  congr 1
  · exact (Finset.sum_coe_sort A (fun z => M x.val z * N z y.val)).symm
  · exact (Finset.sum_coe_sort (Aᶜ) (fun z => M x.val z * N z y.val)).symm

private lemma blockOffDiag_eq_zero_iff_comm_diag {ι : Type u} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : M.IsHermitian) (A : Finset ι) :
    blockOffDiag M A = 0 ↔
      M * Matrix.diagonal (fun i : ι => if i ∈ A then (1 : ℝ) else 0) =
        Matrix.diagonal (fun i : ι => if i ∈ A then (1 : ℝ) else 0) * M := by
  have hsym : ∀ i j : ι, M i j = M j i := fun i j =>
    congrFun₂ (isHermitian_transpose_eq hM).symm i j
  constructor
  · intro h0
    ext i j
    simp only [Matrix.mul_diagonal, Matrix.diagonal_mul]
    by_cases hi : i ∈ A <;> by_cases hj : j ∈ A
    · simp [hi, hj]
    · have hjc : j ∈ Aᶜ := Finset.mem_compl.mpr hj
      have hij : M i j = 0 := by
        simpa [blockOffDiag] using congrFun₂ h0 ⟨i, hi⟩ ⟨j, hjc⟩
      simp [hi, hj, hij]
    · have hic : i ∈ Aᶜ := Finset.mem_compl.mpr hi
      have hji : M j i = 0 := by
        simpa [blockOffDiag] using congrFun₂ h0 ⟨j, hj⟩ ⟨i, hic⟩
      rw [hsym i j]
      simp [hi, hj, hji]
    · simp [hi, hj]
  · intro hcomm
    ext x y
    have h := congrFun₂ hcomm x.val y.val
    have hy : y.val ∉ A := Finset.mem_compl.mp y.property
    simp only [Matrix.mul_diagonal, Matrix.diagonal_mul, x.property, hy, ↓reduceIte, mul_zero,
      one_mul] at h
    simpa [blockOffDiag] using h.symm

private lemma sum_dotProduct_sq_le_of_orthonormal {ι κ : Type*} [Fintype κ] [DecidableEq ι]
    (I : Finset ι) (u : ι → κ → ℝ)
    (hortho : ∀ i ∈ I, ∀ j ∈ I, u i ⬝ᵥ u j = if i = j then 1 else 0) (w : κ → ℝ) :
    ∑ i ∈ I, (w ⬝ᵥ u i) ^ 2 ≤ w ⬝ᵥ w := by
  set c : ι → ℝ := fun i => w ⬝ᵥ u i
  set p : κ → ℝ := ∑ i ∈ I, c i • u i
  set r : κ → ℝ := w - p
  have hr_nn : 0 ≤ r ⬝ᵥ r :=
    Finset.sum_nonneg fun x _ => mul_self_nonneg (r x)
  have hwp : w ⬝ᵥ p = ∑ i ∈ I, c i ^ 2 := by
    simp only [p, dotProduct_sum, dotProduct_smul, smul_eq_mul, sq]
    refine Finset.sum_congr rfl fun i _ => by simp [c]
  have hpp : p ⬝ᵥ p = ∑ i ∈ I, c i ^ 2 := by
    simp only [p, sum_dotProduct, dotProduct_sum, smul_dotProduct, dotProduct_smul, smul_eq_mul,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hinner : ∀ j ∈ I, c i * (c j * (u j ⬝ᵥ u i)) = if j = i then c i ^ 2 else 0 :=
      fun j hj => by
        rw [hortho j hj i hi]
        by_cases hji : j = i
        · subst hji; simp [sq]
        · simp [hji]
    rw [Finset.sum_congr rfl hinner, Finset.sum_ite_eq' I i, ite_eq_left_iff.mpr (fun h => absurd hi h)]
  have hexp : r ⬝ᵥ r = w ⬝ᵥ w - ∑ i ∈ I, c i ^ 2 := by
    have h1 : (w - p) ⬝ᵥ (w - p) = w ⬝ᵥ w - w ⬝ᵥ p - p ⬝ᵥ w + p ⬝ᵥ p := by
      rw [sub_dotProduct, dotProduct_sub, dotProduct_sub]; ring
    rw [show r = w - p from rfl, h1, dotProduct_comm p w, hwp, hpp]
    ring
  linarith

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
  intro X P X_A P_A S_A K_A
  have hM : 0 < M := lt_of_lt_of_le hg hgM
  have hX_cfc : X = cfc (fun t : ℝ => (1 / 2 : ℝ) * (Real.sqrt t)⁻¹) V := by
    change (1 / 2 : ℝ) • cfc (fun t : ℝ => (Real.sqrt t)⁻¹) V = _
    rw [cfc_const_mul (1 / 2 : ℝ) (fun t : ℝ => (Real.sqrt t)⁻¹) V
      (V.finite_real_spectrum.continuousOn _)]
  have hP_cfc : P = cfc (fun t : ℝ => (1 / 2 : ℝ) * Real.sqrt t) V := by
    change (1 / 2 : ℝ) • cfc Real.sqrt V = _
    rw [cfc_const_mul (1 / 2 : ℝ) Real.sqrt V
      (V.finite_real_spectrum.continuousOn _)]
  have hX_herm : X.IsHermitian := by
    rw [hX_cfc]; exact cfc_isHermitian_real V _
  have hP_herm : P.IsHermitian := by
    rw [hP_cfc]; exact cfc_isHermitian_real V _
  have hX_eig : ∀ k : ι,
      (1 / (2 * Real.sqrt M)) ≤ hX_herm.eigenvalues k ∧
      hX_herm.eigenvalues k ≤ (1 / (2 * Real.sqrt g)) := fun k => by
    refine eigenvalues_bounds_of_dotProduct_mulVec hX_herm (fun v => ?_) k
    rw [hX_cfc]
    refine dotProduct_mulVec_cfc_bounds hV (fun j => ?_) (fun j => ?_) v
    · have hsq_le : Real.sqrt (hV.eigenvalues j) ≤ Real.sqrt M := Real.sqrt_le_sqrt (hhigh j)
      have hsq_pos : 0 < Real.sqrt (hV.eigenvalues j) :=
        Real.sqrt_pos.mpr (lt_of_lt_of_le hg (hlow j))
      have hinv := inv_anti₀ hsq_pos hsq_le
      have : 1 / (2 * Real.sqrt M) = (1 / 2 : ℝ) * (Real.sqrt M)⁻¹ := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_left hinv (by norm_num)
    · have hsq_ge : Real.sqrt g ≤ Real.sqrt (hV.eigenvalues j) := Real.sqrt_le_sqrt (hlow j)
      have hsq_pos : 0 < Real.sqrt g := Real.sqrt_pos.mpr hg
      have hinv := inv_anti₀ hsq_pos hsq_ge
      have : 1 / (2 * Real.sqrt g) = (1 / 2 : ℝ) * (Real.sqrt g)⁻¹ := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_left hinv (by norm_num)
  have hP_eig : ∀ k : ι,
      (Real.sqrt g / 2) ≤ hP_herm.eigenvalues k ∧
      hP_herm.eigenvalues k ≤ (Real.sqrt M / 2) := fun k => by
    refine eigenvalues_bounds_of_dotProduct_mulVec hP_herm (fun v => ?_) k
    rw [hP_cfc]
    refine dotProduct_mulVec_cfc_bounds hV (fun j => ?_) (fun j => ?_) v
    · have := Real.sqrt_le_sqrt (hlow j); linarith
    · have := Real.sqrt_le_sqrt (hhigh j); linarith
  have hXP : X * P = (1 / 4 : ℝ) • (1 : Matrix ι ι ℝ) := by
    rw [hX_cfc, hP_cfc, cfc_mul_cfc_real V]
    refine cfc_eq_smul_one_of_const hV fun k => ?_
    have hk : 0 < Real.sqrt (hV.eigenvalues k) :=
      Real.sqrt_pos.mpr (lt_of_lt_of_le hg (hlow k))
    field_simp [hk.ne']
    ring
  have h4XXV : ((4 : ℝ) • (X * X)) * V = 1 := by
    rw [hX_cfc, cfc_mul_cfc_real V,
      ← cfc_const_mul (4 : ℝ) _ V (V.finite_real_spectrum.continuousOn _),
      hV.cfc_mul]
    have h1 := cfc_eq_smul_one_of_const hV (f := fun t => (4 : ℝ) *
        ((1 / 2 : ℝ) * (Real.sqrt t)⁻¹ * ((1 / 2 : ℝ) * (Real.sqrt t)⁻¹)) * t) (c := 1) fun k => ?_
    · simpa using h1
    · have hpos : 0 < hV.eigenvalues k := lt_of_lt_of_le hg (hlow k)
      have hsq : Real.sqrt (hV.eigenvalues k) ^ 2 = hV.eigenvalues k := Real.sq_sqrt hpos.le
      have hne : Real.sqrt (hV.eigenvalues k) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
      field_simp [hne]
      rw [hsq]; ring
  have hV4XX : V * ((4 : ℝ) • (X * X)) = 1 := by
    rw [hX_cfc, cfc_mul_cfc_real V,
      ← cfc_const_mul (4 : ℝ) _ V (V.finite_real_spectrum.continuousOn _),
      hV.mul_cfc]
    have h1 := cfc_eq_smul_one_of_const hV (f := fun t => t * ((4 : ℝ) *
        ((1 / 2 : ℝ) * (Real.sqrt t)⁻¹ * ((1 / 2 : ℝ) * (Real.sqrt t)⁻¹)))) (c := 1) fun k => ?_
    · simpa using h1
    · have hpos : 0 < hV.eigenvalues k := lt_of_lt_of_le hg (hlow k)
      have hsq : Real.sqrt (hV.eigenvalues k) ^ 2 = hV.eigenvalues k := Real.sq_sqrt hpos.le
      have hne : Real.sqrt (hV.eigenvalues k) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
      field_simp [hne]
      rw [hsq]; ring
  have hXA_herm : X_A.IsHermitian := blockDiag_isHermitian hX_herm A
  have hPA_herm : P_A.IsHermitian := blockDiag_isHermitian hP_herm A
  have hPB_herm : (blockDiag P Aᶜ).IsHermitian := blockDiag_isHermitian hP_herm Aᶜ
  have hXA_eig : ∀ k : A,
      (1 / (2 * Real.sqrt M)) ≤ hXA_herm.eigenvalues k ∧
      hXA_herm.eigenvalues k ≤ (1 / (2 * Real.sqrt g)) := fun k =>
    blockDiag_eigenvalues_bounds hX_herm (fun j => (hX_eig j).1) (fun j => (hX_eig j).2) A k
  have hPA_eig : ∀ k : A,
      (Real.sqrt g / 2) ≤ hPA_herm.eigenvalues k ∧
      hPA_herm.eigenvalues k ≤ (Real.sqrt M / 2) := fun k =>
    blockDiag_eigenvalues_bounds hP_herm (fun j => (hP_eig j).1) (fun j => (hP_eig j).2) A k
  have hPB_eig : ∀ k : (Aᶜ : Finset ι),
      (Real.sqrt g / 2) ≤ hPB_herm.eigenvalues k ∧
      hPB_herm.eigenvalues k ≤ (Real.sqrt M / 2) := fun k =>
    blockDiag_eigenvalues_bounds hP_herm (fun j => (hP_eig j).1) (fun j => (hP_eig j).2) Aᶜ k
  have hXA_pos_eig : ∀ k : A, 0 < hXA_herm.eigenvalues k := fun k =>
    lt_of_lt_of_le (by positivity) (hXA_eig k).1
  have hPA_pos_eig : ∀ k : A, 0 < hPA_herm.eigenvalues k := fun k =>
    lt_of_lt_of_le (by positivity) (hPA_eig k).1
  have hPB_pos_eig : ∀ k : (Aᶜ : Finset ι), 0 < hPB_herm.eigenvalues k := fun k =>
    lt_of_lt_of_le (by positivity) (hPB_eig k).1
  have hPA_pos : P_A.PosDef := hPA_herm.posDef_iff_eigenvalues_pos.mpr hPA_pos_eig
  have hSA_herm : S_A.IsHermitian := cfc_isHermitian_real X_A Real.sqrt
  have hSA_sq : S_A * S_A = X_A := by
    change cfc Real.sqrt X_A * cfc Real.sqrt X_A = X_A
    rw [cfc_mul_cfc_real X_A]
    have hcongr : cfc (fun t => Real.sqrt t * Real.sqrt t) X_A = cfc (fun t : ℝ => t) X_A := by
      refine cfc_congr fun t ht => ?_
      obtain ⟨k, rfl⟩ := hXA_herm.spectrum_real_eq_range_eigenvalues ▸ ht
      exact Real.mul_self_sqrt (hXA_pos_eig k).le
    rw [hcongr, cfc_id' ℝ X_A hXA_herm.isSelfAdjoint]
  set S_A_inv : Matrix A A ℝ := cfc (fun t : ℝ => (Real.sqrt t)⁻¹) X_A
  have hSA_inv_herm : S_A_inv.IsHermitian := cfc_isHermitian_real X_A _
  have hSA_inv_mul : S_A_inv * S_A = 1 := by
    rw [show S_A = cfc Real.sqrt X_A from rfl, cfc_mul_cfc_real X_A]
    have h1 := cfc_eq_smul_one_of_const hXA_herm
      (f := fun t => (Real.sqrt t)⁻¹ * Real.sqrt t) (c := 1) fun k =>
        inv_mul_cancel₀ (Real.sqrt_pos.mpr (hXA_pos_eig k)).ne'
    simpa using h1
  have hSA_mul_inv : S_A * S_A_inv = 1 := by
    rw [show S_A = cfc Real.sqrt X_A from rfl, cfc_mul_cfc_real X_A]
    have h1 := cfc_eq_smul_one_of_const hXA_herm
      (f := fun t => Real.sqrt t * (Real.sqrt t)⁻¹) (c := 1) fun k =>
        mul_inv_cancel₀ (Real.sqrt_pos.mpr (hXA_pos_eig k)).ne'
    simpa using h1
  set X_A_inv : Matrix A A ℝ := S_A_inv * S_A_inv
  have hXA_inv_herm : X_A_inv.IsHermitian := by
    change (S_A_inv * S_A_inv)ᴴ = S_A_inv * S_A_inv
    rw [Matrix.conjTranspose_mul, hSA_inv_herm.eq]
  have hXA_inv_mul : X_A_inv * X_A = 1 := by
    calc X_A_inv * X_A = S_A_inv * (S_A_inv * S_A) * S_A := by
          rw [← hSA_sq]; simp only [X_A_inv, Matrix.mul_assoc]
      _ = S_A_inv * 1 * S_A := by rw [hSA_inv_mul]
      _ = 1 := by rw [Matrix.mul_one, hSA_inv_mul]
  have hSA_inv_XA : S_A_inv * X_A = S_A := by
    rw [← hSA_sq, ← Matrix.mul_assoc, hSA_inv_mul, Matrix.one_mul]
  have hXA_inv_SA : X_A_inv * S_A = S_A_inv := by
    simp only [X_A_inv, Matrix.mul_assoc, hSA_inv_mul, Matrix.mul_one]
  have hSA_KA : S_A * K_A = X_A * P_A * S_A := by
    change S_A * (S_A * P_A * S_A) = X_A * P_A * S_A
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hSA_sq]
  have hK : K_A.IsHermitian := by
    change (S_A * P_A * S_A)ᴴ = S_A * P_A * S_A
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hSA_herm.eq, hPA_herm.eq,
      Matrix.mul_assoc]
  have hK_pos : K_A.PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨hK, fun v hv => ?_⟩
    have hSv_ne : S_A *ᵥ v ≠ 0 := by
      intro h0
      have := congrArg (S_A_inv *ᵥ ·) h0
      rw [Matrix.mulVec_mulVec, hSA_inv_mul, Matrix.one_mulVec, Matrix.mulVec_zero] at this
      exact hv this
    have hq : star v ⬝ᵥ (K_A *ᵥ v) = star (S_A *ᵥ v) ⬝ᵥ (P_A *ᵥ (S_A *ᵥ v)) := by
      simp only [star_trivial, K_A, symplecticSqBlock]
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, dotProduct_mulVec_eq_transpose,
        isHermitian_transpose_eq hSA_herm, ← Matrix.mulVec_mulVec]
    rw [hq]
    exact (Matrix.posDef_iff_dotProduct_mulVec.mp hPA_pos).2 hSv_ne
  set P_B : Matrix (Aᶜ : Finset ι) (Aᶜ : Finset ι) ℝ := blockDiag P Aᶜ
  set T_B : Matrix (Aᶜ : Finset ι) (Aᶜ : Finset ι) ℝ := cfc Real.sqrt P_B
  have hTB_herm : T_B.IsHermitian := cfc_isHermitian_real P_B Real.sqrt
  have hTB_sq : T_B * T_B = P_B := by
    rw [cfc_mul_cfc_real P_B]
    have hcongr : cfc (fun t => Real.sqrt t * Real.sqrt t) P_B = cfc (fun t : ℝ => t) P_B := by
      refine cfc_congr fun t ht => ?_
      obtain ⟨k, rfl⟩ := hPB_herm.spectrum_real_eq_range_eigenvalues ▸ ht
      exact Real.mul_self_sqrt (hPB_pos_eig k).le
    rw [hcongr, cfc_id' ℝ P_B hPB_herm.isSelfAdjoint]
  set T_B_inv : Matrix (Aᶜ : Finset ι) (Aᶜ : Finset ι) ℝ :=
    cfc (fun t : ℝ => (Real.sqrt t)⁻¹) P_B
  have hTB_mul_inv : T_B * T_B_inv = 1 := by
    rw [cfc_mul_cfc_real P_B]
    have h1 := cfc_eq_smul_one_of_const hPB_herm
      (f := fun t => Real.sqrt t * (Real.sqrt t)⁻¹) (c := 1) fun k =>
        mul_inv_cancel₀ (Real.sqrt_pos.mpr (hPB_pos_eig k)).ne'
    simpa using h1
  set X_AB : Matrix A (Aᶜ : Finset ι) ℝ := blockOffDiag X A
  set P_AB : Matrix A (Aᶜ : Finset ι) ℝ := blockOffDiag P A
  set C : Matrix A (Aᶜ : Finset ι) ℝ := S_A_inv * X_AB * T_B
  have hblockAA : X_A * P_A + X_AB * P_ABᵀ = (1 / 4 : ℝ) • (1 : Matrix A A ℝ) := by
    have h := blockDiag_mul_eq X P hP_herm A
    rw [hXP] at h
    have h1 : blockDiag ((1 / 4 : ℝ) • (1 : Matrix ι ι ℝ)) A = (1 / 4 : ℝ) • (1 : Matrix A A ℝ) := by
      ext i j
      by_cases hij : i = j
      · subst hij; simp [blockDiag]
      · have hne : i.val ≠ j.val := fun heq => hij (Subtype.ext heq)
        simp [blockDiag, hij, hne]
    rw [h1] at h
    exact h.symm
  have hblockAB : X_A * P_AB + X_AB * P_B = 0 := by
    have h := blockOffDiag_mul_eq X P A
    rw [hXP] at h
    have h0 : blockOffDiag ((1 / 4 : ℝ) • (1 : Matrix ι ι ℝ)) A = 0 := by
      ext x y
      have hne : x.val ≠ y.val := fun heq => (Finset.mem_compl.mp y.property) (heq ▸ x.property)
      simp [blockOffDiag, hne]
    rw [h0] at h
    exact h.symm
  have hPAB_eq : P_AB = -(X_A_inv * X_AB * P_B) := by
    have h1 : X_A * P_AB = -(X_AB * P_B) := eq_neg_of_add_eq_zero_left hblockAB
    calc P_AB = (X_A_inv * X_A) * P_AB := by rw [hXA_inv_mul, Matrix.one_mul]
      _ = X_A_inv * (X_A * P_AB) := by rw [Matrix.mul_assoc]
      _ = X_A_inv * (-(X_AB * P_B)) := by rw [h1]
      _ = -(X_A_inv * X_AB * P_B) := by rw [Matrix.mul_neg]; simp only [X_A_inv, Matrix.mul_assoc]
  have hPAB_T : P_ABᵀ = -(P_B * X_ABᵀ * X_A_inv) := by
    rw [hPAB_eq, Matrix.transpose_neg, Matrix.transpose_mul, Matrix.transpose_mul,
      isHermitian_transpose_eq hPB_herm, isHermitian_transpose_eq hXA_inv_herm, ← Matrix.mul_assoc]
  have hKA_sub : K_A - (1 / 4 : ℝ) • (1 : Matrix A A ℝ) = C * Cᵀ := by
    have h1 : X_A * P_A - (1 / 4 : ℝ) • (1 : Matrix A A ℝ) = X_AB * P_B * X_ABᵀ * X_A_inv := by
      have hsub : X_A * P_A - (1 / 4 : ℝ) • (1 : Matrix A A ℝ) = -(X_AB * P_ABᵀ) := by
        rw [← hblockAA]; abel
      rw [hsub, hPAB_T, Matrix.mul_neg, neg_neg]
      simp only [Matrix.mul_assoc]
    have h2 : K_A - (1 / 4 : ℝ) • (1 : Matrix A A ℝ) =
        S_A_inv * (X_A * P_A - (1 / 4 : ℝ) • (1 : Matrix A A ℝ)) * S_A := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
        hSA_inv_mul, ← Matrix.mul_assoc, hSA_inv_XA]
      rfl
    rw [h2, h1]
    have hCT : Cᵀ = T_B * X_ABᵀ * S_A_inv := by
      simp only [C, Matrix.transpose_mul, isHermitian_transpose_eq hTB_herm,
        isHermitian_transpose_eq hSA_inv_herm, Matrix.mul_assoc]
    rw [hCT]
    calc S_A_inv * (X_AB * P_B * X_ABᵀ * X_A_inv) * S_A
        = S_A_inv * X_AB * P_B * X_ABᵀ * (X_A_inv * S_A) := by simp only [Matrix.mul_assoc]
      _ = S_A_inv * X_AB * (T_B * T_B) * X_ABᵀ * S_A_inv := by rw [hXA_inv_SA, hTB_sq]
      _ = (S_A_inv * X_AB * T_B) * (T_B * X_ABᵀ * S_A_inv) := by simp only [Matrix.mul_assoc]
  have hK_eig_bounds : ∀ k : A,
      (1 / 4 : ℝ) ≤ hK.eigenvalues k ∧
      hK.eigenvalues k ≤ (1 / 4 : ℝ) * Real.sqrt (M / g) := by
    intro k
    refine eigenvalues_bounds_of_dotProduct_mulVec hK (fun v => ?_) k
    constructor
    · have hsub_nn : 0 ≤ v ⬝ᵥ ((K_A - (1 / 4 : ℝ) • 1) *ᵥ v) := by
        rw [hKA_sub, ← Matrix.mulVec_mulVec, dotProduct_mulVec_eq_transpose]
        exact Finset.sum_nonneg fun y _ => mul_self_nonneg ((Cᵀ *ᵥ v) y)
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
        dotProduct_smul, smul_eq_mul] at hsub_nn
      linarith
    · have hq : v ⬝ᵥ (K_A *ᵥ v) = (S_A *ᵥ v) ⬝ᵥ (P_A *ᵥ (S_A *ᵥ v)) := by
        simp only [K_A, symplecticSqBlock]
        rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, dotProduct_mulVec_eq_transpose,
          isHermitian_transpose_eq hSA_herm, ← Matrix.mulVec_mulVec]
      have hP_ub := (dotProduct_mulVec_bounds hPA_herm (fun j => (hPA_eig j).1)
        (fun j => (hPA_eig j).2) (S_A *ᵥ v)).2
      have hSv_sq : (S_A *ᵥ v) ⬝ᵥ (S_A *ᵥ v) = v ⬝ᵥ (X_A *ᵥ v) := by
        rw [← hSA_sq, ← Matrix.mulVec_mulVec, dotProduct_mulVec_eq_transpose,
          isHermitian_transpose_eq hSA_herm, dotProduct_comm]
      have hX_ub := (dotProduct_mulVec_bounds hXA_herm (fun j => (hXA_eig j).1)
        (fun j => (hXA_eig j).2) v).2
      have hcoeff : (Real.sqrt M / 2) * (1 / (2 * Real.sqrt g)) =
          (1 / 4 : ℝ) * Real.sqrt (M / g) := by
        rw [Real.sqrt_div hM.le]
        ring
      calc v ⬝ᵥ (K_A *ᵥ v)
          ≤ (Real.sqrt M / 2) * ((S_A *ᵥ v) ⬝ᵥ (S_A *ᵥ v)) := by rw [hq]; exact hP_ub
        _ = (Real.sqrt M / 2) * (v ⬝ᵥ (X_A *ᵥ v)) := by rw [hSv_sq]
        _ ≤ (Real.sqrt M / 2) * ((1 / (2 * Real.sqrt g)) * (v ⬝ᵥ v)) :=
            mul_le_mul_of_nonneg_left hX_ub (by positivity)
        _ = (1 / 4 : ℝ) * Real.sqrt (M / g) * (v ⬝ᵥ v) := by rw [← mul_assoc, hcoeff]
  have hmode : ∀ k : A,
      (1 / 4 : ℝ) ≤ hK.eigenvalues k ∧
      hK.eigenvalues k ≤ (1 / 4 : ℝ) * Real.sqrt (M / g) ∧
      (1 / 2 : ℝ) ≤ symplecticEigenvalue hK k ∧
      (symplecticEigenvalue hK k) ^ 2 = hK.eigenvalues k ∧
      0 ≤ bosonicModeEntropy (symplecticEigenvalue hK k) ∧
      Real.log (symplecticEigenvalue hK k + 1 / 2) ≤
        bosonicModeEntropy (symplecticEigenvalue hK k) ∧
      bosonicModeEntropy (symplecticEigenvalue hK k) ≤
        2 * Real.sqrt (hK.eigenvalues k - 1 / 4) := fun k => by
    have hlo := (hK_eig_bounds k).1
    have hhi := (hK_eig_bounds k).2
    have hν_ge : (1 / 2 : ℝ) ≤ symplecticEigenvalue hK k := by
      unfold symplecticEigenvalue
      calc (1 / 2 : ℝ) = Real.sqrt (1 / 4) := by norm_num
        _ ≤ Real.sqrt (hK.eigenvalues k) := Real.sqrt_le_sqrt hlo
    have hν_sq : (symplecticEigenvalue hK k) ^ 2 = hK.eigenvalues k :=
      Real.sq_sqrt (by linarith)
    have hbm := bosonicModeEntropy_bounds hν_ge (Real.sqrt_nonneg (hK.eigenvalues k - 1 / 4))
      (by rw [Real.sq_sqrt (by linarith), hν_sq])
    exact ⟨hlo, hhi, hν_ge, hν_sq, hbm.1, hbm.2.1, hbm.2.2⟩
  have htr : gaussianGroundEntropy V A =
      ∑ k : A, bosonicModeEntropy (symplecticEigenvalue hK k) := by
    unfold gaussianGroundEntropy symplecticEigenvalue
    simpa using hK.trace_cfc (fun μ : ℝ => bosonicModeEntropy (Real.sqrt μ))
  have hent_nn : 0 ≤ gaussianGroundEntropy V A := by
    rw [htr]
    exact Finset.sum_nonneg fun k _ => (hmode k).2.2.2.2.1
  have hWill : ∃ W_q W_p : Matrix A A ℝ,
      W_qᵀ * W_p = 1 ∧
      W_qᵀ * X_A * W_q = Matrix.diagonal (symplecticEigenvalue hK) ∧
      W_pᵀ * P_A * W_p = Matrix.diagonal (symplecticEigenvalue hK) := by
    set Q : Matrix A A ℝ := (hK.eigenvectorUnitary : Matrix A A ℝ)
    have hQTQ : Qᵀ * Q = 1 := by
      have := Unitary.coe_star_mul_self hK.eigenvectorUnitary
      simpa [Q, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
        using this
    have hQKAQ : Qᵀ * K_A * Q = Matrix.diagonal hK.eigenvalues := by
      have hspec : K_A = Q * Matrix.diagonal hK.eigenvalues * Qᵀ := by
        simpa [cfc_id' ℝ K_A hK.isSelfAdjoint, Q] using
          cfc_real_eq_mul_diagonal_mul_transpose hK id
      calc Qᵀ * K_A * Q
          = (Qᵀ * Q) * Matrix.diagonal hK.eigenvalues * (Qᵀ * Q) := by
              conv_lhs => rw [hspec]
              simp only [Matrix.mul_assoc]
        _ = Matrix.diagonal hK.eigenvalues := by rw [hQTQ, Matrix.one_mul, Matrix.mul_one]
    set ν : A → ℝ := symplecticEigenvalue hK
    have hν_pos : ∀ k : A, 0 < ν k := fun k => lt_of_lt_of_le (by norm_num) (hmode k).2.2.1
    set Dp : Matrix A A ℝ := Matrix.diagonal fun k => Real.sqrt (ν k)
    set Dm : Matrix A A ℝ := Matrix.diagonal fun k => (Real.sqrt (ν k))⁻¹
    refine ⟨S_A_inv * Q * Dp, S_A * Q * Dm, ?_, ?_, ?_⟩
    · have hT : (S_A_inv * Q * Dp)ᵀ = Dp * Qᵀ * S_A_inv := by
        simp only [Dp, Matrix.transpose_mul, Matrix.diagonal_transpose,
          isHermitian_transpose_eq hSA_inv_herm, Matrix.mul_assoc]
      rw [hT]
      calc (Dp * Qᵀ * S_A_inv) * (S_A * Q * Dm)
          = Dp * Qᵀ * (S_A_inv * S_A) * Q * Dm := by simp only [Matrix.mul_assoc]
        _ = Dp * (Qᵀ * Q) * Dm := by rw [hSA_inv_mul, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = Dp * Dm := by rw [hQTQ, Matrix.mul_one]
        _ = 1 := by
            rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
            congr 1; ext k
            exact mul_inv_cancel₀ (Real.sqrt_pos.mpr (hν_pos k)).ne'
    · have hT : (S_A_inv * Q * Dp)ᵀ = Dp * Qᵀ * S_A_inv := by
        simp only [Dp, Matrix.transpose_mul, Matrix.diagonal_transpose,
          isHermitian_transpose_eq hSA_inv_herm, Matrix.mul_assoc]
      rw [hT]
      calc (Dp * Qᵀ * S_A_inv) * X_A * (S_A_inv * Q * Dp)
          = Dp * Qᵀ * (S_A_inv * S_A) * (S_A * S_A_inv) * Q * Dp := by
              rw [← hSA_sq]; simp only [Matrix.mul_assoc]
        _ = Dp * (Qᵀ * Q) * Dp := by
              rw [hSA_inv_mul, hSA_mul_inv, Matrix.mul_one, Matrix.mul_one]
              simp only [Matrix.mul_assoc]
        _ = Dp * Dp := by rw [hQTQ, Matrix.mul_one]
        _ = Matrix.diagonal ν := by
            rw [Matrix.diagonal_mul_diagonal]
            congr 1; ext k
            exact Real.mul_self_sqrt (hν_pos k).le
    · have hT : (S_A * Q * Dm)ᵀ = Dm * Qᵀ * S_A := by
        simp only [Dm, Matrix.transpose_mul, Matrix.diagonal_transpose,
          isHermitian_transpose_eq hSA_herm, Matrix.mul_assoc]
      rw [hT]
      calc (Dm * Qᵀ * S_A) * P_A * (S_A * Q * Dm)
          = Dm * (Qᵀ * K_A * Q) * Dm := by
              change Dm * Qᵀ * S_A * P_A * (S_A * Q * Dm) =
                Dm * (Qᵀ * (S_A * P_A * S_A) * Q) * Dm
              simp only [Matrix.mul_assoc]
        _ = Dm * Matrix.diagonal hK.eigenvalues * Dm := by rw [hQKAQ]
        _ = Matrix.diagonal ν := by
            rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
            congr 1; ext k
            have hsq : hK.eigenvalues k = ν k ^ 2 := ((hmode k).2.2.2.1).symm
            have hns : Real.sqrt (ν k) ≠ 0 := (Real.sqrt_pos.mpr (hν_pos k)).ne'
            have hms : Real.sqrt (ν k) * Real.sqrt (ν k) = ν k :=
              Real.mul_self_sqrt (hν_pos k).le
            rw [hsq, sq]
            calc (Real.sqrt (ν k))⁻¹ * (ν k * ν k) * (Real.sqrt (ν k))⁻¹
                = (ν k * ν k) * (Real.sqrt (ν k) * Real.sqrt (ν k))⁻¹ := by ring
              _ = (ν k * ν k) * (ν k)⁻¹ := by rw [hms]
              _ = ν k := by field_simp [(hν_pos k).ne']
  have hzero_iff : gaussianGroundEntropy V A = 0 ↔ blockOffDiag V A = 0 := by
    have h1 : gaussianGroundEntropy V A = 0 ↔ ∀ k : A, hK.eigenvalues k = 1 / 4 := by
      rw [htr, Finset.sum_eq_zero_iff_of_nonneg (fun k _ => (hmode k).2.2.2.2.1)]
      constructor
      · intro hall k
        have hbm0 := (bosonicModeEntropy_eq_zero_iff (hmode k).2.2.1).mp (hall k (Finset.mem_univ k))
        have hsq := (hmode k).2.2.2.1
        rw [hbm0] at hsq
        linarith
      · intro hall k _
        have hν : symplecticEigenvalue hK k = 1 / 2 := by
          unfold symplecticEigenvalue; rw [hall k]; norm_num
        exact (bosonicModeEntropy_eq_zero_iff (hmode k).2.2.1).mpr hν
    have h2 : (∀ k : A, hK.eigenvalues k = 1 / 4) ↔ C = 0 := by
      constructor
      · intro hall
        have hKeq : K_A = (1 / 4 : ℝ) • (1 : Matrix A A ℝ) := by
          have := cfc_eq_smul_one_of_const hK (f := id) (c := 1 / 4) hall
          simpa [cfc_id' ℝ K_A hK.isSelfAdjoint] using this
        have hCCT : C * Cᵀ = 0 := by rw [← hKA_sub, hKeq, sub_self]
        have htr0 : Matrix.trace (C * Cᵀ) = 0 := by rw [hCCT, Matrix.trace_zero]
        simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply] at htr0
        have hrow0 : ∀ x ∈ (Finset.univ : Finset A),
            ∑ y : (Aᶜ : Finset ι), C x y * C x y = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg fun x _ =>
            Finset.sum_nonneg fun y _ => mul_self_nonneg (C x y)).mp htr0
        ext x y
        have hent0 := (Finset.sum_eq_zero_iff_of_nonneg fun z _ => mul_self_nonneg (C x z)).mp
          (hrow0 x (Finset.mem_univ x)) y (Finset.mem_univ y)
        exact mul_self_eq_zero.mp hent0
      · intro hC0 k
        have hKeq : K_A = (1 / 4 : ℝ) • (1 : Matrix A A ℝ) := by
          have : K_A - (1 / 4 : ℝ) • (1 : Matrix A A ℝ) = 0 := by rw [hKA_sub, hC0, Matrix.zero_mul]
          exact sub_eq_zero.mp this
        have hb := eigenvalues_bounds_of_dotProduct_mulVec hK (lo := 1 / 4) (hi := 1 / 4) (fun v => by
          rw [hKeq, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
          exact ⟨le_rfl, le_rfl⟩) k
        linarith
    have h3 : C = 0 ↔ X_AB = 0 := by
      constructor
      · intro hC0
        calc X_AB = (S_A * S_A_inv) * X_AB * (T_B * T_B_inv) := by
              rw [hSA_mul_inv, hTB_mul_inv, Matrix.one_mul, Matrix.mul_one]
          _ = S_A * C * T_B_inv := by simp only [C, Matrix.mul_assoc]
          _ = 0 := by rw [hC0, Matrix.mul_zero, Matrix.zero_mul]
      · intro hX0
        simp only [C, hX0, Matrix.mul_zero, Matrix.zero_mul]
    have h4 : X_AB = 0 ↔ blockOffDiag V A = 0 := by
      rw [blockOffDiag_eq_zero_iff_comm_diag hX_herm A,
        blockOffDiag_eq_zero_iff_comm_diag hV A]
      set projA : Matrix ι ι ℝ := Matrix.diagonal fun i : ι => if i ∈ A then (1 : ℝ) else 0
      constructor
      · intro hXproj
        have hBproj : ((4 : ℝ) • (X * X)) * projA = projA * ((4 : ℝ) • (X * X)) := by
          rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc, hXproj, ← Matrix.mul_assoc, hXproj,
            Matrix.mul_assoc]
        calc V * projA = V * projA * (((4 : ℝ) • (X * X)) * V) := by rw [h4XXV, Matrix.mul_one]
          _ = V * (projA * ((4 : ℝ) • (X * X))) * V := by simp only [Matrix.mul_assoc]
          _ = V * (((4 : ℝ) • (X * X)) * projA) * V := by rw [hBproj]
          _ = (V * ((4 : ℝ) • (X * X))) * projA * V := by simp only [Matrix.mul_assoc]
          _ = projA * V := by rw [hV4XX, Matrix.one_mul]
      · intro hVproj
        rw [hX_cfc]
        exact hV.cfc_mul_eq_mul_cfc hV hVproj (fun t : ℝ => (1 / 2 : ℝ) * (Real.sqrt t)⁻¹)
    exact h1.trans (h2.trans (h3.trans h4))
  have hcut : gaussianGroundEntropy V A ≤
      2 * Real.sqrt M * Real.sqrt (Real.sqrt (M / g)) * ∑ x ∈ A, ∑ y ∈ Aᶜ, |X x y| := by
    set s : A → ℝ := fun k => Real.sqrt (hK.eigenvalues k - 1 / 4)
    have hs_nn : ∀ k : A, 0 ≤ s k := fun k => Real.sqrt_nonneg _
    have hs_sq : ∀ k : A, s k ^ 2 = hK.eigenvalues k - 1 / 4 := fun k =>
      Real.sq_sqrt (sub_nonneg.mpr (hmode k).1)
    set I : Finset A := Finset.univ.filter fun k => s k ≠ 0
    set u : A → (A → ℝ) := fun k => (hK.eigenvectorBasis k).ofLp
    have hu_ortho : ∀ i ∈ I, ∀ j ∈ I, u i ⬝ᵥ u j = if i = j then 1 else 0 :=
      fun i _ j _ => eigenvectorBasis_dotProduct_eq_ite hK i j
    have hCTu_dot : ∀ i j : A, (Cᵀ *ᵥ u i) ⬝ᵥ (Cᵀ *ᵥ u j) = if i = j then s i ^ 2 else 0 := by
      intro i j
      have hadj : (Cᵀ *ᵥ u i) ⬝ᵥ (Cᵀ *ᵥ u j) = u i ⬝ᵥ ((C * Cᵀ) *ᵥ u j) := by
        rw [← Matrix.mulVec_mulVec, dotProduct_mulVec_eq_transpose C (u i) (Cᵀ *ᵥ u j)]
      rw [hadj, ← hKA_sub, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
        hK.mulVec_eigenvectorBasis j, ← sub_smul, dotProduct_smul, smul_eq_mul,
        eigenvectorBasis_dotProduct_eq_ite hK i j]
      by_cases hij : i = j
      · subst hij; simp [hs_sq i]
      · simp [hij]
    set v : A → ((Aᶜ : Finset ι) → ℝ) := fun k =>
      if s k = 0 then 0 else (s k)⁻¹ • (Cᵀ *ᵥ u k)
    have hv_ortho : ∀ i ∈ I, ∀ j ∈ I, v i ⬝ᵥ v j = if i = j then 1 else 0 := by
      intro i hi j hj
      have hsi : s i ≠ 0 := (Finset.mem_filter.mp hi).2
      have hsj : s j ≠ 0 := (Finset.mem_filter.mp hj).2
      simp only [v, ite_eq_right_iff.mpr (fun h => absurd h hsi),
        ite_eq_right_iff.mpr (fun h => absurd h hsj), smul_dotProduct, dotProduct_smul, smul_eq_mul,
        hCTu_dot]
      by_cases hij : i = j
      · subst hij; simp only [ite_true]; field_simp [hsi]
      · simp [hij]
    have hsi_eq : ∀ i ∈ I, s i = (S_A_inv *ᵥ u i) ⬝ᵥ (X_AB *ᵥ (T_B *ᵥ v i)) := by
      intro i hi
      have hsi : s i ≠ 0 := (Finset.mem_filter.mp hi).2
      have h1 : (S_A_inv *ᵥ u i) ⬝ᵥ (X_AB *ᵥ (T_B *ᵥ v i)) = u i ⬝ᵥ (C *ᵥ v i) := by
        rw [← isHermitian_transpose_eq hSA_inv_herm, ← dotProduct_mulVec_eq_transpose]
        congr 1
        rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
      have h2 : u i ⬝ᵥ (C *ᵥ v i) = (s i)⁻¹ * ((Cᵀ *ᵥ u i) ⬝ᵥ (Cᵀ *ᵥ u i)) := by
        simp only [v, ite_eq_right_iff.mpr (fun h => absurd h hsi), Matrix.mulVec_smul,
          dotProduct_smul, smul_eq_mul]
        congr 1
        rw [dotProduct_mulVec_eq_transpose]
      rw [h1, h2, hCTu_dot i i]
      simp only [ite_true]
      field_simp [hsi]
    have hsum_s_eq : ∑ k : A, s k =
        ∑ x : A, ∑ y : (Aᶜ : Finset ι),
          X_AB x y * ∑ i ∈ I, (S_A_inv *ᵥ u i) x * (T_B *ᵥ v i) y := by
      have hfilt : ∑ k : A, s k = ∑ k ∈ I, s k := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : A => s k ≠ 0)]
        have hzero : ∑ k ∈ Finset.univ.filter (fun k : A => ¬ s k ≠ 0), s k = 0 :=
          Finset.sum_eq_zero fun k hk => not_not.mp (Finset.mem_filter.mp hk).2
        rw [hzero, add_zero]
      rw [hfilt]
      calc ∑ i ∈ I, s i
          = ∑ i ∈ I, (S_A_inv *ᵥ u i) ⬝ᵥ (X_AB *ᵥ (T_B *ᵥ v i)) :=
              Finset.sum_congr rfl fun i hi => hsi_eq i hi
        _ = ∑ i ∈ I, ∑ x : A, ∑ y : (Aᶜ : Finset ι),
              X_AB x y * ((S_A_inv *ᵥ u i) x * (T_B *ᵥ v i) y) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            set a : A → ℝ := S_A_inv *ᵥ u i
            set b : (Aᶜ : Finset ι) → ℝ := T_B *ᵥ v i
            simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
            refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
        _ = ∑ x : A, ∑ y : (Aᶜ : Finset ι),
              ∑ i ∈ I, X_AB x y * ((S_A_inv *ᵥ u i) x * (T_B *ᵥ v i) y) := by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun x _ => Finset.sum_comm
        _ = ∑ x : A, ∑ y : (Aᶜ : Finset ι),
              X_AB x y * ∑ i ∈ I, (S_A_inv *ᵥ u i) x * (T_B *ᵥ v i) y := by
            exact Finset.sum_congr rfl fun x _ =>
              Finset.sum_congr rfl fun y _ => (Finset.mul_sum _ _ _).symm
    have hcoeff_bound : ∀ (x : A) (y : (Aᶜ : Finset ι)),
        |∑ i ∈ I, (S_A_inv *ᵥ u i) x * (T_B *ᵥ v i) y| ≤ Real.sqrt M := by
      intro x y
      set ex : A → ℝ := Pi.single x (1 : ℝ)
      set ey : (Aᶜ : Finset ι) → ℝ := Pi.single y (1 : ℝ)
      have hex_dot : ex ⬝ᵥ ex = 1 := by
        simp [ex, dotProduct, Pi.single_apply]
      have hey_dot : ey ⬝ᵥ ey = 1 := by
        simp [ey, dotProduct, Pi.single_apply]
      have hux : ∀ i : A, (S_A_inv *ᵥ u i) x = (S_A_inv *ᵥ ex) ⬝ᵥ u i := fun i => by
        have h1 : (S_A_inv *ᵥ u i) x = ex ⬝ᵥ (S_A_inv *ᵥ u i) := by
          simp [ex, dotProduct, Pi.single_apply]
        rw [h1, dotProduct_mulVec_eq_transpose, isHermitian_transpose_eq hSA_inv_herm]
      have hvy : ∀ i : A, (T_B *ᵥ v i) y = (T_B *ᵥ ey) ⬝ᵥ v i := fun i => by
        have h1 : (T_B *ᵥ v i) y = ey ⬝ᵥ (T_B *ᵥ v i) := by
          simp [ey, dotProduct, Pi.single_apply]
        rw [h1, dotProduct_mulVec_eq_transpose, isHermitian_transpose_eq hTB_herm]
      have hbu : ∑ i ∈ I, ((S_A_inv *ᵥ u i) x) ^ 2 ≤ 2 * Real.sqrt M := by
        simp_rw [hux]
        refine (sum_dotProduct_sq_le_of_orthonormal I u hu_ortho (S_A_inv *ᵥ ex)).trans ?_
        have hsq : (S_A_inv *ᵥ ex) ⬝ᵥ (S_A_inv *ᵥ ex) = ex ⬝ᵥ (X_A_inv *ᵥ ex) := by
          simp only [X_A_inv]
          rw [← Matrix.mulVec_mulVec, dotProduct_mulVec_eq_transpose,
            isHermitian_transpose_eq hSA_inv_herm, dotProduct_comm]
        have hXinv_cfc : X_A_inv = cfc (fun t : ℝ => t⁻¹) X_A := by
          simp only [X_A_inv, S_A_inv, cfc_mul_cfc_real X_A]
          refine cfc_congr fun t ht => ?_
          obtain ⟨k, rfl⟩ := hXA_herm.spectrum_real_eq_range_eigenvalues ▸ ht
          rw [← mul_inv, Real.mul_self_sqrt (hXA_pos_eig k).le]
        rw [hsq, hXinv_cfc]
        have hub := (dotProduct_mulVec_cfc_bounds hXA_herm (lo := 0) (hi := 2 * Real.sqrt M)
          (fun k => inv_nonneg.mpr (hXA_pos_eig k).le)
          (fun k => by
            have h1 := (hXA_eig k).1
            have hinv := inv_anti₀ (by positivity : (0 : ℝ) < 1 / (2 * Real.sqrt M)) h1
            simpa [one_div] using hinv) ex).2
        simpa [hex_dot] using hub
      have hbv : ∑ i ∈ I, ((T_B *ᵥ v i) y) ^ 2 ≤ Real.sqrt M / 2 := by
        simp_rw [hvy]
        refine (sum_dotProduct_sq_le_of_orthonormal I v hv_ortho (T_B *ᵥ ey)).trans ?_
        have hsq : (T_B *ᵥ ey) ⬝ᵥ (T_B *ᵥ ey) = ey ⬝ᵥ (P_B *ᵥ ey) := by
          rw [← hTB_sq, ← Matrix.mulVec_mulVec, dotProduct_mulVec_eq_transpose,
            isHermitian_transpose_eq hTB_herm, dotProduct_comm]
        rw [hsq]
        have hub := (dotProduct_mulVec_bounds hPB_herm (fun k => (hPB_eig k).1)
          (fun k => (hPB_eig k).2) ey).2
        simpa [hey_dot] using hub
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq I
        (fun i => |(S_A_inv *ᵥ u i) x|) (fun i => |(T_B *ᵥ v i) y|)
      simp_rw [sq_abs] at hcs
      have hprod : (∑ i ∈ I, ((S_A_inv *ᵥ u i) x) ^ 2) * (∑ i ∈ I, ((T_B *ᵥ v i) y) ^ 2) ≤
          (Real.sqrt M) ^ 2 := by
        have h1 := mul_le_mul hbu hbv
          (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
        have h2 : 2 * Real.sqrt M * (Real.sqrt M / 2) = (Real.sqrt M) ^ 2 := by ring
        linarith
      have habs_le : ∑ i ∈ I, |(S_A_inv *ᵥ u i) x| * |(T_B *ᵥ v i) y| ≤ Real.sqrt M := by
        have hsq_le : (∑ i ∈ I, |(S_A_inv *ᵥ u i) x| * |(T_B *ᵥ v i) y|) ^ 2 ≤ (Real.sqrt M) ^ 2 :=
          hcs.trans hprod
        have hnn_sum : 0 ≤ ∑ i ∈ I, |(S_A_inv *ᵥ u i) x| * |(T_B *ᵥ v i) y| :=
          Finset.sum_nonneg fun _ _ => mul_nonneg (abs_nonneg _) (abs_nonneg _)
        nlinarith [Real.sqrt_nonneg M]
      calc |∑ i ∈ I, (S_A_inv *ᵥ u i) x * (T_B *ᵥ v i) y|
          ≤ ∑ i ∈ I, |(S_A_inv *ᵥ u i) x * (T_B *ᵥ v i) y| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ i ∈ I, |(S_A_inv *ᵥ u i) x| * |(T_B *ᵥ v i) y| :=
            Finset.sum_congr rfl fun _ _ => abs_mul _ _
        _ ≤ Real.sqrt M := habs_le
    have hsum_s_le : ∑ k : A, s k ≤ Real.sqrt M * ∑ x ∈ A, ∑ y ∈ Aᶜ, |X x y| := by
      calc ∑ k : A, s k
          = ∑ x : A, ∑ y : (Aᶜ : Finset ι),
              X_AB x y * ∑ i ∈ I, (S_A_inv *ᵥ u i) x * (T_B *ᵥ v i) y := hsum_s_eq
        _ ≤ ∑ x : A, ∑ y : (Aᶜ : Finset ι),
              |X_AB x y * ∑ i ∈ I, (S_A_inv *ᵥ u i) x * (T_B *ᵥ v i) y| :=
            Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ => le_abs_self _
        _ ≤ ∑ x : A, ∑ y : (Aᶜ : Finset ι), |X_AB x y| * Real.sqrt M := by
            refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
            rw [abs_mul]
            exact mul_le_mul_of_nonneg_left (hcoeff_bound x y) (abs_nonneg _)
        _ = Real.sqrt M * ∑ x : A, ∑ y : (Aᶜ : Finset ι), |X_AB x y| := by
            simp_rw [mul_comm _ (Real.sqrt M), ← Finset.mul_sum]
        _ = Real.sqrt M * ∑ x ∈ A, ∑ y ∈ Aᶜ, |X x y| := by
            congr 1
            simp only [X_AB, blockOffDiag, Matrix.submatrix_apply]
            rw [Finset.sum_coe_sort A (fun x => ∑ y : (Aᶜ : Finset ι), |X x y.val|)]
            exact Finset.sum_congr rfl fun x _ =>
              Finset.sum_coe_sort (Aᶜ) (fun y => |X x y|)
    have hge1 : (1 : ℝ) ≤ Real.sqrt (Real.sqrt (M / g)) := by
      have hMg : (1 : ℝ) ≤ M / g := (one_le_div hg).mpr hgM
      have h1 : (1 : ℝ) ≤ Real.sqrt (M / g) := by
        calc (1 : ℝ) = Real.sqrt 1 := by norm_num
          _ ≤ Real.sqrt (M / g) := Real.sqrt_le_sqrt hMg
      calc (1 : ℝ) = Real.sqrt 1 := by norm_num
        _ ≤ Real.sqrt (Real.sqrt (M / g)) := Real.sqrt_le_sqrt h1
    have hsum_cut_nn : 0 ≤ ∑ x ∈ A, ∑ y ∈ Aᶜ, |X x y| :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
    calc gaussianGroundEntropy V A
        = ∑ k : A, bosonicModeEntropy (symplecticEigenvalue hK k) := htr
      _ ≤ ∑ k : A, 2 * s k := Finset.sum_le_sum fun k _ => (hmode k).2.2.2.2.2.2
      _ = 2 * ∑ k : A, s k := (Finset.mul_sum _ _ _).symm
      _ ≤ 2 * (Real.sqrt M * ∑ x ∈ A, ∑ y ∈ Aᶜ, |X x y|) :=
          mul_le_mul_of_nonneg_left hsum_s_le (by norm_num)
      _ = (2 * Real.sqrt M) * 1 * ∑ x ∈ A, ∑ y ∈ Aᶜ, |X x y| := by ring
      _ ≤ (2 * Real.sqrt M) * Real.sqrt (Real.sqrt (M / g)) * ∑ x ∈ A, ∑ y ∈ Aᶜ, |X x y| := by
          refine mul_le_mul_of_nonneg_right ?_ hsum_cut_nn
          exact mul_le_mul_of_nonneg_left hge1 (by positivity)
      _ = 2 * Real.sqrt M * Real.sqrt (Real.sqrt (M / g)) * ∑ x ∈ A, ∑ y ∈ Aᶜ, |X x y| := by
          ring
  exact ⟨hK, hK_pos, hSA_sq, hSA_KA, hWill, hmode, htr, hent_nn, hzero_iff, hcut⟩

private lemma cast_natAbs_sub_eq_chainDist (n : ℕ) (a b : Fin n) :
    ((Int.natAbs ((a.val : ℤ) - (b.val : ℤ)) : ℕ) : ℝ) = (chainDist n).dist a b := by
  unfold chainDist
  dsimp only
  by_cases h : a.val ≤ b.val
  · have hnat : Int.natAbs ((a.val : ℤ) - (b.val : ℤ)) = b.val - a.val := by omega
    rw [hnat, Nat.cast_sub h, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr h))]
  · have hlt : b.val ≤ a.val := by omega
    have hnat : Int.natAbs ((a.val : ℤ) - (b.val : ℤ)) = a.val - b.val := by omega
    rw [hnat, Nat.cast_sub hlt, abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hlt))]

private lemma chain_boundary_crossing_nat (n : ℕ) (A : Finset (Fin n)) {x y : Fin n}
    (hx : x ∈ A) (hy : y ∈ Aᶜ) :
    ∃ u ∈ innerBoundary (chainAdj n) A,
      Int.natAbs ((x.val : ℤ) - (u.val : ℤ)) + Int.natAbs ((u.val : ℤ) - (y.val : ℤ)) ≤
        Int.natAbs ((x.val : ℤ) - (y.val : ℤ)) := by
  classical
  have hind : ∀ k : ℕ, ∀ x : Fin n, x ∈ A → Int.natAbs ((x.val : ℤ) - (y.val : ℤ)) = k →
      ∃ u ∈ innerBoundary (chainAdj n) A,
        Int.natAbs ((x.val : ℤ) - (u.val : ℤ)) + Int.natAbs ((u.val : ℤ) - (y.val : ℤ)) ≤
          Int.natAbs ((x.val : ℤ) - (y.val : ℤ)) := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro x hx hdist
      have hne : x.val ≠ y.val := fun h => (Finset.mem_compl.mp hy) (Fin.ext h ▸ hx)
      let x' : Fin n :=
        if hlt : x.val < y.val then ⟨x.val + 1, lt_of_le_of_lt hlt y.isLt⟩
        else ⟨x.val - 1, lt_of_le_of_lt (Nat.sub_le _ _) x.isLt⟩
      have hx'v : x'.val = if x.val < y.val then x.val + 1 else x.val - 1 := by
        simp only [x']; split_ifs <;> rfl
      have hstep : Int.natAbs ((x.val : ℤ) - (x'.val : ℤ)) = 1 := by
        rw [hx'v]; split_ifs <;> omega
      have hdec : Int.natAbs ((x'.val : ℤ) - (y.val : ℤ)) + 1 =
          Int.natAbs ((x.val : ℤ) - (y.val : ℤ)) := by
        rw [hx'v]; split_ifs <;> omega
      have hadj : chainAdj n x x' := by
        unfold chainAdj
        rw [← cast_natAbs_sub_eq_chainDist, hstep, Nat.cast_one]
      by_cases hx' : x' ∈ A
      · have hlt_k : Int.natAbs ((x'.val : ℤ) - (y.val : ℤ)) < k := by omega
        obtain ⟨u, hu, htri⟩ := ih (Int.natAbs ((x'.val : ℤ) - (y.val : ℤ))) hlt_k x' hx' rfl
        refine ⟨u, hu, ?_⟩
        omega
      · refine ⟨x, ?_, ?_⟩
        · simp only [innerBoundary, Finset.mem_filter]
          exact ⟨hx, x', Finset.mem_compl.mpr hx', hadj⟩
        · omega
  exact hind (Int.natAbs ((x.val : ℤ) - (y.val : ℤ))) x hx rfl

private lemma oneDim_pow_sum_erase_le (n : ℕ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (u : Fin n) :
    ∑ j ∈ Finset.univ.erase u, r ^ Int.natAbs ((u.val : ℤ) - (j.val : ℤ)) ≤ 2 * r / (1 - r) := by
  have h1r_pos : 0 < 1 - r := sub_pos.mpr hr1
  have hgeom : ∀ m : ℕ, ∑ k ∈ Finset.range m, r * r ^ k ≤ r / (1 - r) := fun m => by
    rw [← Finset.mul_sum, geom_sum_eq hr1.ne]
    have hpow : 0 ≤ r ^ m := pow_nonneg hr0 m
    have h1 : (r ^ m - 1) / (r - 1) = (1 - r ^ m) / (1 - r) := by
      have hne : r - 1 ≠ 0 := by linarith
      field_simp [hne, h1r_pos.ne']
      ring
    rw [h1]
    have hle : (1 - r ^ m) / (1 - r) ≤ 1 / (1 - r) :=
      div_le_div_of_nonneg_right (by linarith) h1r_pos.le
    calc r * ((1 - r ^ m) / (1 - r)) ≤ r * (1 / (1 - r)) := mul_le_mul_of_nonneg_left hle hr0
      _ = r / (1 - r) := by ring
  have hpart : Finset.univ.erase u =
      (Finset.univ.filter fun j : Fin n => j.val < u.val) ∪
      (Finset.univ.filter fun j : Fin n => u.val < j.val) := by
    ext j
    simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union, Finset.mem_filter,
      true_and, ne_eq, Fin.ext_iff]
    omega
  have hdisj : Disjoint (Finset.univ.filter fun j : Fin n => j.val < u.val)
      (Finset.univ.filter fun j : Fin n => u.val < j.val) := by
    rw [Finset.disjoint_left]
    intro j hj1 hj2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj1 hj2
    omega
  rw [hpart, Finset.sum_union hdisj]
  have hleft : ∑ j ∈ Finset.univ.filter (fun j : Fin n => j.val < u.val),
      r ^ Int.natAbs ((u.val : ℤ) - (j.val : ℤ)) ≤ r / (1 - r) := by
    have hterm : ∀ j ∈ Finset.univ.filter (fun j : Fin n => j.val < u.val),
        r ^ Int.natAbs ((u.val : ℤ) - (j.val : ℤ)) = r * r ^ (u.val - j.val - 1) := fun j hj => by
      have hlt : j.val < u.val := (Finset.mem_filter.mp hj).2
      have hd : Int.natAbs ((u.val : ℤ) - (j.val : ℤ)) = (u.val - j.val - 1) + 1 := by omega
      rw [hd, pow_succ']
    rw [Finset.sum_congr rfl hterm]
    have hinj : ∀ a ∈ Finset.univ.filter (fun j : Fin n => j.val < u.val),
        ∀ b ∈ Finset.univ.filter (fun j : Fin n => j.val < u.val),
        u.val - a.val - 1 = u.val - b.val - 1 → a = b := by
      intro a ha b hb hab
      have ha' : a.val < u.val := (Finset.mem_filter.mp ha).2
      have hb' : b.val < u.val := (Finset.mem_filter.mp hb).2
      exact Fin.ext (by omega)
    have hmaps : Finset.image (fun j : Fin n => u.val - j.val - 1)
        (Finset.univ.filter fun j : Fin n => j.val < u.val) ⊆ Finset.range u.val := by
      intro k hk
      rw [Finset.mem_image] at hk
      obtain ⟨j, hj, rfl⟩ := hk
      have hlt : j.val < u.val := (Finset.mem_filter.mp hj).2
      rw [Finset.mem_range]; omega
    calc ∑ j ∈ Finset.univ.filter (fun j : Fin n => j.val < u.val), r * r ^ (u.val - j.val - 1)
        = ∑ k ∈ Finset.image (fun j : Fin n => u.val - j.val - 1)
            (Finset.univ.filter fun j : Fin n => j.val < u.val), r * r ^ k :=
          (Finset.sum_image (f := fun k => r * r ^ k) hinj).symm
      _ ≤ ∑ k ∈ Finset.range u.val, r * r ^ k :=
          Finset.sum_le_sum_of_subset_of_nonneg hmaps fun _ _ _ => by positivity
      _ ≤ r / (1 - r) := hgeom u.val
  have hright : ∑ j ∈ Finset.univ.filter (fun j : Fin n => u.val < j.val),
      r ^ Int.natAbs ((u.val : ℤ) - (j.val : ℤ)) ≤ r / (1 - r) := by
    have hterm : ∀ j ∈ Finset.univ.filter (fun j : Fin n => u.val < j.val),
        r ^ Int.natAbs ((u.val : ℤ) - (j.val : ℤ)) = r * r ^ (j.val - u.val - 1) := fun j hj => by
      have hgt : u.val < j.val := (Finset.mem_filter.mp hj).2
      have hd : Int.natAbs ((u.val : ℤ) - (j.val : ℤ)) = (j.val - u.val - 1) + 1 := by omega
      rw [hd, pow_succ']
    rw [Finset.sum_congr rfl hterm]
    have hinj : ∀ a ∈ Finset.univ.filter (fun j : Fin n => u.val < j.val),
        ∀ b ∈ Finset.univ.filter (fun j : Fin n => u.val < j.val),
        a.val - u.val - 1 = b.val - u.val - 1 → a = b := by
      intro a ha b hb hab
      have ha' : u.val < a.val := (Finset.mem_filter.mp ha).2
      have hb' : u.val < b.val := (Finset.mem_filter.mp hb).2
      exact Fin.ext (by omega)
    have hmaps : Finset.image (fun j : Fin n => j.val - u.val - 1)
        (Finset.univ.filter fun j : Fin n => u.val < j.val) ⊆ Finset.range n := by
      intro k hk
      rw [Finset.mem_image] at hk
      obtain ⟨j, hj, rfl⟩ := hk
      have hgt : u.val < j.val := (Finset.mem_filter.mp hj).2
      rw [Finset.mem_range]; have := j.isLt; omega
    calc ∑ j ∈ Finset.univ.filter (fun j : Fin n => u.val < j.val), r * r ^ (j.val - u.val - 1)
        = ∑ k ∈ Finset.image (fun j : Fin n => j.val - u.val - 1)
            (Finset.univ.filter fun j : Fin n => u.val < j.val), r * r ^ k :=
          (Finset.sum_image (f := fun k => r * r ^ k) hinj).symm
      _ ≤ ∑ k ∈ Finset.range n, r * r ^ k :=
          Finset.sum_le_sum_of_subset_of_nonneg hmaps fun _ _ _ => by positivity
      _ ≤ r / (1 - r) := hgeom n
  have htwo : r / (1 - r) + r / (1 - r) = 2 * r / (1 - r) := by ring
  linarith

private lemma oneDim_pow_sum_univ_le (n : ℕ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (u : Fin n) :
    ∑ j : Fin n, r ^ Int.natAbs ((u.val : ℤ) - (j.val : ℤ)) ≤ (1 + r) / (1 - r) := by
  have h1r_pos : 0 < 1 - r := sub_pos.mpr hr1
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u)]
  have hu0 : r ^ Int.natAbs ((u.val : ℤ) - (u.val : ℤ)) = 1 := by simp
  rw [hu0]
  have hrest := oneDim_pow_sum_erase_le n hr0 hr1 u
  have heq : 1 + 2 * r / (1 - r) = (1 + r) / (1 - r) := by
    field_simp [h1r_pos.ne']
    ring
  linarith

private lemma chain_cut_geom_sum_le (n : ℕ) (A : Finset (Fin n)) {r : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ∑ x ∈ A, ∑ y ∈ Aᶜ, r ^ Int.natAbs ((x.val : ℤ) - (y.val : ℤ)) ≤
      (2 * r * (1 + r) / (1 - r) ^ 2) * ((innerBoundary (chainAdj n) A).card : ℝ) := by
  have h1r_pos : 0 < 1 - r := sub_pos.mpr hr1
  have hpair : ∀ x ∈ A, ∀ y ∈ Aᶜ,
      r ^ Int.natAbs ((x.val : ℤ) - (y.val : ℤ)) ≤
        ∑ u ∈ innerBoundary (chainAdj n) A,
          r ^ Int.natAbs ((u.val : ℤ) - (x.val : ℤ)) *
            r ^ Int.natAbs ((u.val : ℤ) - (y.val : ℤ)) := by
    intro x hx y hy
    obtain ⟨u, hu, htri⟩ := chain_boundary_crossing_nat n A hx hy
    have hpow : r ^ Int.natAbs ((x.val : ℤ) - (y.val : ℤ)) ≤
        r ^ Int.natAbs ((u.val : ℤ) - (x.val : ℤ)) *
          r ^ Int.natAbs ((u.val : ℤ) - (y.val : ℤ)) := by
      have hsym : Int.natAbs ((u.val : ℤ) - (x.val : ℤ)) =
          Int.natAbs ((x.val : ℤ) - (u.val : ℤ)) := by omega
      rw [hsym, ← pow_add]
      exact pow_le_pow_of_le_one hr0 hr1.le htri
    exact hpow.trans (Finset.single_le_sum
      (fun w _ => mul_nonneg (pow_nonneg hr0 _) (pow_nonneg hr0 _)) hu)
  calc ∑ x ∈ A, ∑ y ∈ Aᶜ, r ^ Int.natAbs ((x.val : ℤ) - (y.val : ℤ))
      ≤ ∑ x ∈ A, ∑ y ∈ Aᶜ, ∑ u ∈ innerBoundary (chainAdj n) A,
          r ^ Int.natAbs ((u.val : ℤ) - (x.val : ℤ)) *
            r ^ Int.natAbs ((u.val : ℤ) - (y.val : ℤ)) :=
        Finset.sum_le_sum fun x hx => Finset.sum_le_sum fun y hy => hpair x hx y hy
    _ = ∑ u ∈ innerBoundary (chainAdj n) A,
          (∑ x ∈ A, r ^ Int.natAbs ((u.val : ℤ) - (x.val : ℤ))) *
          (∑ y ∈ Aᶜ, r ^ Int.natAbs ((u.val : ℤ) - (y.val : ℤ))) := by
        calc ∑ x ∈ A, ∑ y ∈ Aᶜ, ∑ u ∈ innerBoundary (chainAdj n) A,
                r ^ Int.natAbs ((u.val : ℤ) - (x.val : ℤ)) *
                  r ^ Int.natAbs ((u.val : ℤ) - (y.val : ℤ))
            = ∑ x ∈ A, ∑ u ∈ innerBoundary (chainAdj n) A, ∑ y ∈ Aᶜ,
                r ^ Int.natAbs ((u.val : ℤ) - (x.val : ℤ)) *
                  r ^ Int.natAbs ((u.val : ℤ) - (y.val : ℤ)) :=
              Finset.sum_congr rfl fun x _ => Finset.sum_comm
          _ = ∑ u ∈ innerBoundary (chainAdj n) A, ∑ x ∈ A, ∑ y ∈ Aᶜ,
                r ^ Int.natAbs ((u.val : ℤ) - (x.val : ℤ)) *
                  r ^ Int.natAbs ((u.val : ℤ) - (y.val : ℤ)) :=
              Finset.sum_comm
          _ = ∑ u ∈ innerBoundary (chainAdj n) A,
                (∑ x ∈ A, r ^ Int.natAbs ((u.val : ℤ) - (x.val : ℤ))) *
                (∑ y ∈ Aᶜ, r ^ Int.natAbs ((u.val : ℤ) - (y.val : ℤ))) := by
              refine Finset.sum_congr rfl fun u _ => ?_
              simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
    _ ≤ ∑ _u ∈ innerBoundary (chainAdj n) A, 2 * r * (1 + r) / (1 - r) ^ 2 := by
        refine Finset.sum_le_sum fun u hu => ?_
        have huA : u ∈ A := by
          simp only [innerBoundary, Finset.mem_filter] at hu
          exact hu.1
        have hA_le : ∑ x ∈ A, r ^ Int.natAbs ((u.val : ℤ) - (x.val : ℤ)) ≤ (1 + r) / (1 - r) :=
          (Finset.sum_le_univ_sum_of_nonneg fun z => pow_nonneg hr0 _).trans
            (oneDim_pow_sum_univ_le n hr0 hr1 u)
        have hAc_sub : Aᶜ ⊆ Finset.univ.erase u := by
          intro y hy
          refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ y⟩
          intro hEq
          exact Finset.mem_compl.mp hy (hEq ▸ huA)
        have hAc_le : ∑ y ∈ Aᶜ, r ^ Int.natAbs ((u.val : ℤ) - (y.val : ℤ)) ≤ 2 * r / (1 - r) :=
          (Finset.sum_le_sum_of_subset_of_nonneg hAc_sub fun _ _ _ => pow_nonneg hr0 _).trans
            (oneDim_pow_sum_erase_le n hr0 hr1 u)
        have hprod : ((1 + r) / (1 - r)) * (2 * r / (1 - r)) = 2 * r * (1 + r) / (1 - r) ^ 2 := by
          field_simp [h1r_pos.ne']
        rw [← hprod]
        exact mul_le_mul hA_le hAc_le
          (Finset.sum_nonneg fun _ _ => pow_nonneg hr0 _) (div_nonneg (by linarith) h1r_pos.le)
    _ = (2 * r * (1 + r) / (1 - r) ^ 2) * ((innerBoundary (chainAdj n) A).card : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_comm]

private lemma chainInterval_boundary_card_le_two (N a b : ℕ) :
    (innerBoundary (chainAdj N) (chainInterval N a b)).card ≤ 2 := by
  classical
  let B := innerBoundary (chainAdj N) (chainInterval N a b)
  have hsub : B.image Fin.val ⊆ {a, b - 1} := by
    intro k hk
    rw [Finset.mem_image] at hk
    obtain ⟨u, hu, rfl⟩ := hk
    simp only [B, innerBoundary, Finset.mem_filter] at hu
    obtain ⟨huI, v, hvC, hadj⟩ := hu
    simp only [chainInterval, Finset.mem_filter, Finset.mem_univ, true_and] at huI
    have hv_not : ¬ (a ≤ v.val ∧ v.val < b) := by
      simpa [chainInterval] using Finset.mem_compl.mp hvC
    have hd1 : Int.natAbs ((u.val : ℤ) - (v.val : ℤ)) = 1 := by
      have hcast : ((Int.natAbs ((u.val : ℤ) - (v.val : ℤ)) : ℕ) : ℝ) = (1 : ℕ) := by
        rw [cast_natAbs_sub_eq_chainDist, Nat.cast_one]
        exact hadj
      exact Nat.cast_injective hcast
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega
  have hcard : B.card = (B.image Fin.val).card :=
    (Finset.card_image_of_injective B Fin.val_injective).symm
  rw [hcard]
  exact (Finset.card_le_card hsub).trans Finset.card_le_two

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
  have hM : 0 < M := lt_of_lt_of_le hg hgM
  have hq0 : 0 ≤ 1 - g / M := sub_nonneg.mpr ((div_le_one hM).mpr hgM)
  have hq1 : 1 - g / M < 1 := by
    have : 0 < g / M := div_pos hg hM
    linarith
  set r : ℝ := harmonicDecayFactor g M R
  have hr0 : 0 ≤ r := Real.rpow_nonneg hq0 (1 / R)
  have hr1 : r < 1 := Real.rpow_lt_one hq0 hq1 (one_div_pos.mpr hR)
  have h1r_pos : 0 < 1 - r := sub_pos.mpr hr1
  have hconst_nn : 0 ≤ harmonicAreaLawConst1D g M R := by
    unfold harmonicAreaLawConst1D
    have hMg : 0 ≤ M / g := div_nonneg hM.le hg.le
    exact mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
      (div_nonneg (by nlinarith) (sq_nonneg _))
  have hconst_pos : g < M → 0 < harmonicAreaLawConst1D g M R := fun hlt => by
    unfold harmonicAreaLawConst1D
    have hq_pos : 0 < 1 - g / M := sub_pos.mpr ((div_lt_one hM).mpr hlt)
    have hr_pos : 0 < harmonicDecayFactor g M R := Real.rpow_pos_of_pos hq_pos (1 / R)
    have hMg_pos : 0 < M / g := div_pos hM hg
    have hs1 : 0 < Real.sqrt (M / g) := Real.sqrt_pos.mpr hMg_pos
    have hs2 : 0 < Real.sqrt (Real.sqrt (M / g)) := Real.sqrt_pos.mpr hs1
    exact mul_pos (mul_pos hs1 hs2) (div_pos (by nlinarith) (sq_pos_of_pos h1r_pos))
  have hconst_zero : g = M → harmonicAreaLawConst1D g M R = 0 := fun heq => by
    unfold harmonicAreaLawConst1D harmonicDecayFactor
    rw [heq, div_self hM.ne', sub_self, Real.zero_rpow (one_div_pos.mpr hR).ne']
    ring
  refine ⟨hconst_nn, hconst_pos, hconst_zero, fun N V hV hlow hhigh hrange => ?_⟩
  have harea : ∀ A : Finset (Fin N),
      gaussianGroundEntropy V A ≤
        harmonicAreaLawConst1D g M R * ((innerBoundary (chainAdj N) A).card : ℝ) := by
    intro A
    rcases eq_or_lt_of_le hgM with heq | hlt
    · have hVeq : V = g • (1 : Matrix (Fin N) (Fin N) ℝ) := by
        have hall : ∀ k : Fin N, hV.eigenvalues k = g := fun k =>
          le_antisymm (heq ▸ hhigh k) (hlow k)
        have h1 := cfc_eq_smul_one_of_const hV (f := id) (c := g) hall
        simpa [cfc_id' ℝ V hV.isSelfAdjoint] using h1
      have hoff : blockOffDiag V A = 0 := by
        ext x y
        have hne : x.val ≠ y.val := fun h => (Finset.mem_compl.mp y.property) (h ▸ x.property)
        simp [hVeq, blockOffDiag, hne]
      obtain ⟨_, _, _, _, _, _, _, _, hzero_iff, _⟩ :=
        gaussianGroundEntropy_symplectic_and_cut_bound V hV g M hg hgM hlow hhigh A
      rw [hzero_iff.mpr hoff, hconst_zero heq, zero_mul]
    · obtain ⟨_, _, _, _, _, _, _, _, _, hcut⟩ :=
        gaussianGroundEntropy_symplectic_and_cut_bound V hV g M hg hgM hlow hhigh A
      have hdecay := (gaussian_oscillator_sqrt_invSqrt_exp_decay (chainDist N) V hV g M R
        hg hgM hR hlow hhigh hrange).2.2.2.2.2.2.2
      have hq_pos : 0 < 1 - g / M := sub_pos.mpr ((div_lt_one hM).mpr hlt)
      have hentry : ∀ x y : Fin N,
          |gaussianPosCov V x y| ≤
            (Real.sqrt (1 / g) / 2) * r ^ Int.natAbs ((x.val : ℤ) - (y.val : ℤ)) := fun x y => by
        have h1 := (hdecay x y).1
        have hrpow : (1 - g / M) ^ ((chainDist N).dist x y / R) =
            r ^ Int.natAbs ((x.val : ℤ) - (y.val : ℤ)) := by
          have hd_div : (chainDist N).dist x y / R =
              (1 / R) * ((Int.natAbs ((x.val : ℤ) - (y.val : ℤ)) : ℕ) : ℝ) := by
            rw [← cast_natAbs_sub_eq_chainDist N x y]; ring
          rw [hd_div, Real.rpow_mul hq_pos.le, Real.rpow_natCast]
          rfl
        simpa only [hrpow] using h1
      have hsum_cut : ∑ x ∈ A, ∑ y ∈ Aᶜ, |gaussianPosCov V x y| ≤
          (Real.sqrt (1 / g) / 2) *
            ((2 * r * (1 + r) / (1 - r) ^ 2) * ((innerBoundary (chainAdj N) A).card : ℝ)) := by
        calc ∑ x ∈ A, ∑ y ∈ Aᶜ, |gaussianPosCov V x y|
            ≤ ∑ x ∈ A, ∑ y ∈ Aᶜ,
                (Real.sqrt (1 / g) / 2) * r ^ Int.natAbs ((x.val : ℤ) - (y.val : ℤ)) :=
              Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => hentry x y
          _ = (Real.sqrt (1 / g) / 2) *
                ∑ x ∈ A, ∑ y ∈ Aᶜ, r ^ Int.natAbs ((x.val : ℤ) - (y.val : ℤ)) := by
              simp_rw [← Finset.mul_sum]
          _ ≤ (Real.sqrt (1 / g) / 2) *
                ((2 * r * (1 + r) / (1 - r) ^ 2) * ((innerBoundary (chainAdj N) A).card : ℝ)) :=
              mul_le_mul_of_nonneg_left (chain_cut_geom_sum_le N A hr0 hr1) (by positivity)
      have hpref : 2 * Real.sqrt M * Real.sqrt (Real.sqrt (M / g)) * (Real.sqrt (1 / g) / 2) =
          Real.sqrt (M / g) * Real.sqrt (Real.sqrt (M / g)) := by
        have hsqrt_div : Real.sqrt M * Real.sqrt (1 / g) = Real.sqrt (M / g) := by
          rw [← Real.sqrt_mul hM.le, mul_one_div]
        calc 2 * Real.sqrt M * Real.sqrt (Real.sqrt (M / g)) * (Real.sqrt (1 / g) / 2)
            = (Real.sqrt M * Real.sqrt (1 / g)) * Real.sqrt (Real.sqrt (M / g)) := by ring
          _ = Real.sqrt (M / g) * Real.sqrt (Real.sqrt (M / g)) := by rw [hsqrt_div]
      calc gaussianGroundEntropy V A
          ≤ 2 * Real.sqrt M * Real.sqrt (Real.sqrt (M / g)) *
              ∑ x ∈ A, ∑ y ∈ Aᶜ, |gaussianPosCov V x y| := hcut
        _ ≤ 2 * Real.sqrt M * Real.sqrt (Real.sqrt (M / g)) *
              ((Real.sqrt (1 / g) / 2) *
                ((2 * r * (1 + r) / (1 - r) ^ 2) * ((innerBoundary (chainAdj N) A).card : ℝ))) :=
            mul_le_mul_of_nonneg_left hsum_cut (by positivity)
        _ = (2 * Real.sqrt M * Real.sqrt (Real.sqrt (M / g)) * (Real.sqrt (1 / g) / 2)) *
              (2 * r * (1 + r) / (1 - r) ^ 2) * ((innerBoundary (chainAdj N) A).card : ℝ) := by
            ring
        _ = harmonicAreaLawConst1D g M R * ((innerBoundary (chainAdj N) A).card : ℝ) := by
            rw [hpref]; rfl
  refine ⟨harea, fun a b => ?_⟩
  have hcard := chainInterval_boundary_card_le_two N a b
  refine ⟨hcard, ?_⟩
  have hcardR : ((innerBoundary (chainAdj N) (chainInterval N a b)).card : ℝ) ≤ 2 := by
    exact_mod_cast hcard
  calc gaussianGroundEntropy V (chainInterval N a b)
      ≤ harmonicAreaLawConst1D g M R *
          ((innerBoundary (chainAdj N) (chainInterval N a b)).card : ℝ) :=
        harea (chainInterval N a b)
    _ ≤ harmonicAreaLawConst1D g M R * 2 := mul_le_mul_of_nonneg_left hcardR hconst_nn
    _ = 2 * harmonicAreaLawConst1D g M R := by ring

private lemma eigenvalues_bounds_of_row_sum {ι : Type u} [Fintype ι] [DecidableEq ι]
    {V : Matrix ι ι ℝ} (hV : V.IsHermitian) {c B : ℝ}
    (hrow : ∀ i : ι, ∑ j : ι, |(V - c • (1 : Matrix ι ι ℝ)) i j| ≤ B) (k : ι) :
    c - B ≤ hV.eigenvalues k ∧ hV.eigenvalues k ≤ c + B := by
  set H : Matrix ι ι ℝ := V - c • (1 : Matrix ι ι ℝ)
  have hH_sym : ∀ i j : ι, H j i = H i j := fun i j => by
    have hVsym : V j i = V i j := congrFun₂ (isHermitian_transpose_eq hV).symm j i
    simp only [H, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    by_cases hij : j = i
    · subst hij; simp
    · have hji : i ≠ j := Ne.symm hij
      simp [hij, hji, hVsym]
  refine eigenvalues_bounds_of_dotProduct_mulVec hV (fun v => ?_) k
  have habs : |v ⬝ᵥ (H *ᵥ v)| ≤ B * (v ⬝ᵥ v) := by
    have hexp : v ⬝ᵥ (H *ᵥ v) = ∑ i : ι, ∑ j : ι, H i j * (v i * v j) := by
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    have hsum1 : ∑ i : ι, ∑ j : ι, |H i j| * ((v i ^ 2 + v j ^ 2) / 2) =
        ∑ i : ι, (∑ j : ι, |H i j|) * v i ^ 2 := by
      have hsplit : ∑ i : ι, ∑ j : ι, |H i j| * ((v i ^ 2 + v j ^ 2) / 2) =
          (∑ i : ι, ∑ j : ι, |H i j| * (v i ^ 2 / 2)) +
          (∑ i : ι, ∑ j : ι, |H i j| * (v j ^ 2 / 2)) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ => by ring
      rw [hsplit, Finset.sum_comm (f := fun i j => |H i j| * (v j ^ 2 / 2))]
      have hswap : ∑ j : ι, ∑ i : ι, |H i j| * (v j ^ 2 / 2) =
          ∑ i : ι, ∑ j : ι, |H i j| * (v i ^ 2 / 2) :=
        Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hH_sym]
      rw [hswap, ← two_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ => by ring
    calc |v ⬝ᵥ (H *ᵥ v)|
        = |∑ i : ι, ∑ j : ι, H i j * (v i * v j)| := by rw [hexp]
      _ ≤ ∑ i : ι, |∑ j : ι, H i j * (v i * v j)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : ι, ∑ j : ι, |H i j * (v i * v j)| :=
          Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : ι, ∑ j : ι, |H i j| * ((v i ^ 2 + v j ^ 2) / 2) := by
          refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
          rw [abs_mul, abs_mul]
          refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          nlinarith [sq_nonneg (|v i| - |v j|), sq_abs (v i), sq_abs (v j)]
      _ = ∑ i : ι, (∑ j : ι, |H i j|) * v i ^ 2 := hsum1
      _ ≤ ∑ i : ι, B * v i ^ 2 :=
          Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hrow i) (sq_nonneg _)
      _ = B * (v ⬝ᵥ v) := by
          rw [← Finset.mul_sum]; congr 1
          simp only [dotProduct, sq]
  have hrel : v ⬝ᵥ (V *ᵥ v) = c * (v ⬝ᵥ v) + v ⬝ᵥ (H *ᵥ v) := by
    have hVeq : V = c • (1 : Matrix ι ι ℝ) + H := by simp [H]
    conv_lhs => rw [hVeq]
    rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_add,
      dotProduct_smul, smul_eq_mul]
  have hbounds := abs_le.mp habs
  constructor <;> linarith

private lemma cfc_of_two_roots {ι : Type u} [Fintype ι] [DecidableEq ι]
    {V : Matrix ι ι ℝ} (hV : V.IsHermitian) {a b : ℝ} (hab : a ≠ b)
    (hpoly : (V - a • (1 : Matrix ι ι ℝ)) * (V - b • (1 : Matrix ι ι ℝ)) = 0) (f : ℝ → ℝ) :
    cfc f V = ((f b - f a) / (b - a)) • V +
      ((b * f a - a * f b) / (b - a)) • (1 : Matrix ι ι ℝ) := by
  have hspec : ∀ t ∈ spectrum ℝ V, t = a ∨ t = b := by
    intro t ht
    obtain ⟨k, rfl⟩ := hV.spectrum_real_eq_range_eigenvalues ▸ ht
    set v : ι → ℝ := (hV.eigenvectorBasis k).ofLp
    have hv1 : v ⬝ᵥ v = 1 := by simpa using eigenvectorBasis_dotProduct_eq_ite hV k k
    have hv_eig : V *ᵥ v = hV.eigenvalues k • v := hV.mulVec_eigenvectorBasis k
    have hstep : ∀ s : ℝ, (V - s • (1 : Matrix ι ι ℝ)) *ᵥ v = (hV.eigenvalues k - s) • v :=
      fun s => by
        rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hv_eig, ← sub_smul]
    have hzero : ((V - a • 1) * (V - b • 1)) *ᵥ v = 0 := by rw [hpoly, Matrix.zero_mulVec]
    have hact : ((V - a • 1) * (V - b • 1)) *ᵥ v =
        ((hV.eigenvalues k - a) * (hV.eigenvalues k - b)) • v := by
      rw [← Matrix.mulVec_mulVec, hstep b, Matrix.mulVec_smul, hstep a, smul_smul, mul_comm]
    rw [hact] at hzero
    have hdot : v ⬝ᵥ (((hV.eigenvalues k - a) * (hV.eigenvalues k - b)) • v) = 0 := by
      rw [hzero, dotProduct_zero]
    rw [dotProduct_smul, hv1, smul_eq_mul, mul_one] at hdot
    rcases mul_eq_zero.mp hdot with h1 | h2
    · exact Or.inl (sub_eq_zero.mp h1)
    · exact Or.inr (sub_eq_zero.mp h2)
  have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  have hcongr : cfc f V =
      cfc (fun t : ℝ => ((f b - f a) / (b - a)) * t + (b * f a - a * f b) / (b - a)) V := by
    refine cfc_congr fun t ht => ?_
    rcases hspec t ht with rfl | rfl <;> (field_simp [hba]; ring)
  rw [hcongr, cfc_add V (fun t => ((f b - f a) / (b - a)) * t)
    (fun _ => (b * f a - a * f b) / (b - a))
    (V.finite_real_spectrum.continuousOn _) (V.finite_real_spectrum.continuousOn _),
    cfc_const_mul ((f b - f a) / (b - a)) (fun t : ℝ => t) V
      (V.finite_real_spectrum.continuousOn _),
    cfc_id' ℝ V hV.isSelfAdjoint,
    cfc_const ((b * f a - a * f b) / (b - a)) V hV.isSelfAdjoint,
    Algebra.algebraMap_eq_smul_one]

private lemma cfc_of_three_roots {ι : Type u} [Fintype ι] [DecidableEq ι]
    {V : Matrix ι ι ℝ} (hV : V.IsHermitian) {a b c : ℝ}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hpoly : (V - a • (1 : Matrix ι ι ℝ)) * (V - b • (1 : Matrix ι ι ℝ)) *
      (V - c • (1 : Matrix ι ι ℝ)) = 0) (f : ℝ → ℝ) :
    cfc f V =
      (f a / ((a - b) * (a - c))) • ((V - b • 1) * (V - c • 1)) +
      (f b / ((b - a) * (b - c))) • ((V - a • 1) * (V - c • 1)) +
      (f c / ((c - a) * (c - b))) • ((V - a • 1) * (V - b • 1)) := by
  have hspec : ∀ t ∈ spectrum ℝ V, t = a ∨ t = b ∨ t = c := by
    intro t ht
    obtain ⟨k, rfl⟩ := hV.spectrum_real_eq_range_eigenvalues ▸ ht
    set v : ι → ℝ := (hV.eigenvectorBasis k).ofLp
    have hv1 : v ⬝ᵥ v = 1 := by simpa using eigenvectorBasis_dotProduct_eq_ite hV k k
    have hv_eig : V *ᵥ v = hV.eigenvalues k • v := hV.mulVec_eigenvectorBasis k
    have hstep : ∀ s : ℝ, (V - s • (1 : Matrix ι ι ℝ)) *ᵥ v = (hV.eigenvalues k - s) • v :=
      fun s => by
        rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hv_eig, ← sub_smul]
    have hzero : ((V - a • 1) * (V - b • 1) * (V - c • 1)) *ᵥ v = 0 := by
      rw [hpoly, Matrix.zero_mulVec]
    have hact : ((V - a • 1) * (V - b • 1) * (V - c • 1)) *ᵥ v =
        ((hV.eigenvalues k - a) * (hV.eigenvalues k - b) * (hV.eigenvalues k - c)) • v := by
      rw [← Matrix.mulVec_mulVec, hstep c, Matrix.mulVec_smul, ← Matrix.mulVec_mulVec,
        hstep b, Matrix.mulVec_smul, hstep a, smul_smul, smul_smul]
      congr 1; ring
    rw [hact] at hzero
    have hdot : v ⬝ᵥ (((hV.eigenvalues k - a) * (hV.eigenvalues k - b) *
        (hV.eigenvalues k - c)) • v) = 0 := by
      rw [hzero, dotProduct_zero]
    rw [dotProduct_smul, hv1, smul_eq_mul, mul_one] at hdot
    rcases mul_eq_zero.mp hdot with h12 | h3
    · rcases mul_eq_zero.mp h12 with h1 | h2
      · exact Or.inl (sub_eq_zero.mp h1)
      · exact Or.inr (Or.inl (sub_eq_zero.mp h2))
    · exact Or.inr (Or.inr (sub_eq_zero.mp h3))
  have hlin : ∀ r : ℝ, cfc (fun t : ℝ => t - r) V = V - r • (1 : Matrix ι ι ℝ) := fun r => by
    rw [cfc_sub (fun t : ℝ => t) (fun _ => r) V
      (V.finite_real_spectrum.continuousOn _) (V.finite_real_spectrum.continuousOn _),
      cfc_id' ℝ V hV.isSelfAdjoint, cfc_const r V hV.isSelfAdjoint,
      Algebra.algebraMap_eq_smul_one]
  have hquad : ∀ r s : ℝ, cfc (fun t : ℝ => (t - r) * (t - s)) V =
      (V - r • (1 : Matrix ι ι ℝ)) * (V - s • (1 : Matrix ι ι ℝ)) := fun r s => by
    rw [← cfc_mul_cfc_real V (fun t => t - r) (fun t => t - s), hlin r, hlin s]
  set ca : ℝ := f a / ((a - b) * (a - c))
  set cb : ℝ := f b / ((b - a) * (b - c))
  set cc : ℝ := f c / ((c - a) * (c - b))
  have hcongr : cfc f V = cfc (fun t : ℝ =>
      ca * ((t - b) * (t - c)) + cb * ((t - a) * (t - c)) + cc * ((t - a) * (t - b))) V := by
    refine cfc_congr fun t ht => ?_
    rcases hspec t ht with ht_eq | ht_eq | ht_eq
    · rw [ht_eq]
      simp only [ca, cb, cc, sub_self, zero_mul, mul_zero, add_zero]
      have hd : (a - b) * (a - c) ≠ 0 := mul_ne_zero (sub_ne_zero.mpr hab) (sub_ne_zero.mpr hac)
      field_simp [hd]
    · rw [ht_eq]
      simp only [ca, cb, cc, sub_self, zero_mul, mul_zero, zero_add, add_zero]
      have hd : (b - a) * (b - c) ≠ 0 :=
        mul_ne_zero (sub_ne_zero.mpr hab.symm) (sub_ne_zero.mpr hbc)
      field_simp [hd]
    · rw [ht_eq]
      simp only [ca, cb, cc, sub_self, mul_zero, zero_add]
      have hd : (c - a) * (c - b) ≠ 0 :=
        mul_ne_zero (sub_ne_zero.mpr hac.symm) (sub_ne_zero.mpr hbc.symm)
      field_simp [hd]
  rw [hcongr,
    cfc_add V (fun t => ca * ((t - b) * (t - c)) + cb * ((t - a) * (t - c)))
      (fun t => cc * ((t - a) * (t - b)))
      (V.finite_real_spectrum.continuousOn _) (V.finite_real_spectrum.continuousOn _),
    cfc_add V (fun t => ca * ((t - b) * (t - c))) (fun t => cb * ((t - a) * (t - c)))
      (V.finite_real_spectrum.continuousOn _) (V.finite_real_spectrum.continuousOn _),
    cfc_const_mul ca (fun t => (t - b) * (t - c)) V (V.finite_real_spectrum.continuousOn _),
    cfc_const_mul cb (fun t => (t - a) * (t - c)) V (V.finite_real_spectrum.continuousOn _),
    cfc_const_mul cc (fun t => (t - a) * (t - b)) V (V.finite_real_spectrum.continuousOn _),
    hquad b c, hquad a c, hquad a b]

private lemma cfc_smul_one_real {ι : Type u} [Fintype ι] [DecidableEq ι]
    (c : ℝ) (f : ℝ → ℝ) :
    cfc f (c • (1 : Matrix ι ι ℝ)) = f c • (1 : Matrix ι ι ℝ) := by
  have hH : (c • (1 : Matrix ι ι ℝ)).IsHermitian := by
    ext i j
    simp [Matrix.one_apply]
  have heig : ∀ k : ι, hH.eigenvalues k = c := fun k => by
    have hb := eigenvalues_bounds_of_dotProduct_mulVec hH (lo := c) (hi := c) (fun v => by
      rw [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
      exact ⟨le_rfl, le_rfl⟩) k
    linarith
  exact cfc_eq_smul_one_of_const hH (fun k => by rw [heig k])

private lemma gaussianGroundEntropy_of_blocks_smul_one {ι : Type u} [Fintype ι] [DecidableEq ι]
    (V : Matrix ι ι ℝ) (A : Finset ι) {x₀ p₀ r : ℝ} (hx0 : 0 ≤ x₀) (hr : 0 ≤ r)
    (hsq : r ^ 2 = x₀ * p₀)
    (hXA : blockDiag (gaussianPosCov V) A = x₀ • (1 : Matrix A A ℝ))
    (hPA : blockDiag (gaussianMomCov V) A = p₀ • (1 : Matrix A A ℝ)) :
    gaussianGroundEntropy V A = (A.card : ℝ) * bosonicModeEntropy r := by
  have hSA : posCovBlockSqrt V A = Real.sqrt x₀ • (1 : Matrix A A ℝ) := by
    unfold posCovBlockSqrt
    rw [hXA, cfc_smul_one_real]
  have hKA : symplecticSqBlock V A = (x₀ * p₀) • (1 : Matrix A A ℝ) := by
    unfold symplecticSqBlock
    rw [hSA, hPA]
    simp only [Matrix.mul_smul, Matrix.mul_one, smul_smul]
    congr 1
    calc Real.sqrt x₀ * (p₀ * Real.sqrt x₀) = (Real.sqrt x₀ * Real.sqrt x₀) * p₀ := by ring
      _ = x₀ * p₀ := by rw [Real.mul_self_sqrt hx0]
  unfold gaussianGroundEntropy
  rw [hKA, cfc_smul_one_real, ← hsq, Real.sqrt_sq hr, Matrix.trace_smul, Matrix.trace_one,
    smul_eq_mul, Fintype.card_coe, mul_comm]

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
  have h1 : ∀ N : ℕ, 2 ≤ N →
      (∃ hV : (gappedChainCoupling N).IsHermitian,
        (∀ k : Fin N, (1 : ℝ) ≤ hV.eigenvalues k ∧ hV.eigenvalues k ≤ 5) ∧
        (∀ i j : Fin N, (1 : ℝ) < (chainDist N).dist i j → gappedChainCoupling N i j = 0)) ∧
      (∀ a b : ℕ, a < b → b ≤ N → (0 < a ∨ b < N) →
        0 < gaussianGroundEntropy (gappedChainCoupling N) (chainInterval N a b) ∧
        gaussianGroundEntropy (gappedChainCoupling N) (chainInterval N a b) ≤
          2 * harmonicAreaLawConst1D 1 5 1) := by
    intro N _hN
    have hV : (gappedChainCoupling N).IsHermitian := by
      ext i j
      simp only [Matrix.conjTranspose_apply, gappedChainCoupling, Matrix.of_apply, star_trivial]
      rw [(chainDist N).symm j i]
      by_cases hij : j = i
      · subst hij; simp
      · have hji : i ≠ j := Ne.symm hij
        simp [hij, hji]
    have hrow : ∀ i : Fin N,
        ∑ j : Fin N, |(gappedChainCoupling N - (3 : ℝ) • (1 : Matrix (Fin N) (Fin N) ℝ)) i j| ≤
          2 := by
      intro i
      let S : Finset (Fin N) := Finset.univ.filter fun j : Fin N => (chainDist N).dist i j = 1
      have hterm : ∀ j : Fin N,
          |(gappedChainCoupling N - (3 : ℝ) • (1 : Matrix (Fin N) (Fin N) ℝ)) i j| =
            if j ∈ S then 1 else 0 := fun j => by
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Matrix.sub_apply,
          Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, gappedChainCoupling, Matrix.of_apply]
        by_cases hij : i = j
        · subst hij
          have hd0 : (chainDist N).dist i i = 0 := (chainDist N).self_eq_zero i
          simp [hd0]
        · simp only [hij, ↓reduceIte, mul_zero, sub_zero]
          by_cases hd : (chainDist N).dist i j = 1
          · simp [hd]
          · simp [hd]
      simp_rw [hterm]
      rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_one]
      have hsub : S.image Fin.val ⊆ {i.val - 1, i.val + 1} := by
        intro k hk
        rw [Finset.mem_image] at hk
        obtain ⟨j, hj, rfl⟩ := hk
        have hd : (chainDist N).dist i j = 1 := (Finset.mem_filter.mp hj).2
        have hdNat : Int.natAbs ((i.val : ℤ) - (j.val : ℤ)) = 1 := by
          have hcast : ((Int.natAbs ((i.val : ℤ) - (j.val : ℤ)) : ℕ) : ℝ) = (1 : ℕ) := by
            rw [cast_natAbs_sub_eq_chainDist, Nat.cast_one]; exact hd
          exact Nat.cast_injective hcast
        simp only [Finset.mem_insert, Finset.mem_singleton]
        omega
      have hcard : S.card ≤ 2 := by
        rw [← Finset.card_image_of_injective S Fin.val_injective]
        exact (Finset.card_le_card hsub).trans Finset.card_le_two
      exact_mod_cast hcard
    have heig : ∀ k : Fin N, (1 : ℝ) ≤ hV.eigenvalues k ∧ hV.eigenvalues k ≤ 5 := fun k => by
      have hb := eigenvalues_bounds_of_row_sum hV hrow k
      constructor <;> linarith
    have hrange : ∀ i j : Fin N, (1 : ℝ) < (chainDist N).dist i j →
        gappedChainCoupling N i j = 0 := by
      intro i j hd
      have hne : i ≠ j := by
        intro h; subst h; rw [(chainDist N).self_eq_zero] at hd; linarith
      simp [gappedChainCoupling, hne, ne_of_gt hd]
    refine ⟨⟨hV, heig, hrange⟩, fun a b hab hbN hcut => ?_⟩
    have hlaw := (harmonic_lattice_1d_area_law 1 5 1 (by norm_num) (by norm_num) (by norm_num)).2.2.2
      N (gappedChainCoupling N) hV (fun k => (heig k).1) (fun k => (heig k).2) hrange
    have hub := (hlaw.2 a b).2
    obtain ⟨_, _, _, _, _, _, _, hent_nn, hzero_iff, _⟩ :=
      gaussianGroundEntropy_symplectic_and_cut_bound (gappedChainCoupling N) hV 1 5
        (by norm_num) (by norm_num) (fun k => (heig k).1) (fun k => (heig k).2)
        (chainInterval N a b)
    have hoff_ne : blockOffDiag (gappedChainCoupling N) (chainInterval N a b) ≠ 0 := by
      intro h0
      rcases hcut with ha_pos | hb_lt
      · let x : Fin N := ⟨a, by omega⟩
        let y : Fin N := ⟨a - 1, by omega⟩
        have hx : x ∈ chainInterval N a b := by simp [chainInterval, x]; omega
        have hy : y ∈ (chainInterval N a b)ᶜ := by simp [chainInterval, y]; omega
        have hxy : gappedChainCoupling N x y = 0 := by
          simpa [blockOffDiag] using congrFun₂ h0 ⟨x, hx⟩ ⟨y, hy⟩
        have hne : x ≠ y := by intro h; have := congrArg Fin.val h; simp [x, y] at this; omega
        have hd : (chainDist N).dist x y = 1 := by
          rw [← cast_natAbs_sub_eq_chainDist]
          have : Int.natAbs ((x.val : ℤ) - (y.val : ℤ)) = 1 := by simp only [x, y]; omega
          rw [this, Nat.cast_one]
        simp [gappedChainCoupling, hne, hd] at hxy
      · let x : Fin N := ⟨b - 1, by omega⟩
        let y : Fin N := ⟨b, by omega⟩
        have hx : x ∈ chainInterval N a b := by simp [chainInterval, x]; omega
        have hy : y ∈ (chainInterval N a b)ᶜ := by simp [chainInterval, y]
        have hxy : gappedChainCoupling N x y = 0 := by
          simpa [blockOffDiag] using congrFun₂ h0 ⟨x, hx⟩ ⟨y, hy⟩
        have hne : x ≠ y := by intro h; have := congrArg Fin.val h; simp [x, y] at this; omega
        have hd : (chainDist N).dist x y = 1 := by
          rw [← cast_natAbs_sub_eq_chainDist]
          have : Int.natAbs ((x.val : ℤ) - (y.val : ℤ)) = 1 := by simp only [x, y]; omega
          rw [this, Nat.cast_one]
        simp [gappedChainCoupling, hne, hd] at hxy
    have hpos : 0 < gaussianGroundEntropy (gappedChainCoupling N) (chainInterval N a b) :=
      lt_of_le_of_ne hent_nn (fun h => hoff_ne (hzero_iff.mp h.symm))
    exact ⟨hpos, hub⟩
  have h2 : (1 / 200 : ℝ) < gaussianGroundEntropy (gappedChainCoupling 2) (chainInterval 2 0 1) ∧
      gappedChainCoupling 3 = chain3Coupling := by
    constructor
    · set V := gappedChainCoupling 2
      have hV : V.IsHermitian := (h1 2 le_rfl).1.choose
      have hpoly : (V - (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) *
          (V - (4 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) = 0 := by
        ext i j
        fin_cases i <;> fin_cases j <;>
          simp [V, gappedChainCoupling, chainDist, Matrix.mul_apply, Fin.sum_univ_two] <;>
          norm_num
      have hcfc : ∀ f : ℝ → ℝ, cfc f V 0 0 = (f 2 + f 4) / 2 := fun f => by
        rw [cfc_of_two_roots hV (by norm_num : (2 : ℝ) ≠ 4) hpoly f]
        have hV00 : V 0 0 = 3 := by simp [V, gappedChainCoupling]
        simp [hV00]
        ring
      have hA_eq : chainInterval 2 0 1 = {0} := by
        ext i; fin_cases i <;> simp [chainInterval]
      have hA_card : (chainInterval 2 0 1).card = 1 := by rw [hA_eq, Finset.card_singleton]
      set x₀ : ℝ := ((Real.sqrt 2)⁻¹ + 1 / 2) / 4
      set p₀ : ℝ := (Real.sqrt 2 + 2) / 4
      have hx₀_nn : 0 ≤ x₀ := by positivity
      have hXA : blockDiag (gaussianPosCov V) (chainInterval 2 0 1) = x₀ • 1 := by
        ext i j
        have hi : i.val = 0 := Finset.mem_singleton.mp (hA_eq ▸ i.property)
        have hj : j.val = 0 := Finset.mem_singleton.mp (hA_eq ▸ j.property)
        have hij : i = j := Subtype.ext (hi.trans hj.symm)
        subst hij
        simp only [blockDiag, Matrix.submatrix_apply, hi, gaussianPosCov, Matrix.smul_apply,
          smul_eq_mul, hcfc, Matrix.one_apply_eq, mul_one, x₀]
        have hs4 : Real.sqrt 4 = 2 := by norm_num
        rw [hs4]; ring
      have hPA : blockDiag (gaussianMomCov V) (chainInterval 2 0 1) = p₀ • 1 := by
        ext i j
        have hi : i.val = 0 := Finset.mem_singleton.mp (hA_eq ▸ i.property)
        have hj : j.val = 0 := Finset.mem_singleton.mp (hA_eq ▸ j.property)
        have hij : i = j := Subtype.ext (hi.trans hj.symm)
        subst hij
        simp only [blockDiag, Matrix.submatrix_apply, hi, gaussianMomCov, Matrix.smul_apply,
          smul_eq_mul, hcfc, Matrix.one_apply_eq, mul_one, p₀]
        have hs4 : Real.sqrt 4 = 2 := by norm_num
        rw [hs4]; ring
      have hxp_nn : 0 ≤ x₀ * p₀ := by positivity
      rw [gaussianGroundEntropy_of_blocks_smul_one V (chainInterval 2 0 1) hx₀_nn
        (Real.sqrt_nonneg _) (Real.sq_sqrt hxp_nn) hXA hPA,
        hA_card, Nat.cast_one, one_mul]
      have hμ : x₀ * p₀ = 1 / 8 + 3 / 32 * Real.sqrt 2 := by
        simp only [x₀, p₀]
        have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
        have hs2_sq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
        field_simp [hs2]
        nlinarith [hs2_sq]
      have hsqrt2 : (1414 / 1000 : ℝ) < Real.sqrt 2 := by
        rw [Real.lt_sqrt (by norm_num)]; norm_num
      have hμ_gt : (507 / 1000 : ℝ) ^ 2 < x₀ * p₀ := by rw [hμ]; linarith
      have hν_gt : (507 / 1000 : ℝ) < Real.sqrt (x₀ * p₀) := by
        rw [Real.lt_sqrt (by norm_num)]; exact hμ_gt
      have hν_ge : (1 / 2 : ℝ) ≤ Real.sqrt (x₀ * p₀) := by linarith
      have hlog_le := log_le_bosonicModeEntropy hν_ge
      have h1 : (1007 / 1000 : ℝ) < Real.sqrt (x₀ * p₀) + 1 / 2 := by linarith
      have hinv_lt : (Real.sqrt (x₀ * p₀) + 1 / 2)⁻¹ < (1007 / 1000 : ℝ)⁻¹ :=
        inv_strictAnti₀ (by norm_num) h1
      have hlog_lb := Real.one_sub_inv_le_log_of_pos (by linarith : (0 : ℝ) < Real.sqrt (x₀ * p₀) + 1 / 2)
      have hnum : (1 / 200 : ℝ) < 1 - (1007 / 1000 : ℝ)⁻¹ := by norm_num
      linarith
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [gappedChainCoupling, chain3Coupling, chainDist] <;> norm_num
  have h3 : ∀ (N : ℕ) (ω : ℝ), 0 < ω →
      (∃ hV : ((ω ^ 2 : ℝ) • (1 : Matrix (Fin N) (Fin N) ℝ)).IsHermitian,
        (∀ k : Fin N, ω ^ 2 ≤ hV.eigenvalues k ∧ hV.eigenvalues k ≤ ω ^ 2) ∧
        (∀ i j : Fin N, (1 : ℝ) < (chainDist N).dist i j →
          ((ω ^ 2 : ℝ) • (1 : Matrix (Fin N) (Fin N) ℝ)) i j = 0)) ∧
      (∀ A : Finset (Fin N),
        gaussianGroundEntropy ((ω ^ 2 : ℝ) • (1 : Matrix (Fin N) (Fin N) ℝ)) A = 0) ∧
      harmonicAreaLawConst1D (ω ^ 2) (ω ^ 2) 1 = 0 := by
    intro N ω hω
    set V : Matrix (Fin N) (Fin N) ℝ := (ω ^ 2 : ℝ) • (1 : Matrix (Fin N) (Fin N) ℝ)
    have hV : V.IsHermitian := by
      ext i j
      simp [V, Matrix.one_apply]
    have heig : ∀ k : Fin N, ω ^ 2 ≤ hV.eigenvalues k ∧ hV.eigenvalues k ≤ ω ^ 2 := fun k =>
      eigenvalues_bounds_of_dotProduct_mulVec hV (fun v => by
        rw [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
        exact ⟨le_rfl, le_rfl⟩) k
    have hrange : ∀ i j : Fin N, (1 : ℝ) < (chainDist N).dist i j → V i j = 0 := by
      intro i j hd
      have hne : i ≠ j := by
        intro h; subst h; rw [(chainDist N).self_eq_zero] at hd; linarith
      simp [V, hne]
    refine ⟨⟨hV, heig, hrange⟩, fun A => ?_, ?_⟩
    · obtain ⟨_, _, _, _, _, _, _, _, hzero_iff, _⟩ :=
        gaussianGroundEntropy_symplectic_and_cut_bound V hV (ω ^ 2) (ω ^ 2)
          (sq_pos_of_pos hω) le_rfl (fun k => (heig k).1) (fun k => (heig k).2) A
      refine hzero_iff.mpr ?_
      ext x y
      have hne : x.val ≠ y.val := fun h => (Finset.mem_compl.mp y.property) (h ▸ x.property)
      simp [V, blockOffDiag, hne]
    · exact (harmonic_lattice_1d_area_law (ω ^ 2) (ω ^ 2) 1 (sq_pos_of_pos hω) le_rfl
        zero_lt_one).2.2.1 rfl
  have h4 : ∀ L : ℕ, 1 ≤ L →
      (∃ hV : (nonlocalPairCoupling L).IsHermitian,
        ∀ k : Fin (2 * L), (1 : ℝ) ≤ hV.eigenvalues k ∧ hV.eigenvalues k ≤ 3) ∧
      (innerBoundary (chainAdj (2 * L)) (chainInterval (2 * L) 0 L)).card = 1 ∧
      (L : ℝ) / 100 ≤
        gaussianGroundEntropy (nonlocalPairCoupling L) (chainInterval (2 * L) 0 L) := by
    intro L hL
    set V := nonlocalPairCoupling L
    have hV : V.IsHermitian := by
      ext i j
      simp only [V, Matrix.conjTranspose_apply, nonlocalPairCoupling, Matrix.of_apply, star_trivial]
      by_cases hij : j = i
      · subst hij; simp
      · have hji : i ≠ j := Ne.symm hij
        simp only [hij, hji, ↓reduceIte, or_comm]
    let partner : Fin (2 * L) → Fin (2 * L) := fun i =>
      if h : i.val < L then ⟨i.val + L, by omega⟩ else ⟨i.val - L, by omega⟩
    have hpartner_val : ∀ i : Fin (2 * L),
        (partner i).val = if i.val < L then i.val + L else i.val - L := fun i => by
      simp only [partner]
      split_ifs <;> rfl
    have hpartner_ne : ∀ i : Fin (2 * L), partner i ≠ i := fun i => by
      intro h
      have hv := congrArg Fin.val h
      rw [hpartner_val] at hv
      split_ifs at hv <;> omega
    have hpartner_iff : ∀ i j : Fin (2 * L),
        (i.val + L = j.val ∨ j.val + L = i.val) ↔ j = partner i := fun i j => by
      rw [Fin.ext_iff, hpartner_val]
      split_ifs <;> omega
    have hpartner_inv : ∀ i : Fin (2 * L), partner (partner i) = i := fun i => by
      apply Fin.ext
      rw [hpartner_val, hpartner_val]
      split_ifs <;> omega
    have hH_entry : ∀ i j : Fin (2 * L),
        (V - (2 : ℝ) • (1 : Matrix (Fin (2 * L)) (Fin (2 * L)) ℝ)) i j =
          if j = partner i then -1 else 0 := fun i j => by
      simp only [V, nonlocalPairCoupling, Matrix.sub_apply, Matrix.of_apply, Matrix.smul_apply,
        Matrix.one_apply, smul_eq_mul, hpartner_iff]
      by_cases hij : i = j
      · subst hij
        have hne : i ≠ partner i := (hpartner_ne i).symm
        simp [hne]
      · simp only [hij, ↓reduceIte, mul_zero, sub_zero]
    have hrow : ∀ i : Fin (2 * L),
        ∑ j : Fin (2 * L), |(V - (2 : ℝ) • (1 : Matrix (Fin (2 * L)) (Fin (2 * L)) ℝ)) i j| ≤
          1 := fun i => by
      simp_rw [hH_entry i]
      have hterm : ∀ j : Fin (2 * L), |(if j = partner i then (-1 : ℝ) else 0)| =
          if j = partner i then 1 else 0 := fun j => by split_ifs <;> norm_num
      simp_rw [hterm]
      simp
    have heig : ∀ k : Fin (2 * L), (1 : ℝ) ≤ hV.eigenvalues k ∧ hV.eigenvalues k ≤ 3 := fun k => by
      have hb := eigenvalues_bounds_of_row_sum hV hrow k
      constructor <;> linarith
    have hbdry : innerBoundary (chainAdj (2 * L)) (chainInterval (2 * L) 0 L) =
        {⟨L - 1, by omega⟩} := by
      ext u
      unfold innerBoundary chainInterval
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff]
      constructor
      · rintro ⟨hu, v, hvC, hadj⟩
        have hv_ge : L ≤ v.val := by
          have := Finset.mem_compl.mp hvC
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at this
          omega
        have hd1 : Int.natAbs ((u.val : ℤ) - (v.val : ℤ)) = 1 := by
          have hcast : ((Int.natAbs ((u.val : ℤ) - (v.val : ℤ)) : ℕ) : ℝ) = (1 : ℕ) := by
            rw [cast_natAbs_sub_eq_chainDist, Nat.cast_one]; exact hadj
          exact Nat.cast_injective hcast
        omega
      · intro hu
        refine ⟨⟨Nat.zero_le _, by omega⟩, ⟨L, by omega⟩, ?_, ?_⟩
        · simp
        · unfold chainAdj
          rw [← cast_natAbs_sub_eq_chainDist]
          have : Int.natAbs ((u.val : ℤ) - ((⟨L, by omega⟩ : Fin (2 * L)).val : ℤ)) = 1 := by
            dsimp only; omega
          rw [this, Nat.cast_one]
    have hbdry_card : (innerBoundary (chainAdj (2 * L)) (chainInterval (2 * L) 0 L)).card = 1 := by
      rw [hbdry, Finset.card_singleton]
    have hpoly : (V - (1 : ℝ) • (1 : Matrix (Fin (2 * L)) (Fin (2 * L)) ℝ)) *
        (V - (3 : ℝ) • (1 : Matrix (Fin (2 * L)) (Fin (2 * L)) ℝ)) = 0 := by
      set H : Matrix (Fin (2 * L)) (Fin (2 * L)) ℝ := V - (2 : ℝ) • 1
      have hHsq : H * H = 1 := by
        ext i j
        rw [Matrix.mul_apply]
        simp_rw [hH_entry]
        rw [Finset.sum_eq_single (partner i)]
        · simp only [↓reduceIte, Matrix.one_apply]
          by_cases hij : i = j
          · subst hij; simp [hpartner_inv i]
          · have hne : j ≠ partner (partner i) := by rw [hpartner_inv]; exact Ne.symm hij
            simp [hij, hne]
        · intro k _ hk; simp [hk]
        · intro h; exact absurd (Finset.mem_univ _) h
      have h1 : V - (1 : ℝ) • (1 : Matrix (Fin (2 * L)) (Fin (2 * L)) ℝ) = H + 1 := by
        ext i j; simp [H]; ring
      have h3' : V - (3 : ℝ) • (1 : Matrix (Fin (2 * L)) (Fin (2 * L)) ℝ) = H - 1 := by
        ext i j; simp [H]; ring
      rw [h1, h3', Matrix.add_mul, Matrix.mul_sub, Matrix.one_mul, hHsq, Matrix.mul_one]
      abel
    have hblockV : blockDiag V (chainInterval (2 * L) 0 L) = (2 : ℝ) • 1 := by
      ext i j
      have hi : i.val.val < L := (Finset.mem_filter.mp i.property).2.2
      have hj : j.val.val < L := (Finset.mem_filter.mp j.property).2.2
      simp only [blockDiag, Matrix.submatrix_apply, V, nonlocalPairCoupling, Matrix.of_apply,
        Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
      by_cases hij : i = j
      · subst hij; simp
      · have hne : i.val ≠ j.val := fun h => hij (Subtype.ext h)
        have hnv : ¬ (i.val.val + L = j.val.val ∨ j.val.val + L = i.val.val) := by omega
        simp [hij, hne, hnv]
    have hblock_cfc : ∀ f : ℝ → ℝ,
        blockDiag (cfc f V) (chainInterval (2 * L) 0 L) = ((f 1 + f 3) / 2) • 1 := fun f => by
      rw [cfc_of_two_roots hV (by norm_num : (1 : ℝ) ≠ 3) hpoly f]
      ext i j
      have hVij := congrFun₂ hblockV i j
      simp only [blockDiag, Matrix.submatrix_apply, Matrix.add_apply, Matrix.smul_apply,
        smul_eq_mul, Matrix.one_apply] at hVij ⊢
      by_cases hij : i = j
      · subst hij
        simp only [↓reduceIte, mul_one] at hVij ⊢
        rw [hVij]; ring
      · have hne : i.val ≠ j.val := fun h => hij (Subtype.ext h)
        simp only [hij, hne, ↓reduceIte, mul_zero] at hVij ⊢
        rw [hVij]; ring
    set x₀ : ℝ := (1 + (Real.sqrt 3)⁻¹) / 4
    set p₀ : ℝ := (1 + Real.sqrt 3) / 4
    have hx₀_nn : 0 ≤ x₀ := by positivity
    have hXA : blockDiag (gaussianPosCov V) (chainInterval (2 * L) 0 L) = x₀ • 1 := by
      have hbc := hblock_cfc (fun t => (Real.sqrt t)⁻¹)
      ext i j
      have hij := congrFun₂ hbc i j
      simp only [gaussianPosCov, blockDiag, Matrix.submatrix_apply, Matrix.smul_apply,
        smul_eq_mul, x₀] at hij ⊢
      rw [hij]; norm_num; ring
    have hPA : blockDiag (gaussianMomCov V) (chainInterval (2 * L) 0 L) = p₀ • 1 := by
      have hbc := hblock_cfc Real.sqrt
      ext i j
      have hij := congrFun₂ hbc i j
      simp only [gaussianMomCov, blockDiag, Matrix.submatrix_apply, Matrix.smul_apply,
        smul_eq_mul, p₀] at hij ⊢
      rw [hij]; norm_num; ring
    have hcard : (chainInterval (2 * L) 0 L).card = L := by
      have hbij : (chainInterval (2 * L) 0 L).card = (Finset.univ : Finset (Fin L)).card := by
        refine Finset.card_bij
          (fun (i : Fin (2 * L)) (hi : i ∈ chainInterval (2 * L) 0 L) =>
            (⟨i.val, (Finset.mem_filter.mp hi).2.2⟩ : Fin L))
          (fun _ _ => Finset.mem_univ _)
          (fun a _ b _ h => Fin.ext (by simpa using congrArg Fin.val h))
          (fun j _ => ⟨⟨j.val, by omega⟩, by simp [chainInterval, j.isLt], rfl⟩)
      rw [hbij, Finset.card_univ, Fintype.card_fin]
    have hent : gaussianGroundEntropy V (chainInterval (2 * L) 0 L) =
        (L : ℝ) * bosonicModeEntropy (Real.sqrt (x₀ * p₀)) := by
      have hxp_nn : 0 ≤ x₀ * p₀ := by positivity
      rw [gaussianGroundEntropy_of_blocks_smul_one V (chainInterval (2 * L) 0 L) hx₀_nn
        (Real.sqrt_nonneg _) (Real.sq_sqrt hxp_nn) hXA hPA,
        hcard]
    have hμ : x₀ * p₀ = 1 / 8 + Real.sqrt 3 / 12 := by
      simp only [x₀, p₀]
      have hs3 : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
      have hs3_sq : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
      field_simp [hs3]
      nlinarith [hs3_sq]
    have hsqrt3 : (173 / 100 : ℝ) < Real.sqrt 3 := by
      rw [Real.lt_sqrt (by norm_num)]; norm_num
    have hμ_gt : (518 / 1000 : ℝ) ^ 2 < x₀ * p₀ := by rw [hμ]; linarith
    have hν_gt : (518 / 1000 : ℝ) < Real.sqrt (x₀ * p₀) := by
      rw [Real.lt_sqrt (by norm_num)]; exact hμ_gt
    have hν_ge : (1 / 2 : ℝ) ≤ Real.sqrt (x₀ * p₀) := by linarith
    have hlog_le := log_le_bosonicModeEntropy hν_ge
    have h1' : (1018 / 1000 : ℝ) < Real.sqrt (x₀ * p₀) + 1 / 2 := by linarith
    have hinv_lt : (Real.sqrt (x₀ * p₀) + 1 / 2)⁻¹ < (1018 / 1000 : ℝ)⁻¹ :=
      inv_strictAnti₀ (by norm_num) h1'
    have hlog_lb := Real.one_sub_inv_le_log_of_pos (by linarith : (0 : ℝ) < Real.sqrt (x₀ * p₀) + 1 / 2)
    have hbm_ge : (1 / 100 : ℝ) ≤ bosonicModeEntropy (Real.sqrt (x₀ * p₀)) := by
      have hnum : (1 / 100 : ℝ) < 1 - (1018 / 1000 : ℝ)⁻¹ := by norm_num
      linarith
    have hlb : (L : ℝ) / 100 ≤ gaussianGroundEntropy V (chainInterval (2 * L) 0 L) := by
      rw [hent]
      have hLnn : (0 : ℝ) ≤ (L : ℝ) := Nat.cast_nonneg L
      calc (L : ℝ) / 100 = (L : ℝ) * (1 / 100) := by ring
        _ ≤ (L : ℝ) * bosonicModeEntropy (Real.sqrt (x₀ * p₀)) :=
            mul_le_mul_of_nonneg_left hbm_ge hLnn
    exact ⟨⟨hV, heig⟩, hbdry_card, hlb⟩
  have h5 : ¬ ∃ C : ℝ, ∀ (N : ℕ) (V : Matrix (Fin N) (Fin N) ℝ) (hV : V.IsHermitian),
      (∀ k : Fin N, (1 : ℝ) ≤ hV.eigenvalues k) →
      (∀ k : Fin N, hV.eigenvalues k ≤ 3) →
      ∀ a b : ℕ, gaussianGroundEntropy V (chainInterval N a b) ≤ C := by
    rintro ⟨C, hC⟩
    let L : ℕ := max 1 (Nat.ceil (100 * max C 0) + 1)
    have hL1 : 1 ≤ L := le_max_left _ _
    obtain ⟨⟨hV, heig⟩, _, hlb⟩ := h4 L hL1
    have hub := hC (2 * L) (nonlocalPairCoupling L) hV (fun k => (heig k).1)
      (fun k => (heig k).2) 0 L
    have hLgt : 100 * max C 0 < (L : ℝ) := by
      have h1 : (Nat.ceil (100 * max C 0) + 1 : ℕ) ≤ L := le_max_right _ _
      have h2 : 100 * max C 0 ≤ (Nat.ceil (100 * max C 0) : ℝ) := Nat.le_ceil _
      have h3 : ((Nat.ceil (100 * max C 0) + 1 : ℕ) : ℝ) ≤ (L : ℝ) := Nat.cast_le.mpr h1
      push_cast at h3
      linarith
    have hC_le : C ≤ max C 0 := le_max_left C 0
    linarith
  have h6 : ∀ B : ℝ, ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧
      (∃ hV : (threeSiteLaplacian ε).IsHermitian,
        (∀ k : Fin 3, ε ≤ hV.eigenvalues k ∧ hV.eigenvalues k ≤ 4) ∧
        (∀ i j : Fin 3, (1 : ℝ) < (chainDist 3).dist i j → threeSiteLaplacian ε i j = 0)) ∧
      (innerBoundary (chainAdj 3) (chainInterval 3 0 1)).card = 1 ∧
      B < gaussianGroundEntropy (threeSiteLaplacian ε) (chainInterval 3 0 1) := by
    intro B
    set T : ℝ := Real.exp (max B 0)
    have hT_ge1 : (1 : ℝ) ≤ T := Real.one_le_exp (le_max_right B 0)
    have hT_pos : 0 < T := by linarith
    set ε : ℝ := (1 / (25 * T ^ 2)) ^ 2
    have hε_pos : 0 < ε := by positivity
    have hε_le1 : ε ≤ 1 := by
      have hden : (1 : ℝ) ≤ 25 * T ^ 2 := by nlinarith
      have hinv : 1 / (25 * T ^ 2) ≤ 1 := (div_le_one (by positivity)).mpr hden
      have hinv_nn : 0 ≤ 1 / (25 * T ^ 2) := by positivity
      nlinarith
    set V := threeSiteLaplacian ε
    have hV : V.IsHermitian := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [V, threeSiteLaplacian]
    have heig : ∀ k : Fin 3, ε ≤ hV.eigenvalues k ∧ hV.eigenvalues k ≤ 4 := fun k => by
      refine eigenvalues_bounds_of_dotProduct_mulVec hV (fun v => ?_) k
      have hq : v ⬝ᵥ (V *ᵥ v) =
          ε * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) + (v 0 - v 1) ^ 2 + (v 1 - v 2) ^ 2 := by
        simp [dotProduct, Matrix.mulVec, Fin.sum_univ_three, V, threeSiteLaplacian]
        ring
      have hvv : v ⬝ᵥ v = v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 := by
        simp only [dotProduct, Fin.sum_univ_three]; ring
      rw [hq, hvv]
      constructor
      · nlinarith [sq_nonneg (v 0 - v 1), sq_nonneg (v 1 - v 2)]
      · nlinarith [sq_nonneg (2 * v 0 + v 1), sq_nonneg (2 * v 2 + v 1), hε_le1,
          sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)]
    have hrange : ∀ i j : Fin 3, (1 : ℝ) < (chainDist 3).dist i j → V i j = 0 := by
      intro i j hd
      fin_cases i <;> fin_cases j <;>
        simp [V, threeSiteLaplacian, chainDist] at hd ⊢ <;> norm_num at hd
    have hA_eq : chainInterval 3 0 1 = {0} := by
      ext i; fin_cases i <;> simp [chainInterval]
    have hA_card : (chainInterval 3 0 1).card = 1 := by rw [hA_eq, Finset.card_singleton]
    have hbdry : innerBoundary (chainAdj 3) (chainInterval 3 0 1) = {0} := by
      ext i
      rw [hA_eq]
      fin_cases i
      · simp only [innerBoundary, Finset.mem_filter, Finset.mem_singleton]
        constructor
        · rintro ⟨h, _⟩; exact h
        · intro h
          refine ⟨h, 1, by simp, ?_⟩
          simp [chainAdj, chainDist]
      · simp [innerBoundary]
      · simp [innerBoundary]
    have hbdry_card : (innerBoundary (chainAdj 3) (chainInterval 3 0 1)).card = 1 := by
      rw [hbdry, Finset.card_singleton]
    have hpoly : (V - ε • (1 : Matrix (Fin 3) (Fin 3) ℝ)) *
        (V - (1 + ε) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) *
        (V - (3 + ε) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) = 0 := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [V, threeSiteLaplacian, Matrix.mul_apply, Fin.sum_univ_three] <;> ring
    have hcfc00 : ∀ f : ℝ → ℝ,
        cfc f V 0 0 = (1 / 3 : ℝ) * f ε + (1 / 2 : ℝ) * f (1 + ε) + (1 / 6 : ℝ) * f (3 + ε) := by
      intro f
      rw [cfc_of_three_roots hV (by linarith : ε ≠ 1 + ε) (by linarith : ε ≠ 3 + ε)
        (by linarith : 1 + ε ≠ 3 + ε) hpoly f]
      have h1 : ((V - (1 + ε) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) *
          (V - (3 + ε) • (1 : Matrix (Fin 3) (Fin 3) ℝ))) 0 0 = 1 := by
        simp [V, threeSiteLaplacian, Matrix.mul_apply, Fin.sum_univ_three]
      have h2' : ((V - ε • (1 : Matrix (Fin 3) (Fin 3) ℝ)) *
          (V - (3 + ε) • (1 : Matrix (Fin 3) (Fin 3) ℝ))) 0 0 = -1 := by
        simp [V, threeSiteLaplacian, Matrix.mul_apply, Fin.sum_univ_three]; ring
      have h3' : ((V - ε • (1 : Matrix (Fin 3) (Fin 3) ℝ)) *
          (V - (1 + ε) • (1 : Matrix (Fin 3) (Fin 3) ℝ))) 0 0 = 1 := by
        simp [V, threeSiteLaplacian, Matrix.mul_apply, Fin.sum_univ_three]
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, h1, h2', h3']
      ring
    set x₀ : ℝ := (1 / 2 : ℝ) *
      ((1 / 3 : ℝ) * (Real.sqrt ε)⁻¹ + (1 / 2 : ℝ) * (Real.sqrt (1 + ε))⁻¹ +
        (1 / 6 : ℝ) * (Real.sqrt (3 + ε))⁻¹)
    set p₀ : ℝ := (1 / 2 : ℝ) *
      ((1 / 3 : ℝ) * Real.sqrt ε + (1 / 2 : ℝ) * Real.sqrt (1 + ε) +
        (1 / 6 : ℝ) * Real.sqrt (3 + ε))
    have hx₀_nn : 0 ≤ x₀ := by positivity
    have hXA : blockDiag (gaussianPosCov V) (chainInterval 3 0 1) = x₀ • 1 := by
      ext i j
      have hi : i.val = 0 := Finset.mem_singleton.mp (hA_eq ▸ i.property)
      have hj : j.val = 0 := Finset.mem_singleton.mp (hA_eq ▸ j.property)
      have hij : i = j := Subtype.ext (hi.trans hj.symm)
      subst hij
      simp only [blockDiag, Matrix.submatrix_apply, hi, gaussianPosCov, Matrix.smul_apply,
        smul_eq_mul, hcfc00, Matrix.one_apply_eq, mul_one, x₀]
    have hPA : blockDiag (gaussianMomCov V) (chainInterval 3 0 1) = p₀ • 1 := by
      ext i j
      have hi : i.val = 0 := Finset.mem_singleton.mp (hA_eq ▸ i.property)
      have hj : j.val = 0 := Finset.mem_singleton.mp (hA_eq ▸ j.property)
      have hij : i = j := Subtype.ext (hi.trans hj.symm)
      subst hij
      simp only [blockDiag, Matrix.submatrix_apply, hi, gaussianMomCov, Matrix.smul_apply,
        smul_eq_mul, hcfc00, Matrix.one_apply_eq, mul_one, p₀]
    have hent : gaussianGroundEntropy V (chainInterval 3 0 1) =
        bosonicModeEntropy (Real.sqrt (x₀ * p₀)) := by
      have hxp_nn : 0 ≤ x₀ * p₀ := by positivity
      rw [gaussianGroundEntropy_of_blocks_smul_one V (chainInterval 3 0 1) hx₀_nn
        (Real.sqrt_nonneg _) (Real.sq_sqrt hxp_nn) hXA hPA,
        hA_card, Nat.cast_one, one_mul]
    have hx₀_ge : (1 / 6 : ℝ) * (Real.sqrt ε)⁻¹ ≤ x₀ := by
      have h1 : 0 ≤ (1 / 2 : ℝ) * (Real.sqrt (1 + ε))⁻¹ := by positivity
      have h2' : 0 ≤ (1 / 6 : ℝ) * (Real.sqrt (3 + ε))⁻¹ := by positivity
      simp only [x₀]; linarith
    have hp₀_ge : (1 / 4 : ℝ) ≤ p₀ := by
      have hs1 : (1 : ℝ) ≤ Real.sqrt (1 + ε) := by
        calc (1 : ℝ) = Real.sqrt 1 := by norm_num
          _ ≤ Real.sqrt (1 + ε) := Real.sqrt_le_sqrt (by linarith)
      have h1 : 0 ≤ (1 / 3 : ℝ) * Real.sqrt ε := by positivity
      have h2' : 0 ≤ (1 / 6 : ℝ) * Real.sqrt (3 + ε) := by positivity
      simp only [p₀]; linarith
    have hsqrtε : Real.sqrt ε = 1 / (25 * T ^ 2) :=
      Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 1 / (25 * T ^ 2))
    have hμ_gt : T ^ 2 < x₀ * p₀ := by
      have hmul : (1 / 6 : ℝ) * (Real.sqrt ε)⁻¹ * (1 / 4) ≤ x₀ * p₀ :=
        mul_le_mul hx₀_ge hp₀_ge (by norm_num) hx₀_nn
      have hval : (1 / 6 : ℝ) * (Real.sqrt ε)⁻¹ * (1 / 4) = 25 / 24 * T ^ 2 := by
        rw [hsqrtε]
        have hden : 25 * T ^ 2 ≠ 0 := by positivity
        field_simp [hden]
        ring
      nlinarith [sq_pos_of_pos hT_pos]
    have hν_gt : T < Real.sqrt (x₀ * p₀) := by
      rw [Real.lt_sqrt hT_pos.le]; exact hμ_gt
    have hν_ge : (1 / 2 : ℝ) ≤ Real.sqrt (x₀ * p₀) := by linarith
    have hlog_le := log_le_bosonicModeEntropy hν_ge
    have hB_lt : B < gaussianGroundEntropy V (chainInterval 3 0 1) := by
      rw [hent]
      have hexp_lt : Real.exp B < Real.sqrt (x₀ * p₀) + 1 / 2 := by
        have h1 : Real.exp B ≤ T := Real.exp_le_exp.mpr (le_max_left B 0)
        linarith
      have hlog_lt : B < Real.log (Real.sqrt (x₀ * p₀) + 1 / 2) := by
        rw [← Real.log_exp B]
        exact Real.log_lt_log (Real.exp_pos B) hexp_lt
      linarith
    exact ⟨ε, hε_pos, hε_le1, ⟨hV, heig, hrange⟩, hbdry_card, hB_lt⟩
  have h7 : ¬ ∃ C : ℝ, ∀ (V : Matrix (Fin 3) (Fin 3) ℝ) (hV : V.IsHermitian),
      (∀ k : Fin 3, (0 : ℝ) < hV.eigenvalues k) →
      (∀ k : Fin 3, hV.eigenvalues k ≤ 4) →
      (∀ i j : Fin 3, (1 : ℝ) < (chainDist 3).dist i j → V i j = 0) →
      ∀ a b : ℕ, gaussianGroundEntropy V (chainInterval 3 a b) ≤ C := by
    rintro ⟨C, hC⟩
    obtain ⟨ε, hε_pos, _, ⟨hV, heig, hrange⟩, _, hgt⟩ := h6 C
    have hub := hC (threeSiteLaplacian ε) hV
      (fun k => lt_of_lt_of_le hε_pos (heig k).1) (fun k => (heig k).2) hrange 0 1
    linarith
  exact ⟨h1, h2, h3, h4, h5, h6, h7⟩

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
assert_no_sorry gaussianGroundEntropy_symplectic_and_cut_bound
assert_pure_kernel gaussianGroundEntropy_symplectic_and_cut_bound
assert_statement_coupled gaussianGroundEntropy_symplectic_and_cut_bound [gaussianPosCov, gaussianMomCov, blockDiag, blockOffDiag, posCovBlockSqrt, symplecticSqBlock, symplecticEigenvalue, bosonicModeEntropy, gaussianGroundEntropy]

assert_no_sorry harmonic_lattice_1d_area_law
assert_pure_kernel harmonic_lattice_1d_area_law
assert_statement_coupled harmonic_lattice_1d_area_law [harmonicAreaLawConst1D, chainDist, gaussianGroundEntropy, innerBoundary, chainAdj, chainInterval]
assert_no_sorry harmonic_lattice_1d_area_law_witnesses_and_controls
assert_pure_kernel harmonic_lattice_1d_area_law_witnesses_and_controls
assert_statement_coupled harmonic_lattice_1d_area_law_witnesses_and_controls [gappedChainCoupling, chainDist, gaussianGroundEntropy, chainInterval, harmonicAreaLawConst1D, chain3Coupling, nonlocalPairCoupling, innerBoundary, chainAdj, threeSiteLaplacian]

end PhysProof.Physics.Quantum.HarmonicLatticeAreaLaw1D
