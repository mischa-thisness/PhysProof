import PhysProof.QuantumInfo.Channel
import PhysProof.Foundations.Pregeometry.CausalOrderFromBitsLimits
import Mathlib.Util.AssertNoSorry
import PhysProof.Util.AssertPureKernel

/-! Quantum Causal Order — OCB causal inequality and indefinite causal order for qubit laboratories (Fin 2 × Fin 2) in the process-matrix formalism; no physical realization claimed. -/

noncomputable section
open scoped BigOperators RealInnerProductSpace Matrix ComplexOrder MatrixOrder Kronecker

namespace PhysProof.Pregeometry.QuantumCausalOrder

abbrev LocalSpace : Type := Fin 2 × Fin 2
abbrev ProcSpace : Type := LocalSpace × LocalSpace

section MatrixHelpers

private theorem psd_smul_real {d : Type*} [Finite d] (r : ℝ) (hr : 0 ≤ r)
    {M : Matrix d d ℂ} (hM : M.PosSemidef) : ((r : ℂ) • M).PosSemidef := by
  let _ := Fintype.ofFinite d
  rw [Matrix.posSemidef_iff_dotProduct_mulVec] at hM ⊢
  refine ⟨by rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Complex.star_def,
      Complex.conj_ofReal, hM.1.eq], fun x => ?_⟩
  rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  exact mul_nonneg (Complex.zero_le_real.mpr hr) (hM.2 x)

private theorem psd_smul_half {d : Type*} [Finite d]
    {M : Matrix d d ℂ} (hM : M.PosSemidef) : ((1 / 2 : ℂ) • M).PosSemidef := by
  have h : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by norm_num
  rw [h]
  exact psd_smul_real (1 / 2) (by norm_num) hM

private theorem psd_smul_quarter {d : Type*} [Finite d]
    {M : Matrix d d ℂ} (hM : M.PosSemidef) : ((1 / 4 : ℂ) • M).PosSemidef := by
  have h : (1 / 4 : ℂ) = ((1 / 4 : ℝ) : ℂ) := by norm_num
  rw [h]
  exact psd_smul_real (1 / 4) (by norm_num) hM

private theorem trace_mul_psd_nonneg {d : Type*} [Fintype d]
    {A B : Matrix d d ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    0 ≤ (A * B).trace.re := by
  classical
  let HA : HermitianMat d ℂ := ⟨A, hA.isHermitian⟩
  let HB : HermitianMat d ℂ := ⟨B, hB.isHermitian⟩
  have hHA : (0 : HermitianMat d ℂ) ≤ HA := (HermitianMat.zero_le_iff (A := HA)).mpr hA
  have hHB : (0 : HermitianMat d ℂ) ≤ HB := (HermitianMat.zero_le_iff (A := HB)).mpr hB
  have h := HermitianMat.inner_ge_zero hHA hHB
  rwa [HermitianMat.inner_eq_re_trace] at h

private theorem one_add_involution_psd {d : Type*} [Fintype d] [DecidableEq d]
    {H : Matrix d d ℂ} (hH : Hᴴ = H) (hsq : H * H = 1) : (1 + H).PosSemidef := by
  have hfact : (1 + H : Matrix d d ℂ) = (1 / 2 : ℂ) • ((1 + H)ᴴ * (1 + H)) := by
    rw [Matrix.conjTranspose_add, Matrix.conjTranspose_one, hH, Matrix.add_mul, Matrix.mul_add,
      Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul, hsq]
    ext i j
    simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
    ring
  rw [hfact]
  exact psd_smul_half (Matrix.posSemidef_conjTranspose_mul_self (1 + H))

private theorem kronecker_traceRight {a b : Type*} [Fintype b]
    (A : Matrix a a ℂ) (B : Matrix b b ℂ) :
    (A ⊗ₖ B).traceRight = B.trace • A := by
  ext i j
  simp only [Matrix.traceRight_apply, Matrix.kronecker_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.trace, Matrix.diag]
  rw [← Finset.mul_sum, mul_comm]

private theorem traceRight_add {a b : Type*} [Fintype b]
    (M N : Matrix (a × b) (a × b) ℂ) :
    (M + N).traceRight = M.traceRight + N.traceRight := by
  ext i j
  simp only [Matrix.traceRight_apply, Matrix.add_apply, Finset.sum_add_distrib]

private theorem traceRight_smul {a b : Type*} [Fintype b]
    (c : ℂ) (M : Matrix (a × b) (a × b) ℂ) :
    (c • M).traceRight = c • M.traceRight := by
  ext i j
  simp only [Matrix.traceRight_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]

private theorem sum_kronecker {a b ι : Type*} (s : Finset ι)
    (f : ι → Matrix a a ℂ) (B : Matrix b b ℂ) :
    (∑ i ∈ s, f i) ⊗ₖ B = ∑ i ∈ s, (f i ⊗ₖ B) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    ext ⟨i, j⟩ ⟨k, l⟩
    simp
  | insert x s hx ih =>
    rw [Finset.sum_insert hx, Matrix.add_kronecker, ih, Finset.sum_insert hx]

private theorem kronecker_sum {a b ι : Type*} (s : Finset ι)
    (A : Matrix a a ℂ) (g : ι → Matrix b b ℂ) :
    A ⊗ₖ (∑ i ∈ s, g i) = ∑ i ∈ s, (A ⊗ₖ g i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    ext ⟨i, j⟩ ⟨k, l⟩
    simp
  | insert x s hx ih =>
    rw [Finset.sum_insert hx, Matrix.kronecker_add, ih, Finset.sum_insert hx]

end MatrixHelpers

section PauliBasis

def pauli (μ : Fin 4) : Matrix (Fin 2) (Fin 2) ℂ :=
  match μ with
  | 0 => !![1, 0; 0, 1]
  | 1 => !![0, 1; 1, 0]
  | 2 => !![0, -Complex.I; Complex.I, 0]
  | 3 => !![1, 0; 0, -1]

theorem pauli_zero_eq_one : pauli 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pauli]

theorem pauli_herm (μ : Fin 4) : (pauli μ)ᴴ = pauli μ := by
  fin_cases μ <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp [pauli]

theorem pauli_mul_self (μ : Fin 4) : pauli μ * pauli μ = 1 := by
  fin_cases μ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [pauli, Matrix.mul_apply, Fin.sum_univ_two]

theorem pauli_trace (μ : Fin 4) :
    (pauli μ).trace = if μ = 0 then 2 else 0 := by
  fin_cases μ <;> simp [pauli, Matrix.trace, Matrix.diag, Fin.sum_univ_two, one_add_one_eq_two]

theorem pauli_trace_mul (μ ν : Fin 4) :
    (pauli μ * pauli ν).trace = if μ = ν then 2 else 0 := by
  fin_cases μ <;> fin_cases ν <;>
    simp [pauli, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two, one_add_one_eq_two]

theorem pauli_anticomm_zx : pauli 3 * pauli 1 = -(pauli 1 * pauli 3) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pauli, Matrix.mul_apply, Fin.sum_univ_two]

theorem matrix_eq_pauli_sum (A : Matrix (Fin 2) (Fin 2) ℂ) :
    A = ∑ μ : Fin 4, (((1 / 2 : ℂ) * (A * pauli μ).trace) • pauli μ) := by
  ext i j
  have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.sum_apply, Matrix.smul_apply,
      smul_eq_mul, Fin.sum_univ_four, Matrix.trace, Matrix.diag, Matrix.mul_apply,
      Fin.sum_univ_two, pauli, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
  · ring
  · linear_combination ((A 0 1 - A 1 0) / 2) * hI
  · linear_combination (-((A 0 1 - A 1 0) / 2)) * hI
  · ring

def pauli2 (μ ν : Fin 4) : Matrix LocalSpace LocalSpace ℂ :=
  pauli μ ⊗ₖ pauli ν

theorem pauli2_zero_eq_one : pauli2 0 0 = 1 := by
  rw [pauli2, pauli_zero_eq_one, Matrix.one_kronecker_one]

theorem pauli2_herm (μ ν : Fin 4) : (pauli2 μ ν)ᴴ = pauli2 μ ν := by
  rw [pauli2, Matrix.conjTranspose_kronecker, pauli_herm, pauli_herm]

theorem pauli2_mul_self (μ ν : Fin 4) : pauli2 μ ν * pauli2 μ ν = 1 := by
  rw [pauli2, ← Matrix.mul_kronecker_mul, pauli_mul_self, pauli_mul_self,
    Matrix.one_kronecker_one]

theorem pauli2_trace_mul (μ₁ ν₁ μ₂ ν₂ : Fin 4) :
    (pauli2 μ₁ ν₁ * pauli2 μ₂ ν₂).trace = if μ₁ = μ₂ ∧ ν₁ = ν₂ then 4 else 0 := by
  rw [pauli2, pauli2, ← Matrix.mul_kronecker_mul, Matrix.trace_kronecker,
    pauli_trace_mul, pauli_trace_mul]
  by_cases h1 : μ₁ = μ₂ <;> by_cases h2 : ν₁ = ν₂ <;> simp [h1, h2]
  norm_num

theorem pauli2_traceRight (μ ν : Fin 4) :
    (pauli2 μ ν).traceRight = (if ν = 0 then (2 : ℂ) else 0) • pauli μ := by
  rw [pauli2, kronecker_traceRight, pauli_trace]

def pauliCoeff2 (M : Matrix LocalSpace LocalSpace ℂ) (μ ν : Fin 4) : ℂ :=
  (1 / 4 : ℂ) * (M * pauli2 μ ν).trace

theorem pauliCoeff2_pauli2 (μ₁ ν₁ μ₂ ν₂ : Fin 4) :
    pauliCoeff2 (pauli2 μ₁ ν₁) μ₂ ν₂ = if μ₁ = μ₂ ∧ ν₁ = ν₂ then 1 else 0 := by
  unfold pauliCoeff2
  rw [pauli2_trace_mul]
  by_cases h : μ₁ = μ₂ ∧ ν₁ = ν₂ <;> simp [h]

theorem matrix_eq_pauli2_sum (M : Matrix LocalSpace LocalSpace ℂ) :
    M = ∑ μ : Fin 4, ∑ ν : Fin 4, pauliCoeff2 M μ ν • pauli2 μ ν := by
  ext ⟨i₁, o₁⟩ ⟨i₂, o₂⟩
  let B : Fin 2 → Fin 2 → Matrix (Fin 2) (Fin 2) ℂ :=
    fun a c => Matrix.of fun b d => M (a, b) (c, d)
  let C : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ :=
    fun ν => Matrix.of fun a c => (1 / 2 : ℂ) * (B a c * pauli ν).trace
  have hB : M (i₁, o₁) (i₂, o₂) =
      ∑ ν : Fin 4, C ν i₁ i₂ * pauli ν o₁ o₂ := by
    have h := congrFun₂ (matrix_eq_pauli_sum (B i₁ i₂)) o₁ o₂
    simpa only [B, C, Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] using h
  have hC : ∀ ν : Fin 4,
      C ν i₁ i₂ = ∑ μ : Fin 4, pauliCoeff2 M μ ν * pauli μ i₁ i₂ := by
    intro ν
    have h := congrFun₂ (matrix_eq_pauli_sum (C ν)) i₁ i₂
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] at h
    rw [h]
    refine Finset.sum_congr rfl fun μ _ => ?_
    congr 1
    unfold pauliCoeff2 pauli2
    simp only [C, B, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.of_apply,
      Matrix.kronecker_apply, Fintype.sum_prod_type, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    have hswap : ∀ (a : Fin 2),
        (∑ x : Fin 2, ∑ c : Fin 2, ∑ b : Fin 2,
          (1 / 2 : ℂ) * ((1 / 2 : ℂ) * (M (a, x) (c, b) * pauli ν b x) * pauli μ c a)) =
        ∑ x : Fin 2, ∑ c : Fin 2, ∑ b : Fin 2,
          (1 / 4 : ℂ) * (M (a, x) (c, b) * (pauli μ c a * pauli ν b x)) := fun a => by
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun c _ =>
        Finset.sum_congr rfl fun b _ => by ring
    have hreord : ∀ a : Fin 2,
        (∑ c : Fin 2, ∑ x : Fin 2, ∑ b : Fin 2,
          (1 / 2 : ℂ) * ((1 / 2 : ℂ) * (M (a, x) (c, b) * pauli ν b x) * pauli μ c a)) =
        ∑ x : Fin 2, ∑ c : Fin 2, ∑ b : Fin 2,
          (1 / 2 : ℂ) * ((1 / 2 : ℂ) * (M (a, x) (c, b) * pauli ν b x) * pauli μ c a) :=
      fun _ => Finset.sum_comm
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [hreord a, hswap a]
  rw [hB]
  simp_rw [hC, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, pauli2, Matrix.kronecker_apply,
    mul_assoc]

def pauli4 (μ₁ ν₁ μ₂ ν₂ : Fin 4) : Matrix ProcSpace ProcSpace ℂ :=
  pauli2 μ₁ ν₁ ⊗ₖ pauli2 μ₂ ν₂

theorem pauli4_zero_eq_one : pauli4 0 0 0 0 = 1 := by
  rw [pauli4, pauli2_zero_eq_one, Matrix.one_kronecker_one]

theorem pauli4_herm (μ₁ ν₁ μ₂ ν₂ : Fin 4) :
    (pauli4 μ₁ ν₁ μ₂ ν₂)ᴴ = pauli4 μ₁ ν₁ μ₂ ν₂ := by
  rw [pauli4, Matrix.conjTranspose_kronecker, pauli2_herm, pauli2_herm]

theorem pauli4_mul_self (μ₁ ν₁ μ₂ ν₂ : Fin 4) :
    pauli4 μ₁ ν₁ μ₂ ν₂ * pauli4 μ₁ ν₁ μ₂ ν₂ = 1 := by
  rw [pauli4, ← Matrix.mul_kronecker_mul, pauli2_mul_self, pauli2_mul_self,
    Matrix.one_kronecker_one]

theorem pauli4_trace_mul (μ₁ ν₁ μ₂ ν₂ α₁ β₁ α₂ β₂ : Fin 4) :
    (pauli4 μ₁ ν₁ μ₂ ν₂ * pauli4 α₁ β₁ α₂ β₂).trace =
      if μ₁ = α₁ ∧ ν₁ = β₁ ∧ μ₂ = α₂ ∧ ν₂ = β₂ then 16 else 0 := by
  rw [pauli4, pauli4, ← Matrix.mul_kronecker_mul, Matrix.trace_kronecker,
    pauli2_trace_mul, pauli2_trace_mul]
  by_cases h1 : μ₁ = α₁ <;> by_cases h2 : ν₁ = β₁ <;>
    by_cases h3 : μ₂ = α₂ <;> by_cases h4 : ν₂ = β₂ <;> simp [h1, h2, h3, h4]
  norm_num

def pauliCoeff4 (W : Matrix ProcSpace ProcSpace ℂ) (μ₁ ν₁ μ₂ ν₂ : Fin 4) : ℂ :=
  (1 / 16 : ℂ) * (W * pauli4 μ₁ ν₁ μ₂ ν₂).trace

theorem pauliCoeff4_pauli4 (μ₁ ν₁ μ₂ ν₂ α₁ β₁ α₂ β₂ : Fin 4) :
    pauliCoeff4 (pauli4 μ₁ ν₁ μ₂ ν₂) α₁ β₁ α₂ β₂ =
      if μ₁ = α₁ ∧ ν₁ = β₁ ∧ μ₂ = α₂ ∧ ν₂ = β₂ then 1 else 0 := by
  unfold pauliCoeff4
  rw [pauli4_trace_mul]
  by_cases h : μ₁ = α₁ ∧ ν₁ = β₁ ∧ μ₂ = α₂ ∧ ν₂ = β₂ <;> simp [h]

theorem pauliCoeff4_add (W₁ W₂ : Matrix ProcSpace ProcSpace ℂ) (μ₁ ν₁ μ₂ ν₂ : Fin 4) :
    pauliCoeff4 (W₁ + W₂) μ₁ ν₁ μ₂ ν₂ =
      pauliCoeff4 W₁ μ₁ ν₁ μ₂ ν₂ + pauliCoeff4 W₂ μ₁ ν₁ μ₂ ν₂ := by
  unfold pauliCoeff4
  rw [Matrix.add_mul, Matrix.trace_add, mul_add]

theorem pauliCoeff4_smul (c : ℂ) (W : Matrix ProcSpace ProcSpace ℂ) (μ₁ ν₁ μ₂ ν₂ : Fin 4) :
    pauliCoeff4 (c • W) μ₁ ν₁ μ₂ ν₂ = c * pauliCoeff4 W μ₁ ν₁ μ₂ ν₂ := by
  unfold pauliCoeff4
  rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
  ring

theorem trace_mul_kronecker_eq_pauli_sum (W : Matrix ProcSpace ProcSpace ℂ)
    (M_A M_B : Matrix LocalSpace LocalSpace ℂ) :
    (W * (M_A ⊗ₖ M_B)).trace =
      16 * ∑ μ₁ : Fin 4, ∑ ν₁ : Fin 4, ∑ μ₂ : Fin 4, ∑ ν₂ : Fin 4,
        pauliCoeff4 W μ₁ ν₁ μ₂ ν₂ * pauliCoeff2 M_A μ₁ ν₁ * pauliCoeff2 M_B μ₂ ν₂ := by
  conv_lhs => rw [matrix_eq_pauli2_sum M_A, matrix_eq_pauli2_sum M_B]
  rw [sum_kronecker, Matrix.mul_sum, Matrix.trace_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun μ₁ _ => ?_
  rw [sum_kronecker, Matrix.mul_sum, Matrix.trace_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ν₁ _ => ?_
  rw [kronecker_sum, Matrix.mul_sum, Matrix.trace_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun μ₂ _ => ?_
  rw [kronecker_sum, Matrix.mul_sum, Matrix.trace_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ν₂ _ => ?_
  rw [Matrix.smul_kronecker, Matrix.kronecker_smul, Matrix.mul_smul, Matrix.mul_smul,
    Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul]
  unfold pauliCoeff4 pauli4
  ring

end PauliBasis

section ChoiAndCPTP

def ioChoi (Φ : MatrixMap (Fin 2) (Fin 2) ℂ) : Matrix LocalSpace LocalSpace ℂ :=
  Φ.choi_matrix.submatrix Prod.swap Prod.swap

def IsCPTPChoi (M : Matrix LocalSpace LocalSpace ℂ) : Prop :=
  M.PosSemidef ∧ M.traceRight = 1

theorem ioChoi_isCPTPChoi (Φ : CPTPMap (Fin 2) (Fin 2)) :
    IsCPTPChoi (ioChoi Φ.map) := by
  refine ⟨(CPTPMap.choi_PSD_of_CPTP Φ).submatrix Prod.swap, ?_⟩
  ext i₁ i₂
  have htr := congrFun₂ (CPTPMap.choi_traceLeft Φ) i₁ i₂
  simpa only [ioChoi, Matrix.traceRight_apply, Matrix.traceLeft_apply, Matrix.submatrix_apply,
    Prod.swap_prod_mk] using htr

theorem exists_cptpMap_of_isCPTPChoi {M : Matrix LocalSpace LocalSpace ℂ}
    (hM : IsCPTPChoi M) :
    ∃ Φ : CPTPMap (Fin 2) (Fin 2), ioChoi Φ.map = M := by
  let J : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ := M.submatrix Prod.swap Prod.swap
  have hJpsd : J.PosSemidef := hM.1.submatrix Prod.swap
  have hJtr : J.traceLeft = 1 := by
    ext i₁ i₂
    have htr := congrFun₂ hM.2 i₁ i₂
    simpa only [J, Matrix.traceLeft_apply, Matrix.traceRight_apply, Matrix.submatrix_apply,
      Prod.swap_prod_mk] using htr
  refine ⟨CPTPMap.CPTP_of_choi_PSD_Tr hJpsd hJtr, ?_⟩
  ext ⟨i₁, o₁⟩ ⟨i₂, o₂⟩
  change (MatrixMap.choi_matrix (MatrixMap.of_choi_matrix J)) (o₁, i₁) (o₂, i₂) = _
  rw [MatrixMap.map_choi_inv]
  rfl

theorem isCPTPChoi_iff_exists_cptpMap (M : Matrix LocalSpace LocalSpace ℂ) :
    IsCPTPChoi M ↔ ∃ Φ : CPTPMap (Fin 2) (Fin 2), ioChoi Φ.map = M :=
  ⟨exists_cptpMap_of_isCPTPChoi, fun ⟨Φ, hΦ⟩ => hΦ ▸ ioChoi_isCPTPChoi Φ⟩

theorem pauliCoeff2_zero_of_traceRight_one {M : Matrix LocalSpace LocalSpace ℂ}
    (hM : M.traceRight = 1) (μ : Fin 4) :
    pauliCoeff2 M μ 0 = if μ = 0 then 1 / 2 else 0 := by
  unfold pauliCoeff2
  have htr : (M * pauli2 μ 0).trace = (M.traceRight * pauli μ).trace := by
    simp only [pauli2, pauli_zero_eq_one, Matrix.trace, Matrix.diag, Matrix.mul_apply,
      Matrix.kronecker_apply, Matrix.one_apply, Matrix.traceRight_apply, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun o _ => ?_
    have h2 : ∀ o' : Fin 2,
        M (i, o) (j, o') * (pauli μ j i * if o' = o then (1 : ℂ) else 0) =
        if o' = o then M (i, o) (j, o) * pauli μ j i else 0 := fun o' => by
      rcases eq_or_ne o' o with rfl | ho
      · simp
      · simp [ho]
    rw [Finset.sum_congr rfl fun o' _ => h2 o', Finset.sum_ite_eq']
    simp
  rw [htr, hM, Matrix.one_mul, pauli_trace]
  by_cases hμ : μ = 0 <;> simp [hμ]
  norm_num

def depolCPTPChoi : Matrix LocalSpace LocalSpace ℂ :=
  (1 / 2 : ℂ) • pauli2 0 0

theorem depolCPTPChoi_isCPTPChoi : IsCPTPChoi depolCPTPChoi := by
  refine ⟨?_, ?_⟩
  · rw [depolCPTPChoi, pauli2_zero_eq_one]
    exact psd_smul_half Matrix.PosSemidef.one
  · rw [depolCPTPChoi, traceRight_smul, pauli2_traceRight]
    simp [pauli_zero_eq_one]

def testCPTPChoi (μ ν : Fin 4) : Matrix LocalSpace LocalSpace ℂ :=
  (1 / 2 : ℂ) • (1 + pauli2 μ ν)

theorem testCPTPChoi_isCPTPChoi (μ ν : Fin 4) (hν : ν ≠ 0) :
    IsCPTPChoi (testCPTPChoi μ ν) := by
  refine ⟨?_, ?_⟩
  · unfold testCPTPChoi
    exact psd_smul_half (one_add_involution_psd (pauli2_herm μ ν) (pauli2_mul_self μ ν))
  · rw [testCPTPChoi, ← pauli2_zero_eq_one, traceRight_smul, traceRight_add,
      pauli2_traceRight, pauli2_traceRight]
    simp [hν, pauli_zero_eq_one]

theorem pauliCoeff2_depol (α β : Fin 4) :
    pauliCoeff2 depolCPTPChoi α β = if α = 0 ∧ β = 0 then 1 / 2 else 0 := by
  unfold depolCPTPChoi pauliCoeff2
  rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, pauli2_trace_mul]
  by_cases h : α = 0 ∧ β = 0
  · rcases h with ⟨rfl, rfl⟩
    simp
    norm_num
  · have h' : ¬ (0 = α ∧ 0 = β) := fun ⟨h1, h2⟩ => h ⟨h1.symm, h2.symm⟩
    simp [h, h']

theorem pauliCoeff2_test (μ ν α β : Fin 4) :
    pauliCoeff2 (testCPTPChoi μ ν) α β =
      (if α = 0 ∧ β = 0 then (1 / 2 : ℂ) else 0) +
        (if α = μ ∧ β = ν then (1 / 2 : ℂ) else 0) := by
  unfold testCPTPChoi pauliCoeff2
  rw [← pauli2_zero_eq_one, Matrix.smul_mul, Matrix.add_mul, Matrix.trace_smul,
    Matrix.trace_add, smul_eq_mul, pauli2_trace_mul, pauli2_trace_mul]
  have h1 : (0 = α ∧ 0 = β) ↔ (α = 0 ∧ β = 0) := ⟨fun ⟨a, b⟩ => ⟨a.symm, b.symm⟩,
    fun ⟨a, b⟩ => ⟨a.symm, b.symm⟩⟩
  have h2 : (μ = α ∧ ν = β) ↔ (α = μ ∧ β = ν) := ⟨fun ⟨a, b⟩ => ⟨a.symm, b.symm⟩,
    fun ⟨a, b⟩ => ⟨a.symm, b.symm⟩⟩
  simp only [h1, h2]
  by_cases ha : α = 0 ∧ β = 0
  · by_cases hb : α = μ ∧ β = ν
    · rw [ite_eq_left ha, ite_eq_left ha, ite_eq_left hb, ite_eq_left hb]; ring
    · rw [ite_eq_left ha, ite_eq_left ha, ite_eq_right hb, ite_eq_right hb]; ring
  · by_cases hb : α = μ ∧ β = ν
    · rw [ite_eq_right ha, ite_eq_right ha, ite_eq_left hb, ite_eq_left hb]; ring
    · rw [ite_eq_right ha, ite_eq_right ha, ite_eq_right hb, ite_eq_right hb]; ring

end ChoiAndCPTP

section ProcessMatrices

def IsProcessMatrix (W : Matrix ProcSpace ProcSpace ℂ) : Prop :=
  W.PosSemidef ∧
    ∀ Φ_A Φ_B : CPTPMap (Fin 2) (Fin 2),
      (W * (ioChoi Φ_A.map ⊗ₖ ioChoi Φ_B.map)).trace = 1

theorem isProcessMatrix_iff_choi (W : Matrix ProcSpace ProcSpace ℂ) :
    IsProcessMatrix W ↔
      W.PosSemidef ∧
        ∀ M_A M_B : Matrix LocalSpace LocalSpace ℂ,
          IsCPTPChoi M_A → IsCPTPChoi M_B → (W * (M_A ⊗ₖ M_B)).trace = 1 := by
  constructor
  · rintro ⟨hpsd, hnorm⟩
    refine ⟨hpsd, fun M_A M_B hA hB => ?_⟩
    obtain ⟨Φ_A, rfl⟩ := exists_cptpMap_of_isCPTPChoi hA
    obtain ⟨Φ_B, rfl⟩ := exists_cptpMap_of_isCPTPChoi hB
    exact hnorm Φ_A Φ_B
  · rintro ⟨hpsd, hnorm⟩
    exact ⟨hpsd, fun Φ_A Φ_B => hnorm _ _ (ioChoi_isCPTPChoi Φ_A) (ioChoi_isCPTPChoi Φ_B)⟩

def IsValidProcessPauli (W : Matrix ProcSpace ProcSpace ℂ) : Prop :=
  pauliCoeff4 W 0 0 0 0 = 1 / 4 ∧
  (∀ μ₁ ν₁ : Fin 4, ν₁ ≠ 0 → pauliCoeff4 W μ₁ ν₁ 0 0 = 0) ∧
  (∀ μ₂ ν₂ : Fin 4, ν₂ ≠ 0 → pauliCoeff4 W 0 0 μ₂ ν₂ = 0) ∧
  (∀ μ₁ ν₁ μ₂ ν₂ : Fin 4, ν₁ ≠ 0 → ν₂ ≠ 0 → pauliCoeff4 W μ₁ ν₁ μ₂ ν₂ = 0)

theorem isProcessMatrix_iff_pauli (W : Matrix ProcSpace ProcSpace ℂ) :
    IsProcessMatrix W ↔ W.PosSemidef ∧ IsValidProcessPauli W := by
  rw [isProcessMatrix_iff_choi]
  refine ⟨fun ⟨hpsd, hnorm⟩ => ⟨hpsd, ?_⟩, fun ⟨hpsd, hpauli⟩ => ⟨hpsd, ?_⟩⟩
  · have h00 : pauliCoeff4 W 0 0 0 0 = 1 / 4 := by
      have h := hnorm depolCPTPChoi depolCPTPChoi depolCPTPChoi_isCPTPChoi depolCPTPChoi_isCPTPChoi
      rw [trace_mul_kronecker_eq_pauli_sum] at h
      simp only [pauliCoeff2_depol] at h
      have hsum : (∑ μ₁ : Fin 4, ∑ ν₁ : Fin 4, ∑ μ₂ : Fin 4, ∑ ν₂ : Fin 4,
          pauliCoeff4 W μ₁ ν₁ μ₂ ν₂ * (if μ₁ = 0 ∧ ν₁ = 0 then (1 / 2 : ℂ) else 0) *
            (if μ₂ = 0 ∧ ν₂ = 0 then (1 / 2 : ℂ) else 0)) =
          pauliCoeff4 W 0 0 0 0 * (1 / 2) * (1 / 2) := by
        simp [Fin.sum_univ_four]
      rw [hsum] at h
      linear_combination (1 / 4 : ℂ) * h
    have hA : ∀ μ₁ ν₁ : Fin 4, ν₁ ≠ 0 → pauliCoeff4 W μ₁ ν₁ 0 0 = 0 := by
      intro μ₁ ν₁ hν₁
      have h := hnorm (testCPTPChoi μ₁ ν₁) depolCPTPChoi
        (testCPTPChoi_isCPTPChoi μ₁ ν₁ hν₁) depolCPTPChoi_isCPTPChoi
      have hd := hnorm depolCPTPChoi depolCPTPChoi
        depolCPTPChoi_isCPTPChoi depolCPTPChoi_isCPTPChoi
      have hsub : (W * ((testCPTPChoi μ₁ ν₁ - depolCPTPChoi) ⊗ₖ depolCPTPChoi)).trace = 0 := by
        have hdiff : testCPTPChoi μ₁ ν₁ - depolCPTPChoi = (1 / 2 : ℂ) • pauli2 μ₁ ν₁ := by
          unfold testCPTPChoi depolCPTPChoi
          rw [← pauli2_zero_eq_one, smul_add, add_sub_cancel_left]
        have hlin : (W * ((testCPTPChoi μ₁ ν₁ - depolCPTPChoi) ⊗ₖ depolCPTPChoi)).trace =
            (W * (testCPTPChoi μ₁ ν₁ ⊗ₖ depolCPTPChoi)).trace -
              (W * (depolCPTPChoi ⊗ₖ depolCPTPChoi)).trace := by
          rw [sub_eq_add_neg, Matrix.add_kronecker, Matrix.mul_add, Matrix.trace_add,
            show (-depolCPTPChoi) ⊗ₖ depolCPTPChoi = -(depolCPTPChoi ⊗ₖ depolCPTPChoi) by
              ext ⟨a, b⟩ ⟨c, d⟩; simp,
            Matrix.mul_neg, Matrix.trace_neg, sub_eq_add_neg]
        rw [hlin, h, hd, sub_self]
      have hdiff : testCPTPChoi μ₁ ν₁ - depolCPTPChoi = (1 / 2 : ℂ) • pauli2 μ₁ ν₁ := by
        unfold testCPTPChoi depolCPTPChoi
        rw [← pauli2_zero_eq_one, smul_add, add_sub_cancel_left]
      rw [hdiff, depolCPTPChoi, Matrix.smul_kronecker, Matrix.kronecker_smul,
        Matrix.mul_smul, Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul,
        smul_eq_mul, smul_eq_mul] at hsub
      unfold pauliCoeff4 pauli4
      linear_combination (1 / 4 : ℂ) * hsub
    have hB : ∀ μ₂ ν₂ : Fin 4, ν₂ ≠ 0 → pauliCoeff4 W 0 0 μ₂ ν₂ = 0 := by
      intro μ₂ ν₂ hν₂
      have h := hnorm depolCPTPChoi (testCPTPChoi μ₂ ν₂)
        depolCPTPChoi_isCPTPChoi (testCPTPChoi_isCPTPChoi μ₂ ν₂ hν₂)
      have hd := hnorm depolCPTPChoi depolCPTPChoi
        depolCPTPChoi_isCPTPChoi depolCPTPChoi_isCPTPChoi
      have hsub : (W * (depolCPTPChoi ⊗ₖ (testCPTPChoi μ₂ ν₂ - depolCPTPChoi))).trace = 0 := by
        have hlin : (W * (depolCPTPChoi ⊗ₖ (testCPTPChoi μ₂ ν₂ - depolCPTPChoi))).trace =
            (W * (depolCPTPChoi ⊗ₖ testCPTPChoi μ₂ ν₂)).trace -
              (W * (depolCPTPChoi ⊗ₖ depolCPTPChoi)).trace := by
          rw [sub_eq_add_neg, Matrix.kronecker_add, Matrix.mul_add, Matrix.trace_add,
            show depolCPTPChoi ⊗ₖ (-depolCPTPChoi) = -(depolCPTPChoi ⊗ₖ depolCPTPChoi) by
              ext ⟨a, b⟩ ⟨c, d⟩; simp,
            Matrix.mul_neg, Matrix.trace_neg, sub_eq_add_neg]
        rw [hlin, h, hd, sub_self]
      have hdiff : testCPTPChoi μ₂ ν₂ - depolCPTPChoi = (1 / 2 : ℂ) • pauli2 μ₂ ν₂ := by
        unfold testCPTPChoi depolCPTPChoi
        rw [← pauli2_zero_eq_one, smul_add, add_sub_cancel_left]
      rw [hdiff, depolCPTPChoi, Matrix.smul_kronecker, Matrix.kronecker_smul,
        Matrix.mul_smul, Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul,
        smul_eq_mul, smul_eq_mul] at hsub
      unfold pauliCoeff4 pauli4
      linear_combination (1 / 4 : ℂ) * hsub
    have hAB : ∀ μ₁ ν₁ μ₂ ν₂ : Fin 4, ν₁ ≠ 0 → ν₂ ≠ 0 → pauliCoeff4 W μ₁ ν₁ μ₂ ν₂ = 0 := by
      intro μ₁ ν₁ μ₂ ν₂ hν₁ hν₂
      have h11 := hnorm (testCPTPChoi μ₁ ν₁) (testCPTPChoi μ₂ ν₂)
        (testCPTPChoi_isCPTPChoi μ₁ ν₁ hν₁) (testCPTPChoi_isCPTPChoi μ₂ ν₂ hν₂)
      have h10 := hnorm (testCPTPChoi μ₁ ν₁) depolCPTPChoi
        (testCPTPChoi_isCPTPChoi μ₁ ν₁ hν₁) depolCPTPChoi_isCPTPChoi
      have h01 := hnorm depolCPTPChoi (testCPTPChoi μ₂ ν₂)
        depolCPTPChoi_isCPTPChoi (testCPTPChoi_isCPTPChoi μ₂ ν₂ hν₂)
      have h00' := hnorm depolCPTPChoi depolCPTPChoi
        depolCPTPChoi_isCPTPChoi depolCPTPChoi_isCPTPChoi
      have hsplit : (testCPTPChoi μ₁ ν₁) ⊗ₖ (testCPTPChoi μ₂ ν₂) =
          depolCPTPChoi ⊗ₖ depolCPTPChoi +
          ((1 / 2 : ℂ) • pauli2 μ₁ ν₁) ⊗ₖ depolCPTPChoi +
          depolCPTPChoi ⊗ₖ ((1 / 2 : ℂ) • pauli2 μ₂ ν₂) +
          ((1 / 2 : ℂ) • pauli2 μ₁ ν₁) ⊗ₖ ((1 / 2 : ℂ) • pauli2 μ₂ ν₂) := by
        have ht1 : testCPTPChoi μ₁ ν₁ = depolCPTPChoi + (1 / 2 : ℂ) • pauli2 μ₁ ν₁ := by
          unfold testCPTPChoi depolCPTPChoi
          rw [← pauli2_zero_eq_one, smul_add]
        have ht2 : testCPTPChoi μ₂ ν₂ = depolCPTPChoi + (1 / 2 : ℂ) • pauli2 μ₂ ν₂ := by
          unfold testCPTPChoi depolCPTPChoi
          rw [← pauli2_zero_eq_one, smul_add]
        rw [ht1, ht2, Matrix.add_kronecker, Matrix.kronecker_add, Matrix.kronecker_add]
        abel
      have h10' : (W * (((1 / 2 : ℂ) • pauli2 μ₁ ν₁) ⊗ₖ depolCPTPChoi)).trace = 0 := by
        have ht1 : testCPTPChoi μ₁ ν₁ = depolCPTPChoi + (1 / 2 : ℂ) • pauli2 μ₁ ν₁ := by
          unfold testCPTPChoi depolCPTPChoi; rw [← pauli2_zero_eq_one, smul_add]
        rw [ht1, Matrix.add_kronecker, Matrix.mul_add, Matrix.trace_add, h00'] at h10
        linear_combination h10
      have h01' : (W * (depolCPTPChoi ⊗ₖ ((1 / 2 : ℂ) • pauli2 μ₂ ν₂))).trace = 0 := by
        have ht2 : testCPTPChoi μ₂ ν₂ = depolCPTPChoi + (1 / 2 : ℂ) • pauli2 μ₂ ν₂ := by
          unfold testCPTPChoi depolCPTPChoi; rw [← pauli2_zero_eq_one, smul_add]
        rw [ht2, Matrix.kronecker_add, Matrix.mul_add, Matrix.trace_add, h00'] at h01
        linear_combination h01
      rw [hsplit, Matrix.mul_add, Matrix.mul_add, Matrix.mul_add,
        Matrix.trace_add, Matrix.trace_add, Matrix.trace_add, h00', h10', h01'] at h11
      rw [Matrix.smul_kronecker, Matrix.kronecker_smul, Matrix.mul_smul, Matrix.mul_smul,
        Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul] at h11
      unfold pauliCoeff4 pauli4
      linear_combination (1 / 4 : ℂ) * h11
    exact ⟨h00, hA, hB, hAB⟩
  · rcases hpauli with ⟨h00, hA, hB, hAB⟩
    intro M_A M_B hMA hMB
    rw [trace_mul_kronecker_eq_pauli_sum]
    have hzero : ∀ μ₁ ν₁ μ₂ ν₂ : Fin 4,
        pauliCoeff4 W μ₁ ν₁ μ₂ ν₂ * pauliCoeff2 M_A μ₁ ν₁ * pauliCoeff2 M_B μ₂ ν₂ =
        if μ₁ = 0 ∧ ν₁ = 0 ∧ μ₂ = 0 ∧ ν₂ = 0 then (1 / 16 : ℂ) else 0 := by
      intro μ₁ ν₁ μ₂ ν₂
      by_cases hν₁ : ν₁ = 0
      · subst hν₁
        rw [pauliCoeff2_zero_of_traceRight_one hMA.2]
        by_cases hμ₁ : μ₁ = 0
        · subst hμ₁
          by_cases hν₂ : ν₂ = 0
          · subst hν₂
            rw [pauliCoeff2_zero_of_traceRight_one hMB.2]
            by_cases hμ₂ : μ₂ = 0
            · subst hμ₂
              simp [h00]
              norm_num
            · simp [hμ₂]
          · simp [hB μ₂ ν₂ hν₂, hν₂]
        · simp [hμ₁]
      · by_cases hν₂ : ν₂ = 0
        · subst hν₂
          rw [pauliCoeff2_zero_of_traceRight_one hMB.2]
          by_cases hμ₂ : μ₂ = 0
          · subst hμ₂
            simp [hA μ₁ ν₁ hν₁, hν₁]
          · simp [hμ₂, hν₁]
        · simp [hAB μ₁ ν₁ μ₂ ν₂ hν₁ hν₂, hν₁]
    simp_rw [hzero]
    simp [Fin.sum_univ_four]

theorem isProcessMatrix_trace {W : Matrix ProcSpace ProcSpace ℂ} (hW : IsProcessMatrix W) :
    W.trace = 4 := by
  have h00 := ((isProcessMatrix_iff_pauli W).mp hW).2.1
  unfold pauliCoeff4 at h00
  rw [pauli4_zero_eq_one, Matrix.mul_one] at h00
  linear_combination 16 * h00

def OneWayAB (W : Matrix ProcSpace ProcSpace ℂ) : Prop :=
  IsProcessMatrix W ∧
    ∀ μ₁ ν₁ μ₂ ν₂ : Fin 4, ν₂ ≠ 0 → pauliCoeff4 W μ₁ ν₁ μ₂ ν₂ = 0

def OneWayBA (W : Matrix ProcSpace ProcSpace ℂ) : Prop :=
  IsProcessMatrix W ∧
    ∀ μ₁ ν₁ μ₂ ν₂ : Fin 4, ν₁ ≠ 0 → pauliCoeff4 W μ₁ ν₁ μ₂ ν₂ = 0

theorem oneWayAB_no_signaling_B_to_A {W : Matrix ProcSpace ProcSpace ℂ} (hW : OneWayAB W)
    (M_A M_B M_B' : Matrix LocalSpace LocalSpace ℂ)
    (hB : IsCPTPChoi M_B) (hB' : IsCPTPChoi M_B') :
    (W * (M_A ⊗ₖ M_B)).trace = (W * (M_A ⊗ₖ M_B')).trace := by
  rw [trace_mul_kronecker_eq_pauli_sum, trace_mul_kronecker_eq_pauli_sum]
  refine congrArg ((16 : ℂ) * ·) ?_
  refine Finset.sum_congr rfl fun μ₁ _ => Finset.sum_congr rfl fun ν₁ _ =>
    Finset.sum_congr rfl fun μ₂ _ => Finset.sum_congr rfl fun ν₂ _ => ?_
  by_cases hν₂ : ν₂ = 0
  · subst hν₂
    rw [pauliCoeff2_zero_of_traceRight_one hB.2, pauliCoeff2_zero_of_traceRight_one hB'.2]
  · rw [hW.2 μ₁ ν₁ μ₂ ν₂ hν₂]
    simp

theorem oneWayAB_iff_no_signaling (W : Matrix ProcSpace ProcSpace ℂ) :
    OneWayAB W ↔
      IsProcessMatrix W ∧
        ∀ (M_A M_B M_B' : Matrix LocalSpace LocalSpace ℂ),
          M_A.PosSemidef → IsCPTPChoi M_B → IsCPTPChoi M_B' →
          (W * (M_A ⊗ₖ M_B)).trace = (W * (M_A ⊗ₖ M_B')).trace := by
  constructor
  · intro hW
    exact ⟨hW.1, fun M_A M_B M_B' _ hB hB' => oneWayAB_no_signaling_B_to_A hW M_A M_B M_B' hB hB'⟩
  · rintro ⟨hW, hns⟩
    refine ⟨hW, fun μ₁ ν₁ μ₂ ν₂ hν₂ => ?_⟩
    have hM1 : (1 + pauli2 μ₁ ν₁).PosSemidef :=
      one_add_involution_psd (pauli2_herm μ₁ ν₁) (pauli2_mul_self μ₁ ν₁)
    have h1 := hns (1 + pauli2 μ₁ ν₁) (testCPTPChoi μ₂ ν₂) depolCPTPChoi
      hM1 (testCPTPChoi_isCPTPChoi μ₂ ν₂ hν₂) depolCPTPChoi_isCPTPChoi
    have h0 := hns 1 (testCPTPChoi μ₂ ν₂) depolCPTPChoi
      Matrix.PosSemidef.one (testCPTPChoi_isCPTPChoi μ₂ ν₂ hν₂) depolCPTPChoi_isCPTPChoi
    have hdiff : testCPTPChoi μ₂ ν₂ = depolCPTPChoi + (1 / 2 : ℂ) • pauli2 μ₂ ν₂ := by
      unfold testCPTPChoi depolCPTPChoi; rw [← pauli2_zero_eq_one, smul_add]
    rw [hdiff, Matrix.kronecker_add, Matrix.mul_add, Matrix.trace_add] at h0 h1
    have hp0 : (W * (1 ⊗ₖ ((1 / 2 : ℂ) • pauli2 μ₂ ν₂))).trace = 0 := by
      linear_combination h0
    have hp1 : (W * ((1 + pauli2 μ₁ ν₁) ⊗ₖ ((1 / 2 : ℂ) • pauli2 μ₂ ν₂))).trace = 0 := by
      linear_combination h1
    rw [Matrix.add_kronecker, Matrix.mul_add, Matrix.trace_add, hp0, zero_add,
      Matrix.kronecker_smul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul] at hp1
    unfold pauliCoeff4 pauli4
    linear_combination (1 / 8 : ℂ) * hp1

theorem oneWayBA_no_signaling_A_to_B {W : Matrix ProcSpace ProcSpace ℂ} (hW : OneWayBA W)
    (M_A M_A' M_B : Matrix LocalSpace LocalSpace ℂ)
    (hA : IsCPTPChoi M_A) (hA' : IsCPTPChoi M_A') :
    (W * (M_A ⊗ₖ M_B)).trace = (W * (M_A' ⊗ₖ M_B)).trace := by
  rw [trace_mul_kronecker_eq_pauli_sum, trace_mul_kronecker_eq_pauli_sum]
  refine congrArg ((16 : ℂ) * ·) ?_
  refine Finset.sum_congr rfl fun μ₁ _ => Finset.sum_congr rfl fun ν₁ _ =>
    Finset.sum_congr rfl fun μ₂ _ => Finset.sum_congr rfl fun ν₂ _ => ?_
  by_cases hν₁ : ν₁ = 0
  · subst hν₁
    rw [pauliCoeff2_zero_of_traceRight_one hA.2, pauliCoeff2_zero_of_traceRight_one hA'.2]
  · rw [hW.2 μ₁ ν₁ μ₂ ν₂ hν₁]
    simp

theorem oneWayBA_iff_no_signaling (W : Matrix ProcSpace ProcSpace ℂ) :
    OneWayBA W ↔
      IsProcessMatrix W ∧
        ∀ (M_A M_A' M_B : Matrix LocalSpace LocalSpace ℂ),
          IsCPTPChoi M_A → IsCPTPChoi M_A' → M_B.PosSemidef →
          (W * (M_A ⊗ₖ M_B)).trace = (W * (M_A' ⊗ₖ M_B)).trace := by
  constructor
  · intro hW
    exact ⟨hW.1, fun M_A M_A' M_B hA hA' _ => oneWayBA_no_signaling_A_to_B hW M_A M_A' M_B hA hA'⟩
  · rintro ⟨hW, hns⟩
    refine ⟨hW, fun μ₁ ν₁ μ₂ ν₂ hν₁ => ?_⟩
    have hM2 : (1 + pauli2 μ₂ ν₂).PosSemidef :=
      one_add_involution_psd (pauli2_herm μ₂ ν₂) (pauli2_mul_self μ₂ ν₂)
    have h1 := hns (testCPTPChoi μ₁ ν₁) depolCPTPChoi (1 + pauli2 μ₂ ν₂)
      (testCPTPChoi_isCPTPChoi μ₁ ν₁ hν₁) depolCPTPChoi_isCPTPChoi hM2
    have h0 := hns (testCPTPChoi μ₁ ν₁) depolCPTPChoi 1
      (testCPTPChoi_isCPTPChoi μ₁ ν₁ hν₁) depolCPTPChoi_isCPTPChoi Matrix.PosSemidef.one
    have hdiff : testCPTPChoi μ₁ ν₁ = depolCPTPChoi + (1 / 2 : ℂ) • pauli2 μ₁ ν₁ := by
      unfold testCPTPChoi depolCPTPChoi; rw [← pauli2_zero_eq_one, smul_add]
    rw [hdiff, Matrix.add_kronecker, Matrix.mul_add, Matrix.trace_add] at h0 h1
    have hp0 : (W * (((1 / 2 : ℂ) • pauli2 μ₁ ν₁) ⊗ₖ 1)).trace = 0 := by
      linear_combination h0
    have hp1 : (W * (((1 / 2 : ℂ) • pauli2 μ₁ ν₁) ⊗ₖ (1 + pauli2 μ₂ ν₂))).trace = 0 := by
      linear_combination h1
    rw [Matrix.kronecker_add, Matrix.mul_add, Matrix.trace_add, hp0, zero_add,
      Matrix.smul_kronecker, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul] at hp1
    unfold pauliCoeff4 pauli4
    linear_combination (1 / 8 : ℂ) * hp1

def CausallySeparable (W : Matrix ProcSpace ProcSpace ℂ) : Prop :=
  ∃ (q : ℝ) (W_AB W_BA : Matrix ProcSpace ProcSpace ℂ),
    0 ≤ q ∧ q ≤ 1 ∧ OneWayAB W_AB ∧ OneWayBA W_BA ∧
      W = (q : ℂ) • W_AB + ((1 - q : ℝ) : ℂ) • W_BA

theorem causallySeparable_isProcessMatrix {W : Matrix ProcSpace ProcSpace ℂ}
    (hW : CausallySeparable W) : IsProcessMatrix W := by
  rcases hW with ⟨q, W_AB, W_BA, hq0, hq1, hAB, hBA, rfl⟩
  refine ⟨(psd_smul_real q hq0 hAB.1.1).add (psd_smul_real (1 - q) (by linarith) hBA.1.1),
    fun Φ_A Φ_B => ?_⟩
  rw [Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.trace_add,
    Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul,
    hAB.1.2 Φ_A Φ_B, hBA.1.2 Φ_A Φ_B]
  push_cast
  ring

end ProcessMatrices

section CausalInequality

set_option genInjectivity false in
set_option genSizeOfSpec false in
structure AliceInstrument where
  op : Bool → Bool → Matrix LocalSpace LocalSpace ℂ
  psd : ∀ a x, (op a x).PosSemidef
  cptp : ∀ a, IsCPTPChoi (op a false + op a true)

set_option genInjectivity false in
set_option genSizeOfSpec false in
structure BobInstrument where
  op : Bool → Bool → Bool → Matrix LocalSpace LocalSpace ℂ
  psd : ∀ b b' y, (op b b' y).PosSemidef
  cptp : ∀ b b', IsCPTPChoi (op b b' false + op b b' true)

def ocbProb (W : Matrix ProcSpace ProcSpace ℂ) (A : AliceInstrument) (B : BobInstrument)
    (a b b' x y : Bool) : ℝ :=
  (W * (A.op a x ⊗ₖ B.op b b' y)).trace.re

theorem ocbProb_nonneg {W : Matrix ProcSpace ProcSpace ℂ} (hW : IsProcessMatrix W)
    (A : AliceInstrument) (B : BobInstrument) (a b b' x y : Bool) :
    0 ≤ ocbProb W A B a b b' x y :=
  trace_mul_psd_nonneg hW.1 ((A.psd a x).PosSemidef_kronecker (B.psd b b' y))

theorem ocbProb_sum_eq_one {W : Matrix ProcSpace ProcSpace ℂ} (hW : IsProcessMatrix W)
    (A : AliceInstrument) (B : BobInstrument) (a b b' : Bool) :
    (∑ x : Bool, ∑ y : Bool, ocbProb W A B a b b' x y) = 1 := by
  unfold ocbProb
  simp only [Fintype.sum_bool]
  have hsum :
      (W * (A.op a true ⊗ₖ B.op b b' true)).trace +
      (W * (A.op a true ⊗ₖ B.op b b' false)).trace +
      ((W * (A.op a false ⊗ₖ B.op b b' true)).trace +
        (W * (A.op a false ⊗ₖ B.op b b' false)).trace) =
      (W * ((A.op a false + A.op a true) ⊗ₖ (B.op b b' false + B.op b b' true))).trace := by
    rw [Matrix.add_kronecker, Matrix.kronecker_add, Matrix.kronecker_add,
      Matrix.mul_add, Matrix.mul_add, Matrix.mul_add,
      Matrix.trace_add, Matrix.trace_add, Matrix.trace_add]
    ring
  have hre := congrArg Complex.re hsum
  simp only [Complex.add_re] at hre
  rw [hre, ((isProcessMatrix_iff_choi W).mp hW).2 _ _ (A.cptp a) (B.cptp b b'), Complex.one_re]

def ocbSuccProb (W : Matrix ProcSpace ProcSpace ℂ) (A : AliceInstrument) (B : BobInstrument) : ℝ :=
  (1 / 8) * (∑ a : Bool, ∑ b : Bool, ∑ y : Bool, ocbProb W A B a b false b y) +
    (1 / 8) * (∑ a : Bool, ∑ b : Bool, ∑ x : Bool, ocbProb W A B a b true x a)

theorem ocbSuccProb_linear (q : ℝ) (W₁ W₂ : Matrix ProcSpace ProcSpace ℂ)
    (A : AliceInstrument) (B : BobInstrument) :
    ocbSuccProb ((q : ℂ) • W₁ + ((1 - q : ℝ) : ℂ) • W₂) A B =
      q * ocbSuccProb W₁ A B + (1 - q) * ocbSuccProb W₂ A B := by
  have hprob : ∀ a b b' x y : Bool,
      ocbProb ((q : ℂ) • W₁ + ((1 - q : ℝ) : ℂ) • W₂) A B a b b' x y =
        q * ocbProb W₁ A B a b b' x y + (1 - q) * ocbProb W₂ A B a b b' x y := by
    intro a b b' x y
    unfold ocbProb
    rw [Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.trace_add,
      Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul,
      Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul]
  unfold ocbSuccProb
  simp_rw [hprob, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

theorem ocbSuccProb_oneWayAB_le {W : Matrix ProcSpace ProcSpace ℂ} (hW : OneWayAB W)
    (A : AliceInstrument) (B : BobInstrument) :
    ocbSuccProb W A B ≤ 3 / 4 := by
  unfold ocbSuccProb
  have hfirst : (∑ a : Bool, ∑ b : Bool, ∑ y : Bool, ocbProb W A B a b false b y) = 2 := by
    have ha : ∀ a : Bool, (∑ b : Bool, ∑ y : Bool, ocbProb W A B a b false b y) = 1 := by
      intro a
      have hb : ∀ b : Bool,
          (∑ y : Bool, ocbProb W A B a b false b y) =
            (W * (A.op a b ⊗ₖ (B.op false false false + B.op false false true))).trace.re := by
        intro b
        unfold ocbProb
        rw [Fintype.sum_bool, ← Complex.add_re, ← Matrix.trace_add, ← Matrix.mul_add,
          ← Matrix.kronecker_add, add_comm (B.op b false true)]
        exact congrArg Complex.re
          (oneWayAB_no_signaling_B_to_A hW (A.op a b) _ _ (B.cptp b false) (B.cptp false false))
      simp_rw [hb]
      rw [Fintype.sum_bool, ← Complex.add_re, ← Matrix.trace_add, ← Matrix.mul_add,
        ← Matrix.add_kronecker, add_comm (A.op a true)]
      rw [((isProcessMatrix_iff_choi W).mp hW.1).2 _ _ (A.cptp a) (B.cptp false false),
        Complex.one_re]
    simp_rw [ha]
    norm_num
  have hsecond : (∑ a : Bool, ∑ b : Bool, ∑ x : Bool, ocbProb W A B a b true x a) ≤ 4 := by
    have hab : ∀ a b : Bool, (∑ x : Bool, ocbProb W A B a b true x a) ≤ 1 := by
      intro a b
      have htot := ocbProb_sum_eq_one hW.1 A B a b true
      rw [← htot]
      refine Finset.sum_le_sum fun x _ => ?_
      exact Finset.single_le_sum (f := fun y => ocbProb W A B a b true x y)
        (fun y _ => ocbProb_nonneg hW.1 A B a b true x y) (Finset.mem_univ a)
    calc (∑ a : Bool, ∑ b : Bool, ∑ x : Bool, ocbProb W A B a b true x a)
        ≤ ∑ _a : Bool, ∑ _b : Bool, (1 : ℝ) :=
          Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => hab a b
      _ = 4 := by norm_num
  rw [hfirst]
  linarith

theorem ocbSuccProb_oneWayBA_le {W : Matrix ProcSpace ProcSpace ℂ} (hW : OneWayBA W)
    (A : AliceInstrument) (B : BobInstrument) :
    ocbSuccProb W A B ≤ 3 / 4 := by
  unfold ocbSuccProb
  have hfirst : (∑ a : Bool, ∑ b : Bool, ∑ y : Bool, ocbProb W A B a b false b y) ≤ 4 := by
    have hab : ∀ a b : Bool, (∑ y : Bool, ocbProb W A B a b false b y) ≤ 1 := by
      intro a b
      have htot := ocbProb_sum_eq_one hW.1 A B a b false
      rw [← htot]
      exact Finset.single_le_sum (f := fun x => ∑ y : Bool, ocbProb W A B a b false x y)
        (fun x _ => Finset.sum_nonneg fun y _ => ocbProb_nonneg hW.1 A B a b false x y)
        (Finset.mem_univ b)
    calc (∑ a : Bool, ∑ b : Bool, ∑ y : Bool, ocbProb W A B a b false b y)
        ≤ ∑ _a : Bool, ∑ _b : Bool, (1 : ℝ) :=
          Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => hab a b
      _ = 4 := by norm_num
  have hsecond : (∑ a : Bool, ∑ b : Bool, ∑ x : Bool, ocbProb W A B a b true x a) = 2 := by
    rw [Finset.sum_comm]
    have hb : ∀ b : Bool, (∑ a : Bool, ∑ x : Bool, ocbProb W A B a b true x a) = 1 := by
      intro b
      have ha : ∀ a : Bool,
          (∑ x : Bool, ocbProb W A B a b true x a) =
            (W * ((A.op false false + A.op false true) ⊗ₖ B.op b true a)).trace.re := by
        intro a
        unfold ocbProb
        rw [Fintype.sum_bool, ← Complex.add_re, ← Matrix.trace_add, ← Matrix.mul_add,
          ← Matrix.add_kronecker, add_comm (A.op a true)]
        exact congrArg Complex.re
          (oneWayBA_no_signaling_A_to_B hW _ _ (B.op b true a) (A.cptp a) (A.cptp false))
      simp_rw [ha]
      rw [Fintype.sum_bool, ← Complex.add_re, ← Matrix.trace_add, ← Matrix.mul_add,
        ← Matrix.kronecker_add, add_comm (B.op b true true)]
      rw [((isProcessMatrix_iff_choi W).mp hW.1).2 _ _ (A.cptp false) (B.cptp b true),
        Complex.one_re]
    simp_rw [hb]
    norm_num
  rw [hsecond]
  linarith

theorem ocb_causal_inequality {W : Matrix ProcSpace ProcSpace ℂ} (hW : CausallySeparable W)
    (A : AliceInstrument) (B : BobInstrument) :
    ocbSuccProb W A B ≤ 3 / 4 := by
  rcases hW with ⟨q, W_AB, W_BA, hq0, hq1, hAB, hBA, rfl⟩
  rw [ocbSuccProb_linear]
  have h1 := ocbSuccProb_oneWayAB_le hAB A B
  have h2 := ocbSuccProb_oneWayBA_le hBA A B
  nlinarith

end CausalInequality

section QuantumWitness

def sgn (c : Bool) : ℝ :=
  if c then -1 else 1

theorem sgn_mul_self (c : Bool) : sgn c * sgn c = 1 := by
  cases c <;> simp [sgn]

theorem sgn_xor (b y : Bool) : sgn (xor b y) = sgn b * sgn y := by
  cases b <;> cases y <;> simp [sgn]

def projZ (c : Bool) : Matrix (Fin 2) (Fin 2) ℂ :=
  (1 / 2 : ℂ) • (1 + (sgn c : ℂ) • pauli 3)

def projX (c : Bool) : Matrix (Fin 2) (Fin 2) ℂ :=
  (1 / 2 : ℂ) • (1 + (sgn c : ℂ) • pauli 1)

theorem projZ_psd (c : Bool) : (projZ c).PosSemidef := by
  unfold projZ
  refine psd_smul_half (one_add_involution_psd ?_ ?_)
  · rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, pauli_herm]
  · rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, pauli_mul_self]
    have hs : (sgn c : ℂ) * (sgn c : ℂ) = 1 := by exact_mod_cast sgn_mul_self c
    rw [hs, one_smul]

theorem projX_psd (c : Bool) : (projX c).PosSemidef := by
  unfold projX
  refine psd_smul_half (one_add_involution_psd ?_ ?_)
  · rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, pauli_herm]
  · rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, pauli_mul_self]
    have hs : (sgn c : ℂ) * (sgn c : ℂ) = 1 := by exact_mod_cast sgn_mul_self c
    rw [hs, one_smul]

theorem projZ_sum : projZ false + projZ true = 1 := by
  unfold projZ
  ext i j
  simp only [sgn, Bool.false_eq_true, ↓reduceIte, Complex.ofReal_one, Complex.ofReal_neg,
    Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  ring

theorem projX_sum : projX false + projX true = 1 := by
  unfold projX
  ext i j
  simp only [sgn, Bool.false_eq_true, ↓reduceIte, Complex.ofReal_one, Complex.ofReal_neg,
    Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  ring

theorem trace_projZ (c : Bool) : (projZ c).trace = 1 := by
  unfold projZ
  rw [Matrix.trace_smul, Matrix.trace_add, Matrix.trace_one, Matrix.trace_smul,
    pauli_trace, smul_eq_mul, smul_eq_mul]
  simp

theorem trace_projX (c : Bool) : (projX c).trace = 1 := by
  unfold projX
  rw [Matrix.trace_smul, Matrix.trace_add, Matrix.trace_one, Matrix.trace_smul,
    pauli_trace, smul_eq_mul, smul_eq_mul]
  simp

theorem trace_pauliZ_projZ (c : Bool) : (pauli 3 * projZ c).trace = (sgn c : ℂ) := by
  unfold projZ
  rw [Matrix.mul_smul, Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul, pauli_mul_self,
    Matrix.trace_smul, Matrix.trace_add, pauli_trace, Matrix.trace_smul, Matrix.trace_one,
    smul_eq_mul, smul_eq_mul]
  simp only [Fin.reduceEq, ↓reduceIte, Fintype.card_fin, Nat.cast_ofNat, zero_add]
  ring

theorem trace_pauliX_projZ (c : Bool) : (pauli 1 * projZ c).trace = 0 := by
  unfold projZ
  rw [Matrix.mul_smul, Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul,
    Matrix.trace_smul, Matrix.trace_add, pauli_trace, Matrix.trace_smul, pauli_trace_mul,
    smul_eq_mul, smul_eq_mul]
  simp

theorem trace_pauliZ_projX (c : Bool) : (pauli 3 * projX c).trace = 0 := by
  unfold projX
  rw [Matrix.mul_smul, Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul,
    Matrix.trace_smul, Matrix.trace_add, pauli_trace, Matrix.trace_smul, pauli_trace_mul,
    smul_eq_mul, smul_eq_mul]
  simp

theorem trace_pauliX_projX (c : Bool) : (pauli 1 * projX c).trace = (sgn c : ℂ) := by
  unfold projX
  rw [Matrix.mul_smul, Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul, pauli_mul_self,
    Matrix.trace_smul, Matrix.trace_add, pauli_trace, Matrix.trace_smul, Matrix.trace_one,
    smul_eq_mul, smul_eq_mul]
  simp only [Fin.reduceEq, ↓reduceIte, Fintype.card_fin, Nat.cast_ofNat, zero_add]
  ring

def ocbAlice : AliceInstrument where
  op a x := projZ x ⊗ₖ projZ a
  psd a x := (projZ_psd x).PosSemidef_kronecker (projZ_psd a)
  cptp a := by
    refine ⟨((projZ_psd false).PosSemidef_kronecker (projZ_psd a)).add
        ((projZ_psd true).PosSemidef_kronecker (projZ_psd a)), ?_⟩
    rw [← Matrix.add_kronecker, projZ_sum, kronecker_traceRight, trace_projZ, one_smul]

def ocbBob : BobInstrument where
  op b b' y := if b' then projZ y ⊗ₖ projZ false else projX y ⊗ₖ projZ (xor b y)
  psd b b' y := by
    cases b'
    · exact (projX_psd y).PosSemidef_kronecker (projZ_psd (xor b y))
    · exact (projZ_psd y).PosSemidef_kronecker (projZ_psd false)
  cptp b b' := by
    cases b'
    · simp only [Bool.false_eq_true, ↓reduceIte]
      refine ⟨((projX_psd false).PosSemidef_kronecker (projZ_psd (xor b false))).add
          ((projX_psd true).PosSemidef_kronecker (projZ_psd (xor b true))), ?_⟩
      rw [traceRight_add, kronecker_traceRight, kronecker_traceRight,
        trace_projZ, trace_projZ, one_smul, one_smul, projX_sum]
    · simp only [↓reduceIte]
      refine ⟨((projZ_psd false).PosSemidef_kronecker (projZ_psd false)).add
          ((projZ_psd true).PosSemidef_kronecker (projZ_psd false)), ?_⟩
      rw [← Matrix.add_kronecker, projZ_sum, kronecker_traceRight, trace_projZ, one_smul]

def classicChannelAB : Matrix ProcSpace ProcSpace ℂ :=
  (1 / 4 : ℂ) • (pauli4 0 0 0 0 + pauli4 0 3 3 0)

theorem classicChannelAB_oneWayAB : OneWayAB classicChannelAB := by
  have hpsd : classicChannelAB.PosSemidef := by
    unfold classicChannelAB
    rw [pauli4_zero_eq_one]
    exact psd_smul_quarter (one_add_involution_psd (pauli4_herm 0 3 3 0) (pauli4_mul_self 0 3 3 0))
  have hcoef : ∀ μ₁ ν₁ μ₂ ν₂ : Fin 4,
      pauliCoeff4 classicChannelAB μ₁ ν₁ μ₂ ν₂ =
        (1 / 4 : ℂ) * ((if 0 = μ₁ ∧ 0 = ν₁ ∧ 0 = μ₂ ∧ 0 = ν₂ then 1 else 0) +
          (if 0 = μ₁ ∧ 3 = ν₁ ∧ 3 = μ₂ ∧ 0 = ν₂ then 1 else 0)) := by
    intro μ₁ ν₁ μ₂ ν₂
    unfold classicChannelAB
    rw [pauliCoeff4_smul, pauliCoeff4_add, pauliCoeff4_pauli4, pauliCoeff4_pauli4]
  have hproc : IsProcessMatrix classicChannelAB := by
    rw [isProcessMatrix_iff_pauli]
    refine ⟨hpsd, ?_, ?_, ?_, ?_⟩
    · rw [hcoef]; norm_num
    · intro μ₁ ν₁ hν₁; rw [hcoef]; simp [Ne.symm hν₁]
    · intro μ₂ ν₂ hν₂; rw [hcoef]; simp [Ne.symm hν₂]
    · intro μ₁ ν₁ μ₂ ν₂ _ hν₂; rw [hcoef]; simp [Ne.symm hν₂]
  refine ⟨hproc, fun μ₁ ν₁ μ₂ ν₂ hν₂ => ?_⟩
  rw [hcoef]
  simp [Ne.symm hν₂]

def classicChannelBA : Matrix ProcSpace ProcSpace ℂ :=
  (1 / 4 : ℂ) • (pauli4 0 0 0 0 + pauli4 3 0 0 3)

theorem classicChannelBA_oneWayBA : OneWayBA classicChannelBA := by
  have hpsd : classicChannelBA.PosSemidef := by
    unfold classicChannelBA
    rw [pauli4_zero_eq_one]
    exact psd_smul_quarter (one_add_involution_psd (pauli4_herm 3 0 0 3) (pauli4_mul_self 3 0 0 3))
  have hcoef : ∀ μ₁ ν₁ μ₂ ν₂ : Fin 4,
      pauliCoeff4 classicChannelBA μ₁ ν₁ μ₂ ν₂ =
        (1 / 4 : ℂ) * ((if 0 = μ₁ ∧ 0 = ν₁ ∧ 0 = μ₂ ∧ 0 = ν₂ then 1 else 0) +
          (if 3 = μ₁ ∧ 0 = ν₁ ∧ 0 = μ₂ ∧ 3 = ν₂ then 1 else 0)) := by
    intro μ₁ ν₁ μ₂ ν₂
    unfold classicChannelBA
    rw [pauliCoeff4_smul, pauliCoeff4_add, pauliCoeff4_pauli4, pauliCoeff4_pauli4]
  have hproc : IsProcessMatrix classicChannelBA := by
    rw [isProcessMatrix_iff_pauli]
    refine ⟨hpsd, ?_, ?_, ?_, ?_⟩
    · rw [hcoef]; norm_num
    · intro μ₁ ν₁ hν₁; rw [hcoef]; simp [Ne.symm hν₁]
    · intro μ₂ ν₂ hν₂; rw [hcoef]; simp [Ne.symm hν₂]
    · intro μ₁ ν₁ μ₂ ν₂ hν₁ _; rw [hcoef]; simp [Ne.symm hν₁]
  refine ⟨hproc, fun μ₁ ν₁ μ₂ ν₂ hν₁ => ?_⟩
  rw [hcoef]
  simp [Ne.symm hν₁]

theorem classicChannelAB_causallySeparable : CausallySeparable classicChannelAB := by
  refine ⟨1, classicChannelAB, classicChannelBA, by norm_num, le_rfl,
    classicChannelAB_oneWayAB, classicChannelBA_oneWayBA, ?_⟩
  simp

private theorem trace_pauli4_ocb_false (a b x y : Bool) :
    (pauli4 0 0 0 0 * (ocbAlice.op a x ⊗ₖ ocbBob.op b false y)).trace = 1 ∧
    (pauli4 0 3 3 0 * (ocbAlice.op a x ⊗ₖ ocbBob.op b false y)).trace = 0 ∧
    (pauli4 3 0 1 3 * (ocbAlice.op a x ⊗ₖ ocbBob.op b false y)).trace =
      ((sgn x * sgn b : ℝ) : ℂ) := by
  dsimp only [ocbAlice, ocbBob]
  simp only [Bool.false_eq_true, ↓reduceIte, pauli4, pauli2]
  refine ⟨?_, ?_, ?_⟩
  · rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
      pauli_zero_eq_one, Matrix.one_mul, Matrix.one_mul, Matrix.one_mul, Matrix.one_mul,
      Matrix.trace_kronecker, Matrix.trace_kronecker, Matrix.trace_kronecker,
      trace_projZ, trace_projZ, trace_projX, trace_projZ]
    ring
  · rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
      pauli_zero_eq_one, Matrix.one_mul, Matrix.one_mul,
      Matrix.trace_kronecker, Matrix.trace_kronecker, Matrix.trace_kronecker,
      trace_projZ, trace_pauliZ_projZ, trace_pauliZ_projX, trace_projZ]
    ring
  · rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
      pauli_zero_eq_one, Matrix.one_mul,
      Matrix.trace_kronecker, Matrix.trace_kronecker, Matrix.trace_kronecker,
      trace_pauliZ_projZ, trace_projZ, trace_pauliX_projX, trace_pauliZ_projZ,
      sgn_xor]
    push_cast
    have hy : (sgn y : ℂ) * (sgn y : ℂ) = 1 := by exact_mod_cast sgn_mul_self y
    linear_combination (sgn x : ℂ) * (sgn b : ℂ) * hy

private theorem trace_pauli4_ocb_true (a b x y : Bool) :
    (pauli4 0 0 0 0 * (ocbAlice.op a x ⊗ₖ ocbBob.op b true y)).trace = 1 ∧
    (pauli4 0 3 3 0 * (ocbAlice.op a x ⊗ₖ ocbBob.op b true y)).trace =
      ((sgn a * sgn y : ℝ) : ℂ) ∧
    (pauli4 3 0 1 3 * (ocbAlice.op a x ⊗ₖ ocbBob.op b true y)).trace = 0 := by
  dsimp only [ocbAlice, ocbBob]
  simp only [↓reduceIte, pauli4, pauli2]
  refine ⟨?_, ?_, ?_⟩
  · rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
      pauli_zero_eq_one, Matrix.one_mul, Matrix.one_mul, Matrix.one_mul, Matrix.one_mul,
      Matrix.trace_kronecker, Matrix.trace_kronecker, Matrix.trace_kronecker,
      trace_projZ, trace_projZ, trace_projZ, trace_projZ]
    ring
  · rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
      pauli_zero_eq_one, Matrix.one_mul, Matrix.one_mul,
      Matrix.trace_kronecker, Matrix.trace_kronecker, Matrix.trace_kronecker,
      trace_projZ, trace_pauliZ_projZ, trace_pauliZ_projZ, trace_projZ]
    push_cast
    ring
  · rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
      pauli_zero_eq_one, Matrix.one_mul,
      Matrix.trace_kronecker, Matrix.trace_kronecker, Matrix.trace_kronecker,
      trace_pauliZ_projZ, trace_projZ, trace_pauliX_projZ, trace_pauliZ_projZ]
    ring

theorem classicChannelAB_achieves_three_fourths :
    ocbSuccProb classicChannelAB ocbAlice ocbBob = 3 / 4 := by
  have hfalse : ∀ a b y : Bool, ocbProb classicChannelAB ocbAlice ocbBob a b false b y = 1 / 4 := by
    intro a b y
    unfold ocbProb classicChannelAB
    obtain ⟨h0, h1, _⟩ := trace_pauli4_ocb_false a b b y
    rw [Matrix.smul_mul, Matrix.add_mul, Matrix.trace_smul, Matrix.trace_add, smul_eq_mul,
      h0, h1]
    norm_num
  have htrue : ∀ a b x : Bool, ocbProb classicChannelAB ocbAlice ocbBob a b true x a = 1 / 2 := by
    intro a b x
    unfold ocbProb classicChannelAB
    obtain ⟨h0, h1, _⟩ := trace_pauli4_ocb_true a b x a
    rw [Matrix.smul_mul, Matrix.add_mul, Matrix.trace_smul, Matrix.trace_add, smul_eq_mul,
      h0, h1, sgn_mul_self]
    norm_num
  unfold ocbSuccProb
  simp_rw [hfalse, htrue]
  simp
  norm_num

def ocbInvSqrt2 : ℝ := (Real.sqrt 2)⁻¹

theorem ocbInvSqrt2_sq : ocbInvSqrt2 * ocbInvSqrt2 = 1 / 2 := by
  unfold ocbInvSqrt2
  rw [← mul_inv, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2), one_div]

def ocbM : Matrix ProcSpace ProcSpace ℂ :=
  (ocbInvSqrt2 : ℂ) • (pauli4 0 3 3 0 + pauli4 3 0 1 3)

theorem ocbM_herm : ocbMᴴ = ocbM := by
  unfold ocbM
  rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_add, Complex.star_def,
    Complex.conj_ofReal, pauli4_herm, pauli4_herm]

theorem ocbM_anticomm :
    pauli4 0 3 3 0 * pauli4 3 0 1 3 + pauli4 3 0 1 3 * pauli4 0 3 3 0 = 0 := by
  unfold pauli4 pauli2
  rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
    ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
  simp only [pauli_zero_eq_one, Matrix.one_mul, Matrix.mul_one, pauli_anticomm_zx]
  have hneg :
      (pauli 3 ⊗ₖ pauli 3) ⊗ₖ ((-(pauli 1 * pauli 3)) ⊗ₖ pauli 3) =
        -((pauli 3 ⊗ₖ pauli 3) ⊗ₖ ((pauli 1 * pauli 3) ⊗ₖ pauli 3)) := by
    ext ⟨⟨a, b⟩, ⟨c, d⟩⟩ ⟨⟨a', b'⟩, ⟨c', d'⟩⟩
    simp only [Matrix.kronecker_apply, Matrix.neg_apply]
    ring
  rw [hneg, neg_add_cancel]

theorem ocbM_sq : ocbM * ocbM = 1 := by
  unfold ocbM
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add,
    pauli4_mul_self, pauli4_mul_self]
  have hmid :
      (1 : Matrix ProcSpace ProcSpace ℂ) + pauli4 0 3 3 0 * pauli4 3 0 1 3 +
        (pauli4 3 0 1 3 * pauli4 0 3 3 0 + 1) = (2 : ℂ) • (1 : Matrix ProcSpace ProcSpace ℂ) := by
    calc (1 : Matrix ProcSpace ProcSpace ℂ) + pauli4 0 3 3 0 * pauli4 3 0 1 3 +
          (pauli4 3 0 1 3 * pauli4 0 3 3 0 + 1)
        = (1 + 1) + (pauli4 0 3 3 0 * pauli4 3 0 1 3 + pauli4 3 0 1 3 * pauli4 0 3 3 0) := by
          abel
      _ = (1 + 1 : Matrix ProcSpace ProcSpace ℂ) + 0 := by rw [ocbM_anticomm]
      _ = (2 : ℂ) • (1 : Matrix ProcSpace ProcSpace ℂ) := by
          rw [add_zero, two_smul]
  rw [hmid, smul_smul]
  have hsq : (ocbInvSqrt2 : ℂ) * (ocbInvSqrt2 : ℂ) * 2 = 1 := by
    have h := ocbInvSqrt2_sq
    have h2 : ocbInvSqrt2 * ocbInvSqrt2 * 2 = 1 := by linarith
    exact_mod_cast h2
  rw [hsq, one_smul]

def ocbProcess : Matrix ProcSpace ProcSpace ℂ :=
  (1 / 4 : ℂ) • (pauli4 0 0 0 0 + ocbM)

theorem ocbProcess_posSemidef : ocbProcess.PosSemidef := by
  unfold ocbProcess
  rw [pauli4_zero_eq_one]
  exact psd_smul_quarter (one_add_involution_psd ocbM_herm ocbM_sq)

theorem ocbProcess_pauliCoeff4 (μ₁ ν₁ μ₂ ν₂ : Fin 4) :
    pauliCoeff4 ocbProcess μ₁ ν₁ μ₂ ν₂ =
      (1 / 4 : ℂ) * ((if 0 = μ₁ ∧ 0 = ν₁ ∧ 0 = μ₂ ∧ 0 = ν₂ then 1 else 0) +
        (ocbInvSqrt2 : ℂ) * ((if 0 = μ₁ ∧ 3 = ν₁ ∧ 3 = μ₂ ∧ 0 = ν₂ then 1 else 0) +
          (if 3 = μ₁ ∧ 0 = ν₁ ∧ 1 = μ₂ ∧ 3 = ν₂ then 1 else 0))) := by
  unfold ocbProcess ocbM
  rw [pauliCoeff4_smul, pauliCoeff4_add, pauliCoeff4_smul, pauliCoeff4_add,
    pauliCoeff4_pauli4, pauliCoeff4_pauli4, pauliCoeff4_pauli4]

theorem ocbProcess_isProcessMatrix : IsProcessMatrix ocbProcess := by
  rw [isProcessMatrix_iff_pauli]
  refine ⟨ocbProcess_posSemidef, ?_, ?_, ?_, ?_⟩
  · rw [ocbProcess_pauliCoeff4]; simp
  · intro μ₁ ν₁ hν₁
    rw [ocbProcess_pauliCoeff4]
    simp [Ne.symm hν₁]
  · intro μ₂ ν₂ hν₂
    rw [ocbProcess_pauliCoeff4]
    simp [Ne.symm hν₂]
  · intro μ₁ ν₁ μ₂ ν₂ hν₁ hν₂
    rw [ocbProcess_pauliCoeff4]
    simp [Ne.symm hν₁, Ne.symm hν₂]

def ocbQuantumSuccess : ℝ :=
  (2 + Real.sqrt 2) / 4

theorem ocbQuantumSuccess_eq_half_add_invSqrt2 :
    ocbQuantumSuccess = (1 + ocbInvSqrt2) / 2 := by
  unfold ocbQuantumSuccess ocbInvSqrt2
  have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hpos : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  field_simp [hpos]
  nlinarith

theorem ocbQuantumSuccess_gt_three_fourths : (3 : ℝ) / 4 < ocbQuantumSuccess := by
  unfold ocbQuantumSuccess
  have hsqrt : (1 : ℝ) < Real.sqrt 2 := by
    have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    nlinarith [Real.sqrt_nonneg 2]
  linarith

theorem ocbProcess_succProb :
    ocbSuccProb ocbProcess ocbAlice ocbBob = ocbQuantumSuccess := by
  have hfalse : ∀ a b y : Bool,
      ocbProb ocbProcess ocbAlice ocbBob a b false b y = (1 + ocbInvSqrt2) / 4 := by
    intro a b y
    unfold ocbProb ocbProcess ocbM
    obtain ⟨h0, h1, h2⟩ := trace_pauli4_ocb_false a b b y
    rw [Matrix.smul_mul, Matrix.add_mul, Matrix.smul_mul, Matrix.add_mul,
      Matrix.trace_smul, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_add,
      smul_eq_mul, smul_eq_mul, h0, h1, h2, sgn_mul_self]
    simp only [zero_add, Complex.ofReal_one, mul_one, Complex.mul_re, Complex.add_re,
      Complex.one_re, Complex.ofReal_re]
    have h14 : ((1 / 4 : ℂ)).re = 1 / 4 := by norm_num
    have h14i : ((1 / 4 : ℂ)).im = 0 := by norm_num
    rw [h14, h14i]
    ring
  have htrue : ∀ a b x : Bool,
      ocbProb ocbProcess ocbAlice ocbBob a b true x a = (1 + ocbInvSqrt2) / 4 := by
    intro a b x
    unfold ocbProb ocbProcess ocbM
    obtain ⟨h0, h1, h2⟩ := trace_pauli4_ocb_true a b x a
    rw [Matrix.smul_mul, Matrix.add_mul, Matrix.smul_mul, Matrix.add_mul,
      Matrix.trace_smul, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_add,
      smul_eq_mul, smul_eq_mul, h0, h1, h2, sgn_mul_self]
    simp only [add_zero, Complex.ofReal_one, mul_one, Complex.mul_re, Complex.add_re,
      Complex.one_re, Complex.ofReal_re]
    have h14 : ((1 / 4 : ℂ)).re = 1 / 4 := by norm_num
    have h14i : ((1 / 4 : ℂ)).im = 0 := by norm_num
    rw [h14, h14i]
    ring
  unfold ocbSuccProb
  simp_rw [hfalse, htrue]
  rw [ocbQuantumSuccess_eq_half_add_invSqrt2]
  simp
  ring

theorem ocb_quantum_violation :
    (3 : ℝ) / 4 < ocbSuccProb ocbProcess ocbAlice ocbBob := by
  rw [ocbProcess_succProb]
  exact ocbQuantumSuccess_gt_three_fourths

theorem ocbProcess_not_causallySeparable : ¬ CausallySeparable ocbProcess := by
  intro hsep
  exact absurd (ocb_causal_inequality hsep ocbAlice ocbBob)
    (not_le.mpr ocb_quantum_violation)

theorem quantum_vs_classical_two_party_causal_order :
    (∀ (X A : Fin 2 → Type) (ω : ∀ j, (∀ i, A i) → X j),
      CausalOrderFromBits.AtMostOneOutcome ω →
      ¬ (CausalOrderFromBits.Influences ω 0 1 ∧ CausalOrderFromBits.Influences ω 1 0)) ∧
    (∀ W A B, CausallySeparable W → ocbSuccProb W A B ≤ 3 / 4) ∧
    (∃ W, CausallySeparable W ∧ ocbSuccProb W ocbAlice ocbBob = 3 / 4) ∧
    (IsProcessMatrix ocbProcess ∧ ¬ CausallySeparable ocbProcess ∧
      ocbSuccProb ocbProcess ocbAlice ocbBob = ocbQuantumSuccess ∧
      (3 : ℝ) / 4 < ocbSuccProb ocbProcess ocbAlice ocbBob) :=
  ⟨fun _ _ _ h => CausalOrderFromBits.two_events_ordered h,
    fun _ A B hsep => ocb_causal_inequality hsep A B,
    ⟨classicChannelAB, classicChannelAB_causallySeparable,
      classicChannelAB_achieves_three_fourths⟩,
    ⟨ocbProcess_isProcessMatrix, ocbProcess_not_causallySeparable,
      ocbProcess_succProb, ocb_quantum_violation⟩⟩

end QuantumWitness

assert_no_sorry isCPTPChoi_iff_exists_cptpMap
assert_pure_kernel isCPTPChoi_iff_exists_cptpMap
assert_no_sorry isProcessMatrix_iff_choi
assert_pure_kernel isProcessMatrix_iff_choi
assert_no_sorry isProcessMatrix_iff_pauli
assert_pure_kernel isProcessMatrix_iff_pauli
assert_no_sorry isProcessMatrix_trace
assert_pure_kernel isProcessMatrix_trace
assert_no_sorry oneWayAB_no_signaling_B_to_A
assert_pure_kernel oneWayAB_no_signaling_B_to_A
assert_no_sorry oneWayAB_iff_no_signaling
assert_pure_kernel oneWayAB_iff_no_signaling
assert_no_sorry oneWayBA_no_signaling_A_to_B
assert_pure_kernel oneWayBA_no_signaling_A_to_B
assert_no_sorry oneWayBA_iff_no_signaling
assert_pure_kernel oneWayBA_iff_no_signaling
assert_no_sorry causallySeparable_isProcessMatrix
assert_pure_kernel causallySeparable_isProcessMatrix
assert_no_sorry ocbProb_nonneg
assert_pure_kernel ocbProb_nonneg
assert_no_sorry ocbProb_sum_eq_one
assert_pure_kernel ocbProb_sum_eq_one
assert_no_sorry ocbSuccProb_oneWayAB_le
assert_pure_kernel ocbSuccProb_oneWayAB_le
assert_no_sorry ocbSuccProb_oneWayBA_le
assert_pure_kernel ocbSuccProb_oneWayBA_le
assert_no_sorry ocb_causal_inequality
assert_pure_kernel ocb_causal_inequality
assert_no_sorry classicChannelAB_oneWayAB
assert_pure_kernel classicChannelAB_oneWayAB
assert_no_sorry classicChannelAB_causallySeparable
assert_pure_kernel classicChannelAB_causallySeparable
assert_no_sorry classicChannelAB_achieves_three_fourths
assert_pure_kernel classicChannelAB_achieves_three_fourths
assert_no_sorry ocbProcess_posSemidef
assert_pure_kernel ocbProcess_posSemidef
assert_no_sorry ocbProcess_isProcessMatrix
assert_pure_kernel ocbProcess_isProcessMatrix
assert_no_sorry ocbQuantumSuccess_gt_three_fourths
assert_pure_kernel ocbQuantumSuccess_gt_three_fourths
assert_no_sorry ocbProcess_succProb
assert_pure_kernel ocbProcess_succProb
assert_no_sorry ocb_quantum_violation
assert_pure_kernel ocb_quantum_violation
assert_no_sorry ocbProcess_not_causallySeparable
assert_pure_kernel ocbProcess_not_causallySeparable
assert_no_sorry quantum_vs_classical_two_party_causal_order
assert_pure_kernel quantum_vs_classical_two_party_causal_order

end PhysProof.Pregeometry.QuantumCausalOrder
