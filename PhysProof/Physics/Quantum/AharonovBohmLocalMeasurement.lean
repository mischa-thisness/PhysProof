import PhysProof.Physics.Quantum.AharonovBohmPhaseChannel

/-! Local projective implementation of a paired path-record readout — The local instruments are constructed from explicit Kraus matrices. -/

namespace PhysProof.AharonovBohmLocalMeasurement
noncomputable section
open Matrix ComplexConjugate
open scoped BigOperators ComplexOrder RealInnerProductSpace Kronecker

abbrev Qubit := Fin 2
abbrev Pair := Qubit × Qubit

def zProjector (a : Qubit) : Matrix Qubit Qubit ℂ :=
  Matrix.diagonal (fun i => if i = a then 1 else 0)

def signX (a i : Qubit) : ℂ := if a = 0 ∨ i = 0 then 1 else -1

def xProjector (a : Qubit) : Matrix Qubit Qubit ℂ :=
  fun i j => signX a i * signX a j / 2

theorem z_adjoint (a : Qubit) : (zProjector a)ᴴ = zProjector a := by
  ext i j
  fin_cases a <;> fin_cases i <;> fin_cases j <;>
    norm_num [zProjector, Matrix.conjTranspose_apply, Matrix.diagonal_apply]

theorem x_adjoint (a : Qubit) : (xProjector a)ᴴ = xProjector a := by
  ext i j
  fin_cases a <;> fin_cases i <;> fin_cases j <;>
    norm_num [xProjector, signX, Matrix.conjTranspose_apply]

theorem z_square (a : Qubit) : zProjector a * zProjector a = zProjector a := by
  ext i j
  fin_cases a <;> fin_cases i <;> fin_cases j <;>
    norm_num [zProjector, Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal_apply]

theorem x_square (a : Qubit) : xProjector a * xProjector a = xProjector a := by
  ext i j
  fin_cases a <;> fin_cases i <;> fin_cases j <;>
    norm_num [xProjector, signX, Matrix.mul_apply, Fin.sum_univ_two]

def pathK (a : Qubit) : Matrix Pair Pair ℂ := zProjector a ⊗ₖ 1
def recordK (b : Qubit) : Matrix Pair Pair ℂ := 1 ⊗ₖ xProjector b
def jointK (o : Pair) : Matrix Pair Pair ℂ := zProjector o.1 ⊗ₖ xProjector o.2

theorem local_products (a b : Qubit) :
    recordK b * pathK a = jointK (a,b) ∧ pathK a * recordK b = jointK (a,b) := by
  constructor <;>
    simp [recordK, pathK, jointK, ← Matrix.mul_kronecker_mul]

theorem joint_square (o : Pair) : (jointK o)ᴴ * jointK o = jointK o := by
  simp [jointK, Matrix.conjTranspose_kronecker, z_adjoint, x_adjoint,
    ← Matrix.mul_kronecker_mul, z_square, x_square]

theorem path_complete : ∑ a, (pathK a)ᴴ * pathK a = 1 := by
  ext ⟨i,j⟩ ⟨k,l⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    norm_num [pathK, Matrix.conjTranspose_kronecker, z_adjoint,
      ← Matrix.mul_kronecker_mul, z_square, Fin.sum_univ_two,
      Matrix.kronecker_apply, zProjector, Matrix.diagonal_apply, Matrix.one_apply]

theorem record_complete : ∑ b, (recordK b)ᴴ * recordK b = 1 := by
  ext ⟨i,j⟩ ⟨k,l⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    norm_num [recordK, Matrix.conjTranspose_kronecker, x_adjoint,
      ← Matrix.mul_kronecker_mul, x_square, Fin.sum_univ_two,
      Matrix.kronecker_apply, xProjector, signX, Matrix.one_apply]

theorem joint_complete : ∑ o, (jointK o)ᴴ * jointK o = 1 := by
  simp_rw [joint_square]
  ext ⟨i,j⟩ ⟨k,l⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    norm_num [jointK, Fintype.sum_prod_type, Fin.sum_univ_two,
      Matrix.kronecker_apply, zProjector, xProjector, signX,
      Matrix.diagonal_apply, Matrix.one_apply]

def pathChannel : CPTPMap Pair Pair := CPTPMap.of_kraus_CPTPMap pathK path_complete
def recordChannel : CPTPMap Pair Pair := CPTPMap.of_kraus_CPTPMap recordK record_complete
def jointChannel : CPTPMap Pair Pair := CPTPMap.of_kraus_CPTPMap jointK joint_complete

def branch (K X : Matrix Pair Pair ℂ) : Matrix Pair Pair ℂ := K * X * Kᴴ

theorem branch_positive (K : Matrix Pair Pair ℂ) (ρ : MState Pair) :
    (branch K ρ.M.mat).PosSemidef := ρ.psd.mul_mul_conjTranspose_same K

def pathThenRecord (o : Pair) (X : Matrix Pair Pair ℂ) :=
  branch (recordK o.2) (branch (pathK o.1) X)

def recordThenPath (o : Pair) (X : Matrix Pair Pair ℂ) :=
  branch (pathK o.1) (branch (recordK o.2) X)

lemma branch_compose (A B X : Matrix Pair Pair ℂ) :
    branch A (branch B X) = branch (A * B) X := by
  simp [branch, Matrix.conjTranspose_mul, Matrix.mul_assoc]

theorem sequential_branches (o : Pair) (X : Matrix Pair Pair ℂ) :
    pathThenRecord o X = branch (jointK o) X ∧
    recordThenPath o X = branch (jointK o) X := by
  constructor
  · rw [pathThenRecord, branch_compose, (local_products o.1 o.2).1]
  · rw [recordThenPath, branch_compose, (local_products o.1 o.2).2]

def localReadout : POVM Pair Pair where
  mats o := ⟨(jointK o)ᴴ * jointK o,
    (Matrix.posSemidef_conjTranspose_mul_self _).1⟩
  nonneg o := HermitianMat.zero_le_iff.mpr (Matrix.posSemidef_conjTranspose_mul_self _)
  normalized := by
    apply HermitianMat.ext
    exact (HermitianMat.mat_finset_sum
      (fun o : Pair => (⟨(jointK o)ᴴ * jointK o,
        (Matrix.posSemidef_conjTranspose_mul_self _).1⟩ : HermitianMat Pair ℂ))
      Finset.univ).trans joint_complete

theorem sequential_probability (o : Pair) (ρ : MState Pair) :
    (Matrix.trace (pathThenRecord o ρ.M.mat)).re = (localReadout.measure ρ o : ℝ) := by
  rw [(sequential_branches o ρ.M.mat).1]
  change (Matrix.trace (jointK o * ρ.M.mat * (jointK o)ᴴ)).re =
    ⟪localReadout.mats o, ρ.M⟫
  rw [HermitianMat.inner_eq_re_trace]
  exact congrArg Complex.re (Matrix.trace_mul_cycle (jointK o) ρ.M.mat (jointK o)ᴴ)

def agreement (D : ProbDistribution Pair) : ProbDistribution Qubit :=
  ProbDistribution.mk'
    (fun b => if b = 0 then (D (0,0) : ℝ) + D (1,1) else (D (0,1) : ℝ) + D (1,0))
    (by intro b; split_ifs <;> exact add_nonneg Prob.zero_le_coe Prob.zero_le_coe)
    (by
      have h := D.normalized
      simp only [Fintype.sum_prod_type, Fin.sum_univ_two] at h
      norm_num [Fin.sum_univ_two]
      linarith)

def fiveCopies (D : ProbDistribution Qubit) :
    ProbDistribution (((Qubit × Qubit) × (Qubit × Qubit)) × Qubit) :=
  ((D.prod D).prod (D.prod D)).prod D

theorem five_agreements (D : ProbDistribution Qubit) :
    (fiveCopies D (((0,0),(0,0)),0) : ℝ) = (D 0 : ℝ)^5 := by
  simp only [fiveCopies, ProbDistribution.prod_def, Prob.coe_mul]
  ring

assert_pure_kernel local_products
assert_pure_kernel path_complete
assert_pure_kernel record_complete
assert_pure_kernel joint_complete
assert_pure_kernel pathChannel
assert_pure_kernel recordChannel
assert_pure_kernel jointChannel
assert_pure_kernel branch_positive
assert_pure_kernel sequential_branches
assert_pure_kernel localReadout
assert_pure_kernel sequential_probability
assert_pure_kernel agreement
assert_pure_kernel fiveCopies
assert_pure_kernel five_agreements
end
end PhysProof.AharonovBohmLocalMeasurement
