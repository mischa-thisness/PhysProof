import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.Matrix.Trace
import PhysProof.Analysis.ModularTheory.ModularCovariance
import PhysProof.Util.AssertPureKernel

/-! Modular Data of a Finite Matrix State — Builds the Tomita-Takesaki data of the state A ↦ Tr(A diag w) on n × n matrices, w positive with sum 1; also J M J = M' for any StandardModularData. -/

namespace PhysProof.Analysis.ModularTheory.FiniteGNSBridge

open Filter Topology Set
open PhysProof.ModularTheory.BoundedRecovery
open scoped BigOperators Matrix ComplexConjugate

noncomputable section

universe u

theorem jConjugate_image_eq_commutant {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (S : StandardModularData H) :
    S.jConjugate '' (S.M : Set (H →L[ℂ] H)) = (S.M.commutant : Set (H →L[ℂ] H)) := by
  apply Set.Subset.antisymm
  · rintro _ ⟨a, ha, rfl⟩
    exact S.jConjugate_mem_commutant a ha
  · intro b hb
    exact ⟨S.jConjugate b, S.jConjugate_mem b hb, S.jConjugate_involutive b⟩

section Diagonal

variable {n : Type u} [DecidableEq n]

def diagRpow (w : n → ℝ) (s : ℝ) : Matrix n n ℂ :=
  Matrix.diagonal (fun i => ((w i ^ s : ℝ) : ℂ))

theorem diagRpow_zero (w : n → ℝ) : diagRpow w 0 = 1 := by
  simp [diagRpow]

theorem diagRpow_one (w : n → ℝ) : diagRpow w 1 = Matrix.diagonal (fun i => (w i : ℂ)) := by
  simp [diagRpow]

theorem diagRpow_conjTranspose (w : n → ℝ) (s : ℝ) : (diagRpow w s)ᴴ = diagRpow w s := by
  unfold diagRpow
  rw [Matrix.diagonal_conjTranspose]
  congr 1

end Diagonal

section Space

variable {n : Type u} [Fintype n]

abbrev HS (n : Type u) [Fintype n] := EuclideanSpace ℂ (n × n)

def ofMat (A : Matrix n n ℂ) : HS n :=
  (WithLp.equiv 2 (n × n → ℂ)).symm (fun p => A p.1 p.2)

def toMat (v : HS n) : Matrix n n ℂ :=
  fun i j => v (i, j)

theorem toMat_ofMat (A : Matrix n n ℂ) : toMat (ofMat A) = A := rfl

theorem ofMat_toMat (v : HS n) : ofMat (toMat v) = v := rfl

def leftMulOp (A : Matrix n n ℂ) : HS n →L[ℂ] HS n :=
  ({ toFun := fun v => ofMat (A * toMat v)
     map_add' := fun u v => by
       ext ⟨i, j⟩
       change (A * (toMat u + toMat v)) i j = (A * toMat u) i j + (A * toMat v) i j
       rw [Matrix.mul_add, Matrix.add_apply]
     map_smul' := fun c v => by
       ext ⟨i, j⟩
       change (A * (c • toMat v)) i j = c * (A * toMat v) i j
       rw [Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul] } :
    HS n →ₗ[ℂ] HS n).toContinuousLinearMap

def rightMulOp (B : Matrix n n ℂ) : HS n →L[ℂ] HS n :=
  ({ toFun := fun v => ofMat (toMat v * B)
     map_add' := fun u v => by
       ext ⟨i, j⟩
       change ((toMat u + toMat v) * B) i j = (toMat u * B) i j + (toMat v * B) i j
       rw [Matrix.add_mul, Matrix.add_apply]
     map_smul' := fun c v => by
       ext ⟨i, j⟩
       change ((c • toMat v) * B) i j = c * (toMat v * B) i j
       rw [Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul] } :
    HS n →ₗ[ℂ] HS n).toContinuousLinearMap

theorem leftMulOp_apply (A : Matrix n n ℂ) (v : HS n) :
    leftMulOp A v = ofMat (A * toMat v) := rfl

theorem rightMulOp_apply (B : Matrix n n ℂ) (v : HS n) :
    rightMulOp B v = ofMat (toMat v * B) := rfl

theorem inner_ofMat (A B : Matrix n n ℂ) : inner ℂ (ofMat A) (ofMat B) = (Aᴴ * B).trace := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  exact mul_comm _ _

theorem leftMulOp_star (A : Matrix n n ℂ) : star (leftMulOp A) = leftMulOp Aᴴ := by
  refine ((ContinuousLinearMap.eq_adjoint_iff _ _).mpr fun u v => ?_).symm
  change inner ℂ (ofMat (Aᴴ * toMat u)) (ofMat (toMat v)) =
    inner ℂ (ofMat (toMat u)) (ofMat (A * toMat v))
  rw [inner_ofMat, inner_ofMat, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    Matrix.mul_assoc]

theorem rightMulOp_star (B : Matrix n n ℂ) : star (rightMulOp B) = rightMulOp Bᴴ := by
  refine ((ContinuousLinearMap.eq_adjoint_iff _ _).mpr fun u v => ?_).symm
  change inner ℂ (ofMat (toMat u * Bᴴ)) (ofMat (toMat v)) =
    inner ℂ (ofMat (toMat u)) (ofMat (toMat v * B))
  rw [inner_ofMat, inner_ofMat, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc]

theorem leftMulOp_comm_rightMulOp (A B : Matrix n n ℂ) :
    leftMulOp A * rightMulOp B = rightMulOp B * leftMulOp A := by
  ext v ⟨i, j⟩
  change (A * (toMat v * B)) i j = ((A * toMat v) * B) i j
  rw [Matrix.mul_assoc]

def hsDiagOp (lam : n × n → ℂ) : HS n →L[ℂ] HS n :=
  ({ toFun := fun v => (WithLp.equiv 2 (n × n → ℂ)).symm (fun p => lam p * v p)
     map_add' := fun u v => by
       ext p
       exact mul_add (lam p) (u p) (v p)
     map_smul' := fun c v => by
       ext p
       exact mul_left_comm (lam p) c (v p) } : HS n →ₗ[ℂ] HS n).toContinuousLinearMap

theorem hsDiagOp_apply (lam : n × n → ℂ) (v : HS n) (p : n × n) :
    hsDiagOp lam v p = lam p * v p := rfl

theorem hsDiagOp_star (lam : n × n → ℂ) :
    star (hsDiagOp lam) = hsDiagOp (fun p => star (lam p)) := by
  refine ((ContinuousLinearMap.eq_adjoint_iff _ _).mpr fun u v => ?_).symm
  simp only [PiLp.inner_apply, RCLike.inner_apply, hsDiagOp_apply, map_mul,
    Complex.star_def, Complex.conj_conj]
  exact Finset.sum_congr rfl fun p _ => by ring

def cutoffBCF (R : ℝ) : BoundedContinuousFunction ℝ ℂ :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun u : ℝ => ((max 0 (min 1 (R + 1 - |u|)) : ℝ) : ℂ)) (by fun_prop) 1 (fun u => by
      rw [Complex.norm_real, Real.norm_of_nonneg (le_max_left _ _)]
      exact max_le zero_le_one (min_le_left _ _))

theorem cutoffBCF_apply (R u : ℝ) :
    cutoffBCF R u = ((max 0 (min 1 (R + 1 - |u|)) : ℝ) : ℂ) := rfl

theorem cutoffBCF_hasCompactSupport (R : ℝ) : HasCompactSupport (cutoffBCF R : ℝ → ℂ) := by
  refine HasCompactSupport.intro (isCompact_Icc (a := -(R + 1)) (b := R + 1)) fun u hu => ?_
  have hgt : R + 1 < |u| := not_le.mp fun h => hu (abs_le.mp h)
  rw [cutoffBCF_apply, max_eq_left ((min_le_right _ _).trans (by linarith)), Complex.ofReal_zero]

theorem cutoffBCF_eq_one_of_abs_le {R u : ℝ} (h : |u| ≤ R) : cutoffBCF R u = 1 := by
  rw [cutoffBCF_apply, min_eq_left (by linarith), max_eq_right zero_le_one, Complex.ofReal_one]

def logRatio (w : n → ℝ) (p : n × n) : ℝ :=
  Real.log (w p.1) - Real.log (w p.2)

theorem exists_abs_logRatio_le {m : Type u} [Finite m] (w : m → ℝ) :
    ∃ R : ℝ, ∀ p, |logRatio w p| ≤ R := by
  obtain ⟨R, hR⟩ := (Set.finite_range fun p => |logRatio w p|).bddAbove
  exact ⟨R, fun p => hR ⟨p, rfl⟩⟩

def finiteSpectralCalculus (w : n → ℝ) : RealSpectralCalculus (HS n) where
  calculus :=
    { toFun := fun f => hsDiagOp (fun p => f (logRatio w p))
      map_one' := by
        ext v p
        simp [hsDiagOp_apply]
      map_mul' := fun f g => by
        ext v p
        simp [hsDiagOp_apply, mul_assoc]
      map_zero' := by
        ext v p
        simp [hsDiagOp_apply]
      map_add' := fun f g => by
        ext v p
        simp [hsDiagOp_apply, add_mul]
      commutes' := fun c => by
        ext v p
        simp [hsDiagOp_apply, Algebra.algebraMap_eq_smul_one]
      map_star' := fun f => by
        rw [hsDiagOp_star]
        ext v p
        simp [hsDiagOp_apply] }
  nondegenerate := by
    obtain ⟨R, hR⟩ := exists_abs_logRatio_le w
    refine dense_univ.mono fun h _ => ⟨cutoffBCF R, cutoffBCF_hasCompactSupport R, h, ?_⟩
    ext p
    change cutoffBCF R (logRatio w p) * h p = h p
    rw [cutoffBCF_eq_one_of_abs_le (hR p), one_mul]

def hsConjEquiv (n : Type u) [Fintype n] : HS n ≃ₗᵢ⋆[ℂ] HS n where
  toFun v := (WithLp.equiv 2 (n × n → ℂ)).symm (fun p => star (v (p.2, p.1)))
  invFun v := (WithLp.equiv 2 (n × n → ℂ)).symm (fun p => star (v (p.2, p.1)))
  left_inv v := by
    ext ⟨i, j⟩
    exact star_star _
  right_inv v := by
    ext ⟨i, j⟩
    exact star_star _
  map_add' u v := by
    ext ⟨i, j⟩
    exact star_add _ _
  map_smul' c v := by
    ext ⟨i, j⟩
    exact star_mul' c (v (j, i))
  norm_map' v := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    congr 1
    simp only [Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    change ‖star (v (i, j))‖ ^ 2 = ‖v (i, j)‖ ^ 2
    rw [norm_star]

theorem hsConjEquiv_ofMat (A : Matrix n n ℂ) : hsConjEquiv n (ofMat A) = ofMat Aᴴ := rfl

def halfOp (w : n → ℝ) : HS n →L[ℂ] HS n :=
  hsDiagOp (fun p => ((Real.exp (logRatio w p / 2) : ℝ) : ℂ))

theorem halfGraph_eq (w : n → ℝ) :
    (finiteSpectralCalculus w).halfGraph = {p : HS n × HS n | p.2 = halfOp w p.1} := by
  ext ⟨u, v⟩
  have hev : ∀ᶠ m : ℕ in atTop,
      (finiteSpectralCalculus w).calculus (halfExponentialCutoff m) u = halfOp w u := by
    obtain ⟨R, hR⟩ := exists_abs_logRatio_le w
    obtain ⟨N, hN⟩ := exists_nat_ge R
    filter_upwards [Filter.eventually_ge_atTop N] with m hm
    ext p
    change (Real.exp (min (m : ℝ) (logRatio w p) / 2) : ℂ) * u p =
      ((Real.exp (logRatio w p / 2) : ℝ) : ℂ) * u p
    have hNm : (N : ℝ) ≤ m := by exact_mod_cast hm
    rw [min_eq_right (((le_abs_self _).trans (hR p)).trans (hN.trans hNm))]
  constructor
  · intro ht
    exact tendsto_nhds_unique (Tendsto.congr' hev ht) tendsto_const_nhds
  · intro hv
    change v = halfOp w u at hv
    subst hv
    exact tendsto_const_nhds.congr' (hev.mono fun _ h => h.symm)

end Space

section Data

variable {n : Type u} [Fintype n] [DecidableEq n]

theorem diagRpow_mul_diagRpow {w : n → ℝ} (hw : ∀ i, 0 < w i) (s t : ℝ) :
    diagRpow w s * diagRpow w t = diagRpow w (s + t) := by
  unfold diagRpow
  rw [Matrix.diagonal_mul_diagonal]
  congr 1
  funext i
  rw [← Complex.ofReal_mul, ← Real.rpow_add (hw i)]

def modularFlow (w : n → ℝ) (t : ℝ) (A : Matrix n n ℂ) : Matrix n n ℂ :=
  Matrix.of fun i j =>
    Complex.exp (((t * (Real.log (w i) - Real.log (w j)) : ℝ) : ℂ) * Complex.I) * A i j

def modularOpPow (w : n → ℝ) (s : ℝ) (A : Matrix n n ℂ) : Matrix n n ℂ :=
  diagRpow w s * A * diagRpow w (-s)

def modularConj (w : n → ℝ) (A : Matrix n n ℂ) : Matrix n n ℂ :=
  diagRpow w (1 / 2) * Aᴴ * diagRpow w (-(1 / 2))

theorem modularConj_involutive {w : n → ℝ} (hw : ∀ i, 0 < w i) :
    Function.Involutive (modularConj w) := by
  intro A
  unfold modularConj
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    diagRpow_conjTranspose, diagRpow_conjTranspose]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (diagRpow w (1 / 2)) (diagRpow w (-(1 / 2))),
    diagRpow_mul_diagRpow hw, add_neg_cancel, diagRpow_zero, Matrix.one_mul, Matrix.mul_one]

theorem tomita_polar_factorization {w : n → ℝ} (hw : ∀ i, 0 < w i) (A : Matrix n n ℂ) :
    modularConj w (modularOpPow w (1 / 2) A) = Aᴴ := by
  unfold modularConj modularOpPow
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    diagRpow_conjTranspose, diagRpow_conjTranspose]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (diagRpow w (1 / 2)) (diagRpow w (-(1 / 2))),
    diagRpow_mul_diagRpow hw, add_neg_cancel, diagRpow_zero, Matrix.one_mul, Matrix.mul_one]

theorem kms_trace_identity {w : n → ℝ} (hw : ∀ i, 0 < w i) (A B : Matrix n n ℂ) :
    (A * B * Matrix.diagonal (fun i => (w i : ℂ))).trace =
      (B * modularOpPow w 1 A * Matrix.diagonal (fun i => (w i : ℂ))).trace := by
  rw [← diagRpow_one, modularOpPow, Matrix.mul_assoc A, Matrix.trace_mul_comm A]
  simp only [Matrix.mul_assoc]
  rw [diagRpow_mul_diagRpow hw, neg_add_cancel, diagRpow_zero, Matrix.mul_one]

def leftMulVN (n : Type u) [Fintype n] [DecidableEq n] : VonNeumannAlgebra (HS n) where
  carrier := Set.centralizer (Set.range rightMulOp)
  mul_mem' {a b} ha hb x hx := by
    rw [← mul_assoc, ha x hx, mul_assoc, hb x hx, ← mul_assoc]
  one_mem' x _ := by simp
  add_mem' {a b} ha hb x hx := by
    rw [mul_add, add_mul, ha x hx, hb x hx]
  zero_mem' x _ := by simp
  algebraMap_mem' c x _ := by
    ext v
    simp [Algebra.algebraMap_eq_smul_one]
  star_mem' {a} ha x hx := by
    rcases hx with ⟨B, rfl⟩
    have hstar : rightMulOp Bᴴ * a = a * rightMulOp Bᴴ := ha (rightMulOp Bᴴ) ⟨Bᴴ, rfl⟩
    have hconj := congrArg star hstar
    simp only [star_mul, rightMulOp_star, Matrix.conjTranspose_conjTranspose] at hconj
    exact hconj.symm
  centralizer_centralizer' := by
    apply Set.Subset.antisymm
    · intro a ha b hb
      exact ha b (Set.subset_centralizer_centralizer hb)
    · exact Set.subset_centralizer_centralizer

theorem mem_leftMulVN_iff (T : HS n →L[ℂ] HS n) :
    T ∈ leftMulVN n ↔ ∃ A : Matrix n n ℂ, T = leftMulOp A := by
  constructor
  · intro hT
    refine ⟨toMat (T (ofMat 1)), ContinuousLinearMap.ext fun v => ?_⟩
    have hcomm : rightMulOp (toMat v) * T = T * rightMulOp (toMat v) := hT _ ⟨toMat v, rfl⟩
    have happ := congrArg (fun f : HS n →L[ℂ] HS n => f (ofMat 1)) hcomm
    change rightMulOp (toMat v) (T (ofMat 1)) = T (ofMat (1 * toMat v)) at happ
    rw [Matrix.one_mul, ofMat_toMat] at happ
    exact happ.symm
  · rintro ⟨A, rfl⟩ x ⟨B, rfl⟩
    exact (leftMulOp_comm_rightMulOp A B).symm

theorem mem_leftMulVN_commutant_iff (T : HS n →L[ℂ] HS n) :
    T ∈ (leftMulVN n).commutant ↔ ∃ B : Matrix n n ℂ, T = rightMulOp B := by
  rw [VonNeumannAlgebra.mem_commutant_iff]
  constructor
  · intro hT
    refine ⟨toMat (T (ofMat 1)), ContinuousLinearMap.ext fun v => ?_⟩
    have hcomm := hT (leftMulOp (toMat v)) ((mem_leftMulVN_iff _).mpr ⟨_, rfl⟩)
    have happ := congrArg (fun f : HS n →L[ℂ] HS n => f (ofMat 1)) hcomm
    change leftMulOp (toMat v) (T (ofMat 1)) = T (ofMat (toMat v * 1)) at happ
    rw [Matrix.mul_one, ofMat_toMat] at happ
    exact happ.symm
  · rintro ⟨B, rfl⟩ a ha
    obtain ⟨A, rfl⟩ := (mem_leftMulVN_iff a).mp ha
    exact leftMulOp_comm_rightMulOp A B

theorem halfOp_ofMat {w : n → ℝ} (hw : ∀ i, 0 < w i) (A : Matrix n n ℂ) :
    halfOp w (ofMat A) = ofMat (modularOpPow w (1 / 2) A) := by
  ext ⟨i, j⟩
  change ((Real.exp (logRatio w (i, j) / 2) : ℝ) : ℂ) * A i j =
    (diagRpow w (1 / 2) * A * diagRpow w (-(1 / 2))) i j
  have hexp : Real.exp (logRatio w (i, j) / 2) = w i ^ (1 / 2 : ℝ) * w j ^ (-(1 / 2) : ℝ) := by
    rw [Real.rpow_def_of_pos (hw i), Real.rpow_def_of_pos (hw j), ← Real.exp_add]
    congr 1
    unfold logRatio
    ring
  rw [diagRpow, diagRpow, Matrix.mul_diagonal, Matrix.diagonal_mul, hexp]
  push_cast
  ring

theorem diagRpow_half_mul_self {w : n → ℝ} (hw : ∀ i, 0 < w i) :
    diagRpow w (1 / 2) * diagRpow w (1 / 2) = Matrix.diagonal (fun i => (w i : ℂ)) := by
  rw [diagRpow_mul_diagRpow hw, add_halves, diagRpow_one]

theorem mul_half_mul_neg_half {w : n → ℝ} (hw : ∀ i, 0 < w i) (A : Matrix n n ℂ) :
    A * diagRpow w (1 / 2) * diagRpow w (-(1 / 2)) = A := by
  rw [Matrix.mul_assoc, diagRpow_mul_diagRpow hw, add_neg_cancel, diagRpow_zero, Matrix.mul_one]

theorem mul_neg_half_mul_half {w : n → ℝ} (hw : ∀ i, 0 < w i) (A : Matrix n n ℂ) :
    A * diagRpow w (-(1 / 2)) * diagRpow w (1 / 2) = A := by
  rw [Matrix.mul_assoc, diagRpow_mul_diagRpow hw, neg_add_cancel, diagRpow_zero, Matrix.mul_one]

theorem hsConjEquiv_halfOp_leftMulOp {w : n → ℝ} (hw : ∀ i, 0 < w i) (A : Matrix n n ℂ) :
    hsConjEquiv n (halfOp w (leftMulOp A (ofMat (diagRpow w (1 / 2))))) =
      leftMulOp Aᴴ (ofMat (diagRpow w (1 / 2))) := by
  rw [leftMulOp_apply, toMat_ofMat, halfOp_ofMat hw, hsConjEquiv_ofMat, leftMulOp_apply,
    toMat_ofMat, modularOpPow, ← Matrix.mul_assoc, mul_half_mul_neg_half hw,
    Matrix.conjTranspose_mul, diagRpow_conjTranspose]

def finiteModularData (w : n → ℝ) (hw : ∀ i, 0 < w i) (hsum : ∑ i, w i = 1) :
    StandardModularData (HS n) where
  M := leftMulVN n
  xi := ofMat (diagRpow w (1 / 2))
  norm_xi := by
    have h : inner ℂ (ofMat (diagRpow w (1 / 2))) (ofMat (diagRpow w (1 / 2))) = (1 : ℂ) := by
      rw [inner_ofMat, diagRpow_conjTranspose, diagRpow_half_mul_self hw, Matrix.trace_diagonal]
      exact_mod_cast hsum
    have h2 : ‖ofMat (diagRpow w (1 / 2))‖ ^ 2 = 1 := by
      rw [norm_sq_eq_re_inner (𝕜 := ℂ), h, RCLike.one_re]
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp h2
  cyclic := by
    refine dense_univ.mono fun h _ =>
      ⟨leftMulOp (toMat h * diagRpow w (-(1 / 2))), (mem_leftMulVN_iff _).mpr ⟨_, rfl⟩, ?_⟩
    rw [leftMulOp_apply, toMat_ofMat, mul_neg_half_mul_half hw, ofMat_toMat]
  separating := by
    intro a ha hzero
    obtain ⟨A, rfl⟩ := (mem_leftMulVN_iff a).mp ha
    have hm : A * diagRpow w (1 / 2) = 0 := congrArg toMat hzero
    have hA : A = 0 := by rw [← mul_half_mul_neg_half hw A, hm, Matrix.zero_mul]
    subst hA
    ext v ⟨i, j⟩
    simp [leftMulOp_apply, ofMat]
  D := finiteSpectralCalculus w
  J := hsConjEquiv n
  conjugation := (hsConjEquiv n).left_inv
  tomita_graph := by
    have hgraph : {p : HS n × HS n | ∃ q : HS n,
        (p.1, q) ∈ (finiteSpectralCalculus w).halfGraph ∧ p.2 = hsConjEquiv n q} =
        {p : HS n × HS n | p.2 = hsConjEquiv n (halfOp w p.1)} := by
      ext ⟨u, v⟩
      rw [halfGraph_eq]
      simp
    have hcore : {p : HS n × HS n | ∃ a : HS n →L[ℂ] HS n, a ∈ leftMulVN n ∧
        p = (a (ofMat (diagRpow w (1 / 2))), (star a) (ofMat (diagRpow w (1 / 2))))} =
        {p : HS n × HS n | p.2 = hsConjEquiv n (halfOp w p.1)} := by
      ext ⟨u, v⟩
      constructor
      · rintro ⟨a, ha, hp⟩
        obtain ⟨A, rfl⟩ := (mem_leftMulVN_iff a).mp ha
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp
        rw [leftMulOp_star]
        exact (hsConjEquiv_halfOp_leftMulOp hw A).symm
      · intro hv
        change v = hsConjEquiv n (halfOp w u) at hv
        have hu : leftMulOp (toMat u * diagRpow w (-(1 / 2))) (ofMat (diagRpow w (1 / 2))) = u := by
          rw [leftMulOp_apply, toMat_ofMat, mul_neg_half_mul_half hw, ofMat_toMat]
        refine ⟨_, (mem_leftMulVN_iff _).mpr ⟨toMat u * diagRpow w (-(1 / 2)), rfl⟩, ?_⟩
        rw [leftMulOp_star, ← hsConjEquiv_halfOp_leftMulOp hw, hu, hv]
    rw [hgraph, hcore]
    exact (isClosed_eq continuous_snd
      ((hsConjEquiv n).continuous.comp ((halfOp w).continuous.comp continuous_fst))).closure_eq

variable (w : n → ℝ) (hw : ∀ i, 0 < w i) (hsum : ∑ i, w i = 1)

theorem finiteModularData_state (A : Matrix n n ℂ) :
    (finiteModularData w hw hsum).state (leftMulOp A) =
      (A * Matrix.diagonal (fun i => (w i : ℂ))).trace := by
  change inner ℂ (ofMat (diagRpow w (1 / 2))) (ofMat (A * diagRpow w (1 / 2))) = _
  rw [inner_ofMat, diagRpow_conjTranspose, Matrix.trace_mul_comm, Matrix.mul_assoc,
    diagRpow_half_mul_self hw]

theorem finiteModularData_sigma (t : ℝ) (A : Matrix n n ℂ) :
    (finiteModularData w hw hsum).sigma t (leftMulOp A) = leftMulOp (modularFlow w t A) := by
  ext v ⟨i, j⟩
  change Complex.exp (((t * (Real.log (w i) - Real.log (w j)) : ℝ) : ℂ) * Complex.I) *
      (∑ k, A i k * (Complex.exp (((-t * (Real.log (w k) - Real.log (w j)) : ℝ) : ℂ) *
        Complex.I) * v (k, j))) =
    ∑ k, Complex.exp (((t * (Real.log (w i) - Real.log (w k)) : ℝ) : ℂ) * Complex.I) * A i k *
      v (k, j)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hexp : Complex.exp (((t * (Real.log (w i) - Real.log (w k)) : ℝ) : ℂ) * Complex.I) =
      Complex.exp (((t * (Real.log (w i) - Real.log (w j)) : ℝ) : ℂ) * Complex.I) *
        Complex.exp (((-t * (Real.log (w k) - Real.log (w j)) : ℝ) : ℂ) * Complex.I) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [hexp]
  ring

theorem finiteModularData_J (A : Matrix n n ℂ) :
    (finiteModularData w hw hsum).J (leftMulOp A (finiteModularData w hw hsum).xi) =
      leftMulOp (modularConj w A) (finiteModularData w hw hsum).xi := by
  change hsConjEquiv n (ofMat (A * diagRpow w (1 / 2))) =
    ofMat (diagRpow w (1 / 2) * Aᴴ * diagRpow w (-(1 / 2)) * diagRpow w (1 / 2))
  rw [hsConjEquiv_ofMat, mul_neg_half_mul_half hw, Matrix.conjTranspose_mul,
    diagRpow_conjTranspose]

theorem finiteModularData_jConjugate (A : Matrix n n ℂ) :
    (finiteModularData w hw hsum).jConjugate (leftMulOp A) = rightMulOp Aᴴ := by
  refine ContinuousLinearMap.ext fun v => ?_
  change hsConjEquiv n (ofMat (A * (toMat v)ᴴ)) = ofMat (toMat v * Aᴴ)
  rw [hsConjEquiv_ofMat, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]

end Data

theorem leftMulVN_two_ne_commutant :
    (leftMulVN (Fin 2) : Set (HS (Fin 2) →L[ℂ] HS (Fin 2))) ≠ (leftMulVN (Fin 2)).commutant := by
  intro h
  have hmem : leftMulOp (Matrix.single (0 : Fin 2) 1 (1 : ℂ)) ∈
      (leftMulVN (Fin 2) : Set (HS (Fin 2) →L[ℂ] HS (Fin 2))) := (mem_leftMulVN_iff _).mpr ⟨_, rfl⟩
  rw [h] at hmem
  obtain ⟨B, hB⟩ := (mem_leftMulVN_commutant_iff _).mp hmem
  have h1 := congrArg (fun T : HS (Fin 2) →L[ℂ] HS (Fin 2) => T (ofMat (Matrix.single 1 1 1)) (0, 1)) hB
  change (Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : ℂ) * Matrix.single (1 : Fin 2) (1 : Fin 2) (1 : ℂ) :
      Matrix (Fin 2) (Fin 2) ℂ) 0 1 = (Matrix.single (1 : Fin 2) (1 : Fin 2) (1 : ℂ) * B) 0 1 at h1
  simp [Matrix.mul_apply, Matrix.single_apply] at h1

def twoLevelModularData : StandardModularData (HS (Fin 2)) :=
  finiteModularData (n := Fin 2) ![1 / 4, 3 / 4] (by intro i; fin_cases i <;> norm_num)
    (by rw [Fin.sum_univ_two]; norm_num)

theorem twoLevelModularData_ne_commutant :
    (twoLevelModularData.M : Set (HS (Fin 2) →L[ℂ] HS (Fin 2))) ≠ twoLevelModularData.M.commutant :=
  leftMulVN_two_ne_commutant

assert_pure_kernel jConjugate_image_eq_commutant
assert_pure_kernel twoLevelModularData_ne_commutant
assert_pure_kernel modularConj_involutive
assert_pure_kernel tomita_polar_factorization
assert_pure_kernel kms_trace_identity
assert_pure_kernel mem_leftMulVN_iff
assert_pure_kernel finiteModularData
assert_pure_kernel finiteModularData_state
assert_pure_kernel finiteModularData_sigma
assert_pure_kernel finiteModularData_J
assert_pure_kernel finiteModularData_jConjugate
assert_pure_kernel mem_leftMulVN_commutant_iff

end

end PhysProof.Analysis.ModularTheory.FiniteGNSBridge
