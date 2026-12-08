import PhysProof.Foundations.QuantumCrypto.ClassicalLHL
import QuantumInfo.Finite.Distance.TraceDistance
import PhysProof.Util.AssertPureKernel

/-! Classical-Quantum Trace Distance Bridge — Diagonal trace norm = TV distance (arXiv:2610.30645). -/

noncomputable section

namespace PhysProof.Foundations.QuantumCrypto

open Finset BigOperators PhysProof.InformationTheory
open scoped Matrix ComplexOrder

def finDistToProbDist {α : Type*} [Fintype α] (p : FinDist α) : ProbDistribution α :=
  ProbDistribution.mk' p.prob p.nonneg p.sum_one

@[simp]
theorem finDistToProbDist_coe {α : Type*} [Fintype α] (p : FinDist α) (x : α) :
    ((finDistToProbDist p x : Prob) : ℝ) = p.prob x :=
  rfl

theorem finDistToProbDist_uniform {α : Type*} [Fintype α] [Nonempty α] :
    finDistToProbDist (uniformDist α) = ProbDistribution.uniform := by
  ext x
  simp [finDistToProbDist_coe, uniformDist, ProbDistribution.uniform_def]

theorem ofClassical_finDist_uniform_eq_uniform {d : Type*} [Fintype d] [DecidableEq d]
    [Nonempty d] :
    MState.ofClassical (finDistToProbDist (uniformDist d)) = MState.uniform := by
  rw [finDistToProbDist_uniform]
  rfl

section DiagonalTraceNorm

open scoped MatrixOrder

theorem traceNorm_diagonal_real {d : Type*} [Fintype d] [DecidableEq d] (f : d → ℝ) :
    (Matrix.diagonal (fun x => (f x : ℂ))).traceNorm = ∑ x : d, |f x| := by
  unfold Matrix.traceNorm
  have hmul :
      (Matrix.diagonal (fun x => (f x : ℂ)))ᴴ * Matrix.diagonal (fun x => (f x : ℂ)) =
        Matrix.diagonal (fun x => ((f x ^ 2 : ℝ) : ℂ)) := by
    rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
    congr 1
    ext x
    simp [sq]
  have hsqrt :
      CFC.sqrt (Matrix.diagonal (fun x => ((f x ^ 2 : ℝ) : ℂ))) =
        Matrix.diagonal (fun x => ((|f x| : ℝ) : ℂ)) := by
    apply CFC.sqrt_unique
    · rw [Matrix.diagonal_mul_diagonal]
      congr 1
      ext x
      norm_cast
      rw [← sq, sq_abs]
    · apply Matrix.PosSemidef.nonneg
      rw [Matrix.posSemidef_diagonal_iff]
      intro x
      exact_mod_cast abs_nonneg (f x)
  rw [hmul, hsqrt]
  simp [Matrix.trace_diagonal]

end DiagonalTraceNorm

theorem trDistance_ofClassical_eq_tvDist {d : Type*} [Fintype d] [DecidableEq d]
    (p q : FinDist d) :
    TrDistance (MState.ofClassical (finDistToProbDist p))
      (MState.ofClassical (finDistToProbDist q)) = tvDist p q := by
  unfold TrDistance tvDist
  congr 1
  have hdiff :
      (MState.ofClassical (finDistToProbDist p)).m -
        (MState.ofClassical (finDistToProbDist q)).m =
        Matrix.diagonal (fun x : d => ((p.prob x - q.prob x : ℝ) : ℂ)) := by
    ext i j
    simp only [Matrix.sub_apply, MState.m, MState.ofClassical, HermitianMat.diagonal_mat,
      Matrix.diagonal_apply, finDistToProbDist_coe]
    split_ifs <;> simp
  rw [hdiff, traceNorm_diagonal_real]

theorem tvDist_le_one {α : Type*} [Fintype α] (p q : FinDist α) :
    tvDist p q ≤ 1 := by
  unfold tvDist
  have hsum : ∑ x : α, |p.prob x - q.prob x| ≤ 2 := by
    calc ∑ x : α, |p.prob x - q.prob x|
      _ ≤ ∑ x : α, (p.prob x + q.prob x) := by
          refine Finset.sum_le_sum fun x _ => ?_
          have h1 := abs_sub (p.prob x) (q.prob x)
          rw [abs_of_nonneg (p.nonneg x), abs_of_nonneg (q.nonneg x)] at h1
          exact h1
      _ = ∑ x : α, p.prob x + ∑ x : α, q.prob x := Finset.sum_add_distrib
      _ = 1 + 1 := by rw [p.sum_one, q.sum_one]
      _ = 2 := by norm_num
  linarith

theorem trDistance_ofClassical_le_one {d : Type*} [Fintype d] [DecidableEq d]
    (p q : FinDist d) :
    TrDistance (MState.ofClassical (finDistToProbDist p))
      (MState.ofClassical (finDistToProbDist q)) ≤ 1 := by
  rw [trDistance_ofClassical_eq_tvDist]
  exact tvDist_le_one p q

theorem trDistance_ofClassical_triangle {d : Type*} [Fintype d] [DecidableEq d]
    (p q r : FinDist d) :
    TrDistance (MState.ofClassical (finDistToProbDist p))
      (MState.ofClassical (finDistToProbDist r)) ≤
    TrDistance (MState.ofClassical (finDistToProbDist p))
      (MState.ofClassical (finDistToProbDist q)) +
    TrDistance (MState.ofClassical (finDistToProbDist q))
      (MState.ofClassical (finDistToProbDist r)) := by
  rw [trDistance_ofClassical_eq_tvDist, trDistance_ofClassical_eq_tvDist,
    trDistance_ofClassical_eq_tvDist]
  exact tvDist_triangle p q r

theorem trDistance_hashJoint_uniform_le {K X Y : Type*} [Fintype K] [Nonempty K] [DecidableEq K]
    [Fintype X] [DecidableEq X] [Fintype Y] [Nonempty Y] [DecidableEq Y]
    {h : K → X → Y} (hu : IsTwoUniversal h) (pX : FinDist X) :
    TrDistance (MState.ofClassical (finDistToProbDist (hashJoint h pX)))
      (MState.uniform : MState (K × Y)) ≤
      (1 / 2 : ℝ) * Real.sqrt ((Fintype.card Y : ℝ) * collisionProb pX) := by
  rw [← ofClassical_finDist_uniform_eq_uniform, trDistance_ofClassical_eq_tvDist]
  exact classical_leftover_hash_lemma hu pX

def pointDist {α : Type*} [Fintype α] [DecidableEq α] (a : α) : FinDist α where
  prob x := if x = a then 1 else 0
  nonneg x := by split_ifs <;> norm_num
  sum_one := by simp

theorem trDistance_pointDist_distinct {d : Type*} [Fintype d] [DecidableEq d]
    (a b : d) (hne : a ≠ b) :
    TrDistance (MState.ofClassical (finDistToProbDist (pointDist a)))
      (MState.ofClassical (finDistToProbDist (pointDist b))) = 1 := by
  rw [trDistance_ofClassical_eq_tvDist]
  unfold tvDist pointDist
  have hsum : ∑ x : d, |(if x = a then (1 : ℝ) else 0) - (if x = b then 1 else 0)| = 2 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a)]
    have ha : |(if a = a then (1 : ℝ) else 0) - (if a = b then 1 else 0)| = 1 := by
      simp [hne]
    rw [ha]
    have hbmem : b ∈ Finset.univ.erase a := Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ b⟩
    rw [← Finset.add_sum_erase _ _ hbmem]
    have hb : |(if b = a then (1 : ℝ) else 0) - (if b = b then 1 else 0)| = 1 := by
      simp [hne.symm]
    rw [hb]
    have hrest :
        ∑ x ∈ (Finset.univ.erase a).erase b,
          |(if x = a then (1 : ℝ) else 0) - (if x = b then 1 else 0)| = 0 := by
      refine Finset.sum_eq_zero fun x hx => ?_
      have hxb : x ≠ b := (Finset.mem_erase.mp hx).1
      have hxa : x ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
      simp [hxa, hxb]
    rw [hrest]
    norm_num
  rw [hsum]
  norm_num

assert_pure_kernel finDistToProbDist_uniform
assert_pure_kernel ofClassical_finDist_uniform_eq_uniform
assert_pure_kernel traceNorm_diagonal_real
assert_pure_kernel trDistance_ofClassical_eq_tvDist
assert_pure_kernel tvDist_le_one
assert_pure_kernel trDistance_ofClassical_le_one
assert_pure_kernel trDistance_ofClassical_triangle
assert_pure_kernel trDistance_hashJoint_uniform_le
assert_pure_kernel trDistance_pointDist_distinct

end PhysProof.Foundations.QuantumCrypto
