import PhysProof.Foundations.InformationTheory.ShannonEntropy
import PhysProof.QuantumInfo.Prob
import PhysProof.Util.AssertPureKernel

/-! Classical Distribution & Entropy Equivalence Bridge — Canonical isomorphism `FinDist α ≃ ProbDistribution α` identifying `InformationTheory.H` with `ProbDistribution.Hₛ`. -/

namespace PhysProof.InformationTheory

open scoped BigOperators

section EquivBridge

variable {α : Type*} [Fintype α]

def FinDist.toProbDistribution (d : FinDist α) : ProbDistribution α where
  prob i := ⟨d.prob i, d.nonneg i, d.prob_le_one i⟩
  normalized' := d.sum_one

def FinDist.ofProbDistribution (p : ProbDistribution α) : FinDist α where
  prob i := (p i : ℝ)
  nonneg i := (p i).2.1
  sum_one := p.normalized

@[simp]
theorem FinDist.toProbDistribution_apply (d : FinDist α) (i : α) :
    ((d.toProbDistribution i : Prob) : ℝ) = d.prob i := rfl

@[simp]
theorem FinDist.ofProbDistribution_apply (p : ProbDistribution α) (i : α) :
    (FinDist.ofProbDistribution p).prob i = (p i : ℝ) := rfl

def finDistEquivProbDistribution (α : Type*) [Fintype α] :
    FinDist α ≃ ProbDistribution α where
  toFun := FinDist.toProbDistribution
  invFun := FinDist.ofProbDistribution
  left_inv d := by
    ext i
    rfl
  right_inv p := by
    ext i
    rfl

theorem H_eq_Hₛ (d : FinDist α) :
    H d = Hₛ d.toProbDistribution := by
  unfold H Hₛ H₁
  rfl

theorem Hₛ_eq_H (p : ProbDistribution α) :
    Hₛ p = H (FinDist.ofProbDistribution p) := by
  unfold H Hₛ H₁
  rfl

theorem toProbDistribution_uniform (α : Type*) [Fintype α] [Nonempty α] :
    (uniformDist α).toProbDistribution = (ProbDistribution.uniform : ProbDistribution α) := by
  ext i
  simp [FinDist.toProbDistribution, uniformDist, ProbDistribution.uniform_def]

end EquivBridge

theorem coin_half_strictly_beats_deterministic :
    H (FinDist.ofProbDistribution (ProbDistribution.constant (0 : Fin 2))) = 0 ∧
    0 < H (FinDist.ofProbDistribution (ProbDistribution.coin ⟨1 / 2, by norm_num, by norm_num⟩)) := by
  rw [← Hₛ_eq_H, ← Hₛ_eq_H, Hₛ_constant_eq_zero]
  refine ⟨rfl, ?_⟩
  have hunif :
      ProbDistribution.coin ⟨(1 / 2 : ℝ), by norm_num, by norm_num⟩ =
        (ProbDistribution.uniform : ProbDistribution (Fin 2)) := by
    ext i
    fin_cases i <;> simp [ProbDistribution.coin, ProbDistribution.uniform_def] <;> norm_num
  rw [hunif, Hₛ_uniform]
  simp only [Finset.card_univ, Fintype.card_fin, Nat.cast_ofNat]
  exact Real.log_pos (by norm_num)

assert_pure_kernel finDistEquivProbDistribution
assert_pure_kernel H_eq_Hₛ
assert_pure_kernel Hₛ_eq_H
assert_pure_kernel toProbDistribution_uniform
assert_pure_kernel coin_half_strictly_beats_deterministic

end PhysProof.InformationTheory
