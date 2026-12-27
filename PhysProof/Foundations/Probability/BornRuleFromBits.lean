import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import PhysProof.Physics.Quantum.HilbertSpaceQM
import Mathlib.Util.AssertNoSorry
import PhysProof.Foundations.AlgorithmicInfo.AlgorithmicProbability

/-! Born Rule and Algorithmic Probability — If a computable measure already equals |ψ|², the Solomonoff prior dominates it up to a constant. The Born rule is an assumption or a definition here; it is not derived. -/

namespace PhysProof

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

noncomputable def bornProbability (φ ψ : H) : ℝ :=
  ‖@inner ℂ _ _ φ ψ‖ ^ 2

theorem bornProbability_nonneg (φ ψ : H) : 0 ≤ bornProbability φ ψ := by
  unfold bornProbability
  positivity

theorem bornProbability_self (ψ : H) :
    bornProbability ψ ψ = ‖@inner ℂ _ _ ψ ψ‖ ^ 2 := by
  rfl

theorem bornProbability_orthogonal (φ ψ : H) (horth : @inner ℂ _ _ φ ψ = 0) :
    bornProbability φ ψ = 0 := by
  unfold bornProbability
  simp [horth]

theorem bornProbability_zero_right (φ : H) : bornProbability φ 0 = 0 := by
  unfold bornProbability
  simp

lemma sq_norm_add_add_third_order (x y z : ℂ) :
    ‖x + y + z‖ ^ 2 - ‖x + y‖ ^ 2 - ‖x + z‖ ^ 2 - ‖y + z‖ ^ 2
      + ‖x‖ ^ 2 + ‖y‖ ^ 2 + ‖z‖ ^ 2 = 0 := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im]
  ring

theorem sorkin_third_order_vanishes (φ ψA ψB ψC : H) :
    bornProbability φ (ψA + ψB + ψC)
      - bornProbability φ (ψA + ψB)
      - bornProbability φ (ψA + ψC)
      - bornProbability φ (ψB + ψC)
      + bornProbability φ ψA + bornProbability φ ψB + bornProbability φ ψC = 0 := by
  unfold bornProbability
  simp only [inner_add_right]
  exact sq_norm_add_add_third_order _ _ _

def EnvariancePrinciple (n : ℕ) (amplitudes : Fin n → ℂ) : Prop :=
  ∀ (prob : Fin n → ℝ),
    (∀ i, 0 ≤ prob i) →
    (∑ i, prob i = 1) →
    (∀ σ : Equiv.Perm (Fin n),
      (∀ i, Complex.normSq (amplitudes i) = Complex.normSq (amplitudes (σ i))) →
      (∀ i, prob i = prob (σ i))) →
    ∀ i, prob i = Complex.normSq (amplitudes i) / ∑ j, Complex.normSq (amplitudes j)

theorem exists_normSq_le_mul_solomonoffPrior_of_born_rule
    (U : PrefixFreeInterpreter) (n : ℕ) (amplitudes : Fin n → ℂ)
    (encode : Fin n → List UInt8) (μ : ComputableMeasure U)
    (h_born : ∀ i, μ.prob (encode i) = Complex.normSq (amplitudes i)) :
    ∃ C : ℝ, 0 < C ∧
      ∀ i, Complex.normSq (amplitudes i) ≤ C * solomonoffPrior U (encode i) := by
  obtain ⟨c, hc, hdom⟩ := solomonoff_dominance U μ
  refine ⟨1 / c, by positivity, fun i => ?_⟩
  have h1 := hdom (encode i)
  rw [ge_iff_le] at h1
  calc Complex.normSq (amplitudes i)
      = μ.prob (encode i) := (h_born i).symm
    _ = (1 / c) * (c * μ.prob (encode i)) := by
        rw [one_div, inv_mul_cancel_left₀ (ne_of_gt hc)]
    _ ≤ (1 / c) * solomonoffPrior U (encode i) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)

theorem born_probability_consistent_with_QM
    (φ ψ : H) (hφ : ‖φ‖ = 1) :
    bornProbability φ ψ = ‖@inner ℂ _ _ φ ψ‖ ^ 2 ∧
    bornProbability φ ψ ≤ ‖ψ‖ ^ 2 ∧
    bornProbability φ φ = 1 ∧
    ∀ (H_op : Observable H) (t : ℝ),
      bornProbability φ (timeEvolution H_op t φ) =
        survivalProbability H_op ⟨φ, hφ⟩ t := by
  refine ⟨rfl, ?_, ?_, fun _ _ => rfl⟩
  · unfold bornProbability
    have hcs : ‖@inner ℂ _ _ φ ψ‖ ≤ ‖ψ‖ := by
      simpa [hφ] using norm_inner_le_norm (𝕜 := ℂ) φ ψ
    exact pow_le_pow_left₀ (norm_nonneg _) hcs 2
  · unfold bornProbability
    rw [inner_self_eq_norm_sq_to_K, hφ]
    norm_num

theorem solomonoff_bounds_born_probability
    (U : PrefixFreeInterpreter)
    (n : ℕ) (amplitudes : Fin n → ℂ)
    (encode : Fin n → List UInt8) (μ : ComputableMeasure U)
    (h_born : ∀ i, μ.prob (encode i) = Complex.normSq (amplitudes i)) :
    ∀ i, 0 < Complex.normSq (amplitudes i) →
      0 < solomonoffPrior U (encode i) := by
  intro i hpos
  obtain ⟨C, hC, hbound⟩ :=
    exists_normSq_le_mul_solomonoffPrior_of_born_rule U n amplitudes encode μ h_born
  by_contra hM
  push_neg at hM
  have hCM : C * solomonoffPrior U (encode i) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (le_of_lt hC) hM
  linarith [hbound i]

end PhysProof

namespace PhysProof
assert_no_sorry exists_normSq_le_mul_solomonoffPrior_of_born_rule
assert_no_sorry bornProbability_nonneg
assert_no_sorry bornProbability_self
assert_no_sorry bornProbability_orthogonal
assert_no_sorry born_probability_consistent_with_QM
assert_no_sorry solomonoff_bounds_born_probability
end PhysProof
