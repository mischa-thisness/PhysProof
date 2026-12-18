import PhysProof.Foundations.InformationTheory.ShannonEntropy

/-! Appraisal Surprisal — The CMCB emotion program's expectedness appraisal, kernel-checked in two honestly separated clauses. -/

namespace PhysProof

namespace Cognition

open PhysProof.InformationTheory

variable {α : Type*} [Fintype α]

theorem expected_appraisal_eq_entropy (d : FinDist α) :
    ∑ i, d.prob i * infoContent d i = H d :=
  (H_eq_expected_surprisal d).symm

theorem appraisal_zero_at_certainty (d : FinDist α) {i : α}
    (hi : d.prob i = 1) : infoContent d i = 0 := by
  unfold infoContent
  rw [hi, Real.log_one, neg_zero]

theorem appraisal_antitone (d e : FinDist α) {i j : α}
    (hp : 0 < d.prob i) (hpq : d.prob i ≤ e.prob j) :
    infoContent e j ≤ infoContent d i := by
  unfold infoContent
  exact neg_le_neg (Real.log_le_log hp hpq)

noncomputable def bhattacharyya (p q : FinDist α) : ℝ :=
  ∑ i, Real.sqrt (p.prob i * q.prob i)

theorem bhattacharyya_self (p : FinDist α) : bhattacharyya p p = 1 := by
  unfold bhattacharyya
  have h : ∀ i, Real.sqrt (p.prob i * p.prob i) = p.prob i := fun i =>
    Real.sqrt_mul_self (p.nonneg i)
  simp only [h]
  exact p.sum_one

theorem bhattacharyya_nonneg (p q : FinDist α) : 0 ≤ bhattacharyya p q :=
  Finset.sum_nonneg fun _i _ => Real.sqrt_nonneg _

theorem bhattacharyya_le_one (p q : FinDist α) : bhattacharyya p q ≤ 1 := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun i => Real.sqrt (p.prob i)) (fun i => Real.sqrt (q.prob i))
  have hsq : ∀ i, Real.sqrt (p.prob i) * Real.sqrt (q.prob i)
      = Real.sqrt (p.prob i * q.prob i) := fun i =>
    (Real.sqrt_mul (p.nonneg i) _).symm
  have hp2 : ∑ i, Real.sqrt (p.prob i) ^ 2 = 1 := by
    have h : ∀ i, Real.sqrt (p.prob i) ^ 2 = p.prob i := fun i =>
      Real.sq_sqrt (p.nonneg i)
    simp only [h]; exact p.sum_one
  have hq2 : ∑ i, Real.sqrt (q.prob i) ^ 2 = 1 := by
    have h : ∀ i, Real.sqrt (q.prob i) ^ 2 = q.prob i := fun i =>
      Real.sq_sqrt (q.nonneg i)
    simp only [h]; exact q.sum_one
  rw [hp2, hq2] at hcs
  simp only [hsq] at hcs
  have hbc := bhattacharyya_nonneg p q
  unfold bhattacharyya at hbc ⊢
  nlinarith [hcs, hbc]

noncomputable def hellingerSq (p q : FinDist α) : ℝ :=
  1 - bhattacharyya p q

theorem hellingerSq_self (p : FinDist α) : hellingerSq p p = 0 := by
  unfold hellingerSq
  rw [bhattacharyya_self]
  ring

theorem hellingerSq_mem_Icc (p q : FinDist α) :
    hellingerSq p q ∈ Set.Icc (0 : ℝ) 1 := by
  unfold hellingerSq
  constructor
  · linarith [bhattacharyya_le_one p q]
  · linarith [bhattacharyya_nonneg p q]

section Probes

example (d : FinDist α) : ∑ i, d.prob i * infoContent d i = H d :=
  expected_appraisal_eq_entropy d

example (p : FinDist α) : bhattacharyya p p = 1 ∧ hellingerSq p p = 0 :=
  ⟨bhattacharyya_self p, hellingerSq_self p⟩

end Probes

end Cognition

end PhysProof

assert_no_sorry PhysProof.Cognition.expected_appraisal_eq_entropy
assert_no_sorry PhysProof.Cognition.appraisal_zero_at_certainty
assert_no_sorry PhysProof.Cognition.appraisal_antitone
assert_no_sorry PhysProof.Cognition.bhattacharyya_self
assert_no_sorry PhysProof.Cognition.bhattacharyya_le_one
assert_no_sorry PhysProof.Cognition.hellingerSq_self
assert_no_sorry PhysProof.Cognition.hellingerSq_mem_Icc
