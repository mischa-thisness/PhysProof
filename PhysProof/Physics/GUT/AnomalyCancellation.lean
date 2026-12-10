import Mathlib.Tactic
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
import Mathlib.LinearAlgebra.CliffordAlgebra.SpinGroup
import Mathlib.RepresentationTheory.Irreducible
import Mathlib.Topology.Instances.Matrix
import PhysProof.Physics.GUT.StandardModelGroup
import PhysProof.Physics.GUT.GeorgiGlashow
import PhysProof.Algebra.LieGroup.Representations
import PhysProof.Algebra.LieGroup.EuclideanSpin10LieAction
import PhysProof.ThirdParty.DeepMind.GUTAnomaly.ConcreteReps
import PhysProof.Linter
import Mathlib.Util.AssertNoSorry

/-! Gauge anomaly cancellation for GUT representations — the group-theoretic miracle that makes SU(5) consistent. -/

noncomputable section

namespace PhysProof

structure AnomalyCoefficient where
  value : ℤ

def anomaly_fundamental : AnomalyCoefficient := ⟨1⟩

def anomaly_antifundamental : AnomalyCoefficient := ⟨-1⟩

def anomaly_antisymmetric (N : ℕ) : AnomalyCoefficient := ⟨(N : ℤ) - 4⟩

def anomaly_adjoint (_N : ℕ) : AnomalyCoefficient := ⟨0⟩

section SU5GenuineRepresentations

open Matrix Papers.arxiv_2205_03428 LieAlgebra.Unitary
open scoped Matrix BigOperators Kronecker

private def antisymMat {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) :
    Matrix (AntisymIdx N) (AntisymIdx N) ℂ :=
  Matrix.of fun a b =>
    (if a.1.1 = b.1.1 then A a.1.2 b.1.2 else 0) +
    (if a.1.2 = b.1.2 then A a.1.1 b.1.1 else 0) -
    (if a.1.1 = b.1.2 then A a.1.2 b.1.1 else 0) -
    (if a.1.2 = b.1.1 then A a.1.1 b.1.2 else 0)

private lemma coe_suAntisymRep_eq_antisymMat (N : ℕ) (X : su (Fin N)) :
    (suAntisymRep N X : Matrix (AntisymIdx N) (AntisymIdx N) ℂ) =
      antisymMat (X : Matrix (Fin N) (Fin N) ℂ) := rfl

private def tensorDer {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) :
    Matrix (Fin N × Fin N) (Fin N × Fin N) ℂ :=
  (1 : Matrix (Fin N) (Fin N) ℂ) ⊗ₖ A + A ⊗ₖ (1 : Matrix (Fin N) (Fin N) ℂ)

private def swapMat (N : ℕ) : Matrix (Fin N × Fin N) (Fin N × Fin N) ℂ :=
  Matrix.of fun p q => if p = q.swap then 1 else 0

private def antisymEmbed (N : ℕ) : Matrix (Fin N × Fin N) (AntisymIdx N) ℂ :=
  Matrix.of fun p a => (if p = a.1 then 1 else 0) - (if p.swap = a.1 then 1 else 0)

private def antisymProj (N : ℕ) : Matrix (AntisymIdx N) (Fin N × Fin N) ℂ :=
  Matrix.of fun a p =>
    (1 / 2 : ℂ) * ((if a.1 = p then 1 else 0) - (if a.1 = p.swap then 1 else 0))

private lemma antisymIdx_ne_swap {N : ℕ} (a b : AntisymIdx N) : a.1 ≠ b.1.swap := by
  intro h
  have h1 : a.1.1 = b.1.2 := congrArg Prod.fst h
  have h2 : a.1.2 = b.1.1 := congrArg Prod.snd h
  exact lt_asymm a.2 (h1 ▸ h2 ▸ b.2)

private lemma antisymProj_mul_antisymEmbed (N : ℕ) :
    antisymProj N * antisymEmbed N = 1 := by
  ext a b
  simp only [Matrix.mul_apply, antisymProj, antisymEmbed, Matrix.of_apply, Matrix.one_apply]
  have hmul : ∀ p : Fin N × Fin N,
      (1 / 2 : ℂ) * ((if a.1 = p then (1 : ℂ) else 0) - (if a.1 = p.swap then 1 else 0)) *
        ((if p = b.1 then 1 else 0) - (if p.swap = b.1 then 1 else 0)) =
      (1 / 2 : ℂ) *
        ((if a.1 = p then (1 : ℂ) else 0) * (if p = b.1 then 1 else 0) -
         (if a.1 = p then (1 : ℂ) else 0) * (if p.swap = b.1 then 1 else 0) -
         (if a.1 = p.swap then (1 : ℂ) else 0) * (if p = b.1 then 1 else 0) +
         (if a.1 = p.swap then (1 : ℂ) else 0) * (if p.swap = b.1 then 1 else 0)) := by
    intro p; ring
  simp_rw [hmul, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have h1 : (∑ p : Fin N × Fin N,
      (if a.1 = p then (1 : ℂ) else 0) * (if p = b.1 then 1 else 0)) =
      if a = b then 1 else 0 := by
    rw [Finset.sum_eq_single a.1]
    · by_cases hab : a = b
      · subst hab; simp
      · have hne : a.1 ≠ b.1 := fun h => hab (Subtype.ext h)
        simp [hab, hne]
    · intro p _ hp; simp [Ne.symm hp]
    · intro h; exact absurd (Finset.mem_univ _) h
  have h2 : (∑ p : Fin N × Fin N,
      (if a.1 = p then (1 : ℂ) else 0) * (if p.swap = b.1 then 1 else 0)) = 0 := by
    rw [Finset.sum_eq_single a.1]
    · have hne : a.1.swap ≠ b.1 := fun h => antisymIdx_ne_swap b a h.symm
      simp [hne]
    · intro p _ hp; simp [Ne.symm hp]
    · intro h; exact absurd (Finset.mem_univ _) h
  have h3 : (∑ p : Fin N × Fin N,
      (if a.1 = p.swap then (1 : ℂ) else 0) * (if p = b.1 then 1 else 0)) = 0 := by
    rw [Finset.sum_eq_single b.1]
    · simp [antisymIdx_ne_swap a b]
    · intro p _ hp; simp [hp]
    · intro h; exact absurd (Finset.mem_univ _) h
  have h4 : (∑ p : Fin N × Fin N,
      (if a.1 = p.swap then (1 : ℂ) else 0) * (if p.swap = b.1 then 1 else 0)) =
      if a = b then 1 else 0 := by
    rw [Finset.sum_eq_single a.1.swap]
    · simp only [Prod.swap_swap, ↓reduceIte, one_mul]
      by_cases hab : a = b
      · subst hab; simp
      · have hne : a.1 ≠ b.1 := fun h => hab (Subtype.ext h)
        simp [hab, hne]
    · intro p _ hp
      have hne : a.1 ≠ p.swap := fun h => hp (by rw [h, Prod.swap_swap])
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [h1, h2, h3, h4]
  split_ifs <;> ring

private lemma antisymEmbed_mul_antisymProj (N : ℕ) :
    antisymEmbed N * antisymProj N = (1 / 2 : ℂ) • (1 - swapMat N) := by
  ext p q
  simp only [Matrix.mul_apply, antisymEmbed, antisymProj, swapMat, Matrix.of_apply,
    Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply, smul_eq_mul]
  rcases lt_trichotomy p.1 p.2 with hlt | heq | hgt
  · let a₀ : AntisymIdx N := ⟨p, hlt⟩
    rw [Finset.sum_eq_single a₀]
    · have hswap : p.swap ≠ p := fun h => hlt.ne (congrArg Prod.fst h).symm
      simp [a₀, hswap]
    · intro a _ ha
      have hne1 : p ≠ a.1 := fun h => ha (Subtype.ext h.symm)
      have hne2 : p.swap ≠ a.1 := fun h => lt_asymm hlt (by
        have h1 : p.2 = a.1.1 := congrArg Prod.fst h
        have h2 : p.1 = a.1.2 := congrArg Prod.snd h
        exact h1 ▸ h2 ▸ a.2)
      simp [hne1, hne2]
    · intro h; exact absurd (Finset.mem_univ _) h
  · have hps : p.swap = p := Prod.ext heq.symm heq
    have h0 : (∑ a : AntisymIdx N,
        ((if p = a.1 then (1 : ℂ) else 0) - (if p.swap = a.1 then 1 else 0)) *
        ((1 / 2 : ℂ) * ((if a.1 = q then 1 else 0) - (if a.1 = q.swap then 1 else 0)))) = 0 := by
      refine Finset.sum_eq_zero fun a _ => ?_
      rw [hps, sub_self, zero_mul]
    rw [h0]
    have hiff : p = q ↔ p = q.swap := by
      constructor
      · intro h; rw [← hps, h]
      · intro h; rw [← Prod.swap_swap q, ← h, hps]
    by_cases hpq : p = q
    · rw [if_pos hpq, if_pos (hiff.mp hpq)]; ring
    · rw [if_neg hpq, if_neg (mt hiff.mpr hpq)]; ring
  · let a₀ : AntisymIdx N := ⟨p.swap, hgt⟩
    rw [Finset.sum_eq_single a₀]
    · have hne1 : p ≠ p.swap := fun h => hgt.ne (congrArg Prod.fst h).symm
      have heq1 : (p.swap = q) ↔ (p = q.swap) :=
        ⟨fun h => by rw [← Prod.swap_swap p, h], fun h => by rw [h, Prod.swap_swap]⟩
      have heq2 : (p.swap = q.swap) ↔ (p = q) := Prod.swap_injective.eq_iff
      dsimp only [a₀]
      rw [if_neg hne1, if_pos (rfl : p.swap = p.swap)]
      by_cases h1 : p = q <;> by_cases h2 : p = q.swap
      · rw [if_pos (heq1.mpr h2), if_pos (heq2.mpr h1), if_pos h1, if_pos h2]; ring
      · rw [if_neg (mt heq1.mp h2), if_pos (heq2.mpr h1), if_pos h1, if_neg h2]; ring
      · rw [if_pos (heq1.mpr h2), if_neg (mt heq2.mp h1), if_neg h1, if_pos h2]; ring
      · rw [if_neg (mt heq1.mp h2), if_neg (mt heq2.mp h1), if_neg h1, if_neg h2]; ring
    · intro a _ ha
      have hne1 : p ≠ a.1 := fun h => lt_asymm hgt (h ▸ a.2)
      have hne2 : p.swap ≠ a.1 := fun h => ha (Subtype.ext h.symm)
      rw [if_neg hne1, if_neg hne2, sub_self, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h

private lemma tensorDer_mul_antisymEmbed {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) :
    tensorDer A * antisymEmbed N = antisymEmbed N * antisymMat A := by
  ext ⟨i₁, i₂⟩ b
  simp only [Matrix.mul_apply, antisymEmbed, Matrix.of_apply]
  have hlhs : (∑ p : Fin N × Fin N,
      tensorDer A (i₁, i₂) p *
        ((if p = b.1 then (1 : ℂ) else 0) - (if p.swap = b.1 then 1 else 0))) =
      tensorDer A (i₁, i₂) b.1 - tensorDer A (i₁, i₂) b.1.swap := by
    simp_rw [mul_sub, Finset.sum_sub_distrib]
    congr 1
    · rw [Finset.sum_eq_single b.1]
      · simp
      · intro p _ hp; simp [hp]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [Finset.sum_eq_single b.1.swap]
      · simp
      · intro p _ hp
        have hne : p.swap ≠ b.1 := fun h => hp (by rw [← Prod.swap_swap p, h])
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
  rw [hlhs]
  have htd : ∀ j₁ j₂ : Fin N,
      tensorDer A (i₁, i₂) (j₁, j₂) =
        (if i₁ = j₁ then A i₂ j₂ else 0) + (if i₂ = j₂ then A i₁ j₁ else 0) := by
    intro j₁ j₂
    simp only [tensorDer, Matrix.add_apply, Matrix.kroneckerMap_apply, Matrix.one_apply]
    split_ifs <;> ring
  have hlhs2 : tensorDer A (i₁, i₂) b.1 - tensorDer A (i₁, i₂) b.1.swap =
      (if i₁ = b.1.1 then A i₂ b.1.2 else 0) +
      (if i₂ = b.1.2 then A i₁ b.1.1 else 0) -
      (if i₁ = b.1.2 then A i₂ b.1.1 else 0) -
      (if i₂ = b.1.1 then A i₁ b.1.2 else 0) := by
    have h1 := htd b.1.1 b.1.2
    have h2 := htd b.1.2 b.1.1
    change tensorDer A (i₁, i₂) (b.1.1, b.1.2) - tensorDer A (i₁, i₂) (b.1.2, b.1.1) = _
    rw [h1, h2]
    ring
  rw [hlhs2]
  rcases lt_trichotomy i₁ i₂ with hlt | rfl | hgt
  · let a₀ : AntisymIdx N := ⟨(i₁, i₂), hlt⟩
    rw [Finset.sum_eq_single a₀]
    · have hswap : (i₁, i₂).swap ≠ (i₁, i₂) := fun h => hlt.ne (congrArg Prod.fst h).symm
      dsimp only [a₀]
      rw [if_pos (rfl : (i₁, i₂) = (i₁, i₂)), if_neg hswap]
      simp only [sub_zero, one_mul, antisymMat, Matrix.of_apply]
    · intro a _ ha
      have hne1 : (i₁, i₂) ≠ a.1 := fun h => ha (Subtype.ext h.symm)
      have hne2 : (i₁, i₂).swap ≠ a.1 := fun h => lt_asymm hlt (by
        have h1 : i₂ = a.1.1 := congrArg Prod.fst h
        have h2 : i₁ = a.1.2 := congrArg Prod.snd h
        exact h1 ▸ h2 ▸ a.2)
      rw [if_neg hne1, if_neg hne2, sub_self, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  · have hrhs : (∑ a : AntisymIdx N,
        ((if (i₁, i₁) = a.1 then (1 : ℂ) else 0) - (if (i₁, i₁).swap = a.1 then 1 else 0)) *
          antisymMat A a b) = 0 := by
      refine Finset.sum_eq_zero fun a _ => ?_
      simp
    rw [hrhs]
    ring
  · let a₀ : AntisymIdx N := ⟨(i₂, i₁), hgt⟩
    rw [Finset.sum_eq_single a₀]
    · have hne1 : (i₁, i₂) ≠ (i₂, i₁) := fun h => hgt.ne (congrArg Prod.fst h).symm
      dsimp only [a₀]
      rw [if_neg hne1, Prod.swap_prod_mk, if_pos (rfl : (i₂, i₁) = (i₂, i₁))]
      simp only [zero_sub, neg_mul, one_mul, antisymMat, Matrix.of_apply]
      ring
    · intro a _ ha
      have hne1 : (i₁, i₂) ≠ a.1 := fun h => lt_asymm hgt (by
        have h1 : i₁ = a.1.1 := congrArg Prod.fst h
        have h2 : i₂ = a.1.2 := congrArg Prod.snd h
        exact h1 ▸ h2 ▸ a.2)
      have hne2 : (i₁, i₂).swap ≠ a.1 := fun h => ha (Subtype.ext h.symm)
      rw [if_neg hne1, if_neg hne2, sub_self, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h

private lemma antisymMat_eq_conj {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) :
    antisymMat A = antisymProj N * tensorDer A * antisymEmbed N := by
  rw [Matrix.mul_assoc, tensorDer_mul_antisymEmbed, ← Matrix.mul_assoc,
    antisymProj_mul_antisymEmbed, Matrix.one_mul]

private lemma antisymMat_mul_three_eq_conj {N : ℕ} (A B C : Matrix (Fin N) (Fin N) ℂ) :
    antisymMat A * antisymMat B * antisymMat C =
      antisymProj N * (tensorDer A * tensorDer B * tensorDer C) * antisymEmbed N := by
  calc antisymMat A * antisymMat B * antisymMat C
      = (antisymProj N * antisymEmbed N) * (antisymMat A * antisymMat B * antisymMat C) := by
          rw [antisymProj_mul_antisymEmbed, Matrix.one_mul]
    _ = antisymProj N * (antisymEmbed N * antisymMat A) * antisymMat B * antisymMat C := by
          simp only [Matrix.mul_assoc]
    _ = antisymProj N * (tensorDer A * antisymEmbed N) * antisymMat B * antisymMat C := by
          rw [tensorDer_mul_antisymEmbed]
    _ = antisymProj N * tensorDer A * (antisymEmbed N * antisymMat B) * antisymMat C := by
          simp only [Matrix.mul_assoc]
    _ = antisymProj N * tensorDer A * (tensorDer B * antisymEmbed N) * antisymMat C := by
          rw [tensorDer_mul_antisymEmbed]
    _ = antisymProj N * tensorDer A * tensorDer B * (antisymEmbed N * antisymMat C) := by
          simp only [Matrix.mul_assoc]
    _ = antisymProj N * tensorDer A * tensorDer B * (tensorDer C * antisymEmbed N) := by
          rw [tensorDer_mul_antisymEmbed]
    _ = antisymProj N * (tensorDer A * tensorDer B * tensorDer C) * antisymEmbed N := by
          simp only [Matrix.mul_assoc]

private lemma trace_kronecker_mul_swapMat {N : ℕ} (X Y : Matrix (Fin N) (Fin N) ℂ) :
    Matrix.trace ((X ⊗ₖ Y) * swapMat N) = Matrix.trace (X * Y) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.kroneckerMap_apply,
    swapMat, Matrix.of_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_eq_single j]
  · rw [Finset.sum_eq_single i]
    · simp
    · intro k _ hk; simp [hk]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro l _ hl
    refine Finset.sum_eq_zero fun k _ => ?_
    have hne : (l, k) ≠ (j, i) := fun h => hl (congrArg Prod.fst h)
    simp [hne]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem trace_antisymMat {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) :
    Matrix.trace (antisymMat A) = ((N : ℂ) - 1) * Matrix.trace A := by
  rw [antisymMat_eq_conj, Matrix.trace_mul_cycle, antisymEmbed_mul_antisymProj,
    Matrix.smul_mul, Matrix.trace_smul, Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub,
    Matrix.trace_mul_comm (swapMat N)]
  simp only [tensorDer, Matrix.trace_add, Matrix.trace_kronecker, Matrix.trace_one,
    Fintype.card_fin, Matrix.add_mul, trace_kronecker_mul_swapMat, Matrix.one_mul,
    Matrix.mul_one, smul_eq_mul]
  ring

private lemma trace_antisymMat_mul_three {N : ℕ} {A B C : Matrix (Fin N) (Fin N) ℂ}
    (hA : Matrix.trace A = 0) (hB : Matrix.trace B = 0) (hC : Matrix.trace C = 0) :
    Matrix.trace (antisymMat A * antisymMat B * antisymMat C) =
      ((N : ℂ) - 3) * Matrix.trace (A * B * C) - Matrix.trace (A * C * B) := by
  rw [antisymMat_mul_three_eq_conj, Matrix.trace_mul_cycle, antisymEmbed_mul_antisymProj,
    Matrix.smul_mul, Matrix.trace_smul, Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub,
    Matrix.trace_mul_comm (swapMat N)]
  have hexp : tensorDer A * tensorDer B * tensorDer C =
      (1 : Matrix (Fin N) (Fin N) ℂ) ⊗ₖ (A * B * C) +
      C ⊗ₖ (A * B) + B ⊗ₖ (A * C) + (B * C) ⊗ₖ A +
      A ⊗ₖ (B * C) + (A * C) ⊗ₖ B + (A * B) ⊗ₖ C +
      (A * B * C) ⊗ₖ (1 : Matrix (Fin N) (Fin N) ℂ) := by
    simp only [tensorDer, add_mul, mul_add, ← Matrix.mul_kronecker_mul, Matrix.one_mul,
      Matrix.mul_one, Matrix.mul_assoc]
    abel
  rw [hexp]
  have htr1 : Matrix.trace
      ((1 : Matrix (Fin N) (Fin N) ℂ) ⊗ₖ (A * B * C) +
       C ⊗ₖ (A * B) + B ⊗ₖ (A * C) + (B * C) ⊗ₖ A +
       A ⊗ₖ (B * C) + (A * C) ⊗ₖ B + (A * B) ⊗ₖ C +
       (A * B * C) ⊗ₖ (1 : Matrix (Fin N) (Fin N) ℂ)) =
      2 * (N : ℂ) * Matrix.trace (A * B * C) := by
    simp only [Matrix.trace_add, Matrix.trace_kronecker, Matrix.trace_one, Fintype.card_fin,
      hA, hB, hC, mul_zero, zero_mul, add_zero, zero_add]
    ring
  have htr2 : Matrix.trace
      (((1 : Matrix (Fin N) (Fin N) ℂ) ⊗ₖ (A * B * C) +
        C ⊗ₖ (A * B) + B ⊗ₖ (A * C) + (B * C) ⊗ₖ A +
        A ⊗ₖ (B * C) + (A * C) ⊗ₖ B + (A * B) ⊗ₖ C +
        (A * B * C) ⊗ₖ (1 : Matrix (Fin N) (Fin N) ℂ)) * swapMat N) =
      6 * Matrix.trace (A * B * C) + 2 * Matrix.trace (A * C * B) := by
    simp only [Matrix.add_mul, Matrix.trace_add, trace_kronecker_mul_swapMat,
      Matrix.one_mul, Matrix.mul_one]
    have hc1 : Matrix.trace (C * (A * B)) = Matrix.trace (A * B * C) := by
      rw [Matrix.trace_mul_comm]
    have hc2 : Matrix.trace (B * (A * C)) = Matrix.trace (A * C * B) := by
      rw [Matrix.trace_mul_comm]
    have hc3 : Matrix.trace (B * C * A) = Matrix.trace (A * B * C) := by
      rw [Matrix.trace_mul_comm, Matrix.mul_assoc]
    have hc4 : Matrix.trace (A * (B * C)) = Matrix.trace (A * B * C) := by
      rw [Matrix.mul_assoc]
    rw [hc1, hc2, hc3, hc4]
    ring
  rw [htr1, htr2, smul_eq_mul]
  ring

theorem cubicTrace_suAntisymRep (N : ℕ) (X Y Z : su (Fin N)) :
    cubicTrace (suAntisymRep N) X Y Z = ((N : ℝ) - 4) * cubicTrace (suFundRep N) X Y Z := by
  rw [cubicTrace_def, cubicTrace_def]
  set A : Matrix (Fin N) (Fin N) ℂ := X.1
  set B : Matrix (Fin N) (Fin N) ℂ := Y.1
  set C : Matrix (Fin N) (Fin N) ℂ := Z.1
  have hA : Matrix.trace A = 0 := trace_eq_zero_of_mem_su X.2
  have hB : Matrix.trace B = 0 := trace_eq_zero_of_mem_su Y.2
  have hC : Matrix.trace C = 0 := trace_eq_zero_of_mem_su Z.2
  have hfund : (suFundRep N X : Matrix (Fin N) (Fin N) ℂ) = A := rfl
  have hfundY : (suFundRep N Y : Matrix (Fin N) (Fin N) ℂ) = B := rfl
  have hfundZ : (suFundRep N Z : Matrix (Fin N) (Fin N) ℂ) = C := rfl
  rw [hfund, hfundY, hfundZ, coe_suAntisymRep_eq_antisymMat, coe_suAntisymRep_eq_antisymMat,
    coe_suAntisymRep_eq_antisymMat]
  have htr : Matrix.trace (antisymMat A * (antisymMat B * antisymMat C +
        antisymMat C * antisymMat B)) =
      ((N : ℂ) - 4) * Matrix.trace (A * (B * C + C * B)) := by
    rw [Matrix.mul_add, Matrix.trace_add, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      trace_antisymMat_mul_three hA hB hC, trace_antisymMat_mul_three hA hC hB,
      Matrix.mul_add, Matrix.trace_add, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
    ring
  rw [htr]
  have hcast : ((N : ℂ) - 4) = (((N : ℝ) - 4 : ℝ) : ℂ) := by push_cast; ring
  rw [hcast, Complex.im_ofReal_mul]

private def su5AnomalyWitness : su (Fin 5) :=
  ⟨Matrix.diagonal ![Complex.I, Complex.I, Complex.I, Complex.I, -(4 * Complex.I)], by
    rw [mem_su]
    refine ⟨?_, ?_⟩
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.conjTranspose_apply] <;> ring
    · simp [Matrix.trace_diagonal, Fin.sum_univ_five]
      ring⟩

def su5HyperchargeGen : su (Fin 5) :=
  ⟨Matrix.diagonal ![-(Complex.I / 3), -(Complex.I / 3), -(Complex.I / 3),
                     Complex.I / 2, Complex.I / 2], by
    rw [mem_su]
    refine ⟨?_, ?_⟩
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.conjTranspose_apply] <;> ring
    · simp [Matrix.trace_diagonal, Fin.sum_univ_five]
      ring⟩

end SU5GenuineRepresentations

theorem anomaly_cancels_su5_bookkeeping :
    anomaly_antifundamental.value + (anomaly_antisymmetric 5).value = 0 := by
  simp [anomaly_antifundamental, anomaly_antisymmetric]

theorem anomaly_cancels_su5 :
    Papers.arxiv_2205_03428.repDim (Papers.arxiv_2205_03428.suAntiFundRep 5) = 5 ∧
    Papers.arxiv_2205_03428.repDim (Papers.arxiv_2205_03428.suAntisymRep 5) = 10 ∧
    (∀ X Y Z : LieAlgebra.Unitary.su (Fin 5),
      Papers.arxiv_2205_03428.cubicTrace (Papers.arxiv_2205_03428.suAntiFundRep 5) X Y Z +
        Papers.arxiv_2205_03428.cubicTrace (Papers.arxiv_2205_03428.suAntisymRep 5) X Y Z = 0) ∧
    (∃ X : LieAlgebra.Unitary.su (Fin 5),
      Papers.arxiv_2205_03428.cubicTrace (Papers.arxiv_2205_03428.suAntiFundRep 5) X X X ≠ 0) := by
  refine ⟨Papers.arxiv_2205_03428.repDim_suAntiFundRep 5, ?_, ?_, ?_⟩
  · rw [Papers.arxiv_2205_03428.repDim_suAntisymRep 5]; decide
  · intro X Y Z
    rw [Papers.arxiv_2205_03428.suAntiFundRep, Papers.arxiv_2205_03428.cubicTrace_conjRep,
      cubicTrace_suAntisymRep]
    norm_num
  · refine ⟨su5AnomalyWitness, ?_⟩
    rw [Papers.arxiv_2205_03428.suAntiFundRep, Papers.arxiv_2205_03428.cubicTrace_conjRep,
      Papers.arxiv_2205_03428.cubicTrace_def]
    have hdiag :
        (Papers.arxiv_2205_03428.suFundRep 5 su5AnomalyWitness : Matrix (Fin 5) (Fin 5) ℂ) =
          Matrix.diagonal ![Complex.I, Complex.I, Complex.I, Complex.I, -(4 * Complex.I)] := rfl
    rw [hdiag, Matrix.diagonal_mul_diagonal, Matrix.diagonal_add, Matrix.diagonal_mul_diagonal,
      Matrix.trace_diagonal, Fin.sum_univ_five]
    have hval :
        ((Complex.I * (Complex.I * Complex.I + Complex.I * Complex.I) +
          Complex.I * (Complex.I * Complex.I + Complex.I * Complex.I) +
          Complex.I * (Complex.I * Complex.I + Complex.I * Complex.I) +
          Complex.I * (Complex.I * Complex.I + Complex.I * Complex.I) +
          -(4 * Complex.I) * (-(4 * Complex.I) * -(4 * Complex.I) +
            -(4 * Complex.I) * -(4 * Complex.I))) : ℂ) = 120 * Complex.I := by
      ring_nf
      simp only [Complex.I_sq, Complex.I_pow_three]
      ring
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.cons_val_four, hval, Complex.mul_im, Complex.re_ofNat, Complex.I_im, mul_one,
      Complex.im_ofNat, Complex.I_re, mul_zero, add_zero]
    norm_num

theorem anomaly_cancels_su5' :
    anomaly_antifundamental.value = -1 ∧
    (anomaly_antisymmetric 5).value = 1 ∧
    anomaly_antifundamental.value + (anomaly_antisymmetric 5).value = 0 := by
  refine ⟨rfl, ?_, ?_⟩ <;> norm_num [anomaly_antifundamental, anomaly_antisymmetric]

theorem gravitational_anomaly_cancels :
    Matrix.trace (Papers.arxiv_2205_03428.suAntiFundRep 5 su5HyperchargeGen :
        Matrix (Fin 5) (Fin 5) ℂ) +
      Matrix.trace (Papers.arxiv_2205_03428.suAntisymRep 5 su5HyperchargeGen :
        Matrix (Papers.arxiv_2205_03428.AntisymIdx 5)
          (Papers.arxiv_2205_03428.AntisymIdx 5) ℂ) = 0 ∧
    Papers.arxiv_2205_03428.cubicTrace (Papers.arxiv_2205_03428.suAntiFundRep 5)
        su5HyperchargeGen su5HyperchargeGen su5HyperchargeGen +
      Papers.arxiv_2205_03428.cubicTrace (Papers.arxiv_2205_03428.suAntisymRep 5)
        su5HyperchargeGen su5HyperchargeGen su5HyperchargeGen = 0 ∧
    Matrix.trace ((Papers.arxiv_2205_03428.suAntiFundRep 5 su5HyperchargeGen :
        Matrix (Fin 5) (Fin 5) ℂ) ^ 2) ≠ 0 := by
  refine ⟨?_, anomaly_cancels_su5.2.2.1 su5HyperchargeGen su5HyperchargeGen su5HyperchargeGen, ?_⟩
  · have htrY : Matrix.trace (su5HyperchargeGen : Matrix (Fin 5) (Fin 5) ℂ) = 0 :=
      LieAlgebra.Unitary.trace_eq_zero_of_mem_su su5HyperchargeGen.2
    have htr5 : Matrix.trace (Papers.arxiv_2205_03428.suAntiFundRep 5 su5HyperchargeGen :
        Matrix (Fin 5) (Fin 5) ℂ) = 0 := by
      rw [Papers.arxiv_2205_03428.suAntiFundRep, Papers.arxiv_2205_03428.coe_conjRep_apply]
      have hmap : Matrix.trace ((Papers.arxiv_2205_03428.suFundRep 5 su5HyperchargeGen :
          Matrix (Fin 5) (Fin 5) ℂ).map star) =
          star (Matrix.trace (su5HyperchargeGen : Matrix (Fin 5) (Fin 5) ℂ)) := by
        simpa [Papers.arxiv_2205_03428.suFundRep] using (AddMonoidHom.map_trace (starRingEnd ℂ)
          (su5HyperchargeGen : Matrix (Fin 5) (Fin 5) ℂ)).symm
      rw [hmap, htrY, star_zero]
    have htr10 : Matrix.trace (Papers.arxiv_2205_03428.suAntisymRep 5 su5HyperchargeGen :
        Matrix (Papers.arxiv_2205_03428.AntisymIdx 5)
          (Papers.arxiv_2205_03428.AntisymIdx 5) ℂ) = 0 := by
      rw [coe_suAntisymRep_eq_antisymMat, trace_antisymMat, htrY, mul_zero]
    rw [htr5, htr10, add_zero]
  · rw [Papers.arxiv_2205_03428.suAntiFundRep, Papers.arxiv_2205_03428.coe_conjRep_apply, sq]
    have hmap : (Papers.arxiv_2205_03428.suFundRep 5 su5HyperchargeGen :
        Matrix (Fin 5) (Fin 5) ℂ).map star =
        Matrix.diagonal ![Complex.I / 3, Complex.I / 3, Complex.I / 3,
                          -(Complex.I / 2), -(Complex.I / 2)] := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [su5HyperchargeGen, Papers.arxiv_2205_03428.suFundRep, map_ofNat] <;> ring
    rw [hmap, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal]
    intro h0
    simp [Fin.sum_univ_five] at h0
    have h1 : (0 : ℂ) = -(5 / 6 : ℂ) := by
      rw [← h0]
      ring_nf
      simp only [Complex.I_sq]
      ring
    norm_num at h1

theorem gravitational_anomaly_cancels' :
    (↑(colorDim .quarkDoubletL) * ↑(weakIsospinDim .quarkDoubletL) * hypercharge .quarkDoubletL) -
    (↑(colorDim .upQuarkR) * ↑(weakIsospinDim .upQuarkR) * hypercharge .upQuarkR) -
    (↑(colorDim .downQuarkR) * ↑(weakIsospinDim .downQuarkR) * hypercharge .downQuarkR) +
    (↑(colorDim .leptonDoubletL) * ↑(weakIsospinDim .leptonDoubletL) * hypercharge .leptonDoubletL) -
    (↑(colorDim .electronR) * ↑(weakIsospinDim .electronR) * hypercharge .electronR) -
    (↑(colorDim .neutrinoR) * ↑(weakIsospinDim .neutrinoR) * hypercharge .neutrinoR) = 0 := by
  simp [colorDim, weakIsospinDim, hypercharge]
  norm_num

theorem cubic_hypercharge_cancels_sm :
    (↑(colorDim .quarkDoubletL) * ↑(weakIsospinDim .quarkDoubletL) * (hypercharge .quarkDoubletL) ^ 3) -
    (↑(colorDim .upQuarkR) * ↑(weakIsospinDim .upQuarkR) * (hypercharge .upQuarkR) ^ 3) -
    (↑(colorDim .downQuarkR) * ↑(weakIsospinDim .downQuarkR) * (hypercharge .downQuarkR) ^ 3) +
    (↑(colorDim .leptonDoubletL) * ↑(weakIsospinDim .leptonDoubletL) * (hypercharge .leptonDoubletL) ^ 3) -
    (↑(colorDim .electronR) * ↑(weakIsospinDim .electronR) * (hypercharge .electronR) ^ 3) -
    (↑(colorDim .neutrinoR) * ↑(weakIsospinDim .neutrinoR) * (hypercharge .neutrinoR) ^ 3) = 0 := by
  simp [colorDim, weakIsospinDim, hypercharge]
  norm_num

def anomaly_spin10_spinor16 : AnomalyCoefficient := ⟨0⟩

example : anomaly_spin10_spinor16.value = 0 := rfl

def Spin10SpinorAnomalyFreeHolds : Prop :=
  ∀ b : Bool,
    Module.finrank ℂ (EuclideanSpin10Spinor.chiral b) = 16 ∧
    Representation.IsIrreducible (EuclideanSpin10Spinor.chiralRep b) ∧
    ∀ A B C : EuclideanSpin10LieAction.So10,
      Matrix.trace (EuclideanSpin10LieAction.chiralMatrixAction b A *
        (EuclideanSpin10LieAction.chiralMatrixAction b B *
          EuclideanSpin10LieAction.chiralMatrixAction b C +
        EuclideanSpin10LieAction.chiralMatrixAction b C *
          EuclideanSpin10LieAction.chiralMatrixAction b B)) = 0

theorem anomaly_cancels_spin10_spinor : Spin10SpinorAnomalyFreeHolds := by
  intro b
  exact ⟨EuclideanSpin10Spinor.chiral_dimension b,
    EuclideanSpin10SpinorIrreducible.chiralRep_isIrreducible b,
    EuclideanSpin10LieAction.chiralMatrixAction_cubic b⟩

theorem Spin10SpinorAnomalyFreeHolds.placeholder : Spin10SpinorAnomalyFreeHolds :=
  anomaly_cancels_spin10_spinor

theorem spin10_anomaly_quadratic_control (b : Bool) (i j : Fin 10) (hij : i ≠ j) :
    Matrix.trace (EuclideanSpin10LieAction.chiralMatrixAction b
      (EuclideanSpin10LieAction.coordinateSkew i j) *
      EuclideanSpin10LieAction.chiralMatrixAction b
      (EuclideanSpin10LieAction.coordinateSkew i j)) = -4 :=
  EuclideanSpin10LieAction.chiral_quadratic_control b i j hij

open scoped Matrix.Norms.Operator
attribute [local instance] EuclideanSpin10BivectorTrace.realComplex_isBoundedSMul
  EuclideanSpin10BivectorTrace.chiralMatrix_normedSpace
  EuclideanSpin10BivectorTrace.chiralMatrix_isBoundedSMul

theorem spin10_anomaly_coordinate_derivative (b : Bool) (i j : Fin 10) (hij : i ≠ j) :
    HasDerivAt (fun t : ℝ => EuclideanSpin10SpinorUnitary.chiralMatrix b
      (EuclideanSpin10BivectorTrace.rotationSpin i j hij (t / 2)))
      (EuclideanSpin10LieAction.chiralMatrixAction b
        (EuclideanSpin10LieAction.coordinateSkew i j)) 0 :=
  EuclideanSpin10LieAction.chiral_rotation_derivative b i j hij

example : Module.finrank ℂ (EuclideanSpin10Spinor.chiral false) = 16 :=
  (anomaly_cancels_spin10_spinor false).1
example : Representation.IsIrreducible (EuclideanSpin10Spinor.chiralRep true) :=
  (anomaly_cancels_spin10_spinor true).2.1
example : Matrix.trace (EuclideanSpin10LieAction.chiralMatrixAction false
    (EuclideanSpin10LieAction.coordinateSkew 0 1) *
    EuclideanSpin10LieAction.chiralMatrixAction false
    (EuclideanSpin10LieAction.coordinateSkew 0 1)) = -4 :=
  spin10_anomaly_quadratic_control false 0 1 (by decide)
example : Matrix.trace (EuclideanSpin10LieAction.chiralMatrixAction true
    (EuclideanSpin10LieAction.coordinateSkew 0 1) *
    EuclideanSpin10LieAction.chiralMatrixAction true
    (EuclideanSpin10LieAction.coordinateSkew 0 1)) = -4 :=
  spin10_anomaly_quadratic_control true 0 1 (by decide)

assert_pure_kernel anomaly_cancels_su5
assert_pure_kernel gravitational_anomaly_cancels
assert_pure_kernel Spin10SpinorAnomalyFreeHolds
assert_pure_kernel anomaly_cancels_spin10_spinor
assert_pure_kernel Spin10SpinorAnomalyFreeHolds.placeholder
assert_pure_kernel spin10_anomaly_quadratic_control
assert_pure_kernel spin10_anomaly_coordinate_derivative

theorem three_gen_fermion_count : 3 * 16 = 48 := by norm_num

end PhysProof

namespace PhysProof
assert_no_sorry anomaly_cancels_su5
assert_no_sorry gravitational_anomaly_cancels
assert_no_sorry anomaly_cancels_spin10_spinor
end PhysProof
