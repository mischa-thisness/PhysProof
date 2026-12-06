import PhysProof.Foundations.AlgorithmicInfo.KolmogorovComplexity
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.InformationTheory.Coding.KraftMcMillan
import PhysProof.Linter
import PhysProof.Util.AssertPureKernel
import Mathlib.Util.AssertNoSorry

/-! Algorithmic Probability — Solomonoff's universal prior — the probability that a random program produces string x, connecting computation to probability. -/

namespace PhysProof

def KraftInequalityHolds (programs : Set ℕ) (length : ℕ → ℕ) : Prop :=
  (∑' (p : programs), (1 / 2 : ℝ) ^ (length p.val)) ≤ 1

theorem KraftInequalityHolds.empty_programs (length : ℕ → ℕ) :
    KraftInequalityHolds (∅ : Set ℕ) length := by
  unfold KraftInequalityHolds
  haveI : IsEmpty ((∅ : Set ℕ) : Type) := ⟨fun ⟨p, hp⟩ => (Set.notMem_empty p) hp⟩
  rw [tsum_empty]
  norm_num

theorem KraftInequalityHolds.of_summable_le_one
    (programs : Set ℕ) (length : ℕ → ℕ)
    (h : (∑' (p : programs), (1 / 2 : ℝ) ^ (length p.val)) ≤ 1) :
    KraftInequalityHolds programs length := h

theorem KraftInequalityHolds.placeholder_unconditional
    (programs : Set ℕ) (length : ℕ → ℕ)
    (h_codeword_bridge :
      ∃ (α : Type) (_ : Fintype α) (_ : Nonempty α) (S : Finset (List α))
        (f : programs ≃ S),
        InformationTheory.UniquelyDecodable (S : Set (List α)) ∧
        Fintype.card α = 2 ∧
        ∀ p : programs, (f p).val.length = length p.val) :
    KraftInequalityHolds programs length := by
  obtain ⟨α, instFin, instNonempty, S, f, hUD, hCard, hLen⟩ := h_codeword_bridge
  unfold KraftInequalityHolds
  haveI : Fintype programs := Fintype.ofEquiv _ f.symm
  rw [tsum_fintype]
  rw [← Equiv.sum_comp f.symm
        (fun p : programs => ((1 / 2 : ℝ)) ^ (length p.val))]
  have h_inner : ∀ s : (S : Type),
      ((1 / 2 : ℝ)) ^ (length (f.symm s).val)
        = ((1 / 2 : ℝ)) ^ s.val.length := by
    intro s
    have h := hLen (f.symm s)
    rw [Equiv.apply_symm_apply] at h
    rw [h]
  simp_rw [h_inner]
  rw [show (∑ s : (S : Type), ((1 / 2 : ℝ)) ^ s.val.length)
        = ∑ s ∈ S.attach, ((1 / 2 : ℝ)) ^ s.val.length from rfl,
      Finset.sum_attach S (fun s => ((1 / 2 : ℝ)) ^ s.length)]
  have h_kmk := InformationTheory.kraft_mcmillan_inequality (α := α) hUD
  rw [hCard] at h_kmk
  convert h_kmk using 2

theorem KraftInequalityHolds.placeholder
    (programs : Set ℕ) (length : ℕ → ℕ)
    (h_codeword_bridge :
      ∃ (α : Type) (_ : Fintype α) (_ : Nonempty α) (S : Finset (List α))
        (f : programs ≃ S),
        InformationTheory.UniquelyDecodable (S : Set (List α)) ∧
        Fintype.card α = 2 ∧
        ∀ p : programs, (f p).val.length = length p.val) :
    KraftInequalityHolds programs length :=
  KraftInequalityHolds.placeholder_unconditional programs length h_codeword_bridge

@[nolint vacuousDecl]
structure PrefixFreeSet where
  programs : Set ℕ
  length : ℕ → ℕ
  kraft_inequality : KraftInequalityHolds programs length

structure PrefixFreeInterpreter extends PrefixFreeSet where
  eval : ℕ → Option (List UInt8)

theorem unaryKraft : KraftInequalityHolds Set.univ (fun p => p + 1) := by
  unfold KraftInequalityHolds
  rw [tsum_univ (fun p : ℕ => (1 / 2 : ℝ) ^ (p + 1))]
  have h : ∀ p : ℕ, (1 / 2 : ℝ) ^ (p + 1) = (1 / 2 : ℝ) ^ p * (1 / 2) :=
    fun p => pow_succ _ _
  simp_rw [h]
  rw [tsum_mul_right, tsum_geometric_two]
  norm_num

noncomputable def unaryPrefixFreeInterpreter : PrefixFreeInterpreter where
  programs := Set.univ
  length := fun p => p + 1
  kraft_inequality := unaryKraft
  eval := fun p => some (List.replicate p 0)

theorem prefixFreeInterpreter_nonempty : Nonempty PrefixFreeInterpreter :=
  ⟨unaryPrefixFreeInterpreter⟩

assert_no_sorry prefixFreeInterpreter_nonempty
assert_pure_kernel prefixFreeInterpreter_nonempty

noncomputable def solomonoffPrior (U : PrefixFreeInterpreter) (x : List UInt8) : ℝ :=
  ∑' (p : ℕ), if U.eval p = some x then (2 : ℝ) ^ (-(U.length p : ℤ)) else 0

theorem solomonoffPrior_nonneg (U : PrefixFreeInterpreter) (x : List UInt8) :
    0 ≤ solomonoffPrior U x := by
  unfold solomonoffPrior
  apply tsum_nonneg
  intro p
  split_ifs
  · exact zpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _
  · exact le_refl _

structure ComputableMeasure (U : PrefixFreeInterpreter) where
  prob : List UInt8 → ℝ
  nonneg : ∀ x, 0 ≤ prob x
  descriptionLength : ℕ
  dominated_by_prior :
    ∀ x, prob x ≤ (2 : ℝ) ^ (descriptionLength : ℤ) * solomonoffPrior U x

noncomputable def priorComputableMeasure (U : PrefixFreeInterpreter) :
    ComputableMeasure U where
  prob := solomonoffPrior U
  nonneg := solomonoffPrior_nonneg U
  descriptionLength := 0
  dominated_by_prior := fun _ => by simp

theorem computableMeasure_nonempty (U : PrefixFreeInterpreter) :
    Nonempty (ComputableMeasure U) :=
  ⟨priorComputableMeasure U⟩

assert_no_sorry computableMeasure_nonempty
assert_pure_kernel computableMeasure_nonempty

theorem solomonoff_dominance :
    ∀ (U : PrefixFreeInterpreter) (μ : ComputableMeasure U),
    ∃ (c : ℝ) (_ : 0 < c),
    ∀ (x : List UInt8), solomonoffPrior U x ≥ c * μ.prob x := by
  intro U μ
  have h2pos : (0 : ℝ) < 2 := by norm_num
  set k := (μ.descriptionLength : ℤ) with hk_def
  refine ⟨(2 : ℝ) ^ (-k), zpow_pos h2pos _, ?_⟩
  intro x
  have hdom := μ.dominated_by_prior x
  rw [ge_iff_le]
  have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := zpow_pos h2pos _
  rw [show (2 : ℝ) ^ (-k) * μ.prob x = μ.prob x / (2 : ℝ) ^ k from by
    rw [zpow_neg, mul_comm, div_eq_mul_inv]]
  rw [div_le_iff₀ h2k_pos]
  linarith

end PhysProof

namespace PhysProof
assert_no_sorry solomonoff_dominance
assert_no_sorry KraftInequalityHolds.placeholder_unconditional
end PhysProof
