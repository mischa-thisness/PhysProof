import PhysProof.Validation.TestablePrediction
import PhysProof.Physics.QFT.FreeField.FockSpace
import Mathlib.Util.AssertNoSorry
import PhysProof.Util.AssertPureKernel

/-! Pauli Exclusion Principle Test — VIP-2 LNGS open-system X-ray bound coupled to FermiFockSpace.pauli_exclusion. -/

namespace PhysProof

def vip2_2022_pauli_exclusion_bound : Measurement where
  experimentName := "VIP-2 LNGS open-system electron Pauli Exclusion Principle upper limit on beta^2 / 2 (90 % confidence level)"
  source := "Napolitano et al. (VIP-2 Collaboration), Symmetry 14(5), 893 (2022)"
  doi := "10.3390/sym14050893"
  year := 2022
  value := 0
  uncertainty := 68 / 10 ^ 44
  uncertainty_nonneg := by norm_num
  dimension := Dimension.dimensionless

inductive VIP2PauliExclusionTest : Type

noncomputable instance : TestablePrediction VIP2PauliExclusionTest where
  theoreticalBound := Set.Icc (-71 / 10 ^ 44) (71 / 10 ^ 44)
  measurement := vip2_2022_pauli_exclusion_bound

theorem vip2PauliExclusionTest_consistent :
    TestablePrediction.isConsistent (alpha := VIP2PauliExclusionTest) := by
  change vip2_2022_pauli_exclusion_bound.consistentWith (Set.Icc (-71 / 10 ^ 44) (71 / 10 ^ 44))
  rw [Measurement.consistentWith_Icc_iff]
  refine ⟨?_, ?_⟩ <;> simp [vip2_2022_pauli_exclusion_bound] <;> norm_num

theorem vip2_2022_falsifies_order_1e40_pep_violation :
    ¬ vip2_2022_pauli_exclusion_bound.consistentWith (Set.Ici ((1 : ℝ) / 10 ^ 40)) := by
  intro hc
  have hval := hc vip2_2022_pauli_exclusion_bound.value_mem_interval
  simp only [Set.mem_Ici, vip2_2022_pauli_exclusion_bound] at hval
  norm_num at hval

theorem fermi_pauli_exclusion_norm_sq_mem_vip2_interval
    {h : Type} [NormedAddCommGroup h] [InnerProductSpace ℂ h] [CompleteSpace h]
    (f : h) (Ψ : FermiFockSpace h) :
    ‖FermiFockSpace.creation h f (FermiFockSpace.creation h f Ψ)‖ ^ 2 ∈
      vip2_2022_pauli_exclusion_bound.interval := by
  rw [FermiFockSpace.pauli_exclusion h f Ψ, norm_zero]
  simp only [Measurement.interval, vip2_2022_pauli_exclusion_bound, Set.mem_Icc]
  norm_num

theorem fermi_pauli_exclusion_norm_sq_eq_vip2_central
    {h : Type} [NormedAddCommGroup h] [InnerProductSpace ℂ h] [CompleteSpace h]
    (f : h) (Ψ : FermiFockSpace h) :
    ‖FermiFockSpace.creation h f (FermiFockSpace.creation h f Ψ)‖ ^ 2 =
      (vip2_2022_pauli_exclusion_bound.value : ℝ) := by
  rw [FermiFockSpace.pauli_exclusion h f Ψ, norm_zero]
  simp [vip2_2022_pauli_exclusion_bound]

assert_no_sorry vip2PauliExclusionTest_consistent
assert_no_sorry vip2_2022_falsifies_order_1e40_pep_violation
assert_no_sorry fermi_pauli_exclusion_norm_sq_mem_vip2_interval
assert_no_sorry fermi_pauli_exclusion_norm_sq_eq_vip2_central

assert_pure_kernel vip2PauliExclusionTest_consistent
assert_pure_kernel vip2_2022_falsifies_order_1e40_pep_violation
assert_pure_kernel fermi_pauli_exclusion_norm_sq_mem_vip2_interval
assert_pure_kernel fermi_pauli_exclusion_norm_sq_eq_vip2_central

end PhysProof
