import Mathlib.Analysis.Real.Pi.Bounds
import PhysProof.Physics.QFT.FreeField.ScalarField
import PhysProof.Physics.QFT.FreeField.ScalarJointSpectralGap

/-! A mass gap for the constructed massive scalar field — The constructed joint momentum PVM has no energy in `(0, 2πm)` and has a nonzero positive-particle state. -/

noncomputable section
open MeasureTheory

namespace PhysProof

theorem constructedEnergy_hasGap (m : ℝ) (hm : 0 < m) :
    ((ScalarJointSpectralConstruction.pvm m).marginalPVMB 0).HasGap
      (2 * Real.pi * m) := by
  obtain ⟨f, hf⟩ := massShellRestriction_nonzero m hm
  exact ScalarJointSpectralGap.hasGap_of_oneParticle_ne_zero m hm
    (massShellRestriction m hm f) hf

private theorem hasGap_of_le {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (E : BorelPVM H)
    {d D : ℝ} (hd : 0 < d) (hle : d ≤ D) (hgap : E.HasGap D) : E.HasGap d := by
  refine ⟨hd, ?_, ?_⟩
  · intro S hS hsub
    exact hgap.2.1 S hS (fun x hx => ⟨(hsub hx).1, lt_of_lt_of_le (hsub hx).2 hle⟩)
  · intro hzero
    exact hgap.2.2 (E.proj_subset_zero measurableSet_Ici measurableSet_Ici
      (fun x hx => le_trans hle hx) hzero)

theorem constructedEnergy_hasGap_mass (m : ℝ) (hm : 0 < m) :
    ((ScalarJointSpectralConstruction.pvm m).marginalPVMB 0).HasGap m := by
  apply hasGap_of_le _ hm _ (constructedEnergy_hasGap m hm)
  nlinarith [Real.pi_gt_three]

theorem freeScalarField_massGap_unconditional (m : ℝ) (hm : 0 < m) :
    (freeScalarField m hm).hasMassGap m := by
  let qft := freeScalarField m hm
  have hnt : Nontrivial (BoseFockSpace (OneParticleSpace m hm)) := by
    refine ⟨⟨BoseFockSpace.vacuum (OneParticleSpace m hm), 0, ?_⟩⟩
    intro h
    have hn := BoseFockSpace.vacuum_norm (OneParticleSpace m hm)
    rw [h, norm_zero] at hn
    exact zero_ne_one hn
  letI : Nontrivial (ScalarFockSpace m hm) := hnt
  let E : SpectralMeasureB (qft.energyMomentumOp 0) (qft.momentum_selfAdjoint 0) :=
    ⟨qft.jointSpectralMeasure.pvm.marginalPVMB 0, qft.jointSpectralMeasure.represents 0⟩
  have hE : HasMassGapB (qft.energyMomentumOp 0) (qft.momentum_selfAdjoint 0) E m :=
    constructedEnergy_hasGap_mass m hm
  exact hasMassGapB_witness_independent hE

example : ((ScalarJointSpectralConstruction.pvm 1).marginalPVMB 0).HasGap
    (2 * Real.pi) := by
  simpa only [mul_one] using constructedEnergy_hasGap 1 zero_lt_one

example : (freeScalarField 1 zero_lt_one).hasMassGap 1 :=
  freeScalarField_massGap_unconditional 1 zero_lt_one

assert_pure_kernel constructedEnergy_hasGap
assert_pure_kernel constructedEnergy_hasGap_mass
assert_pure_kernel hasGap_of_le
assert_no_sorry freeScalarField_massGap_unconditional
assert_pure_kernel freeScalarField_massGap_unconditional

end PhysProof
