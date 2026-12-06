import PhysProof.Physics.QFT.FreeField.TubeDensity.Density

/-! Free Quantum Field Theory: Refutation — Formalizes `free_scalar_not_hasMassGap`, `witnessTubeDensity`, `free_scalar_not_hasMassGap_via_witness`. -/

namespace PhysProof.TubeDensity

open TubeDensityReduction

theorem free_scalar_not_hasMassGap :
    ∀ (m : ℝ) (hm : 0 < m) (Δ : ℝ), ¬ (FreeScalarVacuumAlgebraNet.theory m hm).hasMassGap Δ :=
  fun m hm => not_hasMassGap_of_oneParticleTubeDensity m hm (oneParticleTubeDensity m hm)

theorem witnessTubeDensity (m : ℝ) (hm : 0 < m) : WitnessTubeDensity m hm :=
  witnessTubeDensity_of_density m hm (oneParticleTubeDensity m hm)

theorem symplecticTubeUniqueness (m : ℝ) (hm : 0 < m) : SymplecticTubeUniqueness m hm :=
  (oneParticleTubeDensity_iff_symplecticTubeUniqueness m hm).mp (oneParticleTubeDensity m hm)

theorem free_scalar_not_hasMassGap_via_witness :
    ∀ (m : ℝ) (hm : 0 < m) (Δ : ℝ), ¬ (FreeScalarVacuumAlgebraNet.theory m hm).hasMassGap Δ :=
  fun m hm Δ => not_hasMassGap_of_witnessTubeDensity m hm (witnessTubeDensity m hm) Δ

theorem free_scalar_not_hasMassGap_via_symplectic :
    ∀ (m : ℝ) (hm : 0 < m) (Δ : ℝ), ¬ (FreeScalarVacuumAlgebraNet.theory m hm).hasMassGap Δ :=
  fun m hm => not_hasMassGap_of_symplecticTubeUniqueness m hm (symplecticTubeUniqueness m hm)

assert_pure_kernel free_scalar_not_hasMassGap
assert_pure_kernel oneParticleTubeDensity
assert_pure_kernel witnessTubeDensity
assert_pure_kernel symplecticTubeUniqueness
assert_pure_kernel regularizedCoefficient_transmutation
assert_pure_kernel unique_continuation_of_transmutation
assert_pure_kernel TubeDensityReduction.not_hasMassGap_of_oneParticleTubeDensity
assert_pure_kernel TubeDensityReduction.oneParticleTubeDensity_iff_symplecticTubeUniqueness

end PhysProof.TubeDensity
