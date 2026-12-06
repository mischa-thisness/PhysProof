import PhysProof.Physics.QFT.Constructive.WilsonGibbsMeasure
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Util.AssertNoSorry
import PhysProof.Util.AssertPureKernel

/-! road-003 U4b sub-unit (ii), the reduction step — the missing brick that turns an expectation against the CONSTRUCTED Gibbs measure back into an integral against its base measure. -/

namespace PhysProof
namespace WilsonGibbs

open MeasureTheory

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [Nonempty X]
  [MeasurableSpace X] [BorelSpace X]

theorem integral_gibbsMeasure (μ : Measure X) [IsProbabilityMeasure μ]
    (S : X → ℝ) (hS : Continuous S) (β : ℝ) (g : X → ℝ) :
    ∫ x, g x ∂(gibbsMeasure μ S β)
      = (partitionZ μ S β)⁻¹ * ∫ x, Real.exp (-β * S x) * g x ∂μ := by
  have hZ : 0 < partitionZ μ S β := partitionZ_pos μ S hS β
  have hmeas : Measurable fun x => ENNReal.ofReal (Real.exp (-β * S x)) :=
    (Real.measurable_exp.comp
      ((measurable_const.mul hS.measurable))).ennreal_ofReal
  have hlt : ∀ᵐ x ∂μ, ENNReal.ofReal (Real.exp (-β * S x)) < ⊤ :=
    Filter.Eventually.of_forall fun x => ENNReal.ofReal_lt_top
  rw [gibbsMeasure, integral_smul_measure,
    integral_withDensity_eq_integral_toReal_smul hmeas hlt]
  have hdens : ∀ x, (ENNReal.ofReal (Real.exp (-β * S x))).toReal • g x
      = Real.exp (-β * S x) * g x := by
    intro x
    rw [ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul]
  simp only [hdens]
  rw [ENNReal.toReal_inv, ENNReal.toReal_ofReal hZ.le, smul_eq_mul]

theorem gibbs_expectation_pos_iff (μ : Measure X) [IsProbabilityMeasure μ]
    (S : X → ℝ) (hS : Continuous S) (β : ℝ) (g : X → ℝ) :
    0 < ∫ x, g x ∂(gibbsMeasure μ S β)
      ↔ 0 < ∫ x, Real.exp (-β * S x) * g x ∂μ := by
  rw [integral_gibbsMeasure μ S hS β g]
  exact mul_pos_iff_of_pos_left (inv_pos.mpr (partitionZ_pos μ S hS β))

section Wilson

open WilsonConfiguration

variable {N : ℕ} {E : Type*} [Fintype E]

theorem integral_wilsonGibbs (P : Finset (Fin 4 → E × Bool)) (β : ℝ)
    (g : ConfigSpace N E → ℝ) :
    ∫ U, g U ∂(wilsonGibbs (N := N) (E := E) P β)
      = (partitionZ (configMeasure N E) (wilsonGibbsAction P) β)⁻¹
        * ∫ U, Real.exp (-β * wilsonGibbsAction P U) * g U ∂(configMeasure N E) :=
  integral_gibbsMeasure (configMeasure N E) (wilsonGibbsAction P)
    (continuous_wilsonGibbsAction P) β g

theorem wilsonGibbs_expectation_pos_iff (P : Finset (Fin 4 → E × Bool)) (β : ℝ)
    (g : ConfigSpace N E → ℝ) :
    0 < ∫ U, g U ∂(wilsonGibbs (N := N) (E := E) P β)
      ↔ 0 < ∫ U, Real.exp (-β * wilsonGibbsAction P U) * g U
              ∂(configMeasure N E) :=
  gibbs_expectation_pos_iff (configMeasure N E) (wilsonGibbsAction P)
    (continuous_wilsonGibbsAction P) β g

end Wilson

end WilsonGibbs
end PhysProof

namespace PhysProof.WilsonGibbs
assert_no_sorry integral_gibbsMeasure
assert_no_sorry gibbs_expectation_pos_iff
assert_no_sorry integral_wilsonGibbs
assert_no_sorry wilsonGibbs_expectation_pos_iff
end PhysProof.WilsonGibbs

namespace PhysProof.WilsonGibbs
assert_pure_kernel integral_gibbsMeasure
assert_pure_kernel gibbs_expectation_pos_iff
assert_pure_kernel integral_wilsonGibbs
assert_pure_kernel wilsonGibbs_expectation_pos_iff
end PhysProof.WilsonGibbs
