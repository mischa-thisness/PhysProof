import Mathlib.Util.AssertNoSorry
import OAI.Probability.MemoryPrecision.Main
import PhysProof.Util.AssertPureKernel

/-! Memory Precision Learning Bridge — Exponentially small high-precision learning success under bounded memory and linear-log sample lower bound from streaming Gaussian observations. -/

namespace PhysProof.Foundations.Complexity.MemoryPrecision

open MeasureTheory
open scoped ENNReal

noncomputable section

universe u

theorem memory_precision_cube_sample_lower_bound :
    ∃ D : ℝ, Real.exp 1 ≤ D ∧ ∃ d₀ : ℕ, ∃ hd₀ : 16 ≤ d₀, ∃ c : ℝ, 0 < c ∧
      ∀ d M T : ℕ, ∀ hd : d₀ ≤ d, M ≤ d^2 → ∀ ε : ℝ, 0 < ε → ε ≤ 1/10 →
      ∀ (Ω : Type u) [MeasurableSpace Ω] (ρ : Measure Ω), IsProbabilityMeasure ρ →
      ∀ K : Ω → OAI.MemoryPrecision.Kernel.Policy d M T,
        OAI.MemoryPrecision.Kernel.Policy.ModelAdmissible.{u} K ρ →
        OAI.MemoryPrecision.Kernel.Policy.Success K ρ
          (OAI.MemoryPrecision.Kernel.CubePrior
            (OAI.MemoryPrecision.Kernel.cubePrior_dimension hd₀ hd)) ε ≤
            min 1 (ENNReal.ofReal
              (D^((d/2)*(OAI.MemoryPrecision.Kernel.BlockCount T ((d/2)/4)+1)) *
                ε^((d/2:ℕ)/4:ℝ))) ∧
        ((∀ signal : OAI.MemoryPrecision.Kernel.Sphere d,
          (2 : ℝ≥0∞) / 3 ≤
            (∫⁻ observation,
              OAI.MemoryPrecision.Kernel.Policy.experiment K
                (OAI.MemoryPrecision.Kernel.Policy.angleTest ε) (signal, observation)
              ∂ρ.prod (OAI.MemoryPrecision.Kernel.RowLaw d T))) →
          c*(d:ℝ)*Real.log (1/ε) ≤ (T:ℝ)) :=
  OAI.MemoryPrecision.main.{u}.2.2.2.2.2.2.2.2.1

theorem memory_precision_sphere_stream_bound :
    ∃ C : ℝ, 0 < C ∧ ∃ d₀ : ℕ, 0 < d₀ ∧
      ∀ d M T : ℕ, d₀ ≤ d → ∀ ε : ℝ, 0 < ε → ε ≤ 1/10 →
      ∀ (Ω : Type u) [MeasurableSpace Ω] (ρ : Measure Ω), IsProbabilityMeasure ρ →
      ∀ L : Ω → OAI.MemoryPrecision.Kernel.Policy d M T,
        OAI.MemoryPrecision.Kernel.Policy.Admissible L ρ
          (OAI.MemoryPrecision.Kernel.UniformSphere d) →
        OAI.MemoryPrecision.Kernel.Policy.Success L ρ
          (OAI.MemoryPrecision.Kernel.UniformSphere d) ε ≤
            min 1 (ENNReal.ofReal
              ((2*ε*Real.exp
                (C*(1+(M:ℝ)/(d:ℝ)^2)*
                  (OAI.MemoryPrecision.Kernel.BlockCount T ((d-1)/8):ℝ)))^(((d:ℝ)-1)/2))) :=
  OAI.MemoryPrecision.main.{u}.2.2.2.2.2.2.2.2.2

assert_no_sorry memory_precision_cube_sample_lower_bound
assert_pure_kernel memory_precision_cube_sample_lower_bound
assert_no_sorry memory_precision_sphere_stream_bound
assert_pure_kernel memory_precision_sphere_stream_bound

end

end PhysProof.Foundations.Complexity.MemoryPrecision
