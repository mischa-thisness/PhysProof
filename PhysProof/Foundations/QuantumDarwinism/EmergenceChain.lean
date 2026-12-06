import PhysProof.Foundations.QuantumDarwinism.ObjectivityBound
import PhysProof.Physics.Quantum.JacobsonDerivation
import Mathlib.Util.AssertNoSorry
import PhysProof.Util.AssertPureKernel

/-! Classicality-to-Gravity Chain — The quantum-Darwinism-to-Einstein road stated as a type, at honest composition grade. -/

namespace PhysProof

namespace QuantumDarwinism

structure ClassicalityToGravityChain (N : ℕ) where
  setup : QDarwinismSetup N
  δ : ℝ
  R₀ : ℝ
  hobj : HasQuantumDarwinism setup δ R₀
  data : Jacobson.JacobsonData
  hClausius : Jacobson.ClausiusOnAllHorizons data

theorem chain_has_objectivity {N : ℕ} (c : ClassicalityToGravityChain N) :
    HasQuantumDarwinism c.setup c.δ c.R₀ := c.hobj

theorem chain_yields_einstein {N : ℕ} (c : ClassicalityToGravityChain N) :
    ∃ f : ℝ, ∀ u v : Fin 4 → ℝ,
      c.data.ricci.toFun u v =
        8 * Real.pi * c.data.G_newton * c.data.stressEnergy.toFun u v +
          f * Jacobson.minkowskiMetric.toFun u v :=
  Jacobson.jacobson_einstein_from_thermodynamics c.data c.hClausius

theorem classicality_and_gravity {N : ℕ}
    (c : ClassicalityToGravityChain N) :
    HasQuantumDarwinism c.setup c.δ c.R₀ ∧
      ∃ f : ℝ, ∀ u v : Fin 4 → ℝ,
        c.data.ricci.toFun u v =
          8 * Real.pi * c.data.G_newton * c.data.stressEnergy.toFun u v +
            f * Jacobson.minkowskiMetric.toFun u v :=
  ⟨chain_has_objectivity c, chain_yields_einstein c⟩

noncomputable def zeroForm : Jacobson.SymBilinForm where
  toFun := fun _ _ => 0
  symm := fun _ _ => rfl
  bilin_left := by intro a u v w; ring
  bilin_right := by intro a u v w; ring

noncomputable def flatVacuumData : Jacobson.JacobsonData where
  ricci := zeroForm
  stressEnergy := zeroForm
  G_newton := 1
  G_pos := one_pos

theorem flatVacuum_clausius :
    Jacobson.ClausiusOnAllHorizons flatVacuumData := by
  intro k _
  change zeroForm.eval k = 8 * Real.pi * 1 * zeroForm.eval k
  simp [zeroForm, Jacobson.SymBilinForm.eval]

noncomputable def flatChainProbe : ClassicalityToGravityChain 2 where
  setup := broadcastQubitSetup
  δ := 1/2
  R₀ := redundancy broadcastQubitSetup (1/2)
  hobj := le_refl _
  data := flatVacuumData
  hClausius := flatVacuum_clausius

example : ∃ f : ℝ, ∀ u v : Fin 4 → ℝ,
    flatChainProbe.data.ricci.toFun u v =
      8 * Real.pi * flatChainProbe.data.G_newton *
        flatChainProbe.data.stressEnergy.toFun u v +
        f * Jacobson.minkowskiMetric.toFun u v :=
  chain_yields_einstein flatChainProbe

end QuantumDarwinism

end PhysProof

namespace PhysProof
assert_no_sorry QuantumDarwinism.chain_has_objectivity
assert_no_sorry QuantumDarwinism.chain_yields_einstein
assert_no_sorry QuantumDarwinism.classicality_and_gravity
assert_no_sorry QuantumDarwinism.flatVacuum_clausius
end PhysProof

namespace PhysProof.QuantumDarwinism
assert_pure_kernel chain_yields_einstein
assert_pure_kernel classicality_and_gravity
assert_pure_kernel flatVacuum_clausius
end PhysProof.QuantumDarwinism
