module

public meta import Mathlib.Util.AssertNoSorry
public import OAI.MathematicalPhysics.NewtonianGravity.Four.NewtonianHaltingProbability
public meta import PhysProof.Util.AssertPureKernel
meta import PhysProof.Linter
meta import PhysProof.Axioms.LiveAxiomInventory

/-! Newtonian Halting Bridge — 2D/3D n>=6 mass-1/n stdGaussian unit-time survival halting prob. -/

public section

namespace PhysProof.AlgorithmicInfo.NewtonianGravityHalting

noncomputable section

open Set MeasureTheory
open OAI.MathematicalPhysics.NewtonianGravity (V)
open OAI.MathematicalPhysics.NewtonianMotion (IsNewtonianMotion PrefixMachine)

open Classical in
theorem newtonian_gravity_gaussian_halting_probability {n d : ℕ}
    (hn : 6 ≤ n) (hd : d = 2 ∨ d = 3)
    (velocity : Bool) (i : Fin n) (j : Fin d) :
    let g := Measure.pi fun _ : Fin n => ProbabilityTheory.stdGaussian (V d)
    let μ := g.prod g
    let survives := fun z f => IsNewtonianMotion (fun _ : Fin n => 1 / (n : ℝ))
      (d := d) z (Icc 0 1) f
    let decode := fun x : ℝ => padicValNat 2 (Nat.log 2 (Nat.log 2 ⌊|x|⌋₊))
    ∃ U : PrefixMachine, U.Universal ∧
      μ.real {z | ∃ f, survives z f} =
        ∑' p, (if U.halts p then (2⁻¹ : ℝ) ^ p.length else 0) ∧
      ∀ w, μ.real {z | ∃ f, survives z f ∧
        decode ((if velocity then (f 1).2 else (f 1).1) i j) = w} =
          ∑' p, if U.outputs p w then (2⁻¹ : ℝ) ^ p.length else 0 :=
  OAI.MathematicalPhysics.NewtonianMotion.gaussianHaltingProbability hn hd velocity i j

assert_pure_kernel newtonian_gravity_gaussian_halting_probability
assert_shard_nolint_and_underscore_hyps_confined
#lint only unusedPhysicsHyp sorryInDef in PhysProof

end

end PhysProof.AlgorithmicInfo.NewtonianGravityHalting

end
