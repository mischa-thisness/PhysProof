module

public meta import Mathlib.Util.AssertNoSorry
public import OAI.MathematicalPhysics.NewtonianGravity.One.SuperhyperbolicEscapeThreshold
public meta import PhysProof.Util.AssertPureKernel
meta import PhysProof.Linter
meta import PhysProof.Axioms.LiveAxiomInventory

/-! Newtonian Escape Thresholds Bridge — Sharp 2D/3D positive-mass 4-5 and 5-6 body thresholds. -/

public section

namespace PhysProof.Gravity.NewtonianEscapeThresholds

noncomputable section

open Set Filter Topology MeasureTheory
open OAI.MathematicalPhysics.NewtonianGravity (Phase Mass)
open OAI.MathematicalPhysics.NewtonianMotion (IsNewtonianMotion)

theorem newtonian_five_body_almost_everywhere_complete {n d : ℕ}
    (hn : 2 ≤ n) (hn' : n ≤ 5) (hd : d = 2 ∨ d = 3)
    (m : Mass (Fin n)) (hm : ∀ i, 0 < m i) :
    ∀ᵐ z : Phase (Fin n) d ∂volume, ∃ f, IsNewtonianMotion m z univ f :=
  OAI.MathematicalPhysics.NewtonianMotion.almostEverywhereComplete hn hn' hd m hm

theorem newtonian_six_body_positive_volume_escape {n d : ℕ}
    (hn : 6 ≤ n) (hd : d = 2 ∨ d = 3) (m : Mass (Fin n)) (hm : ∀ i, 0 < m i)
    (a b : ℝ) (ha : 0 ≤ a) (hab : a < b) :
    0 < volume {z : Phase (Fin n) d | ∃ T ∈ Ioo a b, ∃ f,
      IsNewtonianMotion m z (Ico 0 T) f ∧
      Tendsto (fun t => Metric.diam (range (f t).1)) (𝓝[<] T) atTop} :=
  OAI.MathematicalPhysics.NewtonianMotion.positiveVolumeEscape hn hd m hm a b ha hab

theorem newtonian_four_body_almost_everywhere_asymptotic_velocity {n d : ℕ}
    (hn : 2 ≤ n) (hn' : n ≤ 4) (hd : d = 2 ∨ d = 3)
    (m : Mass (Fin n)) (hm : ∀ i, 0 < m i) :
    ∀ᵐ z : Phase (Fin n) d ∂volume, ∃ f, IsNewtonianMotion m z univ f ∧
      (∃ v, Tendsto (fun t => t⁻¹ • (f t).1) atTop (𝓝 v)) ∧
      (∃ v, Tendsto (fun t => t⁻¹ • (f (-t)).1) atTop (𝓝 v)) :=
  OAI.MathematicalPhysics.NewtonianMotion.almostEverywhereAsymptoticVelocity hn hn' hd m hm

theorem newtonian_five_body_positive_volume_superhyperbolic {n d : ℕ}
    (hn : 5 ≤ n) (hd : d = 2 ∨ d = 3) (m : Mass (Fin n)) (hm : ∀ i, 0 < m i) :
    0 < volume {z : Phase (Fin n) d | ∃ f, IsNewtonianMotion m z univ f ∧
      Tendsto (fun t => Metric.diam (range (f t).1) / t) atTop atTop ∧
      Tendsto (fun t => Metric.diam (range (f (-t)).1) / t) atTop atTop} :=
  OAI.MathematicalPhysics.NewtonianMotion.positiveVolumeSuperhyperbolic hn hd m hm

theorem newtonian_sharp_escape_thresholds {d : ℕ} (hd : d = 2 ∨ d = 3) :
    (∀ {n : ℕ}, 2 ≤ n → n ≤ 5 → ∀ (m : Mass (Fin n)), (∀ i, 0 < m i) →
      ∀ᵐ z : Phase (Fin n) d ∂volume, ∃ f, IsNewtonianMotion m z univ f) ∧
    (∀ {n : ℕ}, 6 ≤ n → ∀ (m : Mass (Fin n)), (∀ i, 0 < m i) →
      ∀ (a b : ℝ), 0 ≤ a → a < b →
        0 < volume {z : Phase (Fin n) d | ∃ T ∈ Ioo a b, ∃ f,
          IsNewtonianMotion m z (Ico 0 T) f ∧
          Tendsto (fun t => Metric.diam (range (f t).1)) (𝓝[<] T) atTop}) ∧
    (∀ {n : ℕ}, 2 ≤ n → n ≤ 4 → ∀ (m : Mass (Fin n)), (∀ i, 0 < m i) →
      ∀ᵐ z : Phase (Fin n) d ∂volume, ∃ f, IsNewtonianMotion m z univ f ∧
        (∃ v, Tendsto (fun t => t⁻¹ • (f t).1) atTop (𝓝 v)) ∧
        (∃ v, Tendsto (fun t => t⁻¹ • (f (-t)).1) atTop (𝓝 v))) ∧
    (∀ {n : ℕ}, 5 ≤ n → ∀ (m : Mass (Fin n)), (∀ i, 0 < m i) →
      0 < volume {z : Phase (Fin n) d | ∃ f, IsNewtonianMotion m z univ f ∧
        Tendsto (fun t => Metric.diam (range (f t).1) / t) atTop atTop ∧
        Tendsto (fun t => Metric.diam (range (f (-t)).1) / t) atTop atTop}) :=
  ⟨fun hn hn' m hm => newtonian_five_body_almost_everywhere_complete hn hn' hd m hm,
   fun hn m hm a b ha hab => newtonian_six_body_positive_volume_escape hn hd m hm a b ha hab,
   fun hn hn' m hm => newtonian_four_body_almost_everywhere_asymptotic_velocity hn hn' hd m hm,
   fun hn m hm => newtonian_five_body_positive_volume_superhyperbolic hn hd m hm⟩

assert_pure_kernel newtonian_five_body_almost_everywhere_complete
assert_pure_kernel newtonian_six_body_positive_volume_escape
assert_pure_kernel newtonian_four_body_almost_everywhere_asymptotic_velocity
assert_pure_kernel newtonian_five_body_positive_volume_superhyperbolic
assert_pure_kernel newtonian_sharp_escape_thresholds
assert_shard_nolint_and_underscore_hyps_confined
#lint only unusedPhysicsHyp sorryInDef in PhysProof

end

end PhysProof.Gravity.NewtonianEscapeThresholds

end
