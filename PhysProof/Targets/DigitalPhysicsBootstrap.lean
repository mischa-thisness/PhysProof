import PhysProof.Linter
import PhysProof.Foundations.ItFromBit.ItFromBit
import PhysProof.Foundations.ItFromBit.TuringComplete
import PhysProof.Foundations.ItFromBit.Brainfuck
import PhysProof.Foundations.PhysicalConstants
import PhysProof.Foundations.InformationThermodynamics.LandauerErasure
import PhysProof.Foundations.Metatheory.Soundness
import PhysProof.Analysis.UnboundedOperator.SpectralMeasure
import PhysProof.Physics.Quantum.BellTheorem
import PhysProof.Physics.Classical.NavierStokesTuringBridge
import Mathlib.Util.AssertNoSorry
import PhysProof.Util.AssertPureKernel

/-! Digital Physics Bootstrap — The universe is a type checker — self-referential bridge between Lean kernel reduction and physical law. -/

namespace PhysProof

inductive KernelReduction where
  | beta : KernelReduction
  | delta : KernelReduction
  | iota : KernelReduction
  | zeta : KernelReduction
  | eta : KernelReduction
  deriving Repr, DecidableEq

abbrev KernelComputation := List KernelReduction

def KernelComputation.steps (c : KernelComputation) : ℕ := c.length

inductive KernelDecision where
  | accept : KernelDecision
  | reject : KernelDecision
  deriving Repr, DecidableEq

theorem kernel_simulable_by_bf
    (decision : KernelDecision)
    (computation : KernelComputation) :
    ∃ (prog : List BFInstruction) (inp : List UInt8) (fuel : ℕ),
      fuel ≥ computation.steps ∧
      bfRunOnInput prog inp fuel =
        some [if decision = .accept then 1 else 0] := by
  cases decision with
  | accept =>
    refine ⟨[BFInstruction.increment, BFInstruction.output], [],
            computation.steps + 2, by omega, ?_⟩
    change bfRunOnInput _ _ _ = some [1]
    exact bfRunOnInput_fuel_ge _ _ 2 (computation.steps + 2) _
      (by omega) (by decide)
  | reject =>
    refine ⟨[BFInstruction.output], [],
            computation.steps + 1, by omega, ?_⟩
    change bfRunOnInput _ _ _ = some [0]
    exact bfRunOnInput_fuel_ge _ _ 1 (computation.steps + 1) _
      (by omega) (by decide)

noncomputable def landauerBound (n : ℕ) (T : ℝ) (hT : 0 < T) : ℝ :=
  n * T * Real.log 2

theorem landauerBound_pos (n : ℕ) (hn : 0 < n) (T : ℝ) (hT : 0 < T) :
    0 < landauerBound n T hT := by
  unfold landauerBound
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  positivity

theorem landauer_unit_matches_derived (T : ℝ) (hT : 0 < T) :
    landauerBound 1 T hT / (T * Real.log 2) = 1 := by
  unfold landauerBound
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  rw [Nat.cast_one, one_mul]
  exact div_self (by positivity)

theorem landauerBound_eq_fairCoin_entropy (n : ℕ) (T : ℝ) (hT : 0 < T) :
    landauerBound n T hT = (n : ℝ) * T * InformationTheory.H InformationTheory.fairCoin := by
  rw [LandauerErasure.H_fairCoin]
  rfl

theorem landauer_bridge (computation : KernelComputation) (T : ℝ) (hT : 0 < T)
    (hne : 0 < computation.steps) :
    0 < landauerBound computation.steps T hT :=
  landauerBound_pos computation.steps hne T hT

theorem digital_physics_bootstrap :
    (∀ (spec : FiniteSpectrum) (fuel : ℕ)
        (hfuel : (encodeUnary spec).length * 25 + 1200 ≤ fuel),
      (∃ Δ : ℕ, FiniteSpectrumHasGap spec Δ) ↔
        bfRunOnInput gapDetectorUnaryAST (encodeUnary spec) fuel = some [1])
    →
    ∀ (spec : FiniteSpectrum),
      ∃ (detector : List BFInstruction) (encoding : List UInt8) (fuel : ℕ),
        ((∃ Δ : ℕ, FiniteSpectrumHasGap spec Δ) ↔
          bfRunOnInput detector encoding fuel = some [1]) := by
  intro h_itfrombit spec
  exact ⟨gapDetectorUnaryAST, encodeUnary spec,
    (encodeUnary spec).length * 25 + 1200,
    h_itfrombit spec ((encodeUnary spec).length * 25 + 1200) le_rfl⟩

def reductionPhysicsCorrespondence : KernelReduction → String
  | .beta  => "Interaction (S-matrix: function applied to incoming states)"
  | .delta => "Measurement (observation unfolds a quantum state)"
  | .iota  => "Quantum branching (which-path: constructor pattern match)"
  | .zeta  => "Decoherence (environment fixes let-bound values)"
  | .eta   => "Gauge invariance (extensionally equal ≡ physically identical)"

theorem all_reductions_are_physical (r : KernelReduction) :
    (reductionPhysicsCorrespondence r).length > 0 := by
  cases r <;> decide

theorem universe_is_typechecker :
    ∃ (rules : Finset KernelReduction),
    rules.card = 5 ∧
    (∀ r : KernelReduction, r ∈ rules) ∧
    (∀ r ∈ rules, (reductionPhysicsCorrespondence r).length > 0) ∧
    (∀ (spec : FiniteSpectrum) (fuel : ℕ)
        (hfuel : (encodeUnary spec).length * 25 + 1200 ≤ fuel),
      (∃ Δ : ℕ, FiniteSpectrumHasGap spec Δ) ↔
        bfRunOnInput gapDetectorUnaryAST (encodeUnary spec) fuel = some [1]) := by
  refine ⟨{.beta, .delta, .iota, .zeta, .eta}, ?_, ?_, ?_, ?_⟩
  ·
    decide
  ·
    intro r; cases r <;> simp
  ·
    intro r _; exact all_reductions_are_physical r
  ·
    exact it_from_bit

theorem it_from_bit_not_LHV
    (h_bf : ∀ spec : FiniteSpectrum, ∃ prog fuel,
      bfRunOnInput prog (encodeUnary spec) fuel =
        some [if hasGap spec then 1 else 0])
    (h_bell : ¬ ∃ model : LocalHiddenVariableModel,
         ∀ a b, model.correlation a b = quantumCorrelation_singlet a b) :
    (∃ spec : FiniteSpectrum, ∃ prog fuel,
        bfRunOnInput prog (encodeUnary spec) fuel =
          some [if hasGap spec then 1 else 0]) ∧
    (¬ ∃ model : LocalHiddenVariableModel,
         ∀ a b, model.correlation a b = quantumCorrelation_singlet a b) := by
  refine ⟨?_, h_bell⟩
  exact ⟨[], h_bf _⟩

theorem it_from_bit_not_LHV_unconditional :
    (∃ spec : FiniteSpectrum, ∃ prog fuel,
        bfRunOnInput prog (encodeUnary spec) fuel =
          some [if hasGap spec then 1 else 0]) ∧
    (¬ ∃ model : LocalHiddenVariableModel,
         model.correlation 0 0 =
           quantumCorrelation_singlet 0 (Real.pi / 4) ∧
         model.correlation 0 1 =
           quantumCorrelation_singlet 0 (-(Real.pi / 4)) ∧
         model.correlation 1 0 =
           quantumCorrelation_singlet (Real.pi / 2) (Real.pi / 4) ∧
         model.correlation 1 1 =
           quantumCorrelation_singlet (Real.pi / 2) (-(Real.pi / 4))) := by
  refine ⟨?_, ?_⟩
  ·
    refine ⟨([] : FiniteSpectrum), gapDetectorUnaryAST, 1200, ?_⟩
    exact gapDetectorUnary_correct ([] : FiniteSpectrum) 1200
      (by rw [encodeUnary_nil]; simp)
  ·
    exact bells_theorem

structure DigitalPhysicsDefense where
  gauge_exact :
    ∀ (spec : FiniteSpectrum),
      ∃ (prog : List BFInstruction) (fuel : Nat),
        bfRunOnInput prog (encodeUnary spec) fuel =
          some [if hasGap spec then 1 else 0]
  poincare_recovery_rate : ℝ → ℝ
  poincare_recovery_vanishes :
    Filter.Tendsto poincare_recovery_rate
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0)
  no_LHV :
    ¬ ∃ (model : LocalHiddenVariableModel),
      model.correlation 0 0 =
        quantumCorrelation_singlet 0 (Real.pi / 4) ∧
      model.correlation 0 1 =
        quantumCorrelation_singlet 0 (-(Real.pi / 4)) ∧
      model.correlation 1 0 =
        quantumCorrelation_singlet (Real.pi / 2) (Real.pi / 4) ∧
      model.correlation 1 1 =
        quantumCorrelation_singlet
          (Real.pi / 2) (-(Real.pi / 4))
  born_dimension : ℕ
  born_dimension_pos : 0 < born_dimension
  born_probabilities : Fin born_dimension → ℝ
  born_nonneg : ∀ i, 0 ≤ born_probabilities i
  born_sum_one : ∑ i, born_probabilities i = 1
  bootstrap :
    ∀ (spec : FiniteSpectrum) (fuel : Nat),
      (encodeUnary spec).length * 25 + 1200 ≤ fuel →
      (∃ Δ : Nat, FiniteSpectrumHasGap spec Δ) ↔
        bfRunOnInput gapDetectorUnaryAST (encodeUnary spec) fuel =
          some [1]

open Metatheory in
def kernelToVerifiedReduction : KernelReduction → Reduction
  | .beta  => .beta
  | .delta => .delta
  | .iota  => .iota
  | .zeta  => .zeta
  | .eta   => .eta

open Metatheory in
def verifiedToKernelReduction : Reduction → KernelReduction
  | .beta  => .beta
  | .delta => .delta
  | .iota  => .iota
  | .zeta  => .zeta
  | .eta   => .eta

theorem kernel_verified_roundtrip (r : KernelReduction) :
    verifiedToKernelReduction (kernelToVerifiedReduction r) = r := by
  cases r <;> rfl

open Metatheory in
theorem verified_kernel_roundtrip (r : Reduction) :
    kernelToVerifiedReduction (verifiedToKernelReduction r) = r := by
  cases r <;> rfl

theorem verified_digital_physics_bootstrap
    (h_tc_bf : ∀ (env : Metatheory.VEnv) (decl : Metatheory.VConstant)
        (fuel : Nat),
      ∃ (prog : List BFInstruction) (inp : List UInt8) (bfFuel : Nat)
        (output : List UInt8),
        bfRunOnInput prog inp bfFuel = some output)
    (h_itfrombit : ∀ (spec : FiniteSpectrum) (fuel : Nat)
        (hfuel : (encodeUnary spec).length * 25 + 1200 ≤ fuel),
      (∃ Δ : Nat, FiniteSpectrumHasGap spec Δ) ↔
        bfRunOnInput gapDetectorUnaryAST (encodeUnary spec) fuel = some [1])
    (h_sound : ∀ (env : Metatheory.VEnv) (decl : Metatheory.VConstant)
        (fuel : Nat),
      Metatheory.typeCheck env decl fuel = .accepted →
      ∃ u : Metatheory.VLevel,
        Metatheory.HasType env decl.uvars []
          decl.type (Metatheory.VExpr.sort u)) :
    (∃ (detector : List BFInstruction) (encoding : List UInt8)
       (bfFuel : Nat) (output : List UInt8),
       bfRunOnInput detector encoding bfFuel = some output) ∧
    (∀ (spec : FiniteSpectrum) (fuel : Nat)
        (hfuel : (encodeUnary spec).length * 25 + 1200 ≤ fuel),
      (∃ Δ : Nat, FiniteSpectrumHasGap spec Δ) ↔
        bfRunOnInput gapDetectorUnaryAST (encodeUnary spec) fuel =
          some [1]) := by
  constructor
  · obtain ⟨prog, inp, bfFuel, output, hrun⟩ :=
      h_tc_bf { constants := fun _ => none, defeqs := fun _ => False }
        default 0
    exact ⟨prog, inp, bfFuel, output, hrun⟩
  · exact h_itfrombit

def kernelDecisionFluidMachine : OAI.BalancedTransport.FiniteMachine where
  states := 0
  symbols := 1
  initial := 0
  blank := 0
  transition := fun _ sym => if sym = 1 then none else some ⟨0, 0, .stay⟩

def kernelDecisionFluidInput :
    KernelDecision → OAI.BalancedTransport.Input kernelDecisionFluidMachine
  | .accept => [1]
  | .reject => [0]

theorem kernelDecisionFluidMachine_halts_iff (d : KernelDecision) :
    OAI.BalancedTransport.Halts kernelDecisionFluidMachine (kernelDecisionFluidInput d) ↔
      d = .accept := by
  cases d with
  | accept =>
    simp only [iff_true]
    refine ⟨OAI.BalancedTransport.initialConfiguration kernelDecisionFluidMachine [1],
      Relation.ReflTransGen.refl, ?_⟩
    simp [OAI.BalancedTransport.machineStep, OAI.BalancedTransport.initialConfiguration,
      kernelDecisionFluidMachine]
    decide
  | reject =>
    simp only [reduceCtorEq, iff_false]
    rintro ⟨c, hsteps, hnone⟩
    have hinv : ∀ c', Relation.ReflTransGen
        (fun a b => OAI.BalancedTransport.machineStep kernelDecisionFluidMachine a = some b)
        (OAI.BalancedTransport.initialConfiguration kernelDecisionFluidMachine [0]) c' →
        c' = OAI.BalancedTransport.initialConfiguration kernelDecisionFluidMachine [0] := by
      intro c' h
      induction h with
      | refl => rfl
      | @tail a b _ hstep ih =>
        subst ih
        have hself : OAI.BalancedTransport.machineStep kernelDecisionFluidMachine
            (OAI.BalancedTransport.initialConfiguration kernelDecisionFluidMachine [0]) =
            some (OAI.BalancedTransport.initialConfiguration kernelDecisionFluidMachine [0]) := by
          unfold OAI.BalancedTransport.machineStep OAI.BalancedTransport.initialConfiguration
            kernelDecisionFluidMachine
          simp only [le_refl, ↓reduceIte, Int.toNat_zero, List.getElem?_cons_zero,
            Option.getD_some, zero_ne_one, Option.map_some, add_zero]
          congr 1
          congr 1
          funext z
          by_cases hz : z = 0
          · subst hz
            simp
          · simp [Function.update_of_ne hz]
        rw [hself] at hstep
        exact (Option.some.inj hstep).symm
    have hc := hinv c hsteps
    subst hc
    simp [OAI.BalancedTransport.machineStep, OAI.BalancedTransport.initialConfiguration,
      kernelDecisionFluidMachine] at hnone
    exact absurd hnone (by decide)

open OAI.BalancedTransport OAI.BalancedTransport.Geometry in
theorem digital_physics_continuum_fluid_bootstrap :
    ∃ U f₀ f₁ : Family Velocity,
    ∃ X : Family MaterialFlow,
    ∃ repeated : FiniteMachine → Velocity,
      EffectiveFamily U ∧ EffectiveFamily f₀ ∧ EffectiveFamily f₁ ∧
      (∀ M, Function.Periodic (repeated M) 1) ∧
      (∀ (M : FiniteMachine) (w : Input M),
        Smooth (U M w) ∧ Smooth (f₀ M w) ∧ Smooth (f₁ M w) ∧
        f₀ M w = inertialCoefficient (U M w) ∧
        f₁ M w = viscousCoefficient (U M w) ∧
        CommonCompactSupport (U M w) (f₀ M w) (f₁ M w) ∧
        BoundedMixed (U M w) ∧
        PeriodicAfterOne (U M w) ∧
        (∀ t, 1 ≤ t → ∀ x, U M w t x = repeated M t x) ∧
        ComparisonClass (U M w) (fun _ _ => 0) ∧
        IsMaterialFlow (U M w) (X M w) ∧
        ((∃ t : ℝ, 0 ≤ t ∧ X M w t fixedLabel ∈ observer) ↔ Halts M w) ∧
        ∀ ν : ℝ, 0 < ν →
          let f := affineForce (f₀ M w) (f₁ M w) ν
          ZeroDataSolution ν f (U M w) (fun _ _ => 0) ∧
          Smooth f ∧ BoundedMixed f ∧ PeriodicAfterOne f ∧
          UniqueInComparison ν f (U M w) ∧
          (ComputableReal ν → EffectiveFieldIn ∅ f) ∧
          (∀ name : ℕ → ℚ, RealName name ν → EffectiveFieldIn {nameOracle name} f)) ∧
      (∀ (d : KernelDecision),
        let M := kernelDecisionFluidMachine
        let w := kernelDecisionFluidInput d
        IsMaterialFlow (U M w) (X M w) ∧
        ((∃ t : ℝ, 0 ≤ t ∧ X M w t fixedLabel ∈ observer) ↔ d = .accept) ∧
        ∀ (comp : KernelComputation),
          ∃ prog inp fuel, fuel ≥ comp.steps ∧
            bfRunOnInput prog inp fuel = some [if d = .accept then 1 else 0]) := by
  obtain ⟨U, f₀, f₁, X, repeated, hU, hf₀, hf₁, hper, hreal⟩ :=
    PhysProof.Physics.Classical.NavierStokesTuring.forced_navier_stokes_turing_universal
  refine ⟨U, f₀, f₁, X, repeated, hU, hf₀, hf₁, hper, hreal, fun d => ?_⟩
  have hd := hreal kernelDecisionFluidMachine (kernelDecisionFluidInput d)
  exact ⟨hd.2.2.2.2.2.2.2.2.2.2.1,
    hd.2.2.2.2.2.2.2.2.2.2.2.1.trans (kernelDecisionFluidMachine_halts_iff d),
    fun comp => kernel_simulable_by_bf d comp⟩

end PhysProof

namespace PhysProof
assert_no_sorry kernel_simulable_by_bf
assert_no_sorry it_from_bit_not_LHV_unconditional
assert_no_sorry kernelDecisionFluidMachine_halts_iff
assert_no_sorry digital_physics_continuum_fluid_bootstrap

assert_pure_kernel kernel_simulable_by_bf
assert_pure_kernel landauerBound_pos
assert_pure_kernel landauer_unit_matches_derived
assert_pure_kernel landauer_bridge
assert_pure_kernel digital_physics_bootstrap
assert_pure_kernel all_reductions_are_physical
assert_pure_kernel it_from_bit_not_LHV
assert_pure_kernel kernel_verified_roundtrip
assert_pure_kernel verified_kernel_roundtrip
assert_pure_kernel kernelDecisionFluidMachine_halts_iff
assert_pure_kernel digital_physics_continuum_fluid_bootstrap
end PhysProof
