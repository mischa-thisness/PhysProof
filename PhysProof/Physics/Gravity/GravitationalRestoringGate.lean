import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic
import PhysProof.Physics.Gravity.SoftenedNewtonianCompleteness
import PhysProof.Foundations.Metatheory.StatementCoupling
import PhysProof.Util.AssertPureKernel

/-! Gravitational Restoring Gate — Softened Newtonian pairwise input coupling plus bias drives an assumed 1D bistable switch-hold NAND model with uniform error across depth; blind mass contrast separates gravity from mass-blind mimics. -/

namespace PhysProof.Physics.Gravity.GravitationalRestoringGate

open PhysProof.Physics.Gravity.SoftenedNewtonianCompleteness

noncomputable section

def bitSign (b : Bool) : ℝ :=
  if b then 1 else -1

def nandBool (a b : Bool) : Bool :=
  !(a && b)

def mkVec3 (x y z : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 fun k : Fin 3 =>
    if k = 0 then x else if k = 1 then y else z

def gateMasses (m : ℝ) : Fin 3 → ℝ :=
  fun _ => m

def gateConfig (d L s₁ s₂ : ℝ) : Config 3 3 :=
  fun i =>
    if i = 0 then 0
    else if i = 1 then mkVec3 (-s₁ * d) L 0
    else mkVec3 (-s₂ * d) (-L) 0

def gravCoupling (G m d L r_min s : ℝ) : ℝ :=
  G * m * (s * d) / (Real.sqrt ((s * d) ^ 2 + L ^ 2 + r_min ^ 2)) ^ 3

def gravGateDrive (G m d L r_min s₁ s₂ : ℝ) : ℝ :=
  gravCoupling G m d L r_min (-s₁) + gravCoupling G m d L r_min (-s₂) +
    gravCoupling G m d L r_min 1

theorem softenedAccel_x_eq_gravCoupling_sum
    (G m d L r_min s₁ s₂ : ℝ) (hr : 0 < r_min) :
    (softenedAccel G (gateMasses m) r_min (gateConfig d L s₁ s₂) 0).ofLp 0 =
      gravCoupling G m d L r_min (-s₁) + gravCoupling G m d L r_min (-s₂) ∧
    (softenedAccel G (gateMasses m) r_min (gateConfig d L s₁ s₂) 0).ofLp 0 =
      -(gravCoupling G m d L r_min s₁ + gravCoupling G m d L r_min s₂) ∧
    0 < softenedDist r_min (gateConfig d L s₁ s₂ 0 - gateConfig d L s₁ s₂ 1) ∧
    0 < softenedDist r_min (gateConfig d L s₁ s₂ 0 - gateConfig d L s₁ s₂ 2) := by
  sorry

theorem gravGateDrive_nand_margin
    (G m d L r_min ε s₁ s₂ : ℝ) (a b : Bool)
    (hG : 0 < G) (hm : 0 < m) (hd : 0 < d) (hL : 2 * d ≤ L)
    (hε_le : ε ≤ 1 / 4)
    (hs₁ : |s₁ - bitSign a| ≤ ε) (hs₂ : |s₂ - bitSign b| ≤ ε) :
    0 < gravCoupling G m d L r_min 1 ∧
    |gravGateDrive G m d L r_min s₁ s₂| ≤ (7 / 2 : ℝ) * gravCoupling G m d L r_min 1 ∧
    (nandBool a b = true →
      (1 / 2 : ℝ) * gravCoupling G m d L r_min 1 ≤ gravGateDrive G m d L r_min s₁ s₂) ∧
    (nandBool a b = false →
      gravGateDrive G m d L r_min s₁ s₂ ≤ -(1 / 2 : ℝ) * gravCoupling G m d L r_min 1) := by
  sorry

def IsSwitchTrajectory (α F T : ℝ) (x : ℝ → ℝ) : Prop :=
  ∀ t ∈ Set.Icc (0 : ℝ) T, HasDerivAt x (α * x t * (1 - x t ^ 2) + F) t

def IsHoldTrajectory (α T : ℝ) (x : ℝ → ℝ) : Prop :=
  ∀ t ∈ Set.Icc (0 : ℝ) T, HasDerivAt x (α * x t * (1 - x t ^ 2)) t

def holdSol (α x₀ t : ℝ) : ℝ :=
  x₀ / Real.sqrt (x₀ ^ 2 + (1 - x₀ ^ 2) * Real.exp (-2 * α * t))

theorem bistable_switch_and_invariant_band
    (α F T s : ℝ) (x : ℝ → ℝ)
    (hs : s = 1 ∨ s = -1)
    (hF_lo : (1 / 2 : ℝ) * α ≤ s * F) (hF_hi : s * F ≤ (7 / 2 : ℝ) * α)
    (hT : 30 ≤ α * T)
    (hx : IsSwitchTrajectory α F T x) (hx0 : x 0 ∈ Set.Icc (-2 : ℝ) 2) :
    (∀ t ∈ Set.Icc (0 : ℝ) T, x t ∈ Set.Icc (-2 : ℝ) 2) ∧
    s * x T ∈ Set.Icc (1 : ℝ) 2 := by
  sorry

theorem bistable_switch_trajectory_exists
    (α F T x₀ : ℝ)
    (hF : |F| ≤ (7 / 2 : ℝ) * α)
    (hx₀ : x₀ ∈ Set.Icc (-2 : ℝ) 2) :
    ∃ x : ℝ → ℝ,
      x 0 = x₀ ∧
      IsSwitchTrajectory α F T x ∧
      ∀ t ∈ Set.Icc (0 : ℝ) T, x t ∈ Set.Icc (-2 : ℝ) 2 := by
  sorry

theorem bistable_hold_exact_solution_and_contraction
    (α T : ℝ) (hα : 0 < α) :
    (∀ x₀ : ℝ,
      IsHoldTrajectory α T (holdSol α x₀) ∧
      holdSol α x₀ 0 = x₀ ∧
      ∀ t ∈ Set.Icc (0 : ℝ) T, 0 < x₀ ^ 2 + (1 - x₀ ^ 2) * Real.exp (-2 * α * t)) ∧
    (∀ s : ℝ, (s = 1 ∨ s = -1) →
      ∀ x : ℝ → ℝ, IsHoldTrajectory α T x → s * x 0 ∈ Set.Icc (1 / 2 : ℝ) 2 →
        ∀ t ∈ Set.Icc (0 : ℝ) T,
          s * x t ∈ Set.Icc (1 / 2 : ℝ) 2 ∧
          (x t - s) ^ 2 ≤ Real.exp (-(3 / 2 : ℝ) * α * t) * (x 0 - s) ^ 2) := by
  sorry

set_option genInjectivity false in
set_option genSizeOfSpec false in
inductive NandCircuit (n : ℕ) : Type
  | input (i : Fin n) : NandCircuit n
  | nand (l r : NandCircuit n) : NandCircuit n

def evalCircuit {n : ℕ} (env : Fin n → Bool) : NandCircuit n → Bool
  | .input i => env i
  | .nand l r => nandBool (evalCircuit env l) (evalCircuit env r)

def GravGateStep (G m d L r_min T_sw T_hd : ℝ) (s₁ s₂ x₀ x_out : ℝ) : Prop :=
  x₀ ∈ Set.Icc (-2 : ℝ) 2 ∧
  ∃ (x_sw x_hd : ℝ → ℝ),
    x_sw 0 = x₀ ∧
    IsSwitchTrajectory (gravCoupling G m d L r_min 1)
      (gravGateDrive G m d L r_min s₁ s₂) T_sw x_sw ∧
    x_hd 0 = x_sw T_sw ∧
    IsHoldTrajectory (gravCoupling G m d L r_min 1) T_hd x_hd ∧
    x_hd T_hd = x_out

def GravCircuitEval {n : ℕ} (G m d L r_min T_sw T_hd : ℝ)
    (inputs : Fin n → ℝ) : NandCircuit n → ℝ → Prop
  | .input i, x_out => x_out = inputs i
  | .nand l r, x_out =>
      ∃ s₁ s₂ x₀ : ℝ,
        GravCircuitEval G m d L r_min T_sw T_hd inputs l s₁ ∧
        GravCircuitEval G m d L r_min T_sw T_hd inputs r s₂ ∧
        GravGateStep G m d L r_min T_sw T_hd s₁ s₂ x₀ x_out

theorem gravitational_two_child_fanout_restored
    (G m d L r_min ε T_sw T_hd : ℝ)
    (hG : 0 < G) (hm : 0 < m) (hd : 0 < d) (hL : 2 * d ≤ L)
    (hε_le : ε ≤ 1 / 4)
    (hT_sw : 30 ≤ gravCoupling G m d L r_min 1 * T_sw)
    (hT_hd : 1 ≤ ε ^ 2 * Real.exp ((3 / 2 : ℝ) * gravCoupling G m d L r_min 1 * T_hd)) :
    ∀ (a b c d_bit : Bool) (sa sb sc sd xP0 xL0 xR0 : ℝ),
      |sa - bitSign a| ≤ ε →
      |sb - bitSign b| ≤ ε →
      |sc - bitSign c| ≤ ε →
      |sd - bitSign d_bit| ≤ ε →
      xP0 ∈ Set.Icc (-2 : ℝ) 2 →
      xL0 ∈ Set.Icc (-2 : ℝ) 2 →
      xR0 ∈ Set.Icc (-2 : ℝ) 2 →
      (∃ xP xL xR : ℝ,
        GravGateStep G m d L r_min T_sw T_hd sa sb xP0 xP ∧
        GravGateStep G m d L r_min T_sw T_hd xP sc xL0 xL ∧
        GravGateStep G m d L r_min T_sw T_hd xP sd xR0 xR) ∧
      (∀ xP xL xR : ℝ,
        GravGateStep G m d L r_min T_sw T_hd sa sb xP0 xP →
        GravGateStep G m d L r_min T_sw T_hd xP sc xL0 xL →
        GravGateStep G m d L r_min T_sw T_hd xP sd xR0 xR →
        |xP - bitSign (nandBool a b)| ≤ ε ∧
        |xL - bitSign (nandBool (nandBool a b) c)| ≤ ε ∧
        |xR - bitSign (nandBool (nandBool a b) d_bit)| ≤ ε) := by
  sorry

theorem gravitational_nand_circuit_uniform_error
    {n : ℕ} (G m d L r_min ε T_sw T_hd : ℝ)
    (hG : 0 < G) (hm : 0 < m) (hd : 0 < d) (hL : 2 * d ≤ L)
    (hε_le : ε ≤ 1 / 4)
    (hT_sw : 30 ≤ gravCoupling G m d L r_min 1 * T_sw)
    (hT_hd : 1 ≤ ε ^ 2 * Real.exp ((3 / 2 : ℝ) * gravCoupling G m d L r_min 1 * T_hd))
    (C : NandCircuit n) (env : Fin n → Bool) (inputs : Fin n → ℝ)
    (hinputs : ∀ i : Fin n, |inputs i - bitSign (env i)| ≤ ε) :
    (∃ x_out : ℝ, GravCircuitEval G m d L r_min T_sw T_hd inputs C x_out) ∧
    (∀ x_out : ℝ, GravCircuitEval G m d L r_min T_sw T_hd inputs C x_out →
      |x_out - bitSign (evalCircuit env C)| ≤ ε) := by
  sorry

def mimicDrive (f_ext s₁ s₂ : ℝ) : ℝ :=
  f_ext * (-s₁ - s₂ + 1)

def MimicGateStep (m d L r_min f_ext T_sw T_hd : ℝ) (s₁ s₂ x₀ x_out : ℝ) : Prop :=
  x₀ ∈ Set.Icc (-2 : ℝ) 2 ∧
  ∃ (x_sw x_hd : ℝ → ℝ),
    x_sw 0 = x₀ ∧
    IsSwitchTrajectory f_ext
      (gravGateDrive 0 m d L r_min s₁ s₂ + mimicDrive f_ext s₁ s₂) T_sw x_sw ∧
    x_hd 0 = x_sw T_sw ∧
    IsHoldTrajectory f_ext T_hd x_hd ∧
    x_hd T_hd = x_out

def singleShellAccelX (G m d L r_min s : ℝ) : ℝ :=
  (softenedAccel G (gateMasses m) r_min (gateConfig d L s 0) 0).ofLp 0

theorem zero_gravity_accel_vanishes (m d L r_min s₁ s₂ s : ℝ) (hr : 0 < r_min) :
    softenedAccel 0 (gateMasses m) r_min (gateConfig d L s₁ s₂) 0 = 0 ∧
    gravCoupling 0 m d L r_min s = 0 ∧
    gravGateDrive 0 m d L r_min s₁ s₂ = 0 ∧
    0 < softenedDist r_min (gateConfig d L s₁ s₂ 0 - gateConfig d L s₁ s₂ 1) ∧
    0 < softenedDist r_min (gateConfig d L s₁ s₂ 0 - gateConfig d L s₁ s₂ 2) := by
  sorry

theorem mimic_indistinguishable_on_fanout_truth_table
    (m d L r_min f_ext ε T_sw T_hd : ℝ)
    (hr : 0 < r_min) (hf : 0 < f_ext) (hε_le : ε ≤ 1 / 4)
    (hT_sw : 30 ≤ f_ext * T_sw)
    (hT_hd : 1 ≤ ε ^ 2 * Real.exp ((3 / 2 : ℝ) * f_ext * T_hd)) :
    (∀ s₁ s₂ : ℝ,
      softenedAccel 0 (gateMasses m) r_min (gateConfig d L s₁ s₂) 0 = 0 ∧
      0 < softenedDist r_min (gateConfig d L s₁ s₂ 0 - gateConfig d L s₁ s₂ 1) ∧
      0 < softenedDist r_min (gateConfig d L s₁ s₂ 0 - gateConfig d L s₁ s₂ 2)) ∧
    ∀ (a b c d_bit : Bool) (sa sb sc sd xP0 xL0 xR0 : ℝ),
      |sa - bitSign a| ≤ ε →
      |sb - bitSign b| ≤ ε →
      |sc - bitSign c| ≤ ε →
      |sd - bitSign d_bit| ≤ ε →
      xP0 ∈ Set.Icc (-2 : ℝ) 2 →
      xL0 ∈ Set.Icc (-2 : ℝ) 2 →
      xR0 ∈ Set.Icc (-2 : ℝ) 2 →
      (∃ xP xL xR : ℝ,
        MimicGateStep m d L r_min f_ext T_sw T_hd sa sb xP0 xP ∧
        MimicGateStep m d L r_min f_ext T_sw T_hd xP sc xL0 xL ∧
        MimicGateStep m d L r_min f_ext T_sw T_hd xP sd xR0 xR) ∧
      (∀ xP xL xR : ℝ,
        MimicGateStep m d L r_min f_ext T_sw T_hd sa sb xP0 xP →
        MimicGateStep m d L r_min f_ext T_sw T_hd xP sc xL0 xL →
        MimicGateStep m d L r_min f_ext T_sw T_hd xP sd xR0 xR →
        |xP - bitSign (nandBool a b)| ≤ ε ∧
        |xL - bitSign (nandBool (nandBool a b) c)| ≤ ε ∧
        |xR - bitSign (nandBool (nandBool a b) d_bit)| ≤ ε) := by
  sorry

theorem blind_mass_inversion_separates_gravity_from_mimic
    (G d L r_min s m₁ m₂ : ℝ)
    (hG : 0 < G) (hd : 0 < d) (hr : 0 < r_min) (hs : s ≠ 0) (hm : m₁ ≠ m₂) :
    (∀ F_ext : ℝ → ℝ,
      (singleShellAccelX 0 m₂ d L r_min s + F_ext s) -
        (singleShellAccelX 0 m₁ d L r_min s + F_ext s) = 0) ∧
    (∀ F_ext : ℝ → ℝ,
      (singleShellAccelX G m₂ d L r_min s + F_ext s) -
        (singleShellAccelX G m₁ d L r_min s + F_ext s) =
        gravCoupling G (m₂ - m₁) d L r_min (-s)) ∧
    (Real.sqrt ((s * d) ^ 2 + L ^ 2 + r_min ^ 2)) ^ 3 *
      (singleShellAccelX G m₂ d L r_min s - singleShellAccelX G m₁ d L r_min s) =
      -(G * (m₂ - m₁) * (s * d)) ∧
    singleShellAccelX G m₂ d L r_min s - singleShellAccelX G m₁ d L r_min s ≠ 0 ∧
    0 < softenedDist r_min (gateConfig d L s 0 0 - gateConfig d L s 0 1) ∧
    0 < softenedDist r_min (gateConfig d L s 0 0 - gateConfig d L s 0 2) := by
  sorry

theorem gravitational_restoring_gate_witness :
    let f₀ : ℝ := gravCoupling 1 1 1 2 1 1
    let T_sw : ℝ := 180 * Real.sqrt 6
    let T_hd : ℝ := 12 * Real.sqrt 6
    let C : NandCircuit 3 := .nand (.nand (.input 0) (.input 1)) (.nand (.input 0) (.input 2))
    let env : Fin 3 → Bool := fun i => if i = 0 then true else if i = 1 then false else true
    0 < f₀ ∧
    6 * Real.sqrt 6 * f₀ = 1 ∧
    f₀ * T_sw = 30 ∧
    f₀ * T_hd = 2 ∧
    (1 : ℝ) ≤ (1 / 4 : ℝ) ^ 2 * Real.exp ((3 / 2 : ℝ) * f₀ * T_hd) ∧
    (∀ (a b c d_bit : Bool),
      ∃ xP xL xR : ℝ,
        GravGateStep 1 1 1 2 1 T_sw T_hd (bitSign a) (bitSign b) 0 xP ∧
        GravGateStep 1 1 1 2 1 T_sw T_hd xP (bitSign c) 0 xL ∧
        GravGateStep 1 1 1 2 1 T_sw T_hd xP (bitSign d_bit) 0 xR ∧
        |xP - bitSign (nandBool a b)| ≤ 1 / 4 ∧
        |xL - bitSign (nandBool (nandBool a b) c)| ≤ 1 / 4 ∧
        |xR - bitSign (nandBool (nandBool a b) d_bit)| ≤ 1 / 4) ∧
    (∃ x_out : ℝ,
      GravCircuitEval 1 1 1 2 1 T_sw T_hd (fun i => bitSign (env i)) C x_out ∧
      |x_out - bitSign (evalCircuit env C)| ≤ 1 / 4) ∧
    (∀ (a b c d_bit : Bool),
      ∃ xP xL xR : ℝ,
        MimicGateStep 1 1 2 1 f₀ T_sw T_hd (bitSign a) (bitSign b) 0 xP ∧
        MimicGateStep 1 1 2 1 f₀ T_sw T_hd xP (bitSign c) 0 xL ∧
        MimicGateStep 1 1 2 1 f₀ T_sw T_hd xP (bitSign d_bit) 0 xR ∧
        |xP - bitSign (nandBool a b)| ≤ 1 / 4 ∧
        |xL - bitSign (nandBool (nandBool a b) c)| ≤ 1 / 4 ∧
        |xR - bitSign (nandBool (nandBool a b) d_bit)| ≤ 1 / 4) ∧
    (singleShellAccelX 1 2 1 2 1 1 - singleShellAccelX 1 1 1 2 1 1 = -f₀ ∧
      singleShellAccelX 1 2 1 2 1 1 - singleShellAccelX 1 1 1 2 1 1 ≠ 0) := by
  sorry

end

end PhysProof.Physics.Gravity.GravitationalRestoringGate
