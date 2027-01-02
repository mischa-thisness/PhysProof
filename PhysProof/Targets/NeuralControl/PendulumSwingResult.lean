import Mathlib.Analysis.ODE.PicardLindelof
import PhysProof.Targets.NeuralControl.PendulumCellSoundness
import PhysProof.Targets.NeuralControl.PendulumSwingCertData

/-! Pendulum Swing Result — Concrete 64x64 Q4.11 neural controller, 1,600-bin trig table, upright invariant certificate, and swing-up reach-and-stay theorems. -/

namespace PhysProof.NeuralControl

def mlp64x64Seed101Net : Q411Net 64 64 where
  w1 := mlp64x64Seed101W1At
  b1 := mlp64x64Seed101B1At
  w2 := mlp64x64Seed101W2At
  b2 := mlp64x64Seed101B2At
  w3 := mlp64x64Seed101W3At
  b3 := mlp64x64Seed101B3At

def pendulumTrig1600 : TrigTable 1600 where
  sinTab := pendulumTrig1600SinAt
  cosTab := pendulumTrig1600CosAt

def mlp64x64Seed101StayCert : CellCert 800 480 where
  deltaQ30 := 5368710
  maxRank := 0
  allowed := stayAllowedSym
  good := isTargetCell 800 480
  rank := fun _ _ => 0
  stay := stayReachSym

theorem mlp64x64_seed101_weights_and_mirror :
    IsMirrorPairedNet (p1 := 32) (p2 := 32) mlp64x64Seed101Net ∧
    (∀ (r : Fin 64) (c : Fin 3),
      -32767 ≤ mlp64x64Seed101Net.w1 r c ∧ mlp64x64Seed101Net.w1 r c ≤ 32767) ∧
    (∀ r : Fin 64,
      -32767 ≤ mlp64x64Seed101Net.b1 r ∧ mlp64x64Seed101Net.b1 r ≤ 32767) ∧
    (∀ (r : Fin 64) (c : Fin 64),
      -32767 ≤ mlp64x64Seed101Net.w2 r c ∧ mlp64x64Seed101Net.w2 r c ≤ 32767) ∧
    (∀ r : Fin 64,
      -32767 ≤ mlp64x64Seed101Net.b2 r ∧ mlp64x64Seed101Net.b2 r ≤ 32767) ∧
    (∀ (k : Fin 9) (c : Fin 64),
      -32767 ≤ mlp64x64Seed101Net.w3 k c ∧ mlp64x64Seed101Net.w3 k c ≤ 32767) ∧
    (∀ k : Fin 9,
      -32767 ≤ mlp64x64Seed101Net.b3 k ∧ mlp64x64Seed101Net.b3 k ≤ 32767) ∧
    evalQ411Net mlp64x64Seed101Net
      (pendulumTrig1600.sinTab ⟨799, by omega⟩) (pendulumTrig1600.cosTab ⟨799, by omega⟩) (-33) =
      ⟨8, by omega⟩ ∧
    evalQ411Net mlp64x64Seed101Net
      (pendulumTrig1600.sinTab ⟨800, by omega⟩) (pendulumTrig1600.cosTab ⟨800, by omega⟩) 33 =
      ⟨0, by omega⟩ := by
  sorry

theorem mlp64x64_seed101_trig_table_valid :
    TrigTableValid pendulumTrig1600 (1 / 4096 + 1 / 1000000) ∧
    (∀ (ρθ θ : ℝ) (m : Fin 1600), AngleBinConsistent 1600 ρθ θ m →
      |toRealQ411 (pendulumTrig1600.sinTab m) - Real.sin θ| ≤
        1 / 4096 + 1 / 1000000 + trigBinHalfWidth 1600 + ρθ ∧
      |toRealQ411 (pendulumTrig1600.cosTab m) - Real.cos θ| ≤
        1 / 4096 + 1 / 1000000 + trigBinHalfWidth 1600 + ρθ) ∧
    (∀ m : Fin 1600,
      pendulumTrig1600.sinTab m.rev = -pendulumTrig1600.sinTab m ∧
      pendulumTrig1600.cosTab m.rev = pendulumTrig1600.cosTab m) := by
  sorry

theorem mlp64x64_seed101_upright_cert_witness :
    CellCertValid mlp64x64Seed101StayCert ∧
    CellAllowedByBoxIbp mlp64x64Seed101Net pendulumTrig1600 mlp64x64Seed101StayCert.allowed ∧
    TrigTableValid pendulumTrig1600 (1 / 4096 + 1 / 1000000) ∧
    (∃ (θ ω : ℝ → ℝ) (u : ℕ → Fin 9) (m : ℕ → Fin 1600) (wQ : ℕ → Int),
      PendulumZOHSolution θ ω (1 / 200) u ∧
      (∀ k : ℕ,
        SensorConsistent 1600 rhoTheta rhoOmega
          (θ ((k : ℝ) * decisionPeriod)) (ω ((k : ℝ) * decisionPeriod)) (m k) (wQ k) ∧
        u k = evalQ411Net mlp64x64Seed101Net
          (pendulumTrig1600.sinTab (m k)) (pendulumTrig1600.cosTab (m k)) (wQ k)) ∧
      θ 0 = 0 ∧ ω 0 = -(1 / 25) ∧ θ (1 / 10) = -(1 / 500) ∧
      u 0 = ⟨8, by omega⟩ ∧ u 1 = ⟨0, by omega⟩ ∧
      ∀ t : ℝ, 0 ≤ t → |θ t| ≤ targetRadius ∧ |ω t| ≤ targetRadius) := by
  sorry

theorem mlp64x64_seed101_closed_loop_exists (θ₀ ω₀ : ℝ) :
    ∃ (θ ω : ℝ → ℝ) (u : ℕ → Fin 9) (m : ℕ → Fin 1600) (wQ : ℕ → Int),
      PendulumZOHSolution θ ω 0 u ∧
      θ 0 = θ₀ ∧ ω 0 = ω₀ ∧
      ∀ k : ℕ,
        SensorConsistent 1600 rhoTheta rhoOmega
          (θ ((k : ℝ) * decisionPeriod)) (ω ((k : ℝ) * decisionPeriod)) (m k) (wQ k) ∧
        u k = evalQ411Net mlp64x64Seed101Net
          (pendulumTrig1600.sinTab (m k)) (pendulumTrig1600.cosTab (m k)) (wQ k) := by
  sorry

theorem mlp64x64_seed101_upright_stay_forever
    (δ : ℝ) (θ ω : ℝ → ℝ) (u : ℕ → Fin 9) (m : ℕ → Fin 1600) (wQ : ℕ → Int) (n : Int)
    (hOde : PendulumZOHSolution θ ω δ u)
    (hδ : δ ≤ 1 / 200)
    (hCtrl : ∀ k : ℕ,
      SensorConsistent 1600 rhoTheta rhoOmega
        (θ ((k : ℝ) * decisionPeriod)) (ω ((k : ℝ) * decisionPeriod)) (m k) (wQ k) ∧
      u k = evalQ411Net mlp64x64Seed101Net
        (pendulumTrig1600.sinTab (m k)) (pendulumTrig1600.cosTab (m k)) (wQ k))
    (hInitθ : |θ 0 - 2 * Real.pi * (n : ℝ)| ≤ targetRadius)
    (hInitω : |ω 0| ≤ targetRadius) :
    ∀ t : ℝ, 0 ≤ t →
      |θ t - 2 * Real.pi * (n : ℝ)| ≤ stayRadius ∧ |ω t| ≤ stayRadius := by
  sorry

theorem mlp64x64_seed101_swingup_from_start_box
    (δ : ℝ) (θ ω : ℝ → ℝ) (u : ℕ → Fin 9) (m : ℕ → Fin 1600) (wQ : ℕ → Int) (n₀ : Int)
    (hOde : PendulumZOHSolution θ ω δ u)
    (hδ : δ ≤ 1 / 200)
    (hCtrl : ∀ k : ℕ,
      SensorConsistent 1600 rhoTheta rhoOmega
        (θ ((k : ℝ) * decisionPeriod)) (ω ((k : ℝ) * decisionPeriod)) (m k) (wQ k) ∧
      u k = evalQ411Net mlp64x64Seed101Net
        (pendulumTrig1600.sinTab (m k)) (pendulumTrig1600.cosTab (m k)) (wQ k))
    (hInitθ : |θ 0 - (2 * (n₀ : ℝ) + 1) * Real.pi| ≤ startRadius)
    (hInitω : |ω 0| ≤ startRadius) :
    ∃ k : ℕ, k ≤ 96 ∧
      ∃ n : Int,
        |θ ((k : ℝ) * decisionPeriod) - 2 * Real.pi * (n : ℝ)| ≤ targetRadius ∧
        |ω ((k : ℝ) * decisionPeriod)| ≤ targetRadius ∧
        ∀ t : ℝ, (k : ℝ) * decisionPeriod ≤ t →
          |θ t - 2 * Real.pi * (n : ℝ)| ≤ stayRadius ∧ |ω t| ≤ stayRadius := by
  sorry

end PhysProof.NeuralControl
