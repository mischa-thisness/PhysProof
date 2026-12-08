import PhysProof.Targets.NeuralControl.SDPCrown.EllipsoidTheory
import PhysProof.Util.AssertPureKernel

/-! SDP-CROWN Pure-Kernel Witness Replay — Rational `by decide` checker & negative controls. -/

namespace PhysProof.NeuralControl.SDPCrown

open Finset BigOperators

structure RatBallWitness (n : ℕ) where
  scale : Int
  c : Fin n → Int
  xhat : Fin n → Int
  g : Fin n → Int
  rhoSqNum : Int
  lamNum : Int
  lamDen : Int
  marginNum : Int
  marginDen : Int

def intPhi {n : ℕ} (w : RatBallWitness n) (i : Fin n) : Int :=
  let a := w.lamDen * (w.c i - w.g i) - w.lamNum * w.xhat i
  let b := w.lamDen * w.g i + w.lamNum * w.xhat i
  min (min a b) 0

def checkRatBallWitness {n : ℕ} (w : RatBallWitness n) : Bool :=
  if w.scale ≤ 0 || w.lamNum ≤ 0 || w.lamDen ≤ 0 || w.marginDen ≤ 0 then
    false
  else
    let xhatSq : Int := ∑ i : Fin n, (w.xhat i) ^ 2
    let phiSq : Int := ∑ i : Fin n, (intPhi w i) ^ 2
    let lhs := w.marginDen * (w.lamNum ^ 2 * (w.rhoSqNum - xhatSq) + phiSq)
    let rhs := -2 * w.marginNum * w.lamNum * w.lamDen * w.scale ^ 2
    decide (lhs ≤ rhs)

theorem checkRatBallWitness_sound {n : ℕ} (w : RatBallWitness n)
    (hok : checkRatBallWitness w = true) :
    let S : ℝ := (w.scale : ℝ)
    let cR : Fin n → ℝ := fun i => (w.c i : ℝ) / S
    let xhR : Fin n → ℝ := fun i => (w.xhat i : ℝ) / S
    let gR : Fin n → ℝ := fun i => (w.g i : ℝ) / S
    ∀ (rho : ℝ) (x : Fin n → ℝ),
      rho ^ 2 = (w.rhoSqNum : ℝ) / S ^ 2 →
      (∑ i : Fin n, (x i - xhR i) ^ 2 ≤ rho ^ 2) →
      ∑ i : Fin n, gR i * x i + (w.marginNum : ℝ) / (w.marginDen : ℝ) ≤
        ∑ i : Fin n, cR i * relu (x i) := by
  intro S cR xhR gR rho x hrho hball
  let lamR : ℝ := (w.lamNum : ℝ) / (w.lamDen : ℝ)
  unfold checkRatBallWitness at hok
  split at hok
  · cases hok
  · rename_i hpos_or
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_le] at hpos_or
    obtain ⟨⟨⟨hS_int, hln_int⟩, hld_int⟩, hmd_int⟩ := hpos_or
    have hS : (0 : ℝ) < S := by dsimp only [S]; exact_mod_cast hS_int
    have hln : (0 : ℝ) < (w.lamNum : ℝ) := by exact_mod_cast hln_int
    have hld : (0 : ℝ) < (w.lamDen : ℝ) := by exact_mod_cast hld_int
    have hmd : (0 : ℝ) < (w.marginDen : ℝ) := by exact_mod_cast hmd_int
    have hlam : 0 < lamR := div_pos hln hld
    have hineq_int :
        w.marginDen * (w.lamNum ^ 2 * (w.rhoSqNum - ∑ i : Fin n, (w.xhat i) ^ 2) +
          ∑ i : Fin n, (intPhi w i) ^ 2) ≤
        -2 * w.marginNum * w.lamNum * w.lamDen * w.scale ^ 2 :=
      of_decide_eq_true hok
    have hineq_real :
        (w.marginDen : ℝ) *
          ((w.lamNum : ℝ) ^ 2 * ((w.rhoSqNum : ℝ) - ∑ i : Fin n, (w.xhat i : ℝ) ^ 2) +
            ∑ i : Fin n, (intPhi w i : ℝ) ^ 2) ≤
        -2 * (w.marginNum : ℝ) * (w.lamNum : ℝ) * (w.lamDen : ℝ) * S ^ 2 := by
      dsimp only [S]
      have hcast :
          ((w.marginDen * (w.lamNum ^ 2 * (w.rhoSqNum - ∑ i : Fin n, (w.xhat i) ^ 2) +
            ∑ i : Fin n, (intPhi w i) ^ 2) : Int) : ℝ) ≤
          ((-2 * w.marginNum * w.lamNum * w.lamDen * w.scale ^ 2 : Int) : ℝ) :=
        Int.cast_le.mpr hineq_int
      push_cast at hcast
      exact hcast
    have hphi_eq : ∀ i : Fin n,
        sdpPhi cR xhR gR lamR i = (intPhi w i : ℝ) / ((w.lamDen : ℝ) * S) := by
      intro i
      unfold sdpPhi intPhi
      have hden : (0 : ℝ) < (w.lamDen : ℝ) * S := mul_pos hld hS
      have ha : cR i - gR i - lamR * xhR i =
          ((w.lamDen * (w.c i - w.g i) - w.lamNum * w.xhat i : Int) : ℝ) /
            ((w.lamDen : ℝ) * S) := by
        dsimp only [cR, gR, xhR, lamR]
        push_cast
        field_simp [hS.ne', hld.ne']
      have hb : gR i + lamR * xhR i =
          ((w.lamDen * w.g i + w.lamNum * w.xhat i : Int) : ℝ) /
            ((w.lamDen : ℝ) * S) := by
        dsimp only [gR, xhR, lamR]
        push_cast
        field_simp [hS.ne', hld.ne']
      rw [ha, hb, show (0 : ℝ) = (0 : ℝ) / ((w.lamDen : ℝ) * S) by simp]
      dsimp only
      push_cast
      rw [min_div_div_right hden.le, min_div_div_right hden.le]
    have hphi_sq_sum :
        ∑ i : Fin n, (sdpPhi cR xhR gR lamR i) ^ 2 =
          (∑ i : Fin n, (intPhi w i : ℝ) ^ 2) / ((w.lamDen : ℝ) ^ 2 * S ^ 2) := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hphi_eq i, div_pow, mul_pow]
    have hxhat_sq_sum :
        ∑ i : Fin n, (xhR i) ^ 2 = (∑ i : Fin n, (w.xhat i : ℝ) ^ 2) / S ^ 2 := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => ?_
      dsimp only [xhR]
      rw [div_pow]
    have hmargin_le : (w.marginNum : ℝ) / (w.marginDen : ℝ) ≤ sdpH cR xhR gR rho lamR := by
      have hdenom_pos :
          (0 : ℝ) < 2 * (w.marginDen : ℝ) * (w.lamNum : ℝ) * (w.lamDen : ℝ) * S ^ 2 := by
        positivity
      have hscale_eq :
          -(1 / 2 : ℝ) *
            (lamR * ((w.rhoSqNum : ℝ) / S ^ 2 - (∑ i : Fin n, (w.xhat i : ℝ) ^ 2) / S ^ 2) +
              (1 / lamR) * ((∑ i : Fin n, (intPhi w i : ℝ) ^ 2) / ((w.lamDen : ℝ) ^ 2 * S ^ 2))) -
          (w.marginNum : ℝ) / (w.marginDen : ℝ) =
          (-2 * (w.marginNum : ℝ) * (w.lamNum : ℝ) * (w.lamDen : ℝ) * S ^ 2 -
            (w.marginDen : ℝ) *
              ((w.lamNum : ℝ) ^ 2 * ((w.rhoSqNum : ℝ) - ∑ i : Fin n, (w.xhat i : ℝ) ^ 2) +
                ∑ i : Fin n, (intPhi w i : ℝ) ^ 2)) /
            (2 * (w.marginDen : ℝ) * (w.lamNum : ℝ) * (w.lamDen : ℝ) * S ^ 2) := by
        dsimp only [lamR]
        field_simp [hS.ne', hln.ne', hld.ne', hmd.ne']
        ring
      have hdiff_nn : 0 ≤ sdpH cR xhR gR rho lamR - (w.marginNum : ℝ) / (w.marginDen : ℝ) := by
        unfold sdpH
        rw [hrho, hxhat_sq_sum, hphi_sq_sum, hscale_eq]
        exact div_nonneg (by linarith) hdenom_pos.le
      exact sub_nonneg.mp hdiff_nn
    have hmain := sdpCrown_ball_lb cR xhR gR x rho lamR hlam hball
    linarith

def witness4NeuronSdp : RatBallWitness 4 where
  scale := 2048
  c := fun _ => -2048
  xhat := fun _ => 0
  g := fun _ => -1024
  rhoSqNum := 2048 * 2048
  lamNum := 1
  lamDen := 1
  marginNum := -1
  marginDen := 1

def witness4Neuron1LsbTamper : RatBallWitness 4 :=
  { witness4NeuronSdp with marginNum := -2047, marginDen := 2048 }

theorem sdpCrown_4neuron_witness_ok :
    checkRatBallWitness witness4NeuronSdp = true := by
  decide

theorem sdpCrown_4neuron_beats_chord_and_alpha :
    checkRatBallWitness witness4NeuronSdp = true ∧
      (-(4 : ℝ) / 2) <
        (witness4NeuronSdp.marginNum : ℝ) / (witness4NeuronSdp.marginDen : ℝ) := by
  refine ⟨sdpCrown_4neuron_witness_ok, ?_⟩
  unfold witness4NeuronSdp
  norm_num

theorem sdpCrown_1lsb_dual_tamper_rejected :
    checkRatBallWitness witness4Neuron1LsbTamper = false := by
  decide

assert_pure_kernel checkRatBallWitness_sound
assert_pure_kernel sdpCrown_4neuron_witness_ok
assert_pure_kernel sdpCrown_4neuron_beats_chord_and_alpha
assert_pure_kernel sdpCrown_1lsb_dual_tamper_rejected

end PhysProof.NeuralControl.SDPCrown
