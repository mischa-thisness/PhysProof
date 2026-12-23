import OAI.InformationTheory.BooleanNoise.Main
import PhysProof.Util.AssertPureKernel

/-! Courtade-Kumar Most Informative Boolean Function Bridge — Unconditional mutual information ceiling `1 - h(ε)` for flip rates in `[0, 1]`, attained by dictators on `[0, 1/2]`. Outside `[0, 1]` the bare formulas can exceed it. -/

namespace PhysProof.InformationTheory.CourtadeKumar

noncomputable section

open OAI.LeanBlast.CourtadeKumar

theorem bitFlipKernel_one_sub {n : ℕ} (ε : ℝ) (x y : Cube n) :
    bitFlipKernel (1 - ε) x y = bitFlipKernel ε x (fun i => !(y i)) := by
  unfold bitFlipKernel
  refine Finset.prod_congr rfl fun i _ => ?_
  cases x i <;> cases hy : y i <;> simp [hy]

def flipAll (n : ℕ) : Cube n ≃ Cube n where
  toFun y i := !(y i)
  invFun y i := !(y i)
  left_inv y := by simp
  right_inv y := by simp

theorem jointProbability_one_sub {n : ℕ} (ε : ℝ) (f : Cube n → Bool) (b : Bool) (y : Cube n) :
    jointProbability (1 - ε) f b y = jointProbability ε f b (flipAll n y) := by
  unfold jointProbability cubeAverage
  simp only [bitFlipKernel_one_sub]
  rfl

theorem mutualInformation_one_sub {n : ℕ} (ε : ℝ) (f : Cube n → Bool) :
    mutualInformation (1 - ε) f = mutualInformation ε f := by
  have hF : ∀ b, functionMarginal (1 - ε) f b = functionMarginal ε f b := fun b => by
    unfold functionMarginal
    simp only [jointProbability_one_sub]
    exact (flipAll n).sum_comp fun y => jointProbability ε f b y
  have hO : ∀ y, observationMarginal (1 - ε) f y = observationMarginal ε f (flipAll n y) := by
    intro y
    unfold observationMarginal
    simp only [jointProbability_one_sub]
  unfold mutualInformation
  congr 1
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [hF, hO, jointProbability_one_sub]
  exact (flipAll n).sum_comp fun y => if 0 < jointProbability ε f b y then
    jointProbability ε f b y * Real.log (jointProbability ε f b y /
      (functionMarginal ε f b * observationMarginal ε f y)) else 0

theorem binaryEntropy_one_sub (ε : ℝ) : binaryEntropy (1 - ε) = binaryEntropy ε := by
  unfold binaryEntropy
  rw [sub_sub_cancel, add_comm]

theorem courtade_kumar_bound {n : ℕ} (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (f : Cube n → Bool) : mutualInformation ε f ≤ 1 - binaryEntropy ε := by
  rcases le_total ε (1 / 2) with h | h
  · exact courtadeKumar_bound ε hε0 h f
  · have h1 := courtadeKumar_bound (1 - ε) (by linarith) (by linarith) f
    rwa [mutualInformation_one_sub, binaryEntropy_one_sub] at h1

theorem mutualInformation_dictator_two :
    mutualInformation 2 (fun x : Cube 1 => x 0) = 4 := by
  have hsum : ∀ g : Cube 1 → ℝ, ∑ x, g x = g (fun _ => true) + g (fun _ => false) := by
    intro g
    rw [← (Equiv.funUnique (Fin 1) Bool).symm.sum_comp, Fintype.sum_bool]
    rfl
  have hjoint : ∀ (b : Bool) (y : Cube 1),
      jointProbability 2 (fun x : Cube 1 => x 0) b y = if b = y 0 then -1 / 2 else 1 := by
    intro b y
    unfold jointProbability cubeAverage bitFlipKernel
    rw [hsum]
    cases b <;> cases hy : y 0 <;> norm_num [hy]
  have h4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    norm_num
  have hl : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  unfold mutualInformation functionMarginal observationMarginal ell
  rw [div_eq_iff hl]
  simp only [hjoint, hsum, Fintype.sum_bool]
  norm_num [h4]
  ring

theorem binaryEntropy_two : binaryEntropy 2 = -2 := by
  have hl : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  unfold binaryEntropy xlogx ell
  rw [div_eq_iff hl]
  norm_num

theorem courtade_kumar_bound_needs_le_one :
    ¬ ∀ {n : ℕ} (ε : ℝ), 0 ≤ ε → ∀ f : Cube n → Bool,
      mutualInformation ε f ≤ 1 - binaryEntropy ε := by
  intro h
  have h1 := h (n := 1) 2 (by norm_num) fun x => x 0
  rw [mutualInformation_dictator_two, binaryEntropy_two] at h1
  norm_num at h1

theorem courtade_kumar_bound_needs_nonneg :
    ¬ ∀ {n : ℕ} (ε : ℝ), ε ≤ 1 → ∀ f : Cube n → Bool,
      mutualInformation ε f ≤ 1 - binaryEntropy ε := by
  intro h
  have h1 := h (n := 1) (1 - 2) (by norm_num) fun x => x 0
  rw [mutualInformation_one_sub, binaryEntropy_one_sub, mutualInformation_dictator_two,
    binaryEntropy_two] at h1
  norm_num at h1

theorem courtade_kumar_and_attainment : FullStatement :=
  courtadeKumarAndAttainment

assert_pure_kernel courtade_kumar_bound
assert_pure_kernel courtade_kumar_and_attainment
assert_pure_kernel courtade_kumar_bound_needs_le_one
assert_pure_kernel courtade_kumar_bound_needs_nonneg

end

end PhysProof.InformationTheory.CourtadeKumar
