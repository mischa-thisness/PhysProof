import PhysProof.Physics.QFT.Constructive.WilsonStrongCouplingDecay
import PhysProof.Util.AssertPureKernel
import Mathlib.Util.AssertNoSorry

/-! General-dimension strong-coupling covariance decay — `WilsonStrongCouplingDecay` specialises the geometric covariance bound `abs_covariance_geometric` to four dimensions. -/

noncomputable section

namespace PhysProof.WilsonStrongCouplingDecayGeneral

open MeasureTheory ProbabilityTheory WilsonConfiguration WilsonGibbs ActivatedPlaquette
open LatticeRectangle WilsonPlaquetteGraph WilsonPlaquettePaths WilsonActivatedConnectivity
open WilsonActivatedConnectionBound WilsonCovarianceComparison WilsonTorusGauge
open WilsonStrongCouplingDecay
open scoped ENNReal

variable {N d L : ℕ} [NeZero L]

theorem degreeBound_pos_of_two_le (hd : 2 ≤ d) : 0 < degreeBound d := by
  unfold degreeBound
  omega

theorem degreeBound_real_pos_of_two_le (hd : 2 ≤ d) : (0 : ℝ) < degreeBound d := by
  exact_mod_cast degreeBound_pos_of_two_le hd

theorem degreeBound_two : degreeBound 2 = 4 := by decide
theorem degreeBound_three : degreeBound 3 = 12 := by decide
theorem degreeBound_four : degreeBound 4 = 20 := by decide

def decayRateGen (d : ℕ) (β : ℝ) : ℝ :=
  -Real.log ((degreeBound d : ℝ) * activationBound (2 * β))

theorem decayRateGen_four_eq_decayRate (β : ℝ) : decayRateGen 4 β = decayRate β := by
  unfold decayRateGen decayRate
  norm_num [degreeBound]

theorem small_coupling_of_lt_threshold (hd : 2 ≤ d) {β : ℝ} (_hβ : 0 ≤ β)
    (hβsmall : β < 1 / (4 * (degreeBound d : ℝ))) :
    (degreeBound d : ℝ) * activationBound (2 * β) < 1 := by
  have hD : (0 : ℝ) < degreeBound d := degreeBound_real_pos_of_two_le hd
  have hq : activationBound (2 * β) ≤ 4 * β := by
    have h := activationBound_le_two_mul (2 * β)
    linarith
  have h4 : β * (4 * (degreeBound d : ℝ)) < 1 := (lt_div_iff₀ (by positivity)).mp hβsmall
  have hDq : (degreeBound d : ℝ) * activationBound (2 * β) ≤ (degreeBound d : ℝ) * (4 * β) :=
    mul_le_mul_of_nonneg_left hq hD.le
  linarith

theorem small_coupling_half_of_le_threshold (hd : 2 ≤ d) {β : ℝ} (_hβ : 0 ≤ β)
    (hβsmall : β ≤ 1 / (8 * (degreeBound d : ℝ))) :
    (degreeBound d : ℝ) * activationBound (2 * β) ≤ 1 / 2 := by
  have hD : (0 : ℝ) < degreeBound d := degreeBound_real_pos_of_two_le hd
  have hq : activationBound (2 * β) ≤ 4 * β := by
    have h := activationBound_le_two_mul (2 * β)
    linarith
  have h8 : β * (8 * (degreeBound d : ℝ)) ≤ 1 := (le_div_iff₀ (by positivity)).mp hβsmall
  have hDq : (degreeBound d : ℝ) * activationBound (2 * β) ≤ (degreeBound d : ℝ) * (4 * β) :=
    mul_le_mul_of_nonneg_left hq hD.le
  linarith

theorem geometric_eq_exp_rateGen {β : ℝ}
    (hpos : 0 < (degreeBound d : ℝ) * activationBound (2 * β)) (m : ℕ) :
    ((degreeBound d : ℝ) * activationBound (2 * β)) ^ m =
      Real.exp (-decayRateGen d β * (m : ℝ)) := by
  have he : -decayRateGen d β * (m : ℝ) =
      (m : ℝ) * Real.log ((degreeBound d : ℝ) * activationBound (2 * β)) := by
    unfold decayRateGen
    ring
  rw [he, Real.exp_nat_mul, Real.exp_log hpos]

theorem ratio_pos (hd : 2 ≤ d) {β : ℝ} (hβ : 0 < β) :
    0 < (degreeBound d : ℝ) * activationBound (2 * β) :=
  mul_pos (degreeBound_real_pos_of_two_le hd) (union_activity_pos hβ)

theorem decayRateGen_pos (hd : 2 ≤ d) {β : ℝ} (hβ : 0 < β)
    (hβsmall : β < 1 / (4 * (degreeBound d : ℝ))) : 0 < decayRateGen d β :=
  neg_pos.mpr (Real.log_neg (ratio_pos hd hβ) (small_coupling_of_lt_threshold hd hβ.le hβsmall))

theorem abs_covariance_general_exponential (hd : 2 ≤ d)
    (S T : Finset (Edge d L)) (hST : Disjoint S T)
    (m : ℕ) (hsep : SeparatedAt S T m)
    {β : ℝ} (hβ : 0 < β) (hβsmall : β < 1 / (4 * (degreeBound d : ℝ)))
    {F G : ConfigSpace N (Edge d L) → ℝ} (hF : Measurable F) (hG : Measurable G)
    (hFS : DependsOn F (S : Set _)) (hGT : DependsOn G (T : Set _))
    {MF MG : ℝ} (hMF : 0 ≤ MF) (hMG : 0 ≤ MG)
    (hFb : ∀ U, |F U| ≤ MF) (hGb : ∀ U, |G U| ≤ MG) :
    |covariance F G (wilsonGibbs (torusPlaquettes d L) β)| ≤
      2 * MF * MG * (touching S).card * activationBound (2 * β) /
        (1 - (degreeBound d : ℝ) * activationBound (2 * β)) *
          Real.exp (-decayRateGen d β * (m : ℝ)) := by
  have hsmall := small_coupling_of_lt_threshold hd hβ.le hβsmall
  calc
    _ ≤ 2 * MF * MG * (touching S).card * activationBound (2 * β) *
        ((degreeBound d : ℝ) * activationBound (2 * β)) ^ m /
          (1 - (degreeBound d : ℝ) * activationBound (2 * β)) :=
      abs_covariance_geometric S T hST m hsep hβ.le hsmall hF hG hFS hGT hMF hMG hFb hGb
    _ = _ := by
      rw [← geometric_eq_exp_rateGen (ratio_pos hd hβ) m]
      ring

theorem general_prefactor_le (hd : 2 ≤ d) (S : Finset (Edge d L)) {K : ℕ} (hK : S.card ≤ K)
    {β : ℝ} (hβ : 0 ≤ β) (hβsmall : β ≤ 1 / (8 * (degreeBound d : ℝ))) :
    2 * (touching S).card * activationBound (2 * β) /
        (1 - (degreeBound d : ℝ) * activationBound (2 * β)) ≤
      2 * K * ((2 * (d - 1) : ℕ) : ℝ) / degreeBound d := by
  have hD : (0 : ℝ) < degreeBound d := degreeBound_real_pos_of_two_le hd
  have hq0 : 0 ≤ activationBound (2 * β) := activationBound_nonneg (by linarith)
  have hhalf := small_coupling_half_of_le_threshold hd hβ hβsmall
  have hden : (1 / 2 : ℝ) ≤ 1 - (degreeBound d : ℝ) * activationBound (2 * β) := by linarith
  have hc : (touching S).card ≤ K * (2 * (d - 1)) :=
    (card_touching_le S).trans (Nat.mul_le_mul_right _ hK)
  have hcr : ((touching S).card : ℝ) ≤ (K : ℝ) * ((2 * (d - 1) : ℕ) : ℝ) := by
    exact_mod_cast hc
  have hq : activationBound (2 * β) ≤ 1 / (2 * (degreeBound d : ℝ)) := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  calc
    2 * (touching S).card * activationBound (2 * β) /
        (1 - (degreeBound d : ℝ) * activationBound (2 * β)) ≤
        2 * (touching S).card * activationBound (2 * β) / (1 / 2) :=
      div_le_div_of_nonneg_left (by positivity) (by norm_num) hden
    _ = 4 * (touching S).card * activationBound (2 * β) := by ring
    _ ≤ 4 * ((K : ℝ) * ((2 * (d - 1) : ℕ) : ℝ)) * activationBound (2 * β) := by
      apply mul_le_mul_of_nonneg_right _ hq0
      exact mul_le_mul_of_nonneg_left hcr (by norm_num)
    _ ≤ 4 * ((K : ℝ) * ((2 * (d - 1) : ℕ) : ℝ)) * (1 / (2 * (degreeBound d : ℝ))) :=
      mul_le_mul_of_nonneg_left hq (by positivity)
    _ = 2 * K * ((2 * (d - 1) : ℕ) : ℝ) / degreeBound d := by
      field_simp
      ring

theorem abs_covariance_general_uniform (hd : 2 ≤ d)
    (S T : Finset (Edge d L)) (hST : Disjoint S T)
    (m : ℕ) (hsep : SeparatedAt S T m) {K : ℕ} (hK : S.card ≤ K)
    {β : ℝ} (hβ : 0 ≤ β) (hβsmall : β ≤ 1 / (8 * (degreeBound d : ℝ)))
    {F G : ConfigSpace N (Edge d L) → ℝ} (hF : Measurable F) (hG : Measurable G)
    (hFS : DependsOn F (S : Set _)) (hGT : DependsOn G (T : Set _))
    {MF MG : ℝ} (hMF : 0 ≤ MF) (hMG : 0 ≤ MG)
    (hFb : ∀ U, |F U| ≤ MF) (hGb : ∀ U, |G U| ≤ MG) :
    |covariance F G (wilsonGibbs (torusPlaquettes d L) β)| ≤
      MF * MG * (2 * K * ((2 * (d - 1) : ℕ) : ℝ) / degreeBound d) *
        Real.exp (-Real.log 2 * (m : ℝ)) := by
  by_cases hz : β = 0
  · subst β
    rw [covariance_zero_coupling S T hST hF hG hFS hGT hMF hMG hFb hGb, abs_zero]
    positivity
  have hq0 : 0 ≤ activationBound (2 * β) := activationBound_nonneg (by linarith)
  have hhalf := small_coupling_half_of_le_threshold hd hβ hβsmall
  have hsmall : (degreeBound d : ℝ) * activationBound (2 * β) < 1 := by linarith
  have hp : ((degreeBound d : ℝ) * activationBound (2 * β)) ^ m ≤ (1 / 2 : ℝ) ^ m :=
    pow_le_pow_left₀ (by positivity) hhalf m
  have h := abs_covariance_geometric S T hST m hsep hβ hsmall hF hG hFS hGT hMF hMG hFb hGb
  apply h.trans
  rw [← half_pow_eq_exp]
  have hpre := general_prefactor_le hd S hK hβ hβsmall
  calc
    2 * MF * MG * (touching S).card * activationBound (2 * β) *
        ((degreeBound d : ℝ) * activationBound (2 * β)) ^ m /
          (1 - (degreeBound d : ℝ) * activationBound (2 * β)) =
        MF * MG * (2 * (touching S).card * activationBound (2 * β) /
          (1 - (degreeBound d : ℝ) * activationBound (2 * β))) *
            ((degreeBound d : ℝ) * activationBound (2 * β)) ^ m := by ring
    _ ≤ MF * MG * (2 * K * ((2 * (d - 1) : ℕ) : ℝ) / degreeBound d) * (1 / 2 : ℝ) ^ m :=
      mul_le_mul (mul_le_mul_of_nonneg_left hpre (mul_nonneg hMF hMG)) hp
        (pow_nonneg (by positivity) _) (by positivity)

example : decayRateGen 4 (1 / 200) = decayRate (1 / 200) := decayRateGen_four_eq_decayRate _

example : (1 : ℝ) / (4 * (degreeBound 4 : ℝ)) = 1 / 80 := by norm_num [degreeBound]
example : (1 : ℝ) / (8 * (degreeBound 4 : ℝ)) = 1 / 160 := by norm_num [degreeBound]

example (K : ℕ) : 2 * (K : ℝ) * ((2 * (4 - 1) : ℕ) : ℝ) / (degreeBound 4 : ℝ) = 3 * K / 5 := by
  norm_num [degreeBound]
  ring

example : 0 < decayRateGen 2 (1 / 20) :=
  decayRateGen_pos (by norm_num) (by norm_num) (by norm_num [degreeBound])
example : 0 < decayRateGen 3 (1 / 50) :=
  decayRateGen_pos (by norm_num) (by norm_num) (by norm_num [degreeBound])
example : 0 < decayRateGen 4 (1 / 160) :=
  decayRateGen_pos (by norm_num) (by norm_num) (by norm_num [degreeBound])

example (β : ℝ) : decayRateGen 1 β = 0 := by
  simp [decayRateGen, degreeBound]
example : degreeBound 1 = 0 := by decide
example : degreeBound 0 = 0 := by decide

example : ((degreeBound 3 : ℝ) * activationBound (2 * (1 / 100 : ℝ))) ^ 2 =
    Real.exp (-decayRateGen 3 (1 / 100) * 2) := by
  have h := geometric_eq_exp_rateGen (d := 3)
    (ratio_pos (by norm_num) (by norm_num : (0 : ℝ) < 1 / 100)) 2
  rw [Nat.cast_ofNat] at h
  exact h

assert_no_sorry degreeBound_pos_of_two_le
assert_no_sorry degreeBound_real_pos_of_two_le
assert_no_sorry decayRateGen_four_eq_decayRate
assert_no_sorry small_coupling_of_lt_threshold
assert_no_sorry small_coupling_half_of_le_threshold
assert_no_sorry geometric_eq_exp_rateGen
assert_no_sorry ratio_pos
assert_no_sorry decayRateGen_pos
assert_no_sorry abs_covariance_general_exponential
assert_no_sorry general_prefactor_le
assert_no_sorry abs_covariance_general_uniform

assert_pure_kernel degreeBound_pos_of_two_le
assert_pure_kernel degreeBound_real_pos_of_two_le
assert_pure_kernel degreeBound_two
assert_pure_kernel degreeBound_three
assert_pure_kernel degreeBound_four
assert_pure_kernel decayRateGen_four_eq_decayRate
assert_pure_kernel small_coupling_of_lt_threshold
assert_pure_kernel small_coupling_half_of_le_threshold
assert_pure_kernel geometric_eq_exp_rateGen
assert_pure_kernel ratio_pos
assert_pure_kernel decayRateGen_pos
assert_pure_kernel abs_covariance_general_exponential
assert_pure_kernel general_prefactor_le
assert_pure_kernel abs_covariance_general_uniform

end PhysProof.WilsonStrongCouplingDecayGeneral
