import PhysProof.Foundations.InformationThermodynamics.CanonicalFeedback
import PhysProof.Util.AssertPureKernel
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy

/-! Landauer Erasure — Classical finite Reeb-Wolf form of Landauer's principle. -/

set_option linter.style.longLine false

noncomputable section

namespace PhysProof.LandauerErasure

open Finset InformationTheory PhysProof.CanonicalFeedback
open scoped BigOperators

section Evolution

variable {Ω : Type*} [Fintype Ω]

def evolve (U : Ω ≃ Ω) (d : FinDist Ω) : FinDist Ω where
  prob z := d.prob (U.symm z)
  nonneg z := d.nonneg _
  sum_one := by
    rw [Equiv.sum_comp U.symm d.prob]
    exact d.sum_one

theorem H_evolve (U : Ω ≃ Ω) (d : FinDist Ω) : H (evolve U d) = H d := by
  unfold H
  exact Equiv.sum_comp U.symm (fun z => Real.negMulLog (d.prob z))

def pushforward {Ω' : Type*} [Fintype Ω'] [DecidableEq Ω'] (f : Ω → Ω')
    (d : FinDist Ω) : FinDist Ω' where
  prob y := ∑ x, if f x = y then d.prob x else 0
  nonneg y := Finset.sum_nonneg fun x _ => by
    split_ifs
    · exact d.nonneg x
    · exact le_rfl
  sum_one := by
    rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    exact d.sum_one

theorem evolve_eq_pushforward [DecidableEq Ω] (U : Ω ≃ Ω) (d : FinDist Ω) :
    evolve U d = pushforward U d := by
  ext y
  show d.prob (U.symm y) = ∑ x, if U x = y then d.prob x else 0
  rw [Finset.sum_eq_single (U.symm y)]
  · simp
  · intro x _ hx
    have : U x ≠ y := fun h => hx (by rw [← h, Equiv.symm_apply_apply])
    simp [this]
  · intro h
    exact absurd (Finset.mem_univ _) h

end Evolution

variable {S B : Type*} [Fintype S] [Fintype B]

def meanEnergy (q : FinDist B) (E : B → ℝ) : ℝ := ∑ b, q.prob b * E b

def finalJoint (U : (S × B) ≃ (S × B)) (p : FinDist S) (q : FinDist B) :
    FinDist (S × B) :=
  evolve U (p.prod q)

def bathHeat (E : B → ℝ) (U : (S × B) ≃ (S × B)) (p : FinDist S) (q : FinDist B) : ℝ :=
  meanEnergy (finalJoint U p q).snd E - meanEnergy q E

theorem klDivD_gibbs [Nonempty B] (β : ℝ) (E : B → ℝ) (q : FinDist B) :
    klDivD q (gibbs β E) = -H q + β * meanEnergy q E + Real.log (partition β E) := by
  rw [H_eq_neg_sum]
  unfold klDivD meanEnergy
  have hterm : ∀ b ∈ (Finset.univ : Finset B),
      q.prob b * Real.log (q.prob b / (gibbs β E).prob b) =
        q.prob b * Real.log (q.prob b) + β * (q.prob b * E b) +
          q.prob b * Real.log (partition β E) := by
    intro b _
    rcases (q.nonneg b).eq_or_lt with h0 | hpos
    · rw [← h0]; simp
    · rw [Real.log_div hpos.ne' (gibbs_pos β E b).ne', log_gibbs]
      ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.sum_mul, q.sum_one]
  ring

theorem H_gibbs [Nonempty B] (β : ℝ) (E : B → ℝ) :
    H (gibbs β E) = β * meanEnergy (gibbs β E) E + Real.log (partition β E) := by
  have h := klDivD_gibbs β E (gibbs β E)
  rw [klDivD_self] at h
  linarith

theorem reeb_wolf_identity [Nonempty B] (β : ℝ) (E : B → ℝ)
    (U : (S × B) ≃ (S × B)) (p : FinDist S) :
    β * bathHeat E U p (gibbs β E) =
      (H p - H (finalJoint U p (gibbs β E)).fst) +
        mutualInfo (finalJoint U p (gibbs β E)) +
        klDivD (finalJoint U p (gibbs β E)).snd (gibbs β E) := by
  have hH : H (finalJoint U p (gibbs β E)) = H p + H (gibbs β E) := by
    rw [finalJoint, H_evolve, H_prod]
  have hK := klDivD_gibbs β E (finalJoint U p (gibbs β E)).snd
  have hG := H_gibbs β E
  unfold bathHeat mutualInfo
  linear_combination hH - hK + hG

theorem landauer_entropy_heat_bound [Nonempty B] (β : ℝ) (E : B → ℝ)
    (U : (S × B) ≃ (S × B)) (p : FinDist S) :
    β * bathHeat E U p (gibbs β E) ≥ H p - H (finalJoint U p (gibbs β E)).fst := by
  rw [reeb_wolf_identity]
  have h1 := mutualInfo_nonneg (finalJoint U p (gibbs β E))
  have h2 := klDivD_nonneg (finalJoint U p (gibbs β E)).snd (gibbs β E) (gibbs_pos β E)
  linarith

theorem landauer_heat_bound [Nonempty B] (β : ℝ) (hβ : 0 < β) (E : B → ℝ)
    (U : (S × B) ≃ (S × B)) (p : FinDist S) :
    bathHeat E U p (gibbs β E) ≥ (H p - H (finalJoint U p (gibbs β E)).fst) / β := by
  have h := landauer_entropy_heat_bound β E U p
  rw [ge_iff_le, div_le_iff₀ hβ]
  linarith

theorem H_bool (r : FinDist Bool) : H r = Real.binEntropy (r.prob true) := by
  have hs : r.prob false = 1 - r.prob true := by
    have := r.sum_one
    rw [Fintype.sum_bool] at this
    linarith
  unfold H
  rw [Fintype.sum_bool, hs, Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]

theorem H_fairCoin : H fairCoin = Real.log 2 := by
  rw [H_bool, Real.binEntropy_eq_log_two]
  show (1 : ℝ) / 2 = 2⁻¹
  norm_num

theorem fairCoin_pos (s : Bool) : 0 < fairCoin.prob s := by
  show (0 : ℝ) < 1 / 2
  norm_num

def erasureError (U : (Bool × B) ≃ (Bool × B)) (p : FinDist Bool) (q : FinDist B) : ℝ :=
  (finalJoint U p q).fst.prob true

theorem landauer_bit_erasure_exact_error [Nonempty B] (β : ℝ) (E : B → ℝ)
    (U : (Bool × B) ≃ (Bool × B)) :
    β * bathHeat E U fairCoin (gibbs β E) ≥
      Real.log 2 - Real.binEntropy (erasureError U fairCoin (gibbs β E)) := by
  have h := landauer_entropy_heat_bound β E U fairCoin
  rwa [H_fairCoin, H_bool] at h

theorem landauer_bit_erasure_bound [Nonempty B] (β : ℝ) (E : B → ℝ)
    (U : (Bool × B) ≃ (Bool × B)) (ε : ℝ) (hε : ε ≤ 1 / 2)
    (herr : erasureError U fairCoin (gibbs β E) ≤ ε) :
    β * bathHeat E U fairCoin (gibbs β E) ≥ Real.log 2 - Real.binEntropy ε := by
  have h := landauer_bit_erasure_exact_error β E U
  have h0 : 0 ≤ erasureError U fairCoin (gibbs β E) := FinDist.nonneg _ _
  have hmono : Real.binEntropy (erasureError U fairCoin (gibbs β E)) ≤ Real.binEntropy ε :=
    Real.binEntropy_strictMonoOn.monotoneOn
      ⟨h0, by linarith⟩ ⟨h0.trans herr, by linarith⟩ herr
  linarith

theorem landauer_bit_erasure_heat [Nonempty B] (β : ℝ) (hβ : 0 < β) (E : B → ℝ)
    (U : (Bool × B) ≃ (Bool × B)) (ε : ℝ) (hε : ε ≤ 1 / 2)
    (herr : erasureError U fairCoin (gibbs β E) ≤ ε) :
    bathHeat E U fairCoin (gibbs β E) ≥ (Real.log 2 - Real.binEntropy ε) / β := by
  have h := landauer_bit_erasure_bound β E U ε hε herr
  rw [ge_iff_le, div_le_iff₀ hβ]
  linarith

theorem finalJoint_pos (U : (S × B) ≃ (S × B)) (p : FinDist S) (q : FinDist B)
    (hp : ∀ s, 0 < p.prob s) (hq : ∀ b, 0 < q.prob b) (z : S × B) :
    0 < (finalJoint U p q).prob z :=
  mul_pos (hp _) (hq _)

theorem final_system_full_support [Nonempty B] (U : (S × B) ≃ (S × B)) (p : FinDist S)
    (q : FinDist B) (hp : ∀ s, 0 < p.prob s) (hq : ∀ b, 0 < q.prob b) (s : S) :
    0 < (finalJoint U p q).fst.prob s := by
  obtain ⟨b⟩ := ‹Nonempty B›
  exact lt_of_lt_of_le (finalJoint_pos U p q hp hq (s, b))
    ((finalJoint U p q).prob_le_fst s b)

theorem final_system_floor (U : (S × B) ≃ (S × B)) (p : FinDist S) (q : FinDist B)
    (c g : ℝ) (hc : ∀ s, c ≤ p.prob s) (hg : ∀ b, g ≤ q.prob b) (hg0 : 0 ≤ g) (s : S) :
    (Fintype.card B : ℝ) * (c * g) ≤ (finalJoint U p q).fst.prob s := by
  rw [FinDist.fst_prob]
  calc (Fintype.card B : ℝ) * (c * g) = ∑ _b : B, c * g := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ ≤ ∑ b, (finalJoint U p q).prob (s, b) :=
        Finset.sum_le_sum fun b _ => mul_le_mul (hc _) (hg _) hg0 (p.nonneg _)

theorem exact_erasure_impossible_finite_bath [Nonempty B] (β : ℝ) (E : B → ℝ)
    (U : (Bool × B) ≃ (Bool × B)) (p : FinDist Bool) (hp : ∀ s, 0 < p.prob s) :
    0 < erasureError U p (gibbs β E) ∧ (finalJoint U p (gibbs β E)).fst ≠ dirac false := by
  have hpos : 0 < erasureError U p (gibbs β E) :=
    final_system_full_support U p (gibbs β E) hp (gibbs_pos β E) true
  refine ⟨hpos, fun h => ?_⟩
  have h1 : erasureError U p (gibbs β E) = 0 := by
    rw [erasureError, h, dirac_prob]
    simp
  linarith

theorem erasureError_lt_one [Nonempty B] (β : ℝ) (E : B → ℝ)
    (U : (Bool × B) ≃ (Bool × B)) (p : FinDist Bool) (hp : ∀ s, 0 < p.prob s) :
    erasureError U p (gibbs β E) < 1 := by
  have hf := final_system_full_support U p (gibbs β E) hp (gibbs_pos β E) false
  have hs := (finalJoint U p (gibbs β E)).fst.sum_one
  rw [Fintype.sum_bool] at hs
  unfold erasureError
  linarith

def swapEraser : (Bool × Bool) ≃ (Bool × Bool) := Equiv.prodComm Bool Bool

theorem swap_final_fst (p q : FinDist Bool) : (finalJoint swapEraser p q).fst = q := by
  ext s
  show ∑ b, p.prob b * q.prob s = q.prob s
  rw [← Finset.sum_mul, p.sum_one, one_mul]

theorem swap_final_snd (p q : FinDist Bool) : (finalJoint swapEraser p q).snd = p := by
  ext b
  show ∑ s, p.prob b * q.prob s = p.prob b
  rw [← Finset.mul_sum, q.sum_one, mul_one]

theorem swap_finalJoint (p q : FinDist Bool) : finalJoint swapEraser p q = q.prod p := by
  ext z
  show p.prob z.2 * q.prob z.1 = q.prob z.1 * p.prob z.2
  ring

theorem swap_bathHeat (E : Bool → ℝ) (p q : FinDist Bool) :
    bathHeat E swapEraser p q = meanEnergy p E - meanEnergy q E := by
  rw [bathHeat, swap_final_snd]

theorem swap_erasureError (p q : FinDist Bool) :
    erasureError swapEraser p q = q.prob true := by
  rw [erasureError, swap_final_fst]

theorem swap_concrete_error :
    erasureError swapEraser fairCoin (gibbs 1 binaryEnergy) = 1 / 4 := by
  rw [swap_erasureError, binary_gibbs_prob]
  rfl

theorem swap_concrete_heat :
    bathHeat binaryEnergy swapEraser fairCoin (gibbs 1 binaryEnergy) = Real.log 3 / 4 := by
  rw [swap_bathHeat]
  simp only [meanEnergy, Fintype.sum_bool, binary_gibbs_prob, binaryEnergy, fairCoin,
    Bool.false_eq_true, ite_true, ite_false]
  ring

theorem binEntropy_quarter :
    Real.binEntropy (1 / 4) = 2 * Real.log 2 - 3 / 4 * Real.log 3 := by
  rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  simp only [Real.negMulLog]
  have h4 : Real.log (1 / 4 : ℝ) = -(2 * Real.log 2) := by
    rw [one_div, Real.log_inv, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    push_cast; ring
  have h34 : Real.log (1 - 1 / 4 : ℝ) = Real.log 3 - 2 * Real.log 2 := by
    rw [show (1 - 1 / 4 : ℝ) = 3 / 2 ^ 2 by norm_num,
      Real.log_div (by norm_num) (by norm_num), Real.log_pow]
    push_cast; ring
  rw [h4, h34]
  ring

theorem log_three_bounds : 4 * Real.log 2 < 3 * Real.log 3 ∧ Real.log 3 < 2 * Real.log 2 := by
  have h2 : (0 : ℝ) < 2 := by norm_num
  constructor
  · rw [← Real.log_rpow h2, ← Real.log_rpow (by norm_num : (0 : ℝ) < 3)]
    apply Real.log_lt_log (by positivity)
    norm_num
  · rw [← Real.log_rpow h2]
    apply Real.log_lt_log (by norm_num)
    norm_num

theorem swapEraser_witness :
    erasureError swapEraser fairCoin (gibbs 1 binaryEnergy) = 1 / 4 ∧
    (1 / 4 : ℝ) ≤ 1 / 2 ∧
    0 < Real.log 2 - Real.binEntropy (1 / 4) ∧
    Real.log 2 - Real.binEntropy (1 / 4) ≤
      1 * bathHeat binaryEnergy swapEraser fairCoin (gibbs 1 binaryEnergy) ∧
    0 < bathHeat binaryEnergy swapEraser fairCoin (gibbs 1 binaryEnergy) := by
  obtain ⟨hA, _⟩ := log_three_bounds
  have h3 := Real.log_pos (by norm_num : (1 : ℝ) < 3)
  refine ⟨swap_concrete_error, by norm_num, ?_, ?_, ?_⟩
  · rw [binEntropy_quarter]; linarith
  · exact landauer_bit_erasure_bound 1 binaryEnergy swapEraser (1 / 4) (by norm_num)
      swap_concrete_error.le
  · rw [swap_concrete_heat]; linarith

theorem klDivD_fairCoin_binaryGibbs :
    klDivD fairCoin (gibbs 1 binaryEnergy) = Real.log 2 - Real.log 3 / 2 := by
  unfold klDivD
  rw [Fintype.sum_bool, binary_gibbs_prob, binary_gibbs_prob]
  simp only [fairCoin, ite_true, Bool.false_eq_true, ite_false]
  rw [show (1 / 2 : ℝ) / (1 / 4) = 2 by norm_num, show (1 / 2 : ℝ) / (3 / 4) = 2 / 3 by norm_num,
    Real.log_div (by norm_num) (by norm_num)]
  ring

theorem swap_concrete_reeb_wolf_terms :
    H fairCoin - H (finalJoint swapEraser fairCoin (gibbs 1 binaryEnergy)).fst =
        3 / 4 * Real.log 3 - Real.log 2 ∧
    mutualInfo (finalJoint swapEraser fairCoin (gibbs 1 binaryEnergy)) = 0 ∧
    klDivD (finalJoint swapEraser fairCoin (gibbs 1 binaryEnergy)).snd (gibbs 1 binaryEnergy) =
        Real.log 2 - Real.log 3 / 2 ∧
    (3 / 4 * Real.log 3 - Real.log 2) + 0 + (Real.log 2 - Real.log 3 / 2) =
        1 * bathHeat binaryEnergy swapEraser fairCoin (gibbs 1 binaryEnergy) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [swap_final_fst, H_fairCoin, H_bool, binary_gibbs_prob]
    simp only [ite_true]
    rw [binEntropy_quarter]
    ring
  · rw [swap_finalJoint, mutualInfo_prod]
  · rw [swap_final_snd, klDivD_fairCoin_binaryGibbs]
  · rw [swap_concrete_heat]
    ring

theorem swap_floor_tight :
    (Fintype.card Bool : ℝ) * ((1 / 2) * (1 / 4)) =
      erasureError swapEraser fairCoin (gibbs 1 binaryEnergy) := by
  rw [swap_concrete_error, Fintype.card_bool]
  norm_num

def twoLevel (Δ : ℝ) (b : Bool) : ℝ := if b then Δ else 0

theorem gibbs_twoLevel_true (Δ : ℝ) :
    (gibbs 1 (twoLevel Δ)).prob true = Real.exp (-Δ) / (Real.exp (-Δ) + 1) := by
  simp [gibbs, partition, twoLevel]

theorem approximate_erasure_reachable (ε : ℝ) (hε : 0 < ε) :
    ∃ Δ : ℝ, 0 < erasureError swapEraser fairCoin (gibbs 1 (twoLevel Δ)) ∧
      erasureError swapEraser fairCoin (gibbs 1 (twoLevel Δ)) < ε := by
  refine ⟨-Real.log ε, ?_, ?_⟩
  · rw [swap_erasureError]
    exact gibbs_pos _ _ _
  · rw [swap_erasureError, gibbs_twoLevel_true, neg_neg, Real.exp_log hε,
      div_lt_iff₀ (by linarith)]
    nlinarith

theorem swap_error_attained (e : ℝ) (h0 : 0 < e) (h1 : e < 1) :
    erasureError swapEraser fairCoin (gibbs 1 (twoLevel (Real.log ((1 - e) / e)))) = e := by
  rw [swap_erasureError, gibbs_twoLevel_true, Real.exp_neg,
    Real.exp_log (div_pos (by linarith) h0)]
  have h1e : (1 - e) ≠ 0 := by linarith
  field_simp
  ring

theorem fair_bit_attainable_errors (e : ℝ) :
    (∃ (U : (Bool × Bool) ≃ (Bool × Bool)) (β : ℝ) (E : Bool → ℝ),
        erasureError U fairCoin (gibbs β E) = e) ↔ 0 < e ∧ e < 1 := by
  constructor
  · rintro ⟨U, β, E, rfl⟩
    exact ⟨(exact_erasure_impossible_finite_bath β E U fairCoin fairCoin_pos).1,
      erasureError_lt_one β E U fairCoin fairCoin_pos⟩
  · rintro ⟨h0, h1⟩
    exact ⟨swapEraser, 1, _, swap_error_attained e h0 h1⟩

theorem naive_landauer_fails_imperfect_erasure :
    ¬ (1 * bathHeat binaryEnergy swapEraser fairCoin (gibbs 1 binaryEnergy) ≥ Real.log 2) := by
  rw [swap_concrete_heat]
  obtain ⟨_, hB⟩ := log_three_bounds
  have h2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  intro h
  linarith

theorem binary_gibbs_prob_neg_one (x : Bool) :
    (gibbs (-1) binaryEnergy).prob x = if x then 3 / 4 else 1 / 4 := by
  cases x <;>
    norm_num [gibbs, partition, binaryEnergy, Fintype.sum_bool, Real.exp_log]

theorem heat_form_needs_positive_beta :
    ¬ (bathHeat binaryEnergy swapEraser fairCoin (gibbs (-1) binaryEnergy) ≥
        (H fairCoin - H (finalJoint swapEraser fairCoin (gibbs (-1) binaryEnergy)).fst) / (-1)) := by
  rw [swap_bathHeat, swap_final_fst, H_fairCoin, H_bool, binary_gibbs_prob_neg_one]
  simp only [meanEnergy, Fintype.sum_bool, binary_gibbs_prob_neg_one, binaryEnergy, fairCoin,
    Bool.false_eq_true, ite_true, ite_false]
  rw [show (3 / 4 : ℝ) = 1 - 1 / 4 by norm_num, Real.binEntropy_one_sub, binEntropy_quarter]
  obtain ⟨_, hB⟩ := log_three_bounds
  intro h
  linarith

def resetMap (z : Bool × Bool) : Bool × Bool := (false, z.2)

theorem resetMap_not_injective : ¬ Function.Injective resetMap := by
  intro h
  have := h (a₁ := (true, false)) (a₂ := (false, false)) rfl
  simp at this

def resetLaw (q : FinDist Bool) : FinDist (Bool × Bool) :=
  pushforward resetMap (fairCoin.prod q)

theorem resetLaw_fst (q : FinDist Bool) : (resetLaw q).fst = dirac false := by
  have hq := q.sum_one
  rw [Fintype.sum_bool] at hq
  ext s
  cases s <;>
    simp [resetLaw, pushforward, resetMap, Fintype.sum_prod_type, fairCoin]
  linarith

theorem resetLaw_snd (q : FinDist Bool) : (resetLaw q).snd = q := by
  ext b
  cases b <;>
    simp [resetLaw, pushforward, resetMap, Fintype.sum_prod_type, fairCoin]

theorem irreversible_reset_violates_bound (β : ℝ) (E : Bool → ℝ) :
    ¬ (β * (meanEnergy (resetLaw (gibbs β E)).snd E - meanEnergy (gibbs β E) E) ≥
        H fairCoin - H (resetLaw (gibbs β E)).fst) := by
  rw [resetLaw_snd, resetLaw_fst, H_fairCoin, H_dirac]
  have h2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  intro h
  simp at h
  linarith

theorem dirac_not_gibbs (β : ℝ) (E : Bool → ℝ) : dirac false ≠ gibbs β E := by
  intro h
  have h1 := gibbs_pos β E true
  rw [← h, dirac_prob] at h1
  simp at h1

theorem pure_bath_violates_bound (β : ℝ) :
    ¬ (β * bathHeat (fun _ => (0 : ℝ)) swapEraser fairCoin (dirac false) ≥
        H fairCoin - H (finalJoint swapEraser fairCoin (dirac false)).fst) := by
  rw [swap_bathHeat, swap_final_fst, H_fairCoin, H_dirac]
  have h2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  simp [meanEnergy]
  exact h2

theorem identity_finalJoint (p : FinDist S) (q : FinDist B) :
    finalJoint (Equiv.refl (S × B)) p q = p.prod q := by
  ext z
  rfl

theorem error_cap_hypothesis_needed [Nonempty B] (β : ℝ) (E : B → ℝ) :
    erasureError (Equiv.refl (Bool × B)) fairCoin (gibbs β E) ≤ 1 ∧
    ¬ (β * bathHeat E (Equiv.refl (Bool × B)) fairCoin (gibbs β E) ≥
        Real.log 2 - Real.binEntropy 1) := by
  have hheat : bathHeat E (Equiv.refl (Bool × B)) fairCoin (gibbs β E) = 0 := by
    rw [bathHeat, identity_finalJoint, FinDist.snd_prod, sub_self]
  have herr : erasureError (Equiv.refl (Bool × B)) fairCoin (gibbs β E) = 1 / 2 := by
    rw [erasureError, identity_finalJoint, FinDist.fst_prod]
    rfl
  have h2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  refine ⟨by rw [herr]; norm_num, ?_⟩
  rw [hheat, Real.binEntropy_one]
  intro h
  linarith

theorem already_erased_control [Nonempty B] (β : ℝ) (E : B → ℝ) :
    (finalJoint (Equiv.refl (Bool × B)) (dirac false) (gibbs β E)).fst = dirac false := by
  rw [identity_finalJoint, FinDist.fst_prod]

theorem not_every_positive_error_reachable :
    ¬ ∀ e : ℝ, 0 < e → ∃ (U : (Bool × Bool) ≃ (Bool × Bool)) (β : ℝ) (E : Bool → ℝ),
        erasureError U fairCoin (gibbs β E) = e := by
  intro h
  have := (fair_bit_attainable_errors 1).1 (h 1 one_pos)
  exact lt_irrefl _ this.2

theorem infinite_temperature_only_half [Nonempty B] (E : B → ℝ)
    (U : (Bool × B) ≃ (Bool × B)) :
    erasureError U fairCoin (gibbs 0 E) = 1 / 2 := by
  have hc : (0 : ℝ) < Fintype.card B := by exact_mod_cast Fintype.card_pos
  have hg : ∀ b, (gibbs 0 E).prob b = 1 / (Fintype.card B : ℝ) := by
    intro b
    simp [gibbs, partition]
  have hz : ∀ b, (finalJoint U fairCoin (gibbs 0 E)).prob (true, b) =
      1 / 2 * (1 / (Fintype.card B : ℝ)) := by
    intro b
    show fairCoin.prob (U.symm (true, b)).1 * (gibbs 0 E).prob (U.symm (true, b)).2 = _
    rw [hg]
    rfl
  unfold erasureError
  rw [FinDist.fst_prob, Finset.sum_congr rfl fun b _ => hz b, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul]
  field_simp

theorem attainable_errors_not_per_beta :
    ¬ ∀ β e : ℝ, 0 < e → e < 1 → ∃ (U : (Bool × Bool) ≃ (Bool × Bool)) (E : Bool → ℝ),
        erasureError U fairCoin (gibbs β E) = e := by
  intro h
  obtain ⟨U, E, hU⟩ := h 0 (1 / 4) (by norm_num) (by norm_num)
  rw [infinite_temperature_only_half] at hU
  norm_num at hU

example : 1 * bathHeat binaryEnergy swapEraser fairCoin (gibbs 1 binaryEnergy) ≥
    H fairCoin - H (finalJoint swapEraser fairCoin (gibbs 1 binaryEnergy)).fst :=
  landauer_entropy_heat_bound 1 binaryEnergy swapEraser fairCoin

example : 0 < erasureError swapEraser fairCoin (gibbs 1 binaryEnergy) :=
  (exact_erasure_impossible_finite_bath 1 binaryEnergy swapEraser fairCoin
    (fun _ => by show (0 : ℝ) < 1 / 2; norm_num)).1

example : ∃ Δ : ℝ, 0 < erasureError swapEraser fairCoin (gibbs 1 (twoLevel Δ)) ∧
    erasureError swapEraser fairCoin (gibbs 1 (twoLevel Δ)) < 1 / 1000 :=
  approximate_erasure_reachable (1 / 1000) (by norm_num)

example : erasureError swapEraser fairCoin
    (gibbs 1 (twoLevel (Real.log ((1 - 1 / 4) / (1 / 4))))) = 1 / 4 :=
  swap_error_attained (1 / 4) (by norm_num) (by norm_num)

example : (1 - 1 / 4 : ℝ) / (1 / 4) = 3 := by norm_num

example : (-1) * bathHeat binaryEnergy swapEraser fairCoin (gibbs (-1) binaryEnergy) ≥
    H fairCoin - H (finalJoint swapEraser fairCoin (gibbs (-1) binaryEnergy)).fst :=
  landauer_entropy_heat_bound (-1) binaryEnergy swapEraser fairCoin

example : ∃ (U : (Bool × Bool) ≃ (Bool × Bool)) (β : ℝ) (E : Bool → ℝ),
    erasureError U fairCoin (gibbs β E) = 999 / 1000 :=
  (fair_bit_attainable_errors (999 / 1000)).2 ⟨by norm_num, by norm_num⟩

example : bathHeat binaryEnergy swapEraser fairCoin (gibbs 1 binaryEnergy) ≥
    (Real.log 2 - Real.binEntropy (1 / 4)) / 1 :=
  landauer_bit_erasure_heat 1 one_pos binaryEnergy swapEraser (1 / 4) (by norm_num)
    swap_concrete_error.le

assert_pure_kernel H_evolve
assert_pure_kernel evolve_eq_pushforward
assert_pure_kernel klDivD_gibbs
assert_pure_kernel H_gibbs
assert_pure_kernel reeb_wolf_identity
assert_pure_kernel landauer_entropy_heat_bound
assert_pure_kernel landauer_heat_bound
assert_pure_kernel H_bool
assert_pure_kernel H_fairCoin
assert_pure_kernel landauer_bit_erasure_exact_error
assert_pure_kernel landauer_bit_erasure_bound
assert_pure_kernel landauer_bit_erasure_heat
assert_pure_kernel finalJoint_pos
assert_pure_kernel final_system_full_support
assert_pure_kernel final_system_floor
assert_pure_kernel exact_erasure_impossible_finite_bath
assert_pure_kernel swap_final_fst
assert_pure_kernel swap_final_snd
assert_pure_kernel swap_finalJoint
assert_pure_kernel swap_bathHeat
assert_pure_kernel swap_erasureError
assert_pure_kernel swap_concrete_error
assert_pure_kernel swap_concrete_heat
assert_pure_kernel binEntropy_quarter
assert_pure_kernel log_three_bounds
assert_pure_kernel swapEraser_witness
assert_pure_kernel klDivD_fairCoin_binaryGibbs
assert_pure_kernel swap_concrete_reeb_wolf_terms
assert_pure_kernel swap_floor_tight
assert_pure_kernel gibbs_twoLevel_true
assert_pure_kernel approximate_erasure_reachable
assert_pure_kernel naive_landauer_fails_imperfect_erasure
assert_pure_kernel resetMap_not_injective
assert_pure_kernel resetLaw_fst
assert_pure_kernel resetLaw_snd
assert_pure_kernel irreversible_reset_violates_bound
assert_pure_kernel dirac_not_gibbs
assert_pure_kernel pure_bath_violates_bound
assert_pure_kernel identity_finalJoint
assert_pure_kernel error_cap_hypothesis_needed
assert_pure_kernel already_erased_control
assert_pure_kernel fairCoin_pos
assert_pure_kernel erasureError_lt_one
assert_pure_kernel swap_error_attained
assert_pure_kernel fair_bit_attainable_errors
assert_pure_kernel not_every_positive_error_reachable
assert_pure_kernel infinite_temperature_only_half
assert_pure_kernel attainable_errors_not_per_beta
assert_pure_kernel binary_gibbs_prob_neg_one
assert_pure_kernel heat_form_needs_positive_beta

end PhysProof.LandauerErasure
