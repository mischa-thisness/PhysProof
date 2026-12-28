import PhysProof.Physics.QFT.Antiparticles.RingField

/-! Two Worlds On A Ring — With antiparticles, a sender that starts excited changes nothing in the state of a receiver until light can arrive. Without them, two such devices, switched on weakly, send a signal that beats light. -/

noncomputable section
open MeasureTheory Set Filter
open scoped ComplexConjugate Topology

namespace PhysProof.Antiparticles
open RingWorld

namespace RingField

variable {T : ℝ} [hT : Fact (0 < T)] (F : RingField T)

theorem emit_ne_zero (hw : F.modes.weight 0 = 1) (hm : F.modes.mode 0 nothing = 0) :
    star (F.absorb (bump T)) nothing ≠ 0 := by
  intro h
  have h1 := congrArg star (F.modes.smear_star_mode (summable_fourierCoeff (bump T)) 0)
  rw [star_add, star_mul, star_mul, star_star, star_smul, star_one, hw, Complex.ofReal_one, mul_one,
    RCLike.star_def, Complex.conj_conj] at h1
  have h2 : F.modes.mode 0 (star (F.absorb (bump T)) nothing) +
      star (F.absorb (bump T)) (F.modes.mode 0 nothing) =
        AddCircle.fourierCoeff (bump T) 0 • nothing :=
    congrArg (fun A : Fock →L[ℂ] Fock => A nothing) h1
  rw [h, hm, map_zero, map_zero, add_zero] at h2
  refine absurd ((smul_eq_zero.mp h2.symm).resolve_left (fourierCoeff_bump T)) fun h0 => ?_
  have h3 := norm_nothing
  rw [h0, norm_zero] at h3
  exact zero_ne_one h3

theorem return_ne_zero {f : C(AddCircle T, ℂ)} (h : star (F.absorb f) nothing ≠ 0) :
    F.absorb f (star (F.absorb f) nothing) ≠ 0 := fun h0 => h <| by
  have h1 := F.emit_inner f nothing (star (F.absorb f) nothing)
  rw [h0, inner_zero_right] at h1
  exact inner_self_eq_zero.mp h1

theorem influence_bump : F.theory.influence (T / 2) (bump T) (farBump T) =
    ‖F.absorb (bump T) (star (F.absorb (bump T)) nothing)‖ ^ 2 := by
  set c := Complex.exp (Complex.I * ((T / 2 * freq T 0 : ℝ) : ℂ)) with hc
  have hn : ‖conj c‖ = 1 := by
    rw [RCLike.norm_conj, hc, Complex.norm_exp_I_mul_ofReal]
  have h1 : F.theory.absorbAt (T / 2) (farBump T) = onAll (conj c • F.absorb (bump T)) := by
    rw [absorbAt_eq, later_farBump, absorb_scale]
  have h2 : ∀ x : Fock, F.absorb (bump T) (F.absorb (bump T) x) = 0 := fun x =>
    congrArg (fun A : Fock →L[ℂ] Fock => A x) (F.absorb_twice (bump T))
  rw [ChargedTheory.influence, ChargedTheory.click, h1]
  change ‖conj c • F.absorb (bump T) (star (F.absorb (bump T)) nothing)‖ ^ 2 -
    (inner ℂ (conj c • F.absorb (bump T) nothing) (conj c • F.absorb (bump T)
      (F.absorb (bump T) (star (F.absorb (bump T)) nothing)))).re = _
  rw [h2, smul_zero, inner_zero_right, Complex.zero_re, sub_zero, norm_smul, hn, one_mul]

theorem apart_bump : F.theory.Apart (bump T) (farBump T) := by
  have hT0 := hT.out
  refine ⟨⟨0, subset_tsupport _ (bump_zero T)⟩, ⟨((T / 2 : ℝ) : AddCircle T),
    subset_tsupport _ ?_⟩, T / 4, by positivity, fun p hp q hq => ?_⟩
  · change bump T (((T / 2 : ℝ) : AddCircle T) + -((T / 2 : ℝ) : AddCircle T)) ≠ 0
    rw [add_neg_cancel]
    exact bump_zero T
  · have h1 := Metric.mem_closedBall.mp (tsupport_bump T hp)
    have h2 := Metric.mem_closedBall.mp (tsupport_farBump T hq)
    have h3 : dist (0 : AddCircle T) ((T / 2 : ℝ) : AddCircle T) = T / 2 := by
      rw [dist_eq_norm, zero_sub, norm_neg, AddCircle.norm_half_period_eq, abs_of_pos hT0]
    have h4 := dist_triangle4 (0 : AddCircle T) p q ((T / 2 : ℝ) : AddCircle T)
    rw [dist_comm 0 p] at h4
    linarith

theorem influence_ne_zero (hw : F.modes.weight 0 = 1) (hm : F.modes.mode 0 nothing = 0) :
    F.theory.influence (T / 2) (bump T) (farBump T) ≠ 0 := by
  rw [influence_bump]
  exact pow_ne_zero 2 (norm_ne_zero_iff.mpr (F.return_ne_zero (F.emit_ne_zero hw hm)))

theorem delivers (hw : F.modes.weight 0 = 1) (hm : F.modes.mode 0 nothing = 0) :
    F.theory.Delivers :=
  ⟨bump T, farBump T, F.apart_bump, T / 2, half_pos hT.out, F.influence_ne_zero hw hm⟩

end RingField

namespace RingWorlds

variable (T : ℝ)

theorem freq_nonneg [hT : Fact (0 < T)] {k : ℤ} (hk : 0 ≤ k) : 0 ≤ freq T k := by
  have h : (0 : ℝ) ≤ k := by exact_mod_cast hk
  have := hT.out
  rw [freq]
  positivity

theorem freq_neg [hT : Fact (0 < T)] {k : ℤ} (hk : ¬ 0 ≤ k) : freq T k < 0 := by
  have h : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt (not_le.mp hk)
  rw [freq]
  refine div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg Real.two_pi_pos (by linarith)) hT.out

def allModes : FermiModes ℤ Fock where
  mode k := if 0 ≤ k then lower k else raise k
  weight _ := 1
  weight_le _ := le_rfl
  mode_star j k := by
    rw [Complex.ofReal_one, one_smul]
    by_cases hj : 0 ≤ j <;> by_cases hk : 0 ≤ k
    · rw [ite_eq_left hj, ite_eq_left hk, star_lower]
      exact lower_raise j k
    · rw [ite_eq_left hj, ite_eq_right hk, star_raise,
        ite_eq_right (fun h : j = k => hk (h ▸ hj))]
      exact lower_lower j k
    · rw [ite_eq_right hj, ite_eq_left hk, star_lower,
        ite_eq_right (fun h : j = k => hj (h ▸ hk))]
      exact raise_raise j k
    · rw [ite_eq_right hj, ite_eq_right hk, star_raise, add_comm]
      refine (lower_raise k j).trans ?_
      simp only [eq_comm]
  mode_mode j k := by
    by_cases hj : 0 ≤ j <;> by_cases hk : 0 ≤ k
    · rw [ite_eq_left hj, ite_eq_left hk]
      exact lower_lower j k
    · rw [ite_eq_left hj, ite_eq_right hk]
      exact (lower_raise j k).trans (ite_eq_right fun h : j = k => hk (h ▸ hj))
    · rw [ite_eq_right hj, ite_eq_left hk, add_comm]
      exact (lower_raise k j).trans (ite_eq_right fun h : k = j => hj (h.symm ▸ hk))
    · rw [ite_eq_right hj, ite_eq_right hk]
      exact raise_raise j k

def halfModes : FermiModes ℤ Fock where
  mode k := if 0 ≤ k then lower k else 0
  weight k := if 0 ≤ k then 1 else 0
  weight_le k := by split_ifs <;> norm_num
  mode_star j k := by
    by_cases hj : 0 ≤ j <;> by_cases hk : 0 ≤ k
    · rw [ite_eq_left hj, ite_eq_left hk, ite_eq_left hk, star_lower, Complex.ofReal_one, one_smul]
      exact lower_raise j k
    · rw [ite_eq_left hj, ite_eq_right hk, star_zero, mul_zero, zero_mul, add_zero,
        ite_eq_right (fun h : j = k => hk (h ▸ hj))]
    · rw [ite_eq_right hj, ite_eq_left hk, mul_zero, zero_mul, add_zero,
        ite_eq_right (fun h : j = k => hj (h ▸ hk))]
    · rw [ite_eq_right hj, ite_eq_right hk, ite_eq_right hk, star_zero, mul_zero, add_zero,
        Complex.ofReal_zero, zero_smul, ite_self]
  mode_mode j k := by
    by_cases hj : 0 ≤ j <;> by_cases hk : 0 ≤ k
    · rw [ite_eq_left hj, ite_eq_left hk]
      exact lower_lower j k
    · rw [ite_eq_right hk, mul_zero, zero_mul, add_zero]
    · rw [ite_eq_right hj, mul_zero, zero_mul, add_zero]
    · rw [ite_eq_right hj, zero_mul, mul_zero, add_zero]

variable [hT : Fact (0 < T)]

def withAntiparticles : RingField T where
  modes := allModes
  cost k := |freq T k|
  unit k := if 0 ≤ k then 1 else -1
  cost_nonneg _ := abs_nonneg _
  turn_cost t k := by
    change _ * (if 0 ≤ k then lower k else raise k) * _ = _ • (if 0 ≤ k then lower k else raise k)
    by_cases hk : 0 ≤ k
    · rw [ite_eq_left hk, turn_lower, abs_of_nonneg (freq_nonneg T hk)]
    · rw [ite_eq_right hk, turn_raise, abs_of_neg (freq_neg T hk), mul_neg, Complex.ofReal_neg,
        mul_neg]
  turn_unit s k := by
    change _ * (if 0 ≤ k then lower k else raise k) * _ = _ • (if 0 ≤ k then lower k else raise k)
    by_cases hk : 0 ≤ k
    · rw [ite_eq_left hk, turn_lower, ite_eq_left hk, mul_one]
    · rw [ite_eq_right hk, turn_raise, ite_eq_right hk, mul_neg, mul_one, Complex.ofReal_neg,
        mul_neg]

def withoutAntiparticles : RingField T where
  modes := halfModes
  cost k := |freq T k|
  unit _ := 1
  cost_nonneg _ := abs_nonneg _
  turn_cost t k := by
    change _ * (if 0 ≤ k then lower k else 0) * _ = _ • (if 0 ≤ k then lower k else 0)
    by_cases hk : 0 ≤ k
    · rw [ite_eq_left hk, turn_lower, abs_of_nonneg (freq_nonneg T hk)]
    · rw [ite_eq_right hk, mul_zero, zero_mul, smul_zero]
  turn_unit s k := by
    change _ * (if 0 ≤ k then lower k else 0) * _ = _ • (if 0 ≤ k then lower k else 0)
    by_cases hk : 0 ≤ k
    · rw [ite_eq_left hk, turn_lower, mul_one]
    · rw [ite_eq_right hk, mul_zero, zero_mul, smul_zero]

theorem withAntiparticles_delivers : (withAntiparticles T).theory.Delivers :=
  (withAntiparticles T).delivers rfl (lower_nothing 0)

theorem withoutAntiparticles_influence :
    (withoutAntiparticles T).theory.influence (T / 2) (bump T) (farBump T) ≠ 0 :=
  (withoutAntiparticles T).influence_ne_zero rfl (lower_nothing 0)

theorem withoutAntiparticles_no_opposite :
    ¬ (withoutAntiparticles T).theory.OppositeChargeExists := by
  rintro ⟨x, hx, h⟩
  refine hx (ext_apply fun S => ?_)
  rw [zero_apply]
  set s := Real.pi / (S.card + 1) with hs
  have h1 := congrArg (fun y : Fock => y S) (h s)
  have h2 : (observable fun _ => 1).expOp s x S =
      Complex.exp (-(Complex.I * s)) * x S := h1.trans (smul_apply _ _ S)
  rw [observable_apply, total, Finset.sum_const, nsmul_one] at h2
  have h3 : Complex.exp (Complex.I * ((s * S.card : ℝ) : ℂ)) =
      -Complex.exp (-(Complex.I * s)) := by
    have h4 : Complex.I * ((s * S.card : ℝ) : ℂ) = Real.pi * Complex.I + -(Complex.I * s) := by
      have h5 : s * S.card = Real.pi - s := by
        rw [hs]
        field_simp
        ring
      rw [h5]
      push_cast
      ring
    rw [h4, Complex.exp_add, Complex.exp_pi_mul_I, neg_one_mul]
  rw [h3, neg_mul, neg_eq_iff_add_eq_zero, ← two_mul] at h2
  exact ((mul_eq_zero.mp h2).resolve_left two_ne_zero |> mul_eq_zero.mp).resolve_left
    (Complex.exp_ne_zero _)

theorem ring_with_antiparticles :
    (withAntiparticles T).theory.SpeedLimit ∧ (withAntiparticles T).theory.LowestEnergy ∧
      (withAntiparticles T).theory.Delivers ∧ (withAntiparticles T).theory.OppositeChargeExists :=
  have hS := (withAntiparticles T).speedLimit_of_full_weight fun _ => rfl
  have hE := (withAntiparticles T).lowestEnergy
  have hD := withAntiparticles_delivers T
  ⟨hS, hE, hD, (withAntiparticles T).theory.oppositeChargeExists_of_speedLimit_lowestEnergy_delivers
    hS hE hD⟩

theorem ring_without_antiparticles :
    (withoutAntiparticles T).theory.LowestEnergy ∧ (withoutAntiparticles T).theory.Delivers ∧
      ¬ (withoutAntiparticles T).theory.OppositeChargeExists ∧
      (withoutAntiparticles T).theory.FasterThanLightSignal ∧
      ¬ (withoutAntiparticles T).theory.SpeedLimit :=
  have hE := (withoutAntiparticles T).lowestEnergy
  have hD := (withoutAntiparticles T).delivers rfl (lower_nothing 0)
  have hO := withoutAntiparticles_no_opposite T
  ⟨hE, hD, hO, (withoutAntiparticles T).theory
      |>.fasterThanLightSignal_of_no_oppositeCharge_lowestEnergy_delivers hE hD hO,
    fun hS => hO ((withoutAntiparticles T).theory
      |>.oppositeChargeExists_of_speedLimit_lowestEnergy_delivers hS hE hD)⟩

theorem ring_devices_with_antiparticles_wait_for_light {a b : C(AddCircle T, ℂ)} {t : ℝ}
    (h : (withAntiparticles T).theory.OutOfReach a b t) (ε ε' : ℝ) (α β : ℂ) :
    deviceState (pulse (coupling (onField (atTime (withAntiparticles T).theory.energy t
        ((withAntiparticles T).absorb b)))) ε'
        (either α β (sent (star ((withAntiparticles T).absorb a)) ε nothing))) =
      deviceState (pulse (coupling (onField (atTime (withAntiparticles T).theory.energy t
        ((withAntiparticles T).absorb b)))) ε' (either α β (up nothing))) :=
  (withAntiparticles T).theory.receiver_waits_for_light_of_speedLimit
    ((withAntiparticles T).speedLimit_of_full_weight fun _ => rfl) h (fun _ => rfl) (fun _ => rfl)
    ε ε' α β

theorem ring_devices_with_antiparticles_notice_light : ∀ᶠ ε in 𝓝[≠] (0 : ℝ), ∀ᶠ ε' in 𝓝[≠] (0 : ℝ),
    excited (onField (atTime (withAntiparticles T).theory.energy (T / 2)
        ((withAntiparticles T).absorb (farBump T)))) ε'
        (sent (star ((withAntiparticles T).absorb (bump T))) ε nothing) ≠
      excited (onField (atTime (withAntiparticles T).theory.energy (T / 2)
        ((withAntiparticles T).absorb (farBump T)))) ε' (up nothing) :=
  (withAntiparticles T).theory.reading_changes_of_influence (fun _ => rfl) (fun _ => rfl)
    ((withAntiparticles T).influence_ne_zero rfl (lower_nothing 0))

theorem ring_devices_without_antiparticles_beat_light :
    (∀ t ε, excited (onField (atTime (withoutAntiparticles T).theory.energy t
        ((withoutAntiparticles T).absorb (farBump T)))) ε (up nothing) = 0) ∧
      ∃ t > 0, (withoutAntiparticles T).theory.OutOfReach (bump T) (farBump T) t ∧
        ∀ᶠ ε in 𝓝[≠] (0 : ℝ), ∀ᶠ ε' in 𝓝[≠] (0 : ℝ),
          0 < excited (onField (atTime (withoutAntiparticles T).theory.energy t
            ((withoutAntiparticles T).absorb (farBump T)))) ε'
              (sent (star ((withoutAntiparticles T).absorb (bump T))) ε nothing) :=
  (withoutAntiparticles T).theory
    |>.switched_devices_beat_light_of_no_oppositeCharge_lowestEnergy_delivery
      (withoutAntiparticles T).lowestEnergy (withoutAntiparticles_no_opposite T)
      (withoutAntiparticles T).apart_bump
      ⟨T / 2, withoutAntiparticles_influence T⟩ rfl rfl fun _ => rfl

end RingWorlds

assert_pure_kernel RingField.influence_bump
assert_pure_kernel RingWorlds.ring_with_antiparticles
assert_pure_kernel RingWorlds.ring_without_antiparticles
assert_pure_kernel RingWorlds.ring_devices_with_antiparticles_wait_for_light
assert_pure_kernel RingWorlds.ring_devices_with_antiparticles_notice_light
assert_pure_kernel RingWorlds.ring_devices_without_antiparticles_beat_light

end PhysProof.Antiparticles
