import PhysProof.Physics.QFT.Constructive.PlaquetteExpectation
import PhysProof.Physics.QFT.Constructive.HaarPointExpectation
import PhysProof.Physics.QFT.Constructive.ActivatedPlaquette
import Mathlib.Util.AssertNoSorry
import PhysProof.Util.AssertPureKernel

/-! Wilson Plaquette Bounds — road-2026-10-07-001 U2, the trace half only. The per-plaquette Wilson action contribution plaqAction p U = 1 - (1/N) Re tr U_p of the constructed Wilson-Gibbs action is to lie. -/

namespace PhysProof
namespace WilsonGibbs

open MeasureTheory WilsonConfiguration Matrix ActivatedPlaquette

section Bounds

variable {N : ℕ} {E : Type*}

theorem abs_plaqObservable_le_one_general (p : Fin 4 → E × Bool)
    (U : ConfigSpace N E) : |plaqObservable (N := N) p U| ≤ 1 := by
  unfold plaqObservable
  rcases Nat.eq_zero_or_pos N with hN | hN
  · subst hN; simp
  · have hN' : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
    rw [abs_mul, abs_of_pos (show (0 : ℝ) < 1 / (N : ℝ) by positivity)]
    calc 1 / (N : ℝ) * |((plaqHolonomy U p :
            Matrix (Fin N) (Fin N) ℂ).trace).re|
        ≤ 1 / (N : ℝ) * (N : ℝ) := by
          have := abs_re_trace_le (plaqHolonomy U p)
          gcongr
      _ = 1 := by field_simp

theorem plaqObservable_le_one (p : Fin 4 → E × Bool) (U : ConfigSpace N E) :
    plaqObservable (N := N) p U ≤ 1 :=
  (abs_le.mp (abs_plaqObservable_le_one_general p U)).2

theorem neg_one_le_plaqObservable (p : Fin 4 → E × Bool)
    (U : ConfigSpace N E) :
    -1 ≤ plaqObservable (N := N) p U :=
  (abs_le.mp (abs_plaqObservable_le_one_general p U)).1

noncomputable def plaqAction (p : Fin 4 → E × Bool) (U : ConfigSpace N E) :
    ℝ :=
  1 - plaqObservable (N := N) p U

theorem plaqAction_eq_trace (p : Fin 4 → E × Bool) (U : ConfigSpace N E) :
    plaqAction (N := N) p U
      = 1 - (1 / (N : ℝ))
          * ((plaqHolonomy U p : Matrix (Fin N) (Fin N) ℂ).trace).re :=
  rfl

theorem plaqAction_nonneg (p : Fin 4 → E × Bool) (U : ConfigSpace N E) :
    0 ≤ plaqAction (N := N) p U := by
  unfold plaqAction
  linarith [plaqObservable_le_one (N := N) p U]

theorem plaqAction_le_two (p : Fin 4 → E × Bool) (U : ConfigSpace N E) :
    plaqAction (N := N) p U ≤ 2 := by
  unfold plaqAction
  linarith [neg_one_le_plaqObservable (N := N) p U]

theorem plaqAction_N_zero (p : Fin 4 → E × Bool) (U : ConfigSpace 0 E) :
    plaqAction (N := 0) p U = 1 := by
  simp [plaqAction, plaqObservable]

theorem continuous_plaqAction (p : Fin 4 → E × Bool) :
    Continuous (plaqAction (N := N) (E := E) p) :=
  continuous_const.sub (continuous_const.mul (Complex.continuous_re.comp
    ((continuous_subtype_val.comp (continuous_plaqHolonomy p)).matrix_trace)))

theorem wilsonGibbsAction_eq_sum_plaqAction (P : Finset (Fin 4 → E × Bool))
    (U : ConfigSpace N E) :
    wilsonGibbsAction P U = ∑ p ∈ P, plaqAction (N := N) p U :=
  rfl

theorem wilsonGibbsAction_nonneg (P : Finset (Fin 4 → E × Bool))
    (U : ConfigSpace N E) :
    0 ≤ wilsonGibbsAction (N := N) P U := by
  rw [wilsonGibbsAction_eq_sum_plaqAction]
  exact Finset.sum_nonneg fun p _ => plaqAction_nonneg p U

theorem wilsonGibbsAction_le_two_mul_card (P : Finset (Fin 4 → E × Bool))
    (U : ConfigSpace N E) :
    wilsonGibbsAction (N := N) P U ≤ 2 * (P.card : ℝ) := by
  rw [wilsonGibbsAction_eq_sum_plaqAction]
  calc ∑ p ∈ P, plaqAction (N := N) p U ≤ ∑ _p ∈ P, (2 : ℝ) :=
        Finset.sum_le_sum fun p _ => plaqAction_le_two p U
    _ = 2 * (P.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]

theorem exp_neg_wilsonGibbsAction_eq_prod (P : Finset (Fin 4 → E × Bool))
    (β : ℝ) (U : ConfigSpace N E) :
    Real.exp (-β * wilsonGibbsAction (N := N) P U)
      = Real.exp (-2 * β) ^ P.card
          * ∏ p ∈ P, (1 + activity β (plaqAction (N := N) p U)) := by
  rw [wilsonGibbsAction_eq_sum_plaqAction, Finset.mul_sum, Real.exp_sum,
    Finset.prod_congr rfl fun p _ => weight_split β (plaqAction (N := N) p U),
    Finset.prod_mul_distrib, Finset.prod_const]

theorem exp_neg_wilsonGibbsAction_eq_sum_powerset
    (P : Finset (Fin 4 → E × Bool)) (β : ℝ) (U : ConfigSpace N E) :
    Real.exp (-β * wilsonGibbsAction (N := N) P U)
      = Real.exp (-2 * β) ^ P.card
          * ∑ A ∈ P.powerset, ∏ p ∈ A, activity β (plaqAction (N := N) p U) := by
  rw [exp_neg_wilsonGibbsAction_eq_prod, Finset.prod_one_add]

theorem wilsonGibbs_eq_activatedDensity [Fintype E] (P : Finset (Fin 4 → E × Bool))
    (β : ℝ) :
    wilsonGibbs (N := N) (E := E) P β
      = (ENNReal.ofReal
            (partitionZ (configMeasure N E) (wilsonGibbsAction (N := N) P) β))⁻¹
          • (configMeasure N E).withDensity fun U =>
              ENNReal.ofReal (Real.exp (-2 * β) ^ P.card
                * ∏ p ∈ P, (1 + activity β (plaqAction (N := N) p U))) := by
  unfold wilsonGibbs gibbsMeasure
  simp_rw [exp_neg_wilsonGibbsAction_eq_prod]

theorem wilsonPartitionZ_eq_activated [Fintype E] (P : Finset (Fin 4 → E × Bool))
    (β : ℝ) :
    partitionZ (configMeasure N E) (wilsonGibbsAction (N := N) P) β
      = Real.exp (-2 * β) ^ P.card
          * ∫ U, ∏ p ∈ P, (1 + activity β (plaqAction (N := N) p U))
              ∂(configMeasure N E) := by
  unfold partitionZ
  simp_rw [exp_neg_wilsonGibbsAction_eq_prod]
  exact integral_const_mul _ _

theorem activity_plaqAction_nonneg {β : ℝ} (hβ : 0 ≤ β)
    (p : Fin 4 → E × Bool) (U : ConfigSpace N E) :
    0 ≤ activity β (plaqAction (N := N) p U) :=
  activity_nonneg hβ (plaqAction_le_two p U)

theorem activationProbability_plaqAction_nonneg {β : ℝ} (hβ : 0 ≤ β)
    (p : Fin 4 → E × Bool) (U : ConfigSpace N E) :
    0 ≤ activationProbability β (plaqAction (N := N) p U) :=
  activationProbability_nonneg hβ (plaqAction_le_two p U)

theorem activationProbability_plaqAction_le_uniform {β : ℝ} (hβ : 0 ≤ β)
    (p : Fin 4 → E × Bool) (U : ConfigSpace N E) :
    activationProbability β (plaqAction (N := N) p U)
      ≤ 1 - Real.exp (-2 * β) :=
  activationProbability_le_uniform hβ (plaqAction_nonneg p U)

theorem activationProbability_plaqAction_le_two_mul {β : ℝ} (hβ : 0 ≤ β)
    (p : Fin 4 → E × Bool) (U : ConfigSpace N E) :
    activationProbability β (plaqAction (N := N) p U) ≤ 2 * β :=
  (activationProbability_plaqAction_le_uniform hβ p U).trans
    (uniformActivation_le_two_mul β)

theorem activationProbability_plaqAction_lt_one (β : ℝ)
    (p : Fin 4 → E × Bool) (U : ConfigSpace N E) :
    activationProbability β (plaqAction (N := N) p U) < 1 := by
  unfold activationProbability
  linarith [Real.exp_pos (-β * (2 - plaqAction (N := N) p U))]

theorem plaqAction_activation_bounds {β : ℝ} (hβ : 0 ≤ β)
    (p : Fin 4 → E × Bool) (U : ConfigSpace N E) :
    0 ≤ activity β (plaqAction (N := N) p U)
      ∧ 0 ≤ activationProbability β (plaqAction (N := N) p U)
      ∧ activationProbability β (plaqAction (N := N) p U)
          ≤ 1 - Real.exp (-2 * β)
      ∧ 1 - Real.exp (-2 * β) ≤ 2 * β :=
  ⟨activity_plaqAction_nonneg hβ p U,
    activationProbability_plaqAction_nonneg hβ p U,
    activationProbability_plaqAction_le_uniform hβ p U,
    uniformActivation_le_two_mul β⟩

end Bounds

section Identity

variable {N : ℕ} {E : Type*}

theorem plaqHolonomy_one (p : Fin 4 → E × Bool) :
    plaqHolonomy (1 : ConfigSpace N E) p = 1 := by
  have h : ∀ eb : E × Bool, edgeFactor (1 : ConfigSpace N E) eb = 1 := by
    intro eb
    unfold edgeFactor
    by_cases hb : eb.2 <;> simp [hb]
  unfold plaqHolonomy
  rw [h, h, h, h, one_mul, one_mul, one_mul]

theorem plaqObservable_one (hN : 0 < N) (p : Fin 4 → E × Bool) :
    plaqObservable (N := N) p (1 : ConfigSpace N E) = 1 := by
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  unfold plaqObservable
  rw [plaqHolonomy_one]
  simp [Matrix.trace_one]
  field_simp

theorem plaqAction_one (hN : 0 < N) (p : Fin 4 → E × Bool) :
    plaqAction (N := N) p (1 : ConfigSpace N E) = 0 := by
  unfold plaqAction
  rw [plaqObservable_one hN, sub_self]

end Identity

theorem su2_anchor_plaqAction_one :
    plaqAction (N := 2) (E := Fin 8) anchorPlaquette 1 = 0 :=
  plaqAction_one (by norm_num) anchorPlaquette

theorem su2_anchor_plaqAction_centerFlip :
    plaqAction (N := 2) (E := Fin 8) anchorPlaquette (centerFlip 0) = 2 := by
  have h := plaqObservable_centerFlip_mul (E := Fin 8) (0 : Fin 8)
    anchorPlaquette rfl (by decide) (by decide) (by decide) 1
  rw [mul_one, plaqObservable_one (by norm_num)] at h
  unfold plaqAction
  rw [h]
  norm_num

theorem su2_anchor_weight_factorisation (β : ℝ) (U : ConfigSpace 2 (Fin 8)) :
    Real.exp (-β * wilsonGibbsAction (N := 2) {anchorPlaquette} U)
      = Real.exp (-2 * β)
          * (1 + activity β (plaqAction (N := 2) anchorPlaquette U)) := by
  rw [exp_neg_wilsonGibbsAction_eq_prod, Finset.card_singleton, pow_one,
    Finset.prod_singleton]

theorem su2_anchor_activation_bounds {β : ℝ} (hβ : 0 ≤ β)
    (U : ConfigSpace 2 (Fin 8)) :
    0 ≤ plaqAction (N := 2) anchorPlaquette U
      ∧ plaqAction (N := 2) anchorPlaquette U ≤ 2
      ∧ 0 ≤ activity β (plaqAction (N := 2) anchorPlaquette U)
      ∧ 0 ≤ activationProbability β (plaqAction (N := 2) anchorPlaquette U)
      ∧ activationProbability β (plaqAction (N := 2) anchorPlaquette U)
          ≤ 1 - Real.exp (-2 * β)
      ∧ 1 - Real.exp (-2 * β) ≤ 2 * β :=
  ⟨plaqAction_nonneg _ _, plaqAction_le_two _ _,
    plaqAction_activation_bounds hβ anchorPlaquette U⟩

theorem su2_anchor_activation_extremes (β : ℝ) :
    activationProbability β
        (plaqAction (N := 2) (E := Fin 8) anchorPlaquette 1)
        = 1 - Real.exp (-2 * β)
      ∧ activity β
        (plaqAction (N := 2) (E := Fin 8) anchorPlaquette (centerFlip 0)) = 0 := by
  rw [su2_anchor_plaqAction_one, su2_anchor_plaqAction_centerFlip]
  refine ⟨?_, ?_⟩
  · unfold activationProbability
    congr 2
    ring
  · unfold activity
    simp

end WilsonGibbs
end PhysProof

namespace PhysProof.WilsonGibbs
open ActivatedPlaquette WilsonConfiguration

example (U : ConfigSpace 2 (Fin 8)) :
    activationProbability (1 / 32) (plaqAction (N := 2) anchorPlaquette U)
      ≤ 1 / 16 :=
  (activationProbability_plaqAction_le_two_mul (by norm_num) _ U).trans
    (by norm_num)

example (U : ConfigSpace 3 (Fin 8)) :
    0 ≤ plaqAction (N := 3) anchorPlaquette U
      ∧ plaqAction (N := 3) anchorPlaquette U ≤ 2 :=
  ⟨plaqAction_nonneg _ _, plaqAction_le_two _ _⟩

example :
    plaqAction (N := 2) (E := Fin 8) anchorPlaquette 1
      ≠ plaqAction (N := 2) (E := Fin 8) anchorPlaquette (centerFlip 0) := by
  rw [su2_anchor_plaqAction_one, su2_anchor_plaqAction_centerFlip]
  norm_num

end PhysProof.WilsonGibbs

namespace PhysProof.WilsonGibbs
assert_no_sorry plaqAction_nonneg
assert_no_sorry plaqAction_le_two
assert_no_sorry wilsonGibbsAction_eq_sum_plaqAction
assert_no_sorry exp_neg_wilsonGibbsAction_eq_prod
assert_no_sorry wilsonGibbs_eq_activatedDensity
assert_no_sorry plaqAction_activation_bounds
assert_no_sorry su2_anchor_activation_bounds
assert_no_sorry su2_anchor_activation_extremes
end PhysProof.WilsonGibbs

namespace PhysProof.WilsonGibbs
assert_pure_kernel abs_plaqObservable_le_one_general
assert_pure_kernel plaqObservable_le_one
assert_pure_kernel neg_one_le_plaqObservable
assert_pure_kernel plaqAction_eq_trace
assert_pure_kernel plaqAction_nonneg
assert_pure_kernel plaqAction_le_two
assert_pure_kernel plaqAction_N_zero
assert_pure_kernel continuous_plaqAction
assert_pure_kernel wilsonGibbsAction_eq_sum_plaqAction
assert_pure_kernel wilsonGibbsAction_nonneg
assert_pure_kernel wilsonGibbsAction_le_two_mul_card
assert_pure_kernel exp_neg_wilsonGibbsAction_eq_prod
assert_pure_kernel exp_neg_wilsonGibbsAction_eq_sum_powerset
assert_pure_kernel wilsonGibbs_eq_activatedDensity
assert_pure_kernel wilsonPartitionZ_eq_activated
assert_pure_kernel activity_plaqAction_nonneg
assert_pure_kernel activationProbability_plaqAction_nonneg
assert_pure_kernel activationProbability_plaqAction_le_uniform
assert_pure_kernel activationProbability_plaqAction_le_two_mul
assert_pure_kernel activationProbability_plaqAction_lt_one
assert_pure_kernel plaqAction_activation_bounds
assert_pure_kernel plaqHolonomy_one
assert_pure_kernel plaqObservable_one
assert_pure_kernel plaqAction_one
assert_pure_kernel su2_anchor_plaqAction_one
assert_pure_kernel su2_anchor_plaqAction_centerFlip
assert_pure_kernel su2_anchor_weight_factorisation
assert_pure_kernel su2_anchor_activation_bounds
assert_pure_kernel su2_anchor_activation_extremes
end PhysProof.WilsonGibbs
