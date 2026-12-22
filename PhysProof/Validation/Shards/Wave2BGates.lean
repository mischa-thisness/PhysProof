module

public meta import PhysProof.Linter
public meta import PhysProof.Axioms.LiveAxiomInventory
public meta import PhysProof.Util.AssertPureKernel
public meta import PhysProof.Util.HeadlineScope
public meta import PhysProof.Util.PhysTagAttribute
public meta import PhysProof.Util.ProbePremises
public meta import PhysProof.Util.SorryCarriers
import all PhysProof.Physics.CondensedMatter.CoulombRadiiBridge
import all PhysProof.Physics.CondensedMatter.HardSphereBECBridge

/-! Sharded Wave 2B Verification Root — Module-sealed gates for 2 Wave 2B OAIMath cones. -/

set_option linter.style.longLine false

namespace PhysProof.Validation.Shards.Wave2B

headline_scope PhysProof.Physics.CondensedMatter.CoulombRadii.neutral_atom_outer_radii_asymptotic
  (pillar := "many-body-condensed")
  (source := "OpenAI Math (2026): iterated (Z->inf, then m->inf) m^(1/3) Thomas-Fermi outer atomic radii limit b_TF = (81*pi^2/2)^(1/3) for normalized ground states of spin-1/2 neutral 3D Coulomb atoms.")
  (grade := whole)
  (axioms := [])

headline_scope PhysProof.Physics.CondensedMatter.HardSphereBEC.hard_sphere_condensation_all_ground_states
  (pillar := "many-body-condensed")
  (source := "OpenAI Math (2026): thermodynamic-limit macroscopic BEC (liminf >= c_0 > 0) on 3D periodic tori T_L^3 for all existing pure, mixed, and projection ground states of dilute hard-sphere bosons.")
  (grade := clauses "periodic T_L^3 T=0 BEC liminf>=c0; assumes groundSpace!=bot")
  (axioms := [])

assert_headline_scope_count 2

/--
info:
-/
#guard_msgs (whitespace := lax) in
#headline_scope_flags

add_to_phys_tag "PP-0219" "Neutral atom TF radii" PhysProof.Physics.CondensedMatter.CoulombRadii.neutral_atom_outer_radii_asymptotic
add_to_phys_tier kernel_pure "many-body-condensed" PhysProof.Physics.CondensedMatter.CoulombRadii.neutral_atom_outer_radii_asymptotic
add_to_lit_ref BIB "OpenAIMath2026" "Coulomb outer radii" PhysProof.Physics.CondensedMatter.CoulombRadii.neutral_atom_outer_radii_asymptotic

add_to_phys_tag "PP-0220" "3D hard-sphere BEC" PhysProof.Physics.CondensedMatter.HardSphereBEC.hard_sphere_condensation_all_ground_states
add_to_phys_tier kernel_pure "many-body-condensed" PhysProof.Physics.CondensedMatter.HardSphereBEC.hard_sphere_condensation_all_ground_states
add_to_lit_ref BIB "OpenAIMath2026" "All ground states BEC" PhysProof.Physics.CondensedMatter.HardSphereBEC.hard_sphere_condensation_all_ground_states

assert_phys_tags_unique
verify_all_phys_tier_kernel_pure

assert_pure_kernel PhysProof.Physics.CondensedMatter.CoulombRadii.neutral_atom_outer_radii_asymptotic
assert_pure_kernel PhysProof.Physics.CondensedMatter.HardSphereBEC.hard_sphere_condensation_all_ground_states

assert_premises_not_refutable PhysProof.Physics.CondensedMatter.CoulombRadii.neutral_atom_outer_radii_asymptotic
assert_premises_not_refutable PhysProof.Physics.CondensedMatter.HardSphereBEC.hard_sphere_condensation_all_ground_states

assert_imported_axioms_in_live_inventory
assert_vendored_axiom_inventory_matches_env
assert_vendored_openai_pi_exponent_zero_sorry
assert_shard_zero_native_axioms
assert_shard_nolint_and_underscore_hyps_confined

section PremiseWitnesses

noncomputable section

open MeasureTheory Set Filter
open scoped Topology ContDiff BigOperators ComplexConjugate

private abbrev Pos3 := OAI.NeutralAtom.Position

private noncomputable def h1sAmp : ℝ := (Real.pi) ^ (-(1 / 2 : ℝ))

private noncomputable def h1sRad (x : Pos3) : ℝ := h1sAmp * Real.exp (-‖x‖)

private noncomputable def h1sRadGrad (a : Fin 3) (x : Pos3) : ℝ :=
  if x = 0 then 0 else -h1sAmp * (x a / ‖x‖) * Real.exp (-‖x‖)

def hydrogen1s : OAI.NeutralAtom.Wavefunction 1 :=
  fun σ x => if σ 0 = 0 then (h1sRad (x 0) : ℂ) else 0

def hydrogen1sGrad : OAI.NeutralAtom.Gradient 1 :=
  fun σ _ a x => if σ 0 = 0 then (h1sRadGrad a (x 0) : ℂ) else 0

theorem hydrogen1s_nonzero : hydrogen1s (fun _ => 0) (fun _ => 0) ≠ 0 := by
  simp only [hydrogen1s, ↓reduceIte, h1sRad, norm_zero, neg_zero, Real.exp_zero, mul_one,
    Complex.ofReal_eq_zero, ne_eq]
  exact (Real.rpow_pos_of_pos Real.pi_pos _).ne'

private def pos3EquivCfg1 : Pos3 ≃ₗᵢ[ℝ] OAI.NeutralAtom.Configuration 1 where
  toFun x _ := x
  invFun c := c 0
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv c := funext fun i => by fin_cases i; rfl
  norm_map' x := by
    simp [Pi.norm_def, Finset.univ_unique, Fin.default_eq_zero]

private def pos3MeasCfg1 : Pos3 ≃ᵐ OAI.NeutralAtom.Configuration 1 :=
  (MeasurableEquiv.funUnique (Fin 1) Pos3).symm

private lemma pos3MeasCfg1_mp :
    MeasurePreserving pos3MeasCfg1 (volume : Measure Pos3)
      (volume : Measure (OAI.NeutralAtom.Configuration 1)) :=
  (volume_preserving_funUnique (Fin 1) Pos3).symm

private lemma pos3EquivCfg1_mp :
    MeasurePreserving pos3EquivCfg1 (volume : Measure Pos3)
      (volume : Measure (OAI.NeutralAtom.Configuration 1)) := by
  have heq : (⇑pos3EquivCfg1 : Pos3 → OAI.NeutralAtom.Configuration 1) = ⇑pos3MeasCfg1 := rfl
  rw [heq]
  exact pos3MeasCfg1_mp

private lemma h1sAmp_sq : h1sAmp ^ 2 = Real.pi⁻¹ := by
  unfold h1sAmp
  rw [← Real.rpow_natCast, ← Real.rpow_mul Real.pi_pos.le]
  norm_num
  exact Real.rpow_neg_one Real.pi

private lemma wave2b_integrable_finset_sum {ι α : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x => ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a t)).fun_add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma wave2b_integral_finset_sum {ι α : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, ∑ i ∈ s, f i x ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    have hfa : Integrable (f a) μ := hf a (Finset.mem_insert_self a t)
    have hft : ∀ i ∈ t, Integrable (f i) μ := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    simp only [Finset.sum_insert ha]
    rw [integral_add hfa (wave2b_integrable_finset_sum t f hft), ih hft]

private lemma wave2b_mp_sub_left (x : Pos3) :
    MeasurePreserving (fun y : Pos3 => x - y) (volume : Measure Pos3) (volume : Measure Pos3) := by
  rw [show (fun y : Pos3 => x - y) = (fun z : Pos3 => x + z) ∘ Neg.neg from
    funext fun y => sub_eq_add_neg x y]
  exact (measurePreserving_add_left (volume : Measure Pos3) x).comp (Measure.measurePreserving_neg volume)

private lemma insertNth_contDiff (a : Fin 3) (y : Fin 2 → ℝ) :
    ContDiff ℝ ∞ (fun s : ℝ => (WithLp.toLp 2 (Fin.insertNth a s y) : Pos3)) :=
  (EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearMap.contDiff.comp
    (contDiff_pi.mpr fun i => by
      refine Fin.succAboveCases a ?_ (fun j => ?_) i
      · simp only [Fin.insertNth_apply_same]; exact contDiff_id
      · simp only [Fin.insertNth_apply_succAbove]; exact contDiff_const)

private lemma h1s_hasDeriv_r2 :
    ∀ r : ℝ, HasDerivAt (fun s : ℝ => -((s ^ 2 / 2 + s / 2 + 1 / 4) * Real.exp (-2 * s)))
      (r ^ 2 * Real.exp (-2 * r)) r := by
  intro r
  have h1 : HasDerivAt (fun s : ℝ => s ^ 2 / 2 + s / 2 + 1 / 4) (r + 1 / 2) r := by
    have hp := (((hasDerivAt_pow 2 r).div_const 2).add ((hasDerivAt_id r).div_const 2)).add_const (1 / 4 : ℝ)
    convert hp using 1
    · ext s; simp [Pi.add_apply]
    · push_cast; ring
  have h2 : HasDerivAt (fun s : ℝ => Real.exp (-2 * s)) (-2 * Real.exp (-2 * r)) r := by
    have hl : HasDerivAt (fun s : ℝ => -2 * s) (-2) r := by
      simpa using (hasDerivAt_id r).const_mul (-2 : ℝ)
    have hc := (Real.hasDerivAt_exp (-2 * r)).comp r hl
    convert hc using 1
    · ext s; simp [Function.comp_apply]
    · ring
  convert (h1.mul h2).neg using 1
  ring

private lemma h1s_tendsto_r2 :
    Tendsto (fun r : ℝ => -((r ^ 2 / 2 + r / 2 + 1 / 4) * Real.exp (-2 * r))) atTop (𝓝 0) := by
  have h0 : Tendsto (fun r : ℝ => r ^ 2 * Real.exp (-2 * r)) atTop (𝓝 0) := by
    have h := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2
    have hcomp := h.comp (tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 2))
    have heq : (fun r : ℝ => r ^ 2 * Real.exp (-2 * r)) =
        fun r => (1 / 4 : ℝ) * ((2 * r) ^ 2 * Real.exp (-(2 * r))) := by
      ext r; ring_nf
    rw [heq]
    simpa using hcomp.const_mul (1 / 4 : ℝ)
  have h1 : Tendsto (fun r : ℝ => r * Real.exp (-2 * r)) atTop (𝓝 0) := by
    have h := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
    have hcomp := h.comp (tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 2))
    have heq : (fun r : ℝ => r * Real.exp (-2 * r)) =
        fun r => (1 / 2 : ℝ) * ((2 * r) ^ 1 * Real.exp (-(2 * r))) := by
      ext r; ring_nf
    rw [heq]
    simpa using hcomp.const_mul (1 / 2 : ℝ)
  have h2 : Tendsto (fun r : ℝ => Real.exp (-2 * r)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by norm_num : (-2 : ℝ) < 0))
  have hsum := ((h0.const_mul (1 / 2 : ℝ)).add (h1.const_mul (1 / 2 : ℝ))).add
    (h2.const_mul (1 / 4 : ℝ))
  have heq : (fun r : ℝ => -((r ^ 2 / 2 + r / 2 + 1 / 4) * Real.exp (-2 * r))) =
      fun r => -((1 / 2 : ℝ) * (r ^ 2 * Real.exp (-2 * r)) +
        (1 / 2 : ℝ) * (r * Real.exp (-2 * r)) + (1 / 4 : ℝ) * Real.exp (-2 * r)) := by
    ext r; ring
  rw [heq]
  simpa using hsum.neg

private lemma integrable_r2_exp_neg2r :
    IntegrableOn (fun r : ℝ => r ^ 2 * Real.exp (-2 * r)) (Ioi 0) volume :=
  integrableOn_Ioi_deriv_of_nonneg' (a := (0 : ℝ)) (l := (0 : ℝ)) (fun r _ => h1s_hasDeriv_r2 r)
    (fun r _ => mul_nonneg (sq_nonneg r) (Real.exp_pos _).le) h1s_tendsto_r2

private lemma integral_r2_exp_neg2r :
    ∫ r in Ioi (0 : ℝ), r ^ 2 * Real.exp (-2 * r) = 1 / 4 := by
  have hres := integral_Ioi_of_hasDerivAt_of_nonneg' (a := (0 : ℝ)) (l := (0 : ℝ))
    (fun r _ => h1s_hasDeriv_r2 r)
    (fun r _ => mul_nonneg (sq_nonneg r) (Real.exp_pos _).le)
    h1s_tendsto_r2
  simp only [zero_pow (by norm_num : 2 ≠ 0), zero_div, zero_add, mul_zero, Real.exp_zero, mul_one,
    sub_neg_eq_add] at hres
  linarith

private lemma h1s_hasDeriv_r1 :
    ∀ r : ℝ, HasDerivAt (fun s : ℝ => -((s / 2 + 1 / 4) * Real.exp (-2 * s)))
      (r * Real.exp (-2 * r)) r := by
  intro r
  have h1 : HasDerivAt (fun s : ℝ => s / 2 + 1 / 4) (1 / 2) r := by
    simpa using ((hasDerivAt_id r).div_const 2).add_const (1 / 4 : ℝ)
  have h2 : HasDerivAt (fun s : ℝ => Real.exp (-2 * s)) (-2 * Real.exp (-2 * r)) r := by
    have hl : HasDerivAt (fun s : ℝ => -2 * s) (-2) r := by
      simpa using (hasDerivAt_id r).const_mul (-2 : ℝ)
    have hc := (Real.hasDerivAt_exp (-2 * r)).comp r hl
    convert hc using 1
    · ext s; simp [Function.comp_apply]
    · ring
  convert (h1.mul h2).neg using 1
  ring

private lemma h1s_tendsto_r1 :
    Tendsto (fun r : ℝ => -((r / 2 + 1 / 4) * Real.exp (-2 * r))) atTop (𝓝 0) := by
  have h1 : Tendsto (fun r : ℝ => r * Real.exp (-2 * r)) atTop (𝓝 0) := by
    have h := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
    have hcomp := h.comp (tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 2))
    have heq : (fun r : ℝ => r * Real.exp (-2 * r)) =
        fun r => (1 / 2 : ℝ) * ((2 * r) ^ 1 * Real.exp (-(2 * r))) := by
      ext r; ring_nf
    rw [heq]
    simpa using hcomp.const_mul (1 / 2 : ℝ)
  have h2 : Tendsto (fun r : ℝ => Real.exp (-2 * r)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by norm_num : (-2 : ℝ) < 0))
  have hsum := (h1.const_mul (1 / 2 : ℝ)).add (h2.const_mul (1 / 4 : ℝ))
  have heq : (fun r : ℝ => -((r / 2 + 1 / 4) * Real.exp (-2 * r))) =
      fun r => -((1 / 2 : ℝ) * (r * Real.exp (-2 * r)) + (1 / 4 : ℝ) * Real.exp (-2 * r)) := by
    ext r; ring
  rw [heq]
  simpa using hsum.neg

private lemma integrable_r_exp_neg2r :
    IntegrableOn (fun r : ℝ => r * Real.exp (-2 * r)) (Ioi 0) volume :=
  integrableOn_Ioi_deriv_of_nonneg' (a := (0 : ℝ)) (l := (0 : ℝ)) (fun r _ => h1s_hasDeriv_r1 r)
    (fun _ hr => mul_nonneg (le_of_lt hr) (Real.exp_pos _).le) h1s_tendsto_r1

private lemma integral_r_exp_neg2r :
    ∫ r in Ioi (0 : ℝ), r * Real.exp (-2 * r) = 1 / 4 := by
  have hres := integral_Ioi_of_hasDerivAt_of_nonneg' (a := (0 : ℝ)) (l := (0 : ℝ))
    (fun r _ => h1s_hasDeriv_r1 r)
    (fun r hr => mul_nonneg (le_of_lt hr) (Real.exp_pos _).le)
    h1s_tendsto_r1
  simp only [zero_div, zero_add, mul_zero, Real.exp_zero, mul_one, sub_neg_eq_add] at hres
  linarith

private lemma pos3_unit_ball_vol :
    (Module.finrank ℝ Pos3 : ℝ) * (volume : Measure Pos3).real (Metric.ball 0 1) = 4 * Real.pi := by
  have hdim : Module.finrank ℝ Pos3 = 3 := finrank_euclideanSpace_fin
  rw [hdim, Measure.real_def, EuclideanSpace.volume_ball_fin_three]
  simp only [ENNReal.ofReal_one, one_pow, one_mul, Nat.cast_ofNat]
  rw [ENNReal.toReal_ofReal (by positivity)]
  ring

private lemma h1s_radial_integrable_sq :
    Integrable (fun x : Pos3 => (h1sRad x) ^ 2) volume := by
  have h1 : Integrable (fun x : Pos3 => Real.exp (-2 * ‖x‖)) volume := by
    have hfin : IntegrableOn (fun r : ℝ => r ^ (Module.finrank ℝ Pos3 - 1) • Real.exp (-2 * r))
        (Ioi 0) volume := by
      rw [show Module.finrank ℝ Pos3 - 1 = 2 by rw [finrank_euclideanSpace_fin]]
      simpa [smul_eq_mul] using integrable_r2_exp_neg2r
    exact (integrable_fun_norm_addHaar (μ := (volume : Measure Pos3))
      (f := fun r : ℝ => Real.exp (-2 * r))).mpr hfin
  have heq : (fun x : Pos3 => (h1sRad x) ^ 2) = fun x => h1sAmp ^ 2 * Real.exp (-2 * ‖x‖) := by
    ext x; unfold h1sRad; rw [mul_pow, ← Real.exp_natCast_mul]; ring_nf
  rw [heq]
  exact h1.const_mul _

private lemma h1s_radial_integral_sq :
    ∫ x : Pos3, (h1sRad x) ^ 2 = 1 := by
  have heq : (fun x : Pos3 => (h1sRad x) ^ 2) = fun x => h1sAmp ^ 2 * Real.exp (-2 * ‖x‖) := by
    ext x; unfold h1sRad; rw [mul_pow, ← Real.exp_natCast_mul]; ring_nf
  rw [heq, integral_const_mul, h1sAmp_sq]
  have hs := integral_fun_norm_addHaar (μ := (volume : Measure Pos3))
    (f := fun r : ℝ => Real.exp (-2 * r))
  simp only [smul_eq_mul, nsmul_eq_mul] at hs
  rw [← mul_assoc, pos3_unit_ball_vol,
    show Module.finrank ℝ Pos3 - 1 = 2 by rw [finrank_euclideanSpace_fin]] at hs
  rw [hs, integral_r2_exp_neg2r]
  field_simp [Real.pi_ne_zero]

private lemma h1s_inv_norm_sq_integrable :
    Integrable (fun x : Pos3 => ‖x‖⁻¹ * (h1sRad x) ^ 2) volume := by
  have h1 : Integrable (fun x : Pos3 => ‖x‖⁻¹ * Real.exp (-2 * ‖x‖)) volume := by
    have hfin : IntegrableOn
        (fun r : ℝ => r ^ (Module.finrank ℝ Pos3 - 1) • (r⁻¹ * Real.exp (-2 * r)))
        (Ioi 0) volume := by
      rw [show Module.finrank ℝ Pos3 - 1 = 2 by rw [finrank_euclideanSpace_fin]]
      refine integrable_r_exp_neg2r.congr_fun (fun r hr => ?_) measurableSet_Ioi
      simp only [smul_eq_mul]
      field_simp [(ne_of_gt hr)]
    exact (integrable_fun_norm_addHaar (μ := (volume : Measure Pos3))
      (f := fun r : ℝ => r⁻¹ * Real.exp (-2 * r))).mpr hfin
  have heq : (fun x : Pos3 => ‖x‖⁻¹ * (h1sRad x) ^ 2) =
      fun x => h1sAmp ^ 2 * (‖x‖⁻¹ * Real.exp (-2 * ‖x‖)) := by
    ext x; unfold h1sRad; rw [mul_pow, ← Real.exp_natCast_mul]; ring_nf
  rw [heq]
  exact h1.const_mul _

private lemma h1s_inv_norm_sq_integral :
    ∫ x : Pos3, ‖x‖⁻¹ * (h1sRad x) ^ 2 = 1 := by
  have heq : (fun x : Pos3 => ‖x‖⁻¹ * (h1sRad x) ^ 2) =
      fun x => h1sAmp ^ 2 * (‖x‖⁻¹ * Real.exp (-2 * ‖x‖)) := by
    ext x; unfold h1sRad; rw [mul_pow, ← Real.exp_natCast_mul]; ring_nf
  rw [heq, integral_const_mul, h1sAmp_sq]
  have hs := integral_fun_norm_addHaar (μ := (volume : Measure Pos3))
    (f := fun r : ℝ => r⁻¹ * Real.exp (-2 * r))
  simp only [smul_eq_mul, nsmul_eq_mul] at hs
  rw [← mul_assoc, pos3_unit_ball_vol,
    show Module.finrank ℝ Pos3 - 1 = 2 by rw [finrank_euclideanSpace_fin]] at hs
  have hcongr : ∫ r in Ioi (0 : ℝ), r ^ 2 * (r⁻¹ * Real.exp (-2 * r)) =
      ∫ r in Ioi (0 : ℝ), r * Real.exp (-2 * r) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
    field_simp [(ne_of_gt hr)]
  rw [hs, hcongr, integral_r_exp_neg2r]
  field_simp [Real.pi_ne_zero]

private lemma h1s_grad_norm_sq_sum (x : Pos3) :
    ∑ a : Fin 3, (h1sRadGrad a x) ^ 2 = if x = 0 then 0 else (h1sRad x) ^ 2 := by
  by_cases hx : x = 0
  · simp [h1sRadGrad, hx]
  · simp only [h1sRadGrad, hx, ↓reduceIte, h1sRad]
    have hnsq : ∑ a : Fin 3, (x a) ^ 2 = ‖x‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun a _ => by rw [Real.norm_eq_abs, sq_abs]
    have hrne : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
    have hterm : ∀ a : Fin 3, (-h1sAmp * (x a / ‖x‖) * Real.exp (-‖x‖)) ^ 2 =
        ((h1sAmp * Real.exp (-‖x‖)) ^ 2 / ‖x‖ ^ 2) * (x a) ^ 2 := fun _ => by ring
    simp_rw [hterm, ← Finset.mul_sum, hnsq]
    field_simp [hrne]

private lemma insertNth_hasDerivAt (a : Fin 3) (y : Fin 2 → ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => (WithLp.toLp 2 (Fin.insertNth a s y) : Pos3))
      (EuclideanSpace.single a 1) t := by
  have hpi : HasDerivAt (fun s : ℝ => Fin.insertNth a s y)
      (Pi.single (M := fun _ : Fin 3 => ℝ) a (1 : ℝ)) t := by
    rw [hasDerivAt_pi]
    intro i
    refine Fin.succAboveCases a ?_ (fun j => ?_) i
    · have hid : HasDerivAt (fun s : ℝ => s) 1 t := hasDerivAt_id t
      simpa [Fin.insertNth_apply_same] using hid
    · have hne : a.succAbove j ≠ a := Fin.succAbove_ne a j
      simpa [Fin.insertNth_apply_succAbove, hne] using hasDerivAt_const t (y j)
  have hc := (EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t hpi
  have hdir : (EuclideanSpace.equiv (Fin 3) ℝ).symm (Pi.single (M := fun _ : Fin 3 => ℝ) a (1 : ℝ)) =
      EuclideanSpace.single a 1 := by
    ext i
    by_cases h : i = a <;> simp [h]
  change HasDerivAt (fun s : ℝ => (WithLp.toLp 2 (Fin.insertNth a s y) : Pos3))
    ((EuclideanSpace.equiv (Fin 3) ℝ).symm (Pi.single (M := fun _ : Fin 3 => ℝ) a (1 : ℝ))) t at hc
  rw [hdir] at hc
  exact hc

private lemma h1s_hasWeakGrad_1d (a : Fin 3) (φ : Pos3 → ℝ)
    (hφ : ContDiff ℝ ∞ φ) (hφC : HasCompactSupport φ) :
    (∫ x : Pos3, fderiv ℝ φ x (EuclideanSpace.single a 1) * h1sRad x) =
      -(∫ x : Pos3, φ x * h1sRadGrad a x) := by
  have h1d : ∀ y : Fin 2 → ℝ,
      (∫ t : ℝ,
        deriv (fun s : ℝ => φ (WithLp.toLp 2 (Fin.insertNth a s y))) t *
          h1sRad (WithLp.toLp 2 (Fin.insertNth a t y))) =
      -(∫ t : ℝ,
        φ (WithLp.toLp 2 (Fin.insertNth a t y)) *
          h1sRadGrad a (WithLp.toLp 2 (Fin.insertNth a t y))) := by
    intro y
    let p : ℝ → Pos3 := fun t => WithLp.toLp 2 (Fin.insertNth a t y)
    let r : ℝ → ℝ := fun t => ‖p t‖
    have hρ_sq : ∀ t : ℝ, r t ^ 2 = t ^ 2 + ∑ j : Fin 2, (y j) ^ 2 := by
      intro t
      dsimp only [r, p]
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_succAbove _ a]
      simp [Real.norm_eq_abs, sq_abs]
    let c : ℝ := ∑ j : Fin 2, (y j) ^ 2
    have hc_nn : 0 ≤ c := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hderiv_pos : ∀ t : ℝ, t ≠ 0 ∨ 0 < c →
        HasDerivAt (fun s => h1sRad (p s)) (h1sRadGrad a (p t)) t := by
      intro t hne
      have hpos : 0 < r t ^ 2 := by
        rw [hρ_sq t]
        rcases hne with ht | hc
        · positivity
        · linarith [sq_nonneg t]
      have hpt_ne : p t ≠ 0 := fun h0 => by simp [r, h0] at hpos
      have hr_pos : 0 < r t := norm_pos_iff.mpr hpt_ne
      have hrsq_d : HasDerivAt (fun s => r s ^ 2) (2 * t) t := by
        have heq : (fun s => r s ^ 2) = fun s => s ^ 2 + c := funext hρ_sq
        rw [heq]
        simpa using (hasDerivAt_pow 2 t).add_const c
      have hr_d : HasDerivAt r (t / r t) t := by
        have hsqrt := (Real.hasDerivAt_sqrt hpos.ne').comp t hrsq_d
        have heq : (Real.sqrt ∘ fun s => r s ^ 2) = r :=
          funext fun s => Real.sqrt_sq (norm_nonneg _)
        rw [heq, Real.sqrt_sq hr_pos.le] at hsqrt
        convert hsqrt using 1
        field_simp [hr_pos.ne']
      have hexp := ((Real.hasDerivAt_exp (-r t)).comp t hr_d.neg).const_mul h1sAmp
      have hf_eq : (fun s => h1sRad (p s)) = fun y => h1sAmp * (Real.exp ∘ (-r)) y := rfl
      rw [hf_eq]
      convert hexp using 1
      simp only [h1sRadGrad, hpt_ne, ↓reduceIte, p, r, Fin.insertNth_apply_same]
      ring
    have hp_cd : ContDiff ℝ ∞ p := insertNth_contDiff a y
    have hp_cont : Continuous p := hp_cd.continuous
    have hφ_comp : ContDiff ℝ ∞ (fun t => φ (p t)) := hφ.comp hp_cd
    have hφ_cs : HasCompactSupport (fun t => φ (p t)) := by
      obtain ⟨R, hR⟩ := hφC.isCompact.isBounded.subset_closedBall (0 : Pos3)
      refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -R) (b := R)) fun t ht => ?_
      have hmem : p t ∈ Metric.closedBall (0 : Pos3) R := hR (subset_tsupport _ ht)
      rw [Metric.mem_closedBall, dist_zero_right] at hmem
      have habs : |t| ≤ ‖p t‖ := by
        have h1 : (p t a) ^ 2 ≤ ‖p t‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]
          have hs := Finset.single_le_sum (f := fun i : Fin 3 => ‖p t i‖ ^ 2)
            (fun i _ => sq_nonneg _) (Finset.mem_univ a)
          simpa [Real.norm_eq_abs, sq_abs] using hs
        have : p t a = t := by simp [p]
        rw [this] at h1
        nlinarith [abs_nonneg t, sq_abs t, norm_nonneg (p t)]
      exact abs_le.mp (le_trans habs hmem)
    obtain ⟨R, hR⟩ := hφ_cs.isCompact.isBounded.subset_closedBall (0 : ℝ)
    have hR0 : ∃ B : ℝ, 0 < B ∧ ∀ t : ℝ, B - 1 ≤ |t| → φ (p t) = 0 := by
      refine ⟨max R 0 + 2, by positivity, fun t ht => ?_⟩
      by_contra hne
      have hm := hR (subset_tsupport _ hne)
      rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hm
      linarith [le_max_left R 0]
    obtain ⟨B, hBpos, hBzero⟩ := hR0
    have hzero_b : φ (p B) = 0 := hBzero B (by rw [abs_of_pos hBpos]; linarith)
    have hzero_nb : φ (p (-B)) = 0 := hBzero (-B) (by rw [abs_neg, abs_of_pos hBpos]; linarith)
    let G : ℝ → ℝ := fun t => φ (p t) * h1sRad (p t)
    have hcontG : Continuous G :=
      hφ_comp.continuous.mul (continuous_const.mul
        (Real.continuous_exp.comp hp_cont.norm.neg))
    have hderiv_G : ∀ t : ℝ, t ≠ 0 →
        HasDerivAt G
          (deriv (fun s => φ (p s)) t * h1sRad (p t) + φ (p t) * h1sRadGrad a (p t)) t := by
      intro t ht
      exact (hφ_comp.contDiffAt.differentiableAt (by simp)).hasDerivAt.mul
        (hderiv_pos t (Or.inl ht))
    have hsupp_l : ∀ t : ℝ, B ≤ |t| →
        deriv (fun s => φ (p s)) t * h1sRad (p t) = 0 := by
      intro t ht
      have hgt : B - 1 < |t| := by linarith
      have heq : (fun s => φ (p s)) =ᶠ[𝓝 t] (fun _ => (0 : ℝ)) := by
        filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds hgt] with s hs
        exact hBzero s (le_of_lt hs)
      rw [heq.deriv_eq, deriv_const, zero_mul]
    have hsupp_r : ∀ t : ℝ, B ≤ |t| → φ (p t) * h1sRadGrad a (p t) = 0 := by
      intro t ht
      rw [hBzero t (by linarith), zero_mul]
    let intFn : ℝ → ℝ := fun t =>
      deriv (fun s => φ (p s)) t * h1sRad (p t) + φ (p t) * h1sRadGrad a (p t)
    have hgrad_bdd : ∀ t, |h1sRadGrad a (p t)| ≤ h1sAmp := fun t => by
      unfold h1sRadGrad
      split_ifs with h0
      · simp; exact (Real.rpow_pos_of_pos Real.pi_pos _).le
      · have hle1 : |p t a| ≤ ‖p t‖ := by
          have h1 : (p t a) ^ 2 ≤ ‖p t‖ ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq]
            simpa [Real.norm_eq_abs, sq_abs] using
              Finset.single_le_sum (f := fun i : Fin 3 => ‖p t i‖ ^ 2)
                (fun i _ => sq_nonneg _) (Finset.mem_univ a)
          nlinarith [abs_nonneg (p t a), sq_abs (p t a), norm_nonneg (p t)]
        have hdiv : |p t a / ‖p t‖| ≤ 1 := by
          rw [abs_div, abs_of_pos (norm_pos_iff.mpr h0)]
          exact (div_le_one (norm_pos_iff.mpr h0)).mpr hle1
        have hexp : Real.exp (-‖p t‖) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [norm_nonneg (p t)])
        have ha_pos : 0 < h1sAmp := Real.rpow_pos_of_pos Real.pi_pos _
        calc |-h1sAmp * (p t a / ‖p t‖) * Real.exp (-‖p t‖)|
            = h1sAmp * |p t a / ‖p t‖| * Real.exp (-‖p t‖) := by
              rw [abs_mul, abs_mul, abs_neg, abs_of_pos ha_pos, abs_of_pos (Real.exp_pos _)]
          _ ≤ h1sAmp * 1 * 1 := by gcongr
          _ = h1sAmp := by ring
    have hmeas_g : AEStronglyMeasurable (fun t => φ (p t) * h1sRadGrad a (p t)) volume := by
      have hg_meas : Measurable (fun t => h1sRadGrad a (p t)) := by
        unfold h1sRadGrad
        refine Measurable.ite (measurableSet_eq_fun hp_cont.measurable measurable_const)
          measurable_const ?_
        exact ((measurable_const.mul (((EuclideanSpace.proj a : Pos3 →L[ℝ] ℝ).continuous.measurable.comp
          hp_cont.measurable).div hp_cont.norm.measurable)).mul
          (Real.continuous_exp.comp hp_cont.norm.neg).measurable)
      exact (hφ_comp.continuous.measurable.mul hg_meas).aestronglyMeasurable
    have hII : ∀ u v : ℝ, IntervalIntegrable intFn volume u v := fun u v => by
      have hi1 : IntervalIntegrable (fun t => deriv (fun s => φ (p s)) t * h1sRad (p t))
          volume u v :=
        ((hφ_comp.continuous_deriv (by simp)).mul
          (continuous_const.mul (Real.continuous_exp.comp hp_cont.norm.neg))).intervalIntegrable u v
      have hi2 : IntervalIntegrable (fun t => φ (p t) * h1sRadGrad a (p t)) volume u v := by
        refine (Continuous.intervalIntegrable (by fun_prop : Continuous fun t =>
          |φ (p t)| * h1sAmp) u v).mono_fun' hmeas_g.restrict ?_
        filter_upwards with t
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_left (hgrad_bdd t) (abs_nonneg _)
      exact hi1.add hi2
    have hftc_pos : ∫ t in (0 : ℝ)..B, intFn t = G B - G 0 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hBpos.le
        hcontG.continuousOn (fun t ht => hderiv_G t ht.1.ne') (hII 0 B)
    have hftc_neg : ∫ t in (-B)..(0 : ℝ), intFn t = G 0 - G (-B) :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by linarith)
        hcontG.continuousOn (fun t ht => hderiv_G t ht.2.ne) (hII (-B) 0)
    have htotal0 : ∫ t : ℝ, intFn t = 0 := by
      have heq_set : ∫ t : ℝ, intFn t = ∫ t in (-B)..B, intFn t := by
        rw [intervalIntegral.integral_of_le (by linarith)]
        symm
        refine setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht => ?_
        have hgt : B ≤ |t| := by
          rw [Set.mem_Ioc, not_and_or, not_lt, not_le] at ht
          rcases ht with h1 | h2
          · rw [abs_of_nonpos (by linarith)]; linarith
          · rw [abs_of_pos (by linarith)]; exact h2.le
        dsimp only [intFn]
        rw [hsupp_l t hgt, hsupp_r t hgt, add_zero]
      rw [heq_set, ← intervalIntegral.integral_add_adjacent_intervals (hII (-B) 0) (hII 0 B),
        hftc_neg, hftc_pos]
      simp [G, hzero_b, hzero_nb]
    have hsplit_all :
        (∫ t : ℝ, deriv (fun s => φ (p s)) t * h1sRad (p t)) +
        (∫ t : ℝ, φ (p t) * h1sRadGrad a (p t)) = 0 := by
      have hi1 : Integrable (fun t : ℝ => deriv (fun s => φ (p s)) t * h1sRad (p t)) volume :=
        ((hφ_comp.continuous_deriv (by simp)).mul (continuous_const.mul
          (Real.continuous_exp.comp hp_cont.norm.neg))).integrable_of_hasCompactSupport
          (HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -B) (b := B)) fun t ht =>
            by_contra fun hnot => ht (hsupp_l t (by
              rw [Set.mem_Icc, not_and_or, not_le, not_le] at hnot
              rcases hnot with h1 | h2
              · rw [abs_of_neg (by linarith)]; linarith
              · rw [abs_of_pos (by linarith)]; exact h2.le)))
      have hi2 : Integrable (fun t : ℝ => φ (p t) * h1sRadGrad a (p t)) volume := by
        have hdom : Integrable (fun t : ℝ => |φ (p t)| * h1sAmp) volume :=
          (hφ_comp.continuous.abs.mul continuous_const).integrable_of_hasCompactSupport
            (HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -B) (b := B)) fun t ht =>
              by_contra fun hnot => ht (by
                have hgt : B - 1 ≤ |t| := by
                  rw [Set.mem_Icc, not_and_or, not_le, not_le] at hnot
                  rcases hnot with h1 | h2
                  · rw [abs_of_neg (by linarith)]; linarith
                  · rw [abs_of_pos (by linarith)]; linarith
                simp [hBzero t hgt]))
        refine hdom.mono' hmeas_g (Eventually.of_forall fun t => ?_)
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_left (hgrad_bdd t) (abs_nonneg _)
      rw [← integral_add hi1 hi2]
      exact htotal0
    linarith
  let e : Pos3 ≃ᵐ ℝ × (Fin 2 → ℝ) :=
    (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.trans
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) a)
  have he : MeasurePreserving e volume volume :=
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)).trans
      (volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) a)
  have hconv : ∀ (f : Pos3 → ℝ), Integrable f volume →
      ∫ x : Pos3, f x = ∫ y : Fin 2 → ℝ, ∫ t : ℝ, f (WithLp.toLp 2 (Fin.insertNth a t y)) := by
    intro f hf
    have h1 := he.symm.integral_comp' (g := f)
    have hf_prod : Integrable (fun p : ℝ × (Fin 2 → ℝ) => f (e.symm p)) volume :=
      (he.symm.integrable_comp_emb e.symm.measurableEmbedding).mpr hf
    have h2 : ∫ p : ℝ × (Fin 2 → ℝ), f (e.symm p) =
        ∫ y : Fin 2 → ℝ, ∫ t : ℝ, f (e.symm (t, y)) :=
      integral_prod_symm _ hf_prod
    simpa [e] using h1.symm.trans h2
  have hlhs_int : Integrable (fun x : Pos3 => fderiv ℝ φ x (EuclideanSpace.single a 1) * h1sRad x)
      volume :=
    (((hφ.continuous_fderiv (by simp)).clm_apply continuous_const).mul
      (continuous_const.mul (Real.continuous_exp.comp continuous_norm.neg))).integrable_of_hasCompactSupport
      ((hφC.fderiv_apply ℝ (EuclideanSpace.single a 1)).mul_right)
  have hrhs_int : Integrable (fun x : Pos3 => φ x * h1sRadGrad a x) volume := by
    have hdom : Integrable (fun x : Pos3 => |φ x| * h1sAmp) volume :=
      (hφ.continuous.abs.mul continuous_const).integrable_of_hasCompactSupport
        (HasCompactSupport.of_support_subset_isCompact hφC.isCompact fun x hx =>
          subset_tsupport _ (by intro h0; apply hx; simp [h0]))
    have hg_meas : Measurable (fun x : Pos3 => h1sRadGrad a x) := by
      unfold h1sRadGrad
      refine Measurable.ite (measurableSet_eq_fun measurable_id measurable_const)
        measurable_const ?_
      exact ((measurable_const.mul ((EuclideanSpace.proj a : Pos3 →L[ℝ] ℝ).continuous.measurable
        |>.div continuous_norm.measurable)).mul
        (Real.continuous_exp.comp continuous_norm.neg).measurable)
    refine hdom.mono' (hφ.continuous.measurable.mul hg_meas).aestronglyMeasurable
      (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    unfold h1sRadGrad
    split_ifs with h0
    · simp; exact (Real.rpow_pos_of_pos Real.pi_pos _).le
    · have hle1 : |x a| ≤ ‖x‖ := by
        have h1 : (x a) ^ 2 ≤ ‖x‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]
          simpa [Real.norm_eq_abs, sq_abs] using
            Finset.single_le_sum (f := fun i : Fin 3 => ‖x i‖ ^ 2)
              (fun i _ => sq_nonneg _) (Finset.mem_univ a)
        nlinarith [abs_nonneg (x a), sq_abs (x a), norm_nonneg x]
      have hdiv : |x a / ‖x‖| ≤ 1 := by
        rw [abs_div, abs_of_pos (norm_pos_iff.mpr h0)]
        exact (div_le_one (norm_pos_iff.mpr h0)).mpr hle1
      have hexp : Real.exp (-‖x‖) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [norm_nonneg x])
      have ha_pos : 0 < h1sAmp := Real.rpow_pos_of_pos Real.pi_pos _
      calc |-h1sAmp * (x a / ‖x‖) * Real.exp (-‖x‖)|
          = h1sAmp * |x a / ‖x‖| * Real.exp (-‖x‖) := by
            rw [abs_mul, abs_mul, abs_neg, abs_of_pos ha_pos, abs_of_pos (Real.exp_pos _)]
        _ ≤ h1sAmp * 1 * 1 := by gcongr
        _ = h1sAmp := by ring
  rw [hconv _ hlhs_int, hconv _ hrhs_int]
  have hderiv_eq : ∀ (y : Fin 2 → ℝ) (t : ℝ),
      fderiv ℝ φ (WithLp.toLp 2 (Fin.insertNth a t y)) (EuclideanSpace.single a 1) =
        deriv (fun s : ℝ => φ (WithLp.toLp 2 (Fin.insertNth a s y))) t := by
    intro y t
    let p : ℝ → Pos3 := fun s => WithLp.toLp 2 (Fin.insertNth a s y)
    have hp : HasDerivAt p (EuclideanSpace.single a 1) t := insertNth_hasDerivAt a y t
    exact ((hφ.contDiffAt.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t hp).deriv.symm
  simp_rw [hderiv_eq, h1d, integral_neg]

private lemma h1s_formDomain : OAI.NeutralAtom.FormDomain hydrogen1s hydrogen1sGrad := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p σ
    have hp : p = 1 := Equiv.ext fun i => Subsingleton.elim (p i) i
    subst hp
    refine Eventually.of_forall fun x => ?_
    simp
  · intro σ i a φ hφ hφC
    fin_cases i
    change (∫ x : OAI.NeutralAtom.Configuration 1,
        (fderiv ℝ φ x (OAI.NeutralAtom.coordinateDirection 0 a) : ℂ) * hydrogen1s σ x) =
      -(∫ x : OAI.NeutralAtom.Configuration 1, (φ x : ℂ) * hydrogen1sGrad σ 0 a x)
    by_cases hσ : σ 0 = 0
    · have h1 := pos3MeasCfg1_mp.integral_comp'
        (g := fun c : OAI.NeutralAtom.Configuration 1 =>
          (fderiv ℝ φ c (OAI.NeutralAtom.coordinateDirection 0 a) : ℂ) * hydrogen1s σ c)
      have h2 := pos3MeasCfg1_mp.integral_comp'
        (g := fun c : OAI.NeutralAtom.Configuration 1 =>
          (φ c : ℂ) * hydrogen1sGrad σ 0 a c)
      let φ3 : Pos3 → ℝ := fun x => φ (pos3EquivCfg1 x)
      have hφ3 : ContDiff ℝ ∞ φ3 := hφ.comp pos3EquivCfg1.contDiff
      have hφ3C : HasCompactSupport φ3 := hφC.comp_homeomorph pos3EquivCfg1.toHomeomorph
      have hfd : ∀ x : Pos3,
          fderiv ℝ φ (pos3EquivCfg1 x) (OAI.NeutralAtom.coordinateDirection 0 a) =
          fderiv ℝ φ3 x (EuclideanSpace.single a 1) := by
        intro x
        have hcomp := (hφ.contDiffAt.differentiableAt (by simp)).hasFDerivAt.comp x
          pos3EquivCfg1.toContinuousLinearMap.hasFDerivAt
        have heq_dir : pos3EquivCfg1.toContinuousLinearMap (EuclideanSpace.single a 1) =
            OAI.NeutralAtom.coordinateDirection 0 a := by
          ext j
          fin_cases j
          rfl
        have := congrArg (fun L => L (EuclideanSpace.single a 1)) hcomp.fderiv
        simpa [φ3, Function.comp_def, heq_dir] using this.symm
      have h0 : ∀ x : Pos3, pos3MeasCfg1 x 0 = x := fun _ => rfl
      rw [← h1, ← h2]
      simp only [hydrogen1s, hydrogen1sGrad, hσ, ↓reduceIte, h0, show ∀ x, pos3MeasCfg1 x = pos3EquivCfg1 x from fun _ => rfl, hfd]
      change (∫ x : Pos3, (fderiv ℝ φ3 x (EuclideanSpace.single a 1) : ℂ) * (h1sRad x : ℂ)) =
        -(∫ x : Pos3, (φ3 x : ℂ) * (h1sRadGrad a x : ℂ))
      simp_rw [← Complex.ofReal_mul]
      have hL_real : Integrable (fun x : Pos3 => fderiv ℝ φ3 x (EuclideanSpace.single a 1) * h1sRad x) volume :=
        (((hφ3.continuous_fderiv (by simp)).clm_apply continuous_const).mul
          (continuous_const.mul (Real.continuous_exp.comp continuous_norm.neg))).integrable_of_hasCompactSupport
          ((hφ3C.fderiv_apply ℝ (EuclideanSpace.single a 1)).mul_right)
      have hR_real : Integrable (fun x : Pos3 => φ3 x * h1sRadGrad a x) volume := by
        have hdom : Integrable (fun x : Pos3 => |φ3 x| * h1sAmp) volume :=
          (hφ3.continuous.abs.mul continuous_const).integrable_of_hasCompactSupport
            (HasCompactSupport.of_support_subset_isCompact hφ3C.isCompact fun x hx =>
              subset_tsupport _ (by intro h0; apply hx; simp [h0]))
        have hg_meas : Measurable (fun x : Pos3 => h1sRadGrad a x) := by
          unfold h1sRadGrad
          refine Measurable.ite (measurableSet_eq_fun measurable_id measurable_const)
            measurable_const ?_
          exact ((measurable_const.mul ((EuclideanSpace.proj a : Pos3 →L[ℝ] ℝ).continuous.measurable
            |>.div continuous_norm.measurable)).mul
            (Real.continuous_exp.comp continuous_norm.neg).measurable)
        refine hdom.mono' (hφ3.continuous.measurable.mul hg_meas).aestronglyMeasurable
          (Eventually.of_forall fun x => ?_)
        rw [Real.norm_eq_abs, abs_mul]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        unfold h1sRadGrad
        split_ifs with h0
        · simp; exact (Real.rpow_pos_of_pos Real.pi_pos _).le
        · have hle1 : |x a| ≤ ‖x‖ := by
            have h1 : (x a) ^ 2 ≤ ‖x‖ ^ 2 := by
              rw [EuclideanSpace.norm_sq_eq]
              simpa [Real.norm_eq_abs, sq_abs] using
                Finset.single_le_sum (f := fun i : Fin 3 => ‖x i‖ ^ 2)
                  (fun i _ => sq_nonneg _) (Finset.mem_univ a)
            nlinarith [abs_nonneg (x a), sq_abs (x a), norm_nonneg x]
          have hdiv : |x a / ‖x‖| ≤ 1 := by
            rw [abs_div, abs_of_pos (norm_pos_iff.mpr h0)]
            exact (div_le_one (norm_pos_iff.mpr h0)).mpr hle1
          have hexp : Real.exp (-‖x‖) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [norm_nonneg x])
          have ha_pos : 0 < h1sAmp := Real.rpow_pos_of_pos Real.pi_pos _
          calc |-h1sAmp * (x a / ‖x‖) * Real.exp (-‖x‖)|
              = h1sAmp * |x a / ‖x‖| * Real.exp (-‖x‖) := by
                rw [abs_mul, abs_mul, abs_neg, abs_of_pos ha_pos, abs_of_pos (Real.exp_pos _)]
            _ ≤ h1sAmp * 1 * 1 := by gcongr
            _ = h1sAmp := by ring
      have hcL : (∫ x : Pos3, ((fderiv ℝ φ3 x (EuclideanSpace.single a 1) * h1sRad x : ℝ) : ℂ)) =
          ((∫ x : Pos3, fderiv ℝ φ3 x (EuclideanSpace.single a 1) * h1sRad x : ℝ) : ℂ) :=
        Complex.ofRealCLM.integral_comp_comm hL_real
      have hcR : (∫ x : Pos3, ((φ3 x * h1sRadGrad a x : ℝ) : ℂ)) =
          ((∫ x : Pos3, φ3 x * h1sRadGrad a x : ℝ) : ℂ) :=
        Complex.ofRealCLM.integral_comp_comm hR_real
      rw [hcL, hcR, h1s_hasWeakGrad_1d a φ3 hφ3 hφ3C, Complex.ofReal_neg]
    · simp [hydrogen1s, hydrogen1sGrad, hσ]
  · intro σ
    by_cases hσ : σ 0 = 0
    · have hmeas : AEStronglyMeasurable (hydrogen1s σ) volume := by
        have : hydrogen1s σ = fun c => (h1sRad (c 0) : ℂ) := funext fun c => by simp [hydrogen1s, hσ]
        rw [this]
        exact (Complex.continuous_ofReal.comp
          (continuous_const.mul (Real.continuous_exp.comp
            (continuous_apply 0).norm.neg))).aestronglyMeasurable
      rw [memLp_two_iff_integrable_sq_norm hmeas]
      have heq : (fun c : OAI.NeutralAtom.Configuration 1 => ‖hydrogen1s σ c‖ ^ 2) ∘ pos3EquivCfg1 =
          fun x : Pos3 => (h1sRad x) ^ 2 := by
        ext x
        simp [hydrogen1s, hσ, pos3EquivCfg1]
      exact (pos3EquivCfg1_mp.integrable_comp_emb
        (g := fun c : OAI.NeutralAtom.Configuration 1 => ‖hydrogen1s σ c‖ ^ 2)
        pos3EquivCfg1.toHomeomorph.measurableEmbedding).mp (heq ▸ h1s_radial_integrable_sq)
    · have : hydrogen1s σ = 0 := funext fun c => by simp [hydrogen1s, hσ]
      rw [this]; exact MemLp.zero
  · intro σ i a
    fin_cases i
    change MemLp (hydrogen1sGrad σ 0 a) 2 volume
    by_cases hσ : σ 0 = 0
    · have hg_meas : Measurable (fun c : OAI.NeutralAtom.Configuration 1 => hydrogen1sGrad σ 0 a c) := by
        simp only [hydrogen1sGrad, hσ, ↓reduceIte, h1sRadGrad]
        refine Complex.continuous_ofReal.measurable.comp ?_
        refine Measurable.ite (measurableSet_eq_fun (continuous_apply 0).measurable measurable_const)
          measurable_const ?_
        exact ((measurable_const.mul (((EuclideanSpace.proj a : Pos3 →L[ℝ] ℝ).continuous.measurable.comp
          (continuous_apply 0).measurable).div (continuous_apply 0).norm.measurable)).mul
          (Real.continuous_exp.comp (continuous_apply 0).norm.neg).measurable)
      rw [memLp_two_iff_integrable_sq_norm hg_meas.aestronglyMeasurable]
      have hdom : Integrable (fun c : OAI.NeutralAtom.Configuration 1 => (h1sRad (c 0)) ^ 2) volume := by
        have heq : (fun c : OAI.NeutralAtom.Configuration 1 => (h1sRad (c 0)) ^ 2) ∘ pos3EquivCfg1 =
            fun x : Pos3 => (h1sRad x) ^ 2 := rfl
        exact (pos3EquivCfg1_mp.integrable_comp_emb
          (g := fun c : OAI.NeutralAtom.Configuration 1 => (h1sRad (c 0)) ^ 2)
          pos3EquivCfg1.toHomeomorph.measurableEmbedding).mp (heq ▸ h1s_radial_integrable_sq)
      refine hdom.mono' (hg_meas.aestronglyMeasurable.norm.pow 2) (Eventually.of_forall fun c => ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      have hle : (h1sRadGrad a (c 0)) ^ 2 ≤ ∑ b : Fin 3, (h1sRadGrad b (c 0)) ^ 2 :=
        Finset.single_le_sum (f := fun b : Fin 3 => (h1sRadGrad b (c 0)) ^ 2)
          (fun _ _ => sq_nonneg _) (Finset.mem_univ a)
      rw [h1s_grad_norm_sq_sum] at hle
      simp only [hydrogen1sGrad, hσ, ↓reduceIte, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      split_ifs at hle
      · linarith [sq_nonneg (h1sRad (c 0))]
      · exact hle
    · have : hydrogen1sGrad σ 0 a = 0 := funext fun c => by simp [hydrogen1sGrad, hσ]
      rw [this]; exact MemLp.zero
  · intro σ i
    fin_cases i
    by_cases hσ : σ 0 = 0
    · have heq : (fun c : OAI.NeutralAtom.Configuration 1 => ‖c 0‖⁻¹ * ‖hydrogen1s σ c‖ ^ 2) ∘
          pos3EquivCfg1 = fun x : Pos3 => ‖x‖⁻¹ * (h1sRad x) ^ 2 := by
        ext x
        simp [hydrogen1s, hσ, pos3EquivCfg1]
      exact (pos3MeasCfg1_mp.integrable_comp_emb
        (g := fun c : OAI.NeutralAtom.Configuration 1 => ‖c 0‖⁻¹ * ‖hydrogen1s σ c‖ ^ 2)
        pos3MeasCfg1.measurableEmbedding).mp (heq ▸ h1s_inv_norm_sq_integrable)
    · simp [hydrogen1s, hσ]
  · intro σ i j hij
    exact absurd hij (by omega)

private lemma h1s_normSquared : OAI.NeutralAtom.normSquared hydrogen1s = 1 := by
  unfold OAI.NeutralAtom.normSquared
  rw [Finset.sum_eq_single (fun _ => 0)]
  · rw [← pos3MeasCfg1_mp.integral_comp']
    have heq : (fun x : Pos3 => ‖hydrogen1s (fun _ => 0) (pos3MeasCfg1 x)‖ ^ 2) =
        fun x => (h1sRad x) ^ 2 := by
      ext x
      simp [hydrogen1s, pos3MeasCfg1]
    rw [heq, h1s_radial_integral_sq]
  · intro σ _ hne
    have h0 : σ 0 ≠ 0 := fun h => hne (funext fun i => by fin_cases i; exact h)
    simp [hydrogen1s, h0]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma h1s_energy : OAI.NeutralAtom.energy 1 hydrogen1s hydrogen1sGrad = -(1 / 2) := by
  unfold OAI.NeutralAtom.energy
  have hkin : (∑ σ : OAI.NeutralAtom.Spins 1, ∑ i : Fin 1, ∑ a : Fin 3,
      ∫ x : OAI.NeutralAtom.Configuration 1, ‖hydrogen1sGrad σ i a x‖ ^ 2) = 1 := by
    rw [Finset.sum_eq_single (fun _ => 0)]
    · rw [Fin.sum_univ_one]
      have hterm : ∀ a : Fin 3,
          (∫ x : OAI.NeutralAtom.Configuration 1, ‖hydrogen1sGrad (fun _ => 0) 0 a x‖ ^ 2) =
          ∫ x : Pos3, (h1sRadGrad a x) ^ 2 := by
        intro a
        rw [← pos3MeasCfg1_mp.integral_comp']
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        simp [hydrogen1sGrad, pos3MeasCfg1]
      simp_rw [hterm]
      have hint : ∀ a ∈ (Finset.univ : Finset (Fin 3)),
          Integrable (fun x : Pos3 => (h1sRadGrad a x) ^ 2) volume := fun a _ => by
        have h1 : Integrable (fun c => ‖hydrogen1sGrad (fun _ => 0) 0 a c‖ ^ 2) volume :=
          (h1s_formDomain.2.2.2.1 (fun _ => 0) 0 a).integrable_norm_pow (by norm_num)
        have h2 := (pos3EquivCfg1_mp.integrable_comp_emb
          pos3EquivCfg1.toHomeomorph.measurableEmbedding).mpr h1
        refine h2.congr (Eventually.of_forall fun x => ?_)
        simp [hydrogen1sGrad, pos3EquivCfg1]
      rw [← wave2b_integral_finset_sum _ _ hint]
      have hae : (fun x : Pos3 => ∑ a : Fin 3, (h1sRadGrad a x) ^ 2) =ᵐ[volume]
          (fun x => (h1sRad x) ^ 2) := by
        have hzero : volume ({(0 : Pos3)} : Set Pos3) = 0 := measure_singleton 0
        have hne : ∀ᵐ x : Pos3 ∂volume, x ≠ 0 := by
          rw [ae_iff]; simp
        filter_upwards [hne] with x hx
        rw [h1s_grad_norm_sq_sum, ite_eq_right hx]
      rw [integral_congr_ae hae, h1s_radial_integral_sq]
    · intro σ _ hne
      have h0 : σ 0 ≠ 0 := fun h => hne (funext fun i => by fin_cases i; exact h)
      simp [hydrogen1sGrad, h0]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hpot : (∑ σ : OAI.NeutralAtom.Spins 1,
      ∫ x : OAI.NeutralAtom.Configuration 1,
        OAI.NeutralAtom.coulombPotential 1 x * ‖hydrogen1s σ x‖ ^ 2) = -1 := by
    rw [Finset.sum_eq_single (fun _ => 0)]
    · rw [← pos3MeasCfg1_mp.integral_comp']
      have heq : (fun x : Pos3 => OAI.NeutralAtom.coulombPotential 1 (pos3MeasCfg1 x) *
          ‖hydrogen1s (fun _ => 0) (pos3MeasCfg1 x)‖ ^ 2) =
          fun x => -(‖x‖⁻¹ * (h1sRad x) ^ 2) := by
        ext x
        simp [OAI.NeutralAtom.coulombPotential, hydrogen1s, pos3MeasCfg1]
      rw [heq, integral_neg, h1s_inv_norm_sq_integral]
    · intro σ _ hne
      have h0 : σ 0 ≠ 0 := fun h => hne (funext fun i => by fin_cases i; exact h)
      simp [hydrogen1s, h0]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hkin, hpot]
  norm_num

private lemma reg_div_bound (r ε : ℝ) (hr : 0 < r) (hε : 0 < ε) :
    (2 * r ^ 2 + 3 * ε ^ 2) / (Real.sqrt (r ^ 2 + ε ^ 2)) ^ 3 ≤ 2 / r := by
  have hpos1 : 0 < Real.sqrt (r ^ 2 + ε ^ 2) := Real.sqrt_pos.mpr (by positivity)
  rw [div_le_div_iff₀ (pow_pos hpos1 3) hr]
  have hl_nn : 0 ≤ (2 * r ^ 2 + 3 * ε ^ 2) * r := by positivity
  have hr_nn : 0 ≤ 2 * (Real.sqrt (r ^ 2 + ε ^ 2)) ^ 3 := by positivity
  have hsq : ((2 * r ^ 2 + 3 * ε ^ 2) * r) ^ 2 ≤ (2 * (Real.sqrt (r ^ 2 + ε ^ 2)) ^ 3) ^ 2 := by
    have hs : ((Real.sqrt (r ^ 2 + ε ^ 2)) ^ 3) ^ 2 = (r ^ 2 + ε ^ 2) ^ 3 := by
      rw [← pow_mul, show 3 * 2 = 2 * 3 by norm_num, pow_mul, Real.sq_sqrt (by positivity)]
    rw [mul_pow, mul_pow, hs]
    have hdiff : 2 ^ 2 * (r ^ 2 + ε ^ 2) ^ 3 - (2 * r ^ 2 + 3 * ε ^ 2) ^ 2 * r ^ 2 =
        ε ^ 4 * (3 * r ^ 2 + 4 * ε ^ 2) := by ring
    linarith [show 0 ≤ ε ^ 4 * (3 * r ^ 2 + 4 * ε ^ 2) by positivity]
  nlinarith

private lemma smooth_compact_reg_lower {ε : ℝ} (hε : 0 < ε) (w : Pos3 → ℂ)
    (hw : ContDiff ℝ ∞ w) (hwC : HasCompactSupport w) :
    -(1 / 2 : ℝ) * (∫ x : Pos3, ‖w x‖ ^ 2) ≤
      (1 / 2 : ℝ) * (∑ a : Fin 3, ∫ x : Pos3, ‖fderiv ℝ w x (EuclideanSpace.single a 1)‖ ^ 2) -
      (1 / 2 : ℝ) * (∫ x : Pos3,
        ((2 * ‖x‖ ^ 2 + 3 * ε ^ 2) / (Real.sqrt (‖x‖ ^ 2 + ε ^ 2)) ^ 3) * ‖w x‖ ^ 2) := by
  let rε : Pos3 → ℝ := fun x => Real.sqrt (‖x‖ ^ 2 + ε ^ 2)
  let Fε : Fin 3 → Pos3 → ℝ := fun a x => x a / rε x
  let gε : Pos3 → ℝ := fun x => (2 * ‖x‖ ^ 2 + 3 * ε ^ 2) / (rε x) ^ 3
  let dw : Fin 3 → Pos3 → ℂ := fun a x => fderiv ℝ w x (EuclideanSpace.single a 1)
  have hrε_pos : ∀ x, 0 < rε x := fun x => Real.sqrt_pos.mpr (by positivity)
  have hnsq_cd : ContDiff ℝ ∞ (fun x : Pos3 => ‖x‖ ^ 2 + ε ^ 2) := by
    have heq : (fun x : Pos3 => ‖x‖ ^ 2 + ε ^ 2) = fun x => (∑ i : Fin 3, (x i) ^ 2) + ε ^ 2 := by
      ext x; rw [EuclideanSpace.norm_sq_eq]; congr 1
      refine Finset.sum_congr rfl fun i _ => by rw [Real.norm_eq_abs, sq_abs]
    rw [heq]
    exact (ContDiff.sum fun i _ =>
      ((EuclideanSpace.proj i : Pos3 →L[ℝ] ℝ).contDiff).pow 2).add contDiff_const
  have hrε_cd : ContDiff ℝ ∞ rε := by
    rw [contDiff_iff_contDiffAt]
    intro x
    exact (Real.contDiffAt_sqrt (by positivity)).comp x hnsq_cd.contDiffAt
  have hFε_cd : ∀ a : Fin 3, ContDiff ℝ ∞ (Fε a) := fun a =>
    (EuclideanSpace.proj a : Pos3 →L[ℝ] ℝ).contDiff.div hrε_cd (fun x => (hrε_pos x).ne')
  have hwsq_cd : ContDiff ℝ ∞ (fun x : Pos3 => ‖w x‖ ^ 2) := by
    have heq : (fun x : Pos3 => ‖w x‖ ^ 2) = fun x => (w x).re ^ 2 + (w x).im ^ 2 := by
      ext x; rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    rw [heq]
    exact ((Complex.reCLM.contDiff.comp hw).pow 2).add ((Complex.imCLM.contDiff.comp hw).pow 2)
  have hwsq_cs : HasCompactSupport (fun x : Pos3 => ‖w x‖ ^ 2) :=
    HasCompactSupport.of_support_subset_isCompact hwC.isCompact fun x hx =>
      subset_tsupport _ (by intro h0; apply hx; simp [h0])
  have hdw_cd : ∀ a : Fin 3, ContDiff ℝ ∞ (dw a) := fun a =>
    (hw.fderiv_right (by simp)).clm_apply contDiff_const
  have hdw_cs : ∀ a : Fin 3, HasCompactSupport (dw a) := fun a =>
    hwC.fderiv_apply ℝ (EuclideanSpace.single a 1)
  have hibp : ∀ a : Fin 3,
      (∫ x : Pos3, Fε a x * (2 * (star (w x) * dw a x).re)) =
      -(∫ x : Pos3, fderiv ℝ (Fε a) x (EuclideanSpace.single a 1) * ‖w x‖ ^ 2) := by
    intro a
    have hre_deriv : ∀ x : Pos3,
        fderiv ℝ (fun y => ‖w y‖ ^ 2) x (EuclideanSpace.single a 1) =
        2 * (star (w x) * dw a x).re := by
      intro x
      have hd_re := Complex.reCLM.hasFDerivAt.comp x (hw.contDiffAt.differentiableAt (by simp)).hasFDerivAt
      have hd_im := Complex.imCLM.hasFDerivAt.comp x (hw.contDiffAt.differentiableAt (by simp)).hasFDerivAt
      have hd_sq := (hd_re.pow 2).add (hd_im.pow 2)
      have heq : (fun y : Pos3 => ‖w y‖ ^ 2) = fun y => (w y).re ^ 2 + (w y).im ^ 2 := by
        ext y; rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
      change HasFDerivAt (fun y => (w y).re ^ 2 + (w y).im ^ 2) _ x at hd_sq
      rw [heq, hd_sq.fderiv]
      simp [dw, Complex.mul_re, Complex.conj_re, Complex.conj_im]
      ring
    let e : Pos3 ≃ᵐ ℝ × (Fin 2 → ℝ) :=
      (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.trans
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) a)
    have he : MeasurePreserving e volume volume :=
      (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)).trans
        (volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) a)
    have h1d : ∀ y : Fin 2 → ℝ,
        (∫ t : ℝ, Fε a (WithLp.toLp 2 (Fin.insertNth a t y)) *
          deriv (fun s => ‖w (WithLp.toLp 2 (Fin.insertNth a s y))‖ ^ 2) t) =
        -(∫ t : ℝ, deriv (fun s => Fε a (WithLp.toLp 2 (Fin.insertNth a s y))) t *
          ‖w (WithLp.toLp 2 (Fin.insertNth a t y))‖ ^ 2) := by
      intro y
      let p : ℝ → Pos3 := fun s => WithLp.toLp 2 (Fin.insertNth a s y)
      have hp_cd : ContDiff ℝ ∞ p := insertNth_contDiff a y
      have hf1 : ContDiff ℝ ∞ (fun t => Fε a (p t)) := (hFε_cd a).comp hp_cd
      have hf2 : ContDiff ℝ ∞ (fun t => ‖w (p t)‖ ^ 2) := hwsq_cd.comp hp_cd
      have hf2_cs : HasCompactSupport (fun t => ‖w (p t)‖ ^ 2) := by
        obtain ⟨R, hR⟩ := hwsq_cs.isCompact.isBounded.subset_closedBall (0 : Pos3)
        refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -R) (b := R)) fun t ht => ?_
        have hmem := hR (subset_tsupport _ ht)
        rw [Metric.mem_closedBall, dist_zero_right] at hmem
        have habs : |t| ≤ ‖p t‖ := by
          have h1 : (p t a) ^ 2 ≤ ‖p t‖ ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq]
            simpa [Real.norm_eq_abs, sq_abs] using
              Finset.single_le_sum (f := fun i : Fin 3 => ‖p t i‖ ^ 2)
                (fun i _ => sq_nonneg _) (Finset.mem_univ a)
          have : p t a = t := by simp [p]
          rw [this] at h1
          nlinarith [abs_nonneg t, sq_abs t, norm_nonneg (p t)]
        exact abs_le.mp (le_trans habs hmem)
      obtain ⟨R, hR⟩ := hf2_cs.isCompact.isBounded.subset_closedBall (0 : ℝ)
      let B : ℝ := max R 0 + 2
      have hBpos : 0 < B := by positivity
      have hB0 : ∀ t, B - 1 ≤ |t| → ‖w (p t)‖ ^ 2 = 0 := fun t ht => by
        by_contra hne
        have hm := hR (subset_tsupport _ hne)
        rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hm
        linarith [le_max_left R 0]
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := -B) (b := B)
        (f := fun t => Fε a (p t) * ‖w (p t)‖ ^ 2)
        (f' := fun t => deriv (fun s => Fε a (p s)) t * ‖w (p t)‖ ^ 2 +
          Fε a (p t) * deriv (fun s => ‖w (p s)‖ ^ 2) t)
        (fun t _ => ((hf1.contDiffAt.differentiableAt (by simp)).hasDerivAt.mul
          (hf2.contDiffAt.differentiableAt (by simp)).hasDerivAt))
        (by
          have hcont : Continuous (fun t : ℝ => deriv (fun s => Fε a (p s)) t * ‖w (p t)‖ ^ 2 +
              Fε a (p t) * deriv (fun s => ‖w (p s)‖ ^ 2) t) :=
            ((hf1.continuous_deriv (by simp)).mul hf2.continuous).add
              (hf1.continuous.mul (hf2.continuous_deriv (by simp)))
          exact hcont.intervalIntegrable (-B) B)
      have hbd : Fε a (p B) * ‖w (p B)‖ ^ 2 - Fε a (p (-B)) * ‖w (p (-B))‖ ^ 2 = 0 := by
        rw [hB0 B (by rw [abs_of_pos hBpos]; linarith),
          hB0 (-B) (by rw [abs_neg, abs_of_pos hBpos]; linarith)]
        ring
      rw [hbd] at hftc
      have heq_set : ∫ t : ℝ, (deriv (fun s => Fε a (p s)) t * ‖w (p t)‖ ^ 2 +
          Fε a (p t) * deriv (fun s => ‖w (p s)‖ ^ 2) t) =
          ∫ t in (-B)..B, (deriv (fun s => Fε a (p s)) t * ‖w (p t)‖ ^ 2 +
          Fε a (p t) * deriv (fun s => ‖w (p s)‖ ^ 2) t) := by
        rw [intervalIntegral.integral_of_le (by linarith)]
        symm
        refine setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht => ?_
        have hgt : B ≤ |t| := by
          rw [Set.mem_Ioc, not_and_or, not_lt, not_le] at ht
          rcases ht with h1 | h2
          · rw [abs_of_nonpos (by linarith)]; linarith
          · rw [abs_of_pos (by linarith)]; exact h2.le
        have hderiv0 : deriv (fun s => ‖w (p s)‖ ^ 2) t = 0 := by
          have heq : (fun s => ‖w (p s)‖ ^ 2) =ᶠ[𝓝 t] (fun _ => (0 : ℝ)) := by
            filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds (by linarith : B - 1 < |t|)] with s hs
            exact hB0 s (le_of_lt hs)
          rw [heq.deriv_eq, deriv_const]
        rw [hB0 t (by linarith), hderiv0]
        ring
      have hi_a : Integrable (fun t => deriv (fun s => Fε a (p s)) t * ‖w (p t)‖ ^ 2) volume :=
        ((hf1.continuous_deriv (by simp)).mul hf2.continuous).integrable_of_hasCompactSupport
          hf2_cs.mul_left
      have hi_b : Integrable (fun t => Fε a (p t) * deriv (fun s => ‖w (p s)‖ ^ 2) t) volume :=
        (hf1.continuous.mul (hf2.continuous_deriv (by simp))).integrable_of_hasCompactSupport
          hf2_cs.deriv.mul_left
      have hsum0 : (∫ t : ℝ, deriv (fun s => Fε a (p s)) t * ‖w (p t)‖ ^ 2) +
          (∫ t : ℝ, Fε a (p t) * deriv (fun s => ‖w (p s)‖ ^ 2) t) = 0 := by
        rw [← integral_add hi_a hi_b, heq_set, hftc]
      linarith
    have hdir : ∀ (g : Pos3 → ℝ), ContDiff ℝ ∞ g → ∀ (y : Fin 2 → ℝ) (t : ℝ),
        fderiv ℝ g (WithLp.toLp 2 (Fin.insertNth a t y)) (EuclideanSpace.single a 1) =
          deriv (fun s => g (WithLp.toLp 2 (Fin.insertNth a s y))) t := by
      intro g hg y t
      let p : ℝ → Pos3 := fun s => WithLp.toLp 2 (Fin.insertNth a s y)
      have hp : HasDerivAt p (EuclideanSpace.single a 1) t := insertNth_hasDerivAt a y t
      exact ((hg.contDiffAt.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t hp).deriv.symm
    have hconv : ∀ (f : Pos3 → ℝ), Integrable f volume →
        ∫ x : Pos3, f x = ∫ y : Fin 2 → ℝ, ∫ t : ℝ, f (WithLp.toLp 2 (Fin.insertNth a t y)) := by
      intro f hf
      have h1 := he.symm.integral_comp' (g := f)
      have hf_prod := (he.symm.integrable_comp_emb e.symm.measurableEmbedding).mpr hf
      simpa [e] using h1.symm.trans (integral_prod_symm _ hf_prod)
    have hL_eq : (fun x : Pos3 => Fε a x * (2 * (star (w x) * dw a x).re)) =
        fun x => Fε a x * fderiv ℝ (fun y => ‖w y‖ ^ 2) x (EuclideanSpace.single a 1) :=
      funext fun x => by rw [hre_deriv x]
    have hL_int : Integrable (fun x => Fε a x *
        fderiv ℝ (fun y => ‖w y‖ ^ 2) x (EuclideanSpace.single a 1)) volume :=
      ((hFε_cd a).continuous.mul ((hwsq_cd.continuous_fderiv (by simp)).clm_apply
        continuous_const)).integrable_of_hasCompactSupport
        ((hwsq_cs.fderiv_apply ℝ (EuclideanSpace.single a 1)).mul_left)
    have hR_int : Integrable (fun x =>
        fderiv ℝ (Fε a) x (EuclideanSpace.single a 1) * ‖w x‖ ^ 2) volume :=
      ((((hFε_cd a).continuous_fderiv (by simp)).clm_apply continuous_const).mul
        hwsq_cd.continuous).integrable_of_hasCompactSupport hwsq_cs.mul_left
    rw [hL_eq, hconv _ hL_int, hconv _ hR_int]
    simp_rw [hdir _ hwsq_cd, hdir _ (hFε_cd a), h1d, integral_neg]
  have hdiv_Fε : ∀ x : Pos3,
      ∑ a : Fin 3, fderiv ℝ (Fε a) x (EuclideanSpace.single a 1) = gε x := by
    intro x
    have hpart : ∀ a : Fin 3, fderiv ℝ (Fε a) x (EuclideanSpace.single a 1) =
        (rε x)⁻¹ - (x a) ^ 2 / (rε x) ^ 3 := by
      intro a
      let p : ℝ → Pos3 := fun t => x + t • EuclideanSpace.single a 1
      have hp : HasDerivAt p (EuclideanSpace.single a 1) 0 := by
        simpa [p] using ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single a 1)).const_add x
      have hf' : HasFDerivAt (Fε a) (fderiv ℝ (Fε a) x) (p 0) := by
        simpa [p] using ((hFε_cd a).contDiffAt.differentiableAt (by simp)).hasFDerivAt
      rw [← (hf'.comp_hasDerivAt 0 hp).deriv]
      have hsq : HasDerivAt (fun t => ‖p t‖ ^ 2 + ε ^ 2) (2 * x a) 0 := by
        have heq : (fun t => ‖p t‖ ^ 2 + ε ^ 2) =
            fun t => (∑ j : Fin 3, (x j + t * EuclideanSpace.single a (1 : ℝ) j) ^ 2) + ε ^ 2 := by
          ext t; rw [EuclideanSpace.norm_sq_eq]; congr 1
          refine Finset.sum_congr rfl fun j _ => by simp [p, Real.norm_eq_abs, sq_abs]
        rw [heq]
        have hd := (HasDerivAt.fun_sum (u := Finset.univ) fun j _ => by
          have hl : HasDerivAt (fun t => x j + t * EuclideanSpace.single a (1 : ℝ) j)
              (EuclideanSpace.single a (1 : ℝ) j) 0 := by
            simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (EuclideanSpace.single a (1 : ℝ) j)).const_add (x j)
          exact hl.pow 2).add_const (ε ^ 2)
        convert hd using 1
        rw [Finset.sum_eq_single a]
        · simp
        · intro j _ hja; simp [hja]
        · intro ha; exact absurd (Finset.mem_univ a) ha
      have hrt : HasDerivAt (fun t => rε (p t)) (x a / rε x) 0 := by
        have hs := (Real.hasDerivAt_sqrt (by positivity : ‖p 0‖ ^ 2 + ε ^ 2 ≠ 0)).comp (0 : ℝ) hsq
        convert hs using 1
        · ext t; rfl
        · simp only [p, zero_smul, add_zero, rε]
          field_simp [(hrε_pos x).ne']
      have hcoord : HasDerivAt (fun t => p t a) 1 0 := by
        have heq : (fun t => p t a) = fun t => x a + t := by ext t; simp [p]
        rw [heq]; simpa using (hasDerivAt_id (0 : ℝ)).const_add (x a)
      have hdiv : HasDerivAt (fun t => p t a / rε (p t)) _ 0 :=
        hcoord.div hrt (by simpa [p] using (hrε_pos x).ne')
      change deriv (fun t => p t a / rε (p t)) 0 = _
      rw [hdiv.deriv]
      simp only [p, zero_smul, add_zero]
      field_simp [(hrε_pos x).ne']
    rw [Finset.sum_congr rfl fun a _ => hpart a, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.sum_div]
    have hnsq : ∑ a : Fin 3, (x a) ^ 2 = ‖x‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun a _ => by rw [Real.norm_eq_abs, sq_abs]
    rw [hnsq]
    unfold gε
    field_simp [(hrε_pos x).ne']
    have hrsq : (rε x) ^ 2 = ‖x‖ ^ 2 + ε ^ 2 := Real.sq_sqrt (by positivity)
    push_cast
    nlinarith [hrsq]
  have hsq_nn : 0 ≤ (1 / 2 : ℝ) * ∑ a : Fin 3, ∫ x : Pos3, ‖dw a x + (Fε a x : ℂ) • w x‖ ^ 2 :=
    mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _)
  have hexp : ∀ a : Fin 3,
      (∫ x : Pos3, ‖dw a x + (Fε a x : ℂ) • w x‖ ^ 2) =
      (∫ x : Pos3, ‖dw a x‖ ^ 2) +
      (∫ x : Pos3, (Fε a x) ^ 2 * ‖w x‖ ^ 2) +
      (∫ x : Pos3, Fε a x * (2 * (star (w x) * dw a x).re)) := by
    intro a
    have hpt : ∀ x : Pos3, ‖dw a x + (Fε a x : ℂ) • w x‖ ^ 2 =
        ‖dw a x‖ ^ 2 + (Fε a x) ^ 2 * ‖w x‖ ^ 2 +
        Fε a x * (2 * (star (w x) * dw a x).re) := by
      intro x
      simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.add_re, Complex.add_im,
        smul_eq_mul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.star_def, Complex.conj_re, Complex.conj_im]
      ring
    simp_rw [hpt]
    have hi1 : Integrable (fun x : Pos3 => ‖dw a x‖ ^ 2) volume :=
      ((hdw_cd a).continuous.norm.pow 2).integrable_of_hasCompactSupport
        (HasCompactSupport.of_support_subset_isCompact (hdw_cs a).isCompact fun x hx =>
          subset_tsupport _ (by intro h0; apply hx; simp [h0]))
    have hi2 : Integrable (fun x : Pos3 => (Fε a x) ^ 2 * ‖w x‖ ^ 2) volume :=
      (((hFε_cd a).continuous.pow 2).mul hwsq_cd.continuous).integrable_of_hasCompactSupport
        hwsq_cs.mul_left
    have hi3 : Integrable (fun x : Pos3 => Fε a x * (2 * (star (w x) * dw a x).re)) volume :=
      ((hFε_cd a).continuous.mul (continuous_const.mul
        (Complex.continuous_re.comp ((continuous_star.comp hw.continuous).mul
          (hdw_cd a).continuous)))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_support_subset_isCompact hwC.isCompact fun x hx =>
          subset_tsupport _ (by intro h0; apply hx; simp [h0]))
    rw [integral_add (hi1.fun_add hi2) hi3, integral_add hi1 hi2]
  simp_rw [hexp, hibp, Finset.sum_add_distrib, Finset.sum_neg_distrib] at hsq_nn
  have hF_le : (∑ a : Fin 3, ∫ x : Pos3, (Fε a x) ^ 2 * ‖w x‖ ^ 2) ≤ ∫ x : Pos3, ‖w x‖ ^ 2 := by
    have hi : ∀ a ∈ (Finset.univ : Finset (Fin 3)),
        Integrable (fun x : Pos3 => (Fε a x) ^ 2 * ‖w x‖ ^ 2) volume := fun a _ =>
      (((hFε_cd a).continuous.pow 2).mul hwsq_cd.continuous).integrable_of_hasCompactSupport
        hwsq_cs.mul_left
    rw [← wave2b_integral_finset_sum _ _ hi]
    refine integral_mono (by
      have hsum : ∀ s : Finset (Fin 3), Integrable (fun x : Pos3 => ∑ a ∈ s, (Fε a x) ^ 2 * ‖w x‖ ^ 2) volume := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp
        | @insert b u hb ihu =>
          simp only [Finset.sum_insert hb]
          exact (hi b (Finset.mem_univ b)).fun_add ihu
      exact hsum Finset.univ)
      (hwsq_cd.continuous.integrable_of_hasCompactSupport hwsq_cs) fun x => ?_
    rw [← Finset.sum_mul]
    have hsum_F : ∑ a : Fin 3, (Fε a x) ^ 2 ≤ 1 := by
      unfold Fε
      have hnsq : ∑ a : Fin 3, (x a) ^ 2 = ‖x‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        refine Finset.sum_congr rfl fun a _ => by rw [Real.norm_eq_abs, sq_abs]
      simp_rw [div_pow, ← Finset.sum_div, hnsq]
      rw [show (rε x) ^ 2 = ‖x‖ ^ 2 + ε ^ 2 from Real.sq_sqrt (by positivity)]
      exact (div_le_one (by positivity)).mpr (by linarith [sq_nonneg ε])
    calc (∑ a : Fin 3, (Fε a x) ^ 2) * ‖w x‖ ^ 2
        ≤ 1 * ‖w x‖ ^ 2 := mul_le_mul_of_nonneg_right hsum_F (sq_nonneg _)
      _ = ‖w x‖ ^ 2 := one_mul _
  have hdiv_int : (∑ a : Fin 3, ∫ x : Pos3, fderiv ℝ (Fε a) x (EuclideanSpace.single a 1) * ‖w x‖ ^ 2) =
      ∫ x : Pos3, gε x * ‖w x‖ ^ 2 := by
    have hi : ∀ a ∈ (Finset.univ : Finset (Fin 3)),
        Integrable (fun x : Pos3 => fderiv ℝ (Fε a) x (EuclideanSpace.single a 1) * ‖w x‖ ^ 2) volume :=
      fun a _ => ((((hFε_cd a).continuous_fderiv (by simp)).clm_apply continuous_const).mul
        hwsq_cd.continuous).integrable_of_hasCompactSupport hwsq_cs.mul_left
    rw [← wave2b_integral_finset_sum _ _ hi]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    dsimp only
    rw [← Finset.sum_mul, hdiv_Fε x]
  rw [hdiv_int] at hsq_nn
  linarith

private lemma gε_bdd {ε : ℝ} (hε : 0 < ε) (x : Pos3) :
    0 ≤ (2 * ‖x‖ ^ 2 + 3 * ε ^ 2) / (Real.sqrt (‖x‖ ^ 2 + ε ^ 2)) ^ 3 ∧
    (2 * ‖x‖ ^ 2 + 3 * ε ^ 2) / (Real.sqrt (‖x‖ ^ 2 + ε ^ 2)) ^ 3 ≤ 3 / ε := by
  have hrε_pos : 0 < Real.sqrt (‖x‖ ^ 2 + ε ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hge : ε ≤ Real.sqrt (‖x‖ ^ 2 + ε ^ 2) :=
    calc ε = Real.sqrt (ε ^ 2) := (Real.sqrt_sq hε.le).symm
      _ ≤ Real.sqrt (‖x‖ ^ 2 + ε ^ 2) := Real.sqrt_le_sqrt (by linarith [sq_nonneg ‖x‖])
  refine ⟨by positivity, ?_⟩
  rw [div_le_div_iff₀ (pow_pos hrε_pos 3) hε]
  have hs : (Real.sqrt (‖x‖ ^ 2 + ε ^ 2)) ^ 2 = ‖x‖ ^ 2 + ε ^ 2 := Real.sq_sqrt (by positivity)
  have hmul : (‖x‖ ^ 2 + ε ^ 2) * ε ≤ (Real.sqrt (‖x‖ ^ 2 + ε ^ 2)) ^ 3 :=
    calc (‖x‖ ^ 2 + ε ^ 2) * ε
        = Real.sqrt (‖x‖ ^ 2 + ε ^ 2) ^ 2 * ε := congrArg (· * ε) hs.symm
      _ ≤ Real.sqrt (‖x‖ ^ 2 + ε ^ 2) ^ 2 * Real.sqrt (‖x‖ ^ 2 + ε ^ 2) :=
          mul_le_mul_of_nonneg_left hge (sq_nonneg _)
      _ = Real.sqrt (‖x‖ ^ 2 + ε ^ 2) ^ 3 := by ring
  nlinarith [sq_nonneg ‖x‖, sq_nonneg ε]

private lemma gε_cont {ε : ℝ} (hε : 0 < ε) :
    Continuous (fun x : Pos3 => (2 * ‖x‖ ^ 2 + 3 * ε ^ 2) / (Real.sqrt (‖x‖ ^ 2 + ε ^ 2)) ^ 3) := by
  refine Continuous.div (by fun_prop) (by fun_prop) fun x => ?_
  exact pow_ne_zero 3 (Real.sqrt_pos.mpr (by positivity)).ne'

private lemma smooth_L2_reg_lower {ε : ℝ} (hε : 0 < ε) (w : Pos3 → ℂ)
    (hw : ContDiff ℝ ∞ w) (hwL : MemLp w 2 volume)
    (hdwL : ∀ a : Fin 3, MemLp (fun x : Pos3 => fderiv ℝ w x (EuclideanSpace.single a 1)) 2 volume) :
    -(1 / 2 : ℝ) * (∫ x : Pos3, ‖w x‖ ^ 2) ≤
      (1 / 2 : ℝ) * (∑ a : Fin 3, ∫ x : Pos3, ‖fderiv ℝ w x (EuclideanSpace.single a 1)‖ ^ 2) -
      (1 / 2 : ℝ) * (∫ x : Pos3,
        ((2 * ‖x‖ ^ 2 + 3 * ε ^ 2) / (Real.sqrt (‖x‖ ^ 2 + ε ^ 2)) ^ 3) * ‖w x‖ ^ 2) := by
  let β : ContDiffBump (0 : Pos3) := ⟨1, 2, by norm_num, by norm_num⟩
  let η : ℕ → Pos3 → ℝ := fun n x => β ((1 / ((n : ℝ) + 1)) • x)
  let wN : ℕ → Pos3 → ℂ := fun n x => (η n x : ℂ) * w x
  let gε : Pos3 → ℝ := fun x => (2 * ‖x‖ ^ 2 + 3 * ε ^ 2) / (Real.sqrt (‖x‖ ^ 2 + ε ^ 2)) ^ 3
  have hη_cd : ∀ n, ContDiff ℝ ∞ (η n) := fun n =>
    β.contDiff.comp (((1 / ((n : ℝ) + 1)) • ContinuousLinearMap.id ℝ Pos3).contDiff)
  have hη_cs : ∀ n, HasCompactSupport (η n) := fun n => by
    have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    refine HasCompactSupport.of_support_subset_isCompact
      (isCompact_closedBall (0 : Pos3) (2 * ((n : ℝ) + 1))) fun x hx => ?_
    by_contra hnot
    apply hx
    rw [Metric.mem_closedBall, dist_zero_right, not_le] at hnot
    have hmem : (1 / ((n : ℝ) + 1)) • x ∉ Metric.ball (0 : Pos3) β.rOut := by
      simp only [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / ((n : ℝ) + 1)), not_lt, β]
      rw [one_div, inv_mul_eq_div, le_div_iff₀ hpos]
      linarith
    exact β.zero_of_le_dist (by simpa [Metric.mem_ball] using hmem)
  have hη_01 : ∀ n x, 0 ≤ η n x ∧ η n x ≤ 1 := fun n x => ⟨β.nonneg, β.le_one⟩
  have hη_tend : ∀ x : Pos3, Tendsto (fun n => η n x) atTop (𝓝 1) := fun x => by
    refine tendsto_const_nhds.congr' ?_
    obtain ⟨N, hN⟩ := exists_nat_gt ‖x‖
    filter_upwards [eventually_ge_atTop N] with n hn
    have hle : ‖(1 / ((n : ℝ) + 1)) • x‖ ≤ 1 := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      rw [one_div, inv_mul_le_iff₀ hpos, mul_one]
      have : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    symm
    exact β.one_of_mem_closedBall (by simpa [Metric.mem_closedBall, dist_zero_right, β] using hle)
  have hstep : ∀ n, -(1 / 2 : ℝ) * (∫ x : Pos3, ‖wN n x‖ ^ 2) ≤
      (1 / 2 : ℝ) * (∑ a : Fin 3, ∫ x : Pos3, ‖fderiv ℝ (wN n) x (EuclideanSpace.single a 1)‖ ^ 2) -
      (1 / 2 : ℝ) * (∫ x : Pos3, gε x * ‖wN n x‖ ^ 2) := fun n =>
    smooth_compact_reg_lower hε (wN n)
      ((Complex.ofRealCLM.contDiff.comp (hη_cd n)).mul hw)
      (HasCompactSupport.of_support_subset_isCompact (hη_cs n).isCompact fun x hx =>
        subset_tsupport _ (by intro h0; apply hx; dsimp only [wN]; rw [h0]; simp))
  have ht_w : Tendsto (fun n => ∫ x : Pos3, ‖wN n x‖ ^ 2) atTop (𝓝 (∫ x : Pos3, ‖w x‖ ^ 2)) := by
    refine tendsto_integral_of_dominated_convergence (fun x => ‖w x‖ ^ 2) ?_
      (hwL.integrable_norm_pow (by norm_num)) ?_ ?_
    · intro n
      exact (((Complex.continuous_ofReal.comp (hη_cd n).continuous).mul hw.continuous).norm.pow 2).aestronglyMeasurable
    · intro n
      refine Eventually.of_forall fun x => ?_
      rw [Real.norm_of_nonneg (sq_nonneg _), norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (hη_01 n x).1, mul_pow]
      exact mul_le_of_le_one_left (sq_nonneg _) (by nlinarith [(hη_01 n x).1, (hη_01 n x).2])
    · refine Eventually.of_forall fun x => ?_
      have := (hη_tend x).pow 2
      have heq : (fun n => ‖wN n x‖ ^ 2) = fun n => (η n x) ^ 2 * ‖w x‖ ^ 2 := by
        ext n; simp [wN, norm_mul, Real.norm_of_nonneg (hη_01 n x).1, mul_pow]
      rw [heq]
      simpa using this.mul_const (‖w x‖ ^ 2)
  have ht_g : Tendsto (fun n => ∫ x : Pos3, gε x * ‖wN n x‖ ^ 2) atTop
      (𝓝 (∫ x : Pos3, gε x * ‖w x‖ ^ 2)) := by
    refine tendsto_integral_of_dominated_convergence (fun x => (3 / ε) * ‖w x‖ ^ 2)
      ?_ ((hwL.integrable_norm_pow (by norm_num)).const_mul _) ?_ ?_
    · intro n
      exact ((gε_cont hε).mul (((Complex.continuous_ofReal.comp (hη_cd n).continuous).mul
        hw.continuous).norm.pow 2)).aestronglyMeasurable
    · intro n
      refine Eventually.of_forall fun x => ?_
      rw [Real.norm_of_nonneg (mul_nonneg (gε_bdd hε x).1 (sq_nonneg _)), norm_mul,
        Complex.norm_real, Real.norm_of_nonneg (hη_01 n x).1, mul_pow]
      have h1 : (η n x) ^ 2 * ‖w x‖ ^ 2 ≤ ‖w x‖ ^ 2 :=
        mul_le_of_le_one_left (sq_nonneg _) (by nlinarith [(hη_01 n x).1, (hη_01 n x).2])
      exact mul_le_mul (gε_bdd hε x).2 h1 (by positivity) (by positivity)
    · refine Eventually.of_forall fun x => ?_
      have heq : (fun n => gε x * ‖wN n x‖ ^ 2) = fun n => gε x * ((η n x) ^ 2 * ‖w x‖ ^ 2) := by
        ext n; simp [wN, norm_mul, Real.norm_of_nonneg (hη_01 n x).1, mul_pow]
      rw [heq]
      simpa using (((hη_tend x).pow 2).mul_const (‖w x‖ ^ 2)).const_mul (gε x)
  have ht_dw : ∀ a : Fin 3,
      Tendsto (fun n => ∫ x : Pos3, ‖fderiv ℝ (wN n) x (EuclideanSpace.single a 1)‖ ^ 2) atTop
      (𝓝 (∫ x : Pos3, ‖fderiv ℝ w x (EuclideanSpace.single a 1)‖ ^ 2)) := by
    intro a
    obtain ⟨Cβ, hCβ⟩ := β.hasCompactSupport.isCompact.exists_bound_of_continuousOn
      (((β.contDiff (n := 1)).continuous_fderiv one_ne_zero).clm_apply continuous_const).continuousOn
    have hgrad_β : ∀ y : Pos3, ‖fderiv ℝ β y (EuclideanSpace.single a 1)‖ ≤ max Cβ 0 := fun y => by
      by_cases hy : y ∈ tsupport β
      · exact le_trans (hCβ y hy) (le_max_left _ _)
      · have heq : β =ᶠ[𝓝 y] (fun _ => (0 : ℝ)) := by
          filter_upwards [(isClosed_tsupport β).isOpen_compl.mem_nhds hy] with z hz
          exact image_eq_zero_of_notMem_tsupport hz
        simp [heq.fderiv_eq, fderiv_const]
    have hdwN_eq : ∀ n x, fderiv ℝ (wN n) x (EuclideanSpace.single a 1) =
        (η n x : ℂ) * fderiv ℝ w x (EuclideanSpace.single a 1) +
        (((1 / ((n : ℝ) + 1)) * fderiv ℝ β ((1 / ((n : ℝ) + 1)) • x)
          (EuclideanSpace.single a 1) : ℝ) : ℂ) * w x := by
      intro n x
      have hd_η := (((β.contDiff (n := 1)).contDiffAt.differentiableAt one_ne_zero).hasFDerivAt.comp x
        ((hasFDerivAt_id x).const_smul (1 / ((n : ℝ) + 1))))
      have hd_ηC := Complex.ofRealCLM.hasFDerivAt.comp x hd_η
      have hd_wN := hd_ηC.mul (hw.contDiffAt.differentiableAt (by simp)).hasFDerivAt
      change HasFDerivAt (wN n) _ x at hd_wN
      rw [hd_wN.fderiv]
      simp [η, smul_eq_mul, mul_comm, add_comm]
    have hsub_tend : Tendsto (fun n => ∫ x : Pos3,
        ‖fderiv ℝ (wN n) x (EuclideanSpace.single a 1) -
          fderiv ℝ w x (EuclideanSpace.single a 1)‖ ^ 2) atTop (𝓝 0) := by
      let M : ℝ := max Cβ 0
      let dom : Pos3 → ℝ := fun x =>
        2 * ‖fderiv ℝ w x (EuclideanSpace.single a 1)‖ ^ 2 + 2 * M ^ 2 * ‖w x‖ ^ 2
      have hdom_int : Integrable dom volume :=
        (((hdwL a).integrable_norm_pow (by norm_num)).const_mul 2).add
          ((hwL.integrable_norm_pow (by norm_num)).const_mul (2 * M ^ 2))
      have hres := tendsto_integral_of_dominated_convergence
        (F := fun n x => ‖fderiv ℝ (wN n) x (EuclideanSpace.single a 1) -
          fderiv ℝ w x (EuclideanSpace.single a 1)‖ ^ 2)
        (f := fun _ => (0 : ℝ))
        dom ?_ hdom_int ?_ ?_
      · simpa using hres
      · intro n
        exact ((((Complex.ofRealCLM.contDiff.comp (hη_cd n)).mul hw).continuous_fderiv
          (by simp)).clm_apply continuous_const |>.sub
          ((hw.continuous_fderiv (by simp)).clm_apply continuous_const) |>.norm.pow 2).aestronglyMeasurable
      · intro n
        refine Eventually.of_forall fun x => ?_
        rw [Real.norm_of_nonneg (sq_nonneg _), hdwN_eq n x]
        have hdiff : ((η n x : ℂ) * fderiv ℝ w x (EuclideanSpace.single a 1) +
            (((1 / ((n : ℝ) + 1)) * fderiv ℝ β ((1 / ((n : ℝ) + 1)) • x)
              (EuclideanSpace.single a 1) : ℝ) : ℂ) * w x) -
            fderiv ℝ w x (EuclideanSpace.single a 1) =
            (((η n x - 1 : ℝ) : ℂ) * fderiv ℝ w x (EuclideanSpace.single a 1)) +
            (((1 / ((n : ℝ) + 1)) * fderiv ℝ β ((1 / ((n : ℝ) + 1)) • x)
              (EuclideanSpace.single a 1) : ℝ) : ℂ) * w x := by push_cast; ring
        rw [hdiff]
        have h1 : ‖((η n x - 1 : ℝ) : ℂ) * fderiv ℝ w x (EuclideanSpace.single a 1)‖ ≤
            ‖fderiv ℝ w x (EuclideanSpace.single a 1)‖ := by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          have : |η n x - 1| ≤ 1 := abs_le.mpr ⟨by linarith [(hη_01 n x).1], by linarith [(hη_01 n x).2]⟩
          exact mul_le_of_le_one_left (norm_nonneg _) this
        have h2 : ‖(((1 / ((n : ℝ) + 1)) * fderiv ℝ β ((1 / ((n : ℝ) + 1)) • x)
            (EuclideanSpace.single a 1) : ℝ) : ℂ) * w x‖ ≤ M * ‖w x‖ := by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul,
            abs_of_pos (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1))]
          have hn1 : 1 / ((n : ℝ) + 1) ≤ 1 := by
            rw [one_div, inv_le_one_iff₀]; right; linarith [Nat.cast_nonneg (α := ℝ) n]
          have hb : |fderiv ℝ β ((1 / ((n : ℝ) + 1)) • x) (EuclideanSpace.single a 1)| ≤ M := by
            have hg := hgrad_β ((1 / ((n : ℝ) + 1)) • x)
            rwa [Real.norm_eq_abs] at hg
          calc 1 / ((n : ℝ) + 1) * |fderiv ℝ β ((1 / ((n : ℝ) + 1)) • x)
                (EuclideanSpace.single a 1)| * ‖w x‖
              ≤ 1 * M * ‖w x‖ := by gcongr
            _ = M * ‖w x‖ := by ring
        have htri := norm_add_le
          (((η n x - 1 : ℝ) : ℂ) * fderiv ℝ w x (EuclideanSpace.single a 1))
          ((((1 / ((n : ℝ) + 1)) * fderiv ℝ β ((1 / ((n : ℝ) + 1)) • x)
            (EuclideanSpace.single a 1) : ℝ) : ℂ) * w x)
        have hle := le_trans htri (add_le_add h1 h2)
        have hsq := pow_le_pow_left₀ (norm_nonneg _) hle 2
        dsimp only [dom]
        nlinarith [sq_nonneg (‖fderiv ℝ w x (EuclideanSpace.single a 1)‖ - M * ‖w x‖)]
      · refine Eventually.of_forall fun x => ?_
        have h0_l : Tendsto (fun n => ‖((η n x - 1 : ℝ) : ℂ) *
            fderiv ℝ w x (EuclideanSpace.single a 1)‖) atTop (𝓝 0) := by
          have ht := ((hη_tend x).sub_const 1).abs.mul_const ‖fderiv ℝ w x (EuclideanSpace.single a 1)‖
          have heq : (fun n => ‖((η n x - 1 : ℝ) : ℂ) * fderiv ℝ w x (EuclideanSpace.single a 1)‖) =
              fun n => |η n x - 1| * ‖fderiv ℝ w x (EuclideanSpace.single a 1)‖ := by
            ext n; rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          rw [heq]
          simpa using ht
        have h0_r : Tendsto (fun n : ℕ => ‖(((1 / ((n : ℝ) + 1)) *
            fderiv ℝ β ((1 / ((n : ℝ) + 1)) • x) (EuclideanSpace.single a 1) : ℝ) : ℂ) * w x‖)
            atTop (𝓝 0) := by
          refine squeeze_zero (g := fun n : ℕ => (1 / ((n : ℝ) + 1)) * (M * ‖w x‖))
            (fun _ => norm_nonneg _) (fun n => ?_) ?_
          · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul,
              abs_of_pos (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1))]
            have hb : |fderiv ℝ β ((1 / ((n : ℝ) + 1)) • x) (EuclideanSpace.single a 1)| ≤ M := by
              have hg := hgrad_β ((1 / ((n : ℝ) + 1)) • x)
              rwa [Real.norm_eq_abs] at hg
            rw [mul_assoc]
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hb (norm_nonneg _)) (by positivity)
          · simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const (M * ‖w x‖)
        have h0_sum : Tendsto (fun n : ℕ => (‖((η n x - 1 : ℝ) : ℂ) *
              fderiv ℝ w x (EuclideanSpace.single a 1)‖ +
            ‖(((1 / ((n : ℝ) + 1)) * fderiv ℝ β ((1 / ((n : ℝ) + 1)) • x)
              (EuclideanSpace.single a 1) : ℝ) : ℂ) * w x‖) ^ 2) atTop (𝓝 0) := by
          simpa using (h0_l.add h0_r).pow 2
        refine squeeze_zero (fun _ => sq_nonneg _) (fun n => ?_) h0_sum
        rw [hdwN_eq n x]
        have hdiff : ((η n x : ℂ) * fderiv ℝ w x (EuclideanSpace.single a 1) +
            (((1 / ((n : ℝ) + 1)) * fderiv ℝ β ((1 / ((n : ℝ) + 1)) • x)
              (EuclideanSpace.single a 1) : ℝ) : ℂ) * w x) -
            fderiv ℝ w x (EuclideanSpace.single a 1) =
            (((η n x - 1 : ℝ) : ℂ) * fderiv ℝ w x (EuclideanSpace.single a 1)) +
            (((1 / ((n : ℝ) + 1)) * fderiv ℝ β ((1 / ((n : ℝ) + 1)) • x)
              (EuclideanSpace.single a 1) : ℝ) : ℂ) * w x := by push_cast; ring
        rw [hdiff]
        exact pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2
    have hLp : ∀ n, MemLp (fun x : Pos3 => fderiv ℝ (wN n) x (EuclideanSpace.single a 1)) 2 volume :=
      fun n => ((((Complex.ofRealCLM.contDiff.comp (hη_cd n)).mul hw).continuous_fderiv
        (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
        ((HasCompactSupport.of_support_subset_isCompact (hη_cs n).isCompact fun x hx =>
          subset_tsupport _ (by intro h0; apply hx; simp [Function.comp_apply, h0])).fderiv_apply ℝ _)
    have hdiff_bound : ∀ δ : ℝ, 0 < δ → ∀ n : ℕ,
        |(∫ x : Pos3, ‖fderiv ℝ (wN n) x (EuclideanSpace.single a 1)‖ ^ 2) -
          (∫ x : Pos3, ‖fderiv ℝ w x (EuclideanSpace.single a 1)‖ ^ 2)| ≤
        (1 + δ⁻¹) * (∫ x : Pos3, ‖fderiv ℝ (wN n) x (EuclideanSpace.single a 1) -
          fderiv ℝ w x (EuclideanSpace.single a 1)‖ ^ 2) +
        δ * (∫ x : Pos3, ‖fderiv ℝ w x (EuclideanSpace.single a 1)‖ ^ 2) := by
      intro δ hδ n
      let f1 := fun x : Pos3 => fderiv ℝ (wN n) x (EuclideanSpace.single a 1)
      let f2 := fun x : Pos3 => fderiv ℝ w x (EuclideanSpace.single a 1)
      have hi1 : Integrable (fun x => ‖f1 x‖ ^ 2) volume := (hLp n).integrable_norm_pow (by norm_num)
      have hi2 : Integrable (fun x => ‖f2 x‖ ^ 2) volume := (hdwL a).integrable_norm_pow (by norm_num)
      have hid : Integrable (fun x => ‖f1 x - f2 x‖ ^ 2) volume :=
        ((hLp n).sub (hdwL a)).integrable_norm_pow (by norm_num)
      rw [← integral_sub hi1 hi2]
      calc |∫ x, (‖f1 x‖ ^ 2 - ‖f2 x‖ ^ 2)|
          ≤ ∫ x, |‖f1 x‖ ^ 2 - ‖f2 x‖ ^ 2| := abs_integral_le_integral_abs
        _ ≤ ∫ x, ((1 + δ⁻¹) * ‖f1 x - f2 x‖ ^ 2 + δ * ‖f2 x‖ ^ 2) := by
            refine integral_mono (hi1.sub hi2).abs
              ((hid.const_mul (1 + δ⁻¹)).add (hi2.const_mul δ)) fun x => ?_
            have htri1 : ‖f1 x‖ - ‖f2 x‖ ≤ ‖f1 x - f2 x‖ := norm_sub_norm_le (f1 x) (f2 x)
            have htri2 : ‖f2 x‖ - ‖f1 x‖ ≤ ‖f1 x - f2 x‖ := by
              rw [norm_sub_rev]; exact norm_sub_norm_le (f2 x) (f1 x)
            have habs : |‖f1 x‖ - ‖f2 x‖| ≤ ‖f1 x - f2 x‖ := abs_le.mpr ⟨by linarith, htri1⟩
            have hsum_le : ‖f1 x‖ + ‖f2 x‖ ≤ ‖f1 x - f2 x‖ + 2 * ‖f2 x‖ := by linarith
            have hfact : |‖f1 x‖ ^ 2 - ‖f2 x‖ ^ 2| = |‖f1 x‖ - ‖f2 x‖| * (‖f1 x‖ + ‖f2 x‖) := by
              rw [show ‖f1 x‖ ^ 2 - ‖f2 x‖ ^ 2 = (‖f1 x‖ - ‖f2 x‖) * (‖f1 x‖ + ‖f2 x‖) by ring,
                abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
            rw [hfact]
            have hstep1 : |‖f1 x‖ - ‖f2 x‖| * (‖f1 x‖ + ‖f2 x‖) ≤
                ‖f1 x - f2 x‖ * (‖f1 x - f2 x‖ + 2 * ‖f2 x‖) :=
              mul_le_mul habs hsum_le (add_nonneg (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _)
            have hamgm : 2 * ‖f1 x - f2 x‖ * ‖f2 x‖ ≤
                δ⁻¹ * ‖f1 x - f2 x‖ ^ 2 + δ * ‖f2 x‖ ^ 2 := by
              have hsq : 0 ≤ (δ⁻¹ * ‖f1 x - f2 x‖ - ‖f2 x‖) ^ 2 := sq_nonneg _
              have hmul : 0 ≤ δ * (δ⁻¹ * ‖f1 x - f2 x‖ - ‖f2 x‖) ^ 2 := mul_nonneg hδ.le hsq
              have hexp : δ * (δ⁻¹ * ‖f1 x - f2 x‖ - ‖f2 x‖) ^ 2 =
                  δ⁻¹ * ‖f1 x - f2 x‖ ^ 2 + δ * ‖f2 x‖ ^ 2 - 2 * ‖f1 x - f2 x‖ * ‖f2 x‖ := by
                field_simp [hδ.ne']; ring
              linarith
            linarith
        _ = (1 + δ⁻¹) * (∫ x, ‖f1 x - f2 x‖ ^ 2) + δ * (∫ x, ‖f2 x‖ ^ 2) := by
            rw [integral_add (hid.const_mul _) (hi2.const_mul _),
              integral_const_mul, integral_const_mul]
    rw [Metric.tendsto_atTop]
    intro ε' hε'
    let I0 : ℝ := ∫ x : Pos3, ‖fderiv ℝ w x (EuclideanSpace.single a 1)‖ ^ 2
    have hI0_nn : 0 ≤ I0 := integral_nonneg fun _ => sq_nonneg _
    let δ : ℝ := ε' / (2 * (I0 + 1))
    have hδ : 0 < δ := by positivity
    have hδI : δ * I0 < ε' / 2 := by
      have h1 : I0 < I0 + 1 := by linarith
      calc δ * I0 < δ * (I0 + 1) := mul_lt_mul_of_pos_left h1 hδ
        _ = ε' / 2 := by dsimp only [δ]; field_simp [(by positivity : I0 + 1 ≠ 0)]
    have hcpos : 0 < 1 + δ⁻¹ := by positivity
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hsub_tend) (ε' / (2 * (1 + δ⁻¹))) (by positivity)
    refine ⟨N, fun n hn => ?_⟩
    rw [Real.dist_eq]
    have hsub_lt : ∫ x : Pos3, ‖fderiv ℝ (wN n) x (EuclideanSpace.single a 1) -
        fderiv ℝ w x (EuclideanSpace.single a 1)‖ ^ 2 < ε' / (2 * (1 + δ⁻¹)) := by
      have h := hN n hn
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ => sq_nonneg _)] at h
      exact h
    have h1 : (1 + δ⁻¹) * ∫ x : Pos3, ‖fderiv ℝ (wN n) x (EuclideanSpace.single a 1) -
        fderiv ℝ w x (EuclideanSpace.single a 1)‖ ^ 2 < ε' / 2 := by
      calc (1 + δ⁻¹) * _ < (1 + δ⁻¹) * (ε' / (2 * (1 + δ⁻¹))) :=
          mul_lt_mul_of_pos_left hsub_lt hcpos
        _ = ε' / 2 := by field_simp [hcpos.ne']
    linarith [hdiff_bound δ hδ n]
  have ht_dw_sum : Tendsto (fun n => ∑ a : Fin 3,
      ∫ x : Pos3, ‖fderiv ℝ (wN n) x (EuclideanSpace.single a 1)‖ ^ 2) atTop
      (𝓝 (∑ a : Fin 3, ∫ x : Pos3, ‖fderiv ℝ w x (EuclideanSpace.single a 1)‖ ^ 2)) := by
    simp only [Fin.sum_univ_three]
    exact ((ht_dw 0).add (ht_dw 1)).add (ht_dw 2)
  exact le_of_tendsto_of_tendsto (ht_w.const_mul _)
    ((ht_dw_sum.const_mul _).sub (ht_g.const_mul _))
    (Eventually.of_forall hstep)

private lemma h1s_weak_ground_lower (u : Pos3 → ℂ) (v : Fin 3 → Pos3 → ℂ)
    (hu : MemLp u 2 volume) (hv : ∀ a, MemLp (v a) 2 volume)
    (hw : ∀ a (φ : Pos3 → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ →
      (∫ x : Pos3, (fderiv ℝ φ x (EuclideanSpace.single a 1) : ℂ) * u x) =
      -(∫ x : Pos3, (φ x : ℂ) * v a x))
    (hpot : Integrable (fun x : Pos3 => ‖x‖⁻¹ * ‖u x‖ ^ 2) volume) :
    -(1 / 2 : ℝ) * (∫ x : Pos3, ‖u x‖ ^ 2) ≤
      (1 / 2 : ℝ) * (∑ a : Fin 3, ∫ x : Pos3, ‖v a x‖ ^ 2) -
      (∫ x : Pos3, ‖x‖⁻¹ * ‖u x‖ ^ 2) := by
  let bump : ℕ → ContDiffBump (0 : Pos3) := fun k =>
    ⟨1 / ((k : ℝ) + 1), 2 / ((k : ℝ) + 1), by positivity,
      div_lt_div_of_pos_right (by norm_num) (by positivity)⟩
  let κ : ℕ → Pos3 → ℝ := fun k => (bump k).normed volume
  let mC : ℕ → (Pos3 → ℂ) → (Pos3 → ℂ) := fun k f =>
    MeasureTheory.convolution (fun y => (κ k y : ℂ)) f (ContinuousLinearMap.mul ℝ ℂ) volume
  have hκ_cd : ∀ k, ContDiff ℝ ∞ (fun y => (κ k y : ℂ)) := fun k =>
    Complex.ofRealCLM.contDiff.comp (bump k).contDiff_normed
  have hκ_cs : ∀ k, HasCompactSupport (fun y => (κ k y : ℂ)) := fun k =>
    HasCompactSupport.of_support_subset_isCompact (bump k).hasCompactSupport_normed.isCompact
      fun y hy => subset_tsupport _ (by intro h0; apply hy; dsimp only [κ]; rw [h0]; simp)
  have hm_cd : ∀ k f, MemLp f 2 volume → ContDiff ℝ ∞ (mC k f) := fun k f hf =>
    (hκ_cs k).contDiff_convolution_left (ContinuousLinearMap.mul ℝ ℂ) (hκ_cd k)
      (hf.locallyIntegrable (by norm_num))
  have hm_fderiv : ∀ k a x,
      fderiv ℝ (mC k u) x (EuclideanSpace.single a 1) = mC k (v a) x := by
    intro k a x
    have hfd := (hκ_cs k).hasFDerivAt_convolution_left (ContinuousLinearMap.mul ℝ ℂ)
      ((hκ_cd k).of_le (by simp)) (hu.locallyIntegrable (by norm_num)) x
    have heq_f : fderiv ℝ (mC k u) x (EuclideanSpace.single a 1) =
        MeasureTheory.convolution (fun y => fderiv ℝ (fun z => (κ k z : ℂ)) y
          (EuclideanSpace.single a 1)) u (ContinuousLinearMap.mul ℝ ℂ) volume x := by
      have hconv_int : Integrable (fun t : Pos3 =>
          (ContinuousLinearMap.precompL Pos3 (ContinuousLinearMap.mul ℝ ℂ)
            (fderiv ℝ (fun y => (κ k y : ℂ)) t)) (u (x - t))) volume :=
        ((hκ_cs k).fderiv ℝ).convolutionExists_left
          (ContinuousLinearMap.precompL Pos3 (ContinuousLinearMap.mul ℝ ℂ))
          ((hκ_cd k).continuous_fderiv (by simp)) (hu.locallyIntegrable (by norm_num)) x
      change (fderiv ℝ (mC k u) x) (EuclideanSpace.single a 1) = _
      rw [hfd.fderiv]
      change (∫ t : Pos3,
          ((ContinuousLinearMap.precompL Pos3 (ContinuousLinearMap.mul ℝ ℂ))
            (fderiv ℝ (fun y => (κ k y : ℂ)) t)) (u (x - t))) (EuclideanSpace.single a 1) = _
      rw [ContinuousLinearMap.integral_apply hconv_int]
      simp [MeasureTheory.convolution_def]
    rw [heq_f, MeasureTheory.convolution_eq_swap]
    conv_rhs => unfold mC; rw [MeasureTheory.convolution_eq_swap]
    have hphi_cd : ContDiff ℝ ∞ (fun y => κ k (x - y)) :=
      (bump k).contDiff_normed.comp (contDiff_const.sub contDiff_id)
    have hphi_cs : HasCompactSupport (fun y => κ k (x - y)) :=
      (bump k).hasCompactSupport_normed.comp_homeomorph (Homeomorph.subLeft x)
    have hw_a := hw a (fun y => κ k (x - y)) hphi_cd hphi_cs
    have hneg : ∀ y : Pos3,
        fderiv ℝ (fun z => (κ k z : ℂ)) (x - y) (EuclideanSpace.single a 1) =
        -((fderiv ℝ (fun z => κ k (x - z)) y (EuclideanSpace.single a 1) : ℝ) : ℂ) := by
      intro y
      have hd_κ : HasFDerivAt (κ k) (fderiv ℝ (κ k) (x - y)) (x - y) :=
        (((bump k).contDiff_normed (μ := volume) (n := 1)).contDiffAt.differentiableAt one_ne_zero).hasFDerivAt
      have hsub : HasFDerivAt (fun z : Pos3 => x - z) (-(ContinuousLinearMap.id ℝ Pos3)) y := by
        have h : HasFDerivAt ((fun _ : Pos3 => x) - id) (0 - ContinuousLinearMap.id ℝ Pos3) y :=
          (hasFDerivAt_const x y).sub (hasFDerivAt_id y)
        rw [zero_sub] at h
        exact h.congr_of_eventuallyEq (Eventually.of_forall fun z =>
          (Pi.sub_apply (fun _ : Pos3 => x) id z).symm)
      have h1 : fderiv ℝ (fun z => κ k (x - z)) y =
          (fderiv ℝ (κ k) (x - y)).comp (-(ContinuousLinearMap.id ℝ Pos3)) :=
        (hd_κ.comp y hsub).fderiv
      have h2 : fderiv ℝ (fun z => (κ k z : ℂ)) (x - y) =
          Complex.ofRealCLM.comp (fderiv ℝ (κ k) (x - y)) :=
        (Complex.ofRealCLM.hasFDerivAt.comp (x - y) hd_κ).fderiv
      rw [h1, h2]
      simp
    simp_rw [hneg]
    change (∫ y : Pos3, -((fderiv ℝ (fun z => κ k (x - z)) y
        (EuclideanSpace.single a 1) : ℝ) : ℂ) * u y) =
      ∫ y : Pos3, (κ k (x - y) : ℂ) * v a y
    simp_rw [neg_mul, integral_neg, hw_a, neg_neg]
  have hm_sq_le : ∀ k f, MemLp f 2 volume →
      MemLp (mC k f) 2 volume ∧ (∫ x : Pos3, ‖mC k f x‖ ^ 2) ≤ ∫ x : Pos3, ‖f x‖ ^ 2 := by
    intro k f hf
    have hpt : ∀ x : Pos3, ‖mC k f x‖ ^ 2 ≤ ∫ y : Pos3, κ k y * ‖f (x - y)‖ ^ 2 := by
      intro x
      have hκ_nn : ∀ y, 0 ≤ κ k y := fun y => (bump k).nonneg_normed y
      have hκ_one : ∫ y : Pos3, κ k y = 1 := (bump k).integral_normed
      have hnorm : ‖mC k f x‖ ≤ ∫ y : Pos3, κ k y * ‖f (x - y)‖ := by
        calc ‖∫ y : Pos3, (κ k y : ℂ) * f (x - y)‖
            ≤ ∫ y : Pos3, ‖(κ k y : ℂ) * f (x - y)‖ := norm_integral_le_integral_norm _
          _ = ∫ y : Pos3, κ k y * ‖f (x - y)‖ := by
              refine integral_congr_ae (Eventually.of_forall fun y => ?_)
              dsimp only
              rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hκ_nn y)]
      have hcs_sq : (∫ y : Pos3, κ k y * ‖f (x - y)‖) ^ 2 ≤
          (∫ y : Pos3, κ k y) * (∫ y : Pos3, κ k y * ‖f (x - y)‖ ^ 2) := by
        have hi1 : Integrable (fun y : Pos3 => Real.sqrt (κ k y) ^ 2) volume := by
          simpa [Real.sq_sqrt (hκ_nn _)] using (bump k).integrable_normed
        have hi2 : Integrable (fun y : Pos3 => (Real.sqrt (κ k y) * ‖f (x - y)‖) ^ 2) volume := by
          have hsq_sub : Integrable (fun y : Pos3 => ‖f (x - y)‖ ^ 2) volume :=
            (hf.integrable_norm_pow (by norm_num)).comp_sub_left x
          obtain ⟨Mκ, hMκ⟩ := ((bump k).hasCompactSupport_normed (μ := volume)).isCompact.exists_bound_of_continuousOn
            ((bump k).contDiff_normed (μ := volume) (n := 1)).continuous.continuousOn
          refine (hsq_sub.const_mul (max Mκ 0)).mono'
            (((Real.continuous_sqrt.comp ((bump k).contDiff_normed (μ := volume) (n := 1)).continuous).aestronglyMeasurable.mul
              ((hf.aestronglyMeasurable.comp_quasiMeasurePreserving
                (wave2b_mp_sub_left x).quasiMeasurePreserving).norm)).pow 2)
            (Eventually.of_forall fun y => ?_)
          rw [Real.norm_of_nonneg (sq_nonneg _), mul_pow, Real.sq_sqrt (hκ_nn y)]
          have hb : κ k y ≤ max Mκ 0 := by
            by_cases hy : y ∈ tsupport (κ k)
            · have hm := hMκ y hy
              rw [Real.norm_of_nonneg (hκ_nn y)] at hm
              exact le_trans hm (le_max_left _ _)
            · rw [image_eq_zero_of_notMem_tsupport hy]
              exact le_max_right _ _
          exact mul_le_mul_of_nonneg_right hb (sq_nonneg _)
        have hquad : ∀ c : ℝ, 0 ≤ ∫ y : Pos3,
            (c * Real.sqrt (κ k y) - Real.sqrt (κ k y) * ‖f (x - y)‖) ^ 2 :=
          fun _ => integral_nonneg fun _ => sq_nonneg _
        set A : ℝ := ∫ y : Pos3, κ k y
        set B : ℝ := ∫ y : Pos3, κ k y * ‖f (x - y)‖
        set C : ℝ := ∫ y : Pos3, κ k y * ‖f (x - y)‖ ^ 2
        have hB_int : Integrable (fun y : Pos3 => κ k y * ‖f (x - y)‖) volume := by
          have hsq_sub : Integrable (fun y : Pos3 => ‖f (x - y)‖ ^ 2) volume :=
            (hf.integrable_norm_pow (by norm_num)).comp_sub_left x
          have hκsq_int : Integrable (fun y : Pos3 => κ k y * ‖f (x - y)‖ ^ 2) volume :=
            hi2.congr (Eventually.of_forall fun y => by dsimp only; rw [mul_pow, Real.sq_sqrt (hκ_nn y)])
          refine (((bump k).integrable_normed (μ := volume)).add hκsq_int).mono'
            ((((bump k).contDiff_normed (μ := volume) (n := 1)).continuous.aestronglyMeasurable).mul
              (hf.aestronglyMeasurable.comp_quasiMeasurePreserving
                (wave2b_mp_sub_left x).quasiMeasurePreserving).norm)
            (Eventually.of_forall fun y => ?_)
          rw [Real.norm_of_nonneg (mul_nonneg (hκ_nn y) (norm_nonneg _))]
          have hle1 : ‖f (x - y)‖ ≤ 1 + ‖f (x - y)‖ ^ 2 := by
            nlinarith [sq_nonneg (‖f (x - y)‖ - 1)]
          calc κ k y * ‖f (x - y)‖
              ≤ κ k y * (1 + ‖f (x - y)‖ ^ 2) := mul_le_mul_of_nonneg_left hle1 (hκ_nn y)
            _ = κ k y + κ k y * ‖f (x - y)‖ ^ 2 := by ring
        have hq := hquad B
        have heq_q : (fun y : Pos3 =>
            (B * Real.sqrt (κ k y) - Real.sqrt (κ k y) * ‖f (x - y)‖) ^ 2) =
            fun y => B ^ 2 * κ k y - 2 * B * (κ k y * ‖f (x - y)‖) + κ k y * ‖f (x - y)‖ ^ 2 := by
          ext y
          have hs : Real.sqrt (κ k y) ^ 2 = κ k y := Real.sq_sqrt (hκ_nn y)
          rw [sub_sq, mul_pow, mul_pow, hs]
          calc B ^ 2 * κ k y - 2 * (B * Real.sqrt (κ k y)) * (Real.sqrt (κ k y) * ‖f (x - y)‖) +
                κ k y * ‖f (x - y)‖ ^ 2
              = B ^ 2 * κ k y - 2 * B * (Real.sqrt (κ k y) ^ 2 * ‖f (x - y)‖) +
                κ k y * ‖f (x - y)‖ ^ 2 := by ring
            _ = B ^ 2 * κ k y - 2 * B * (κ k y * ‖f (x - y)‖) + κ k y * ‖f (x - y)‖ ^ 2 := by
                rw [hs]
        have hC_int : Integrable (fun y : Pos3 => κ k y * ‖f (x - y)‖ ^ 2) volume :=
          hi2.congr (Eventually.of_forall fun y => by dsimp only; rw [mul_pow, Real.sq_sqrt (hκ_nn y)])
        have hκ_int : Integrable (κ k) volume := (bump k).integrable_normed (μ := volume)
        have h12 : Integrable (fun y : Pos3 => B ^ 2 * κ k y - 2 * B * (κ k y * ‖f (x - y)‖)) volume :=
          (hκ_int.const_mul (B ^ 2)).sub (hB_int.const_mul (2 * B))
        rw [heq_q, integral_add h12 hC_int, integral_sub (hκ_int.const_mul (B ^ 2))
          (hB_int.const_mul (2 * B)), integral_const_mul, integral_const_mul] at hq
        change 0 ≤ B ^ 2 * A - 2 * B * B + C at hq
        have hA1 : A = 1 := hκ_one
        rw [hA1] at hq ⊢
        linarith
      rw [hκ_one, one_mul] at hcs_sq
      exact le_trans (pow_le_pow_left₀ (norm_nonneg _) hnorm 2) hcs_sq
    have hprod_int : Integrable (fun p : Pos3 × Pos3 => κ k p.2 * ‖f (p.1 - p.2)‖ ^ 2)
        (volume.prod volume) := by
      have hsub_meas : Measurable (fun p : Pos3 × Pos3 => p.1 - p.2) :=
        continuous_fst.sub continuous_snd |>.measurable
      have hqmp : MeasureTheory.QuasiMeasurePreserving (fun p : Pos3 × Pos3 => p.1 - p.2)
          (volume.prod volume) volume :=
        ⟨hsub_meas.aemeasurable,
          Measure.AbsolutelyContinuous.mk fun s hs h0 => by
            let A : Set (Pos3 × Pos3) := (fun p : Pos3 × Pos3 => p.1 - p.2) ⁻¹' s
            have hA : MeasurableSet A := hsub_meas hs
            rw [Measure.map_apply hsub_meas hs, Measure.prod_apply_symm hA]
            have hzero : (fun y : Pos3 => volume ((fun x : Pos3 => (x, y)) ⁻¹' A)) =
                fun _ => 0 := funext fun y => by
              have hpre := (MeasureTheory.measurePreserving_sub_right (volume : Measure Pos3) y).measure_preimage
                hs.nullMeasurableSet
              have hset : (fun x : Pos3 => (x, y)) ⁻¹' A = (fun x : Pos3 => x - y) ⁻¹' s := rfl
              rw [hset, hpre, h0]
            rw [hzero]
            simp⟩
      have hmeas : AEStronglyMeasurable
          (fun p : Pos3 × Pos3 => κ k p.2 * ‖f (p.1 - p.2)‖ ^ 2) (volume.prod volume) :=
        (((bump k).contDiff_normed (μ := volume) (n := 1)).continuous.comp continuous_snd).aestronglyMeasurable.mul
          ((hf.aestronglyMeasurable.comp_quasiMeasurePreserving hqmp).norm.pow 2)
      rw [integrable_prod_iff' hmeas]
      refine ⟨Eventually.of_forall fun y => ((hf.integrable_norm_pow (by norm_num)).comp_sub_right y).const_mul (κ k y), ?_⟩
      have heq_in : (fun y : Pos3 => ∫ x : Pos3, ‖κ k y * ‖f (x - y)‖ ^ 2‖) =
          fun y => κ k y * ∫ x : Pos3, ‖f x‖ ^ 2 := by
        ext y
        refine (integral_congr_ae (Eventually.of_forall fun x =>
          Real.norm_of_nonneg (mul_nonneg ((bump k).nonneg_normed (μ := volume) y)
            (sq_nonneg _)))).trans ?_
        rw [integral_const_mul, integral_sub_right_eq_self (f := fun x => ‖f x‖ ^ 2) y]
      rw [heq_in]
      exact ((bump k).integrable_normed (μ := volume)).mul_const _
    have hdom_int : Integrable (fun x : Pos3 => ∫ y : Pos3, κ k y * ‖f (x - y)‖ ^ 2) volume :=
      hprod_int.integral_prod_left
    have hm_int : Integrable (fun x : Pos3 => ‖mC k f x‖ ^ 2) volume :=
      hdom_int.mono' ((hm_cd k f hf).continuous.norm.pow 2).aestronglyMeasurable
        (Eventually.of_forall fun x => by
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          exact hpt x)
    have hle : (∫ x : Pos3, ‖mC k f x‖ ^ 2) ≤ ∫ x : Pos3, ‖f x‖ ^ 2 := by
      calc (∫ x : Pos3, ‖mC k f x‖ ^ 2)
          ≤ ∫ x : Pos3, ∫ y : Pos3, κ k y * ‖f (x - y)‖ ^ 2 :=
            integral_mono hm_int hdom_int hpt
        _ = ∫ y : Pos3, ∫ x : Pos3, κ k y * ‖f (x - y)‖ ^ 2 :=
            integral_integral_swap hprod_int
        _ = ∫ y : Pos3, κ k y * ∫ x : Pos3, ‖f x‖ ^ 2 := by
            refine integral_congr_ae (Eventually.of_forall fun y => ?_)
            dsimp only
            rw [integral_const_mul]
            congr 1
            exact integral_sub_right_eq_self (fun x => ‖f x‖ ^ 2) y
        _ = (∫ y : Pos3, κ k y) * ∫ x : Pos3, ‖f x‖ ^ 2 := integral_mul_const _ _
        _ = ∫ x : Pos3, ‖f x‖ ^ 2 := by rw [(bump k).integral_normed, one_mul]
    exact ⟨(memLp_two_iff_integrable_sq_norm (hm_cd k f hf).continuous.aestronglyMeasurable).mpr hm_int,
      hle⟩
  have hm_ae : ∀ f, MemLp f 2 volume →
      ∀ᵐ x : Pos3 ∂volume, Tendsto (fun k => mC k f x) atTop (𝓝 (f x)) := fun f hf => by
    have hrt : Tendsto (fun k => (bump k).rOut) atTop (𝓝 0) := by
      have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 2
      simpa only [bump, mul_one_div, mul_zero] using h
    have hre := ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable
      (φ := bump) (K := 2) hrt (Eventually.of_forall fun k => by
        simp [bump, div_eq_mul_inv])
      ((Complex.reCLM.comp_memLp' hf).locallyIntegrable (by norm_num))
    have him := ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable
      (φ := bump) (K := 2) hrt (Eventually.of_forall fun k => by
        simp [bump, div_eq_mul_inv])
      ((Complex.imCLM.comp_memLp' hf).locallyIntegrable (by norm_num))
    filter_upwards [hre, him] with x hr hi
    have hcomb := (Complex.continuous_ofReal.tendsto _ |>.comp hr).add
      ((Complex.continuous_ofReal.tendsto _ |>.comp hi).mul_const Complex.I)
    simp only [Function.comp_apply, Complex.reCLM_apply, Complex.imCLM_apply] at hcomb
    have htarget : ((f x).re : ℂ) + ((f x).im : ℂ) * Complex.I = f x := Complex.re_add_im (f x)
    rw [htarget] at hcomb
    refine hcomb.congr fun k => ?_
    have hloc := hf.locallyIntegrable (by norm_num)
    have h1 : ((MeasureTheory.convolution (κ k) (fun y => (f y).re)
        (ContinuousLinearMap.lsmul ℝ ℝ) volume x : ℝ) : ℂ) =
        (Complex.reCLM (mC k f x) : ℂ) := by
      have := Complex.reCLM.integral_comp_comm
        ((hκ_cs k).convolutionExists_left (ContinuousLinearMap.mul ℝ ℂ)
          (hκ_cd k).continuous hloc x)
      simp [MeasureTheory.convolution_def, mC] at this ⊢
      exact this
    have h2 : ((MeasureTheory.convolution (κ k) (fun y => (f y).im)
        (ContinuousLinearMap.lsmul ℝ ℝ) volume x : ℝ) : ℂ) =
        (Complex.imCLM (mC k f x) : ℂ) := by
      have := Complex.imCLM.integral_comp_comm
        ((hκ_cs k).convolutionExists_left (ContinuousLinearMap.mul ℝ ℂ)
          (hκ_cd k).continuous hloc x)
      simp [MeasureTheory.convolution_def, mC] at this ⊢
      exact this
    change ((MeasureTheory.convolution (κ k) (fun y => (f y).re)
        (ContinuousLinearMap.lsmul ℝ ℝ) volume x : ℝ) : ℂ) +
      ((MeasureTheory.convolution (κ k) (fun y => (f y).im)
        (ContinuousLinearMap.lsmul ℝ ℝ) volume x : ℝ) : ℂ) * Complex.I = mC k f x
    rw [h1, h2]
    exact Complex.re_add_im (mC k f x)
  have hnorm_tend : ∀ f, MemLp f 2 volume →
      Tendsto (fun k => ∫ x : Pos3, ‖mC k f x‖ ^ 2) atTop (𝓝 (∫ x : Pos3, ‖f x‖ ^ 2)) := by
    intro f hf
    have hliminf : ∫ x : Pos3, ‖f x‖ ^ 2 ≤
        liminf (fun k => ∫ x : Pos3, ‖mC k f x‖ ^ 2) atTop := by
      have hfat := lintegral_liminf_le' (u := (atTop : Filter ℕ)) (μ := (volume : Measure Pos3))
        (f := fun k x => ENNReal.ofReal (‖mC k f x‖ ^ 2)) fun k =>
        (((hm_cd k f hf).continuous.norm.pow 2).measurable.aemeasurable.ennreal_ofReal)
      have hae : (fun x : Pos3 => ENNReal.ofReal (‖f x‖ ^ 2)) =ᵐ[volume]
          fun x => liminf (fun k => ENNReal.ofReal (‖mC k f x‖ ^ 2)) atTop := by
        filter_upwards [hm_ae f hf] with x hx
        exact ((ENNReal.continuous_ofReal.tendsto _).comp (hx.norm.pow 2)).liminf_eq.symm
      have hL : ENNReal.ofReal (∫ x : Pos3, ‖f x‖ ^ 2) =
          ∫⁻ x : Pos3, ENNReal.ofReal (‖f x‖ ^ 2) :=
        ofReal_integral_eq_lintegral_ofReal (hf.integrable_norm_pow (by norm_num))
          (Eventually.of_forall fun _ => sq_nonneg _)
      have hR : ∀ k, ENNReal.ofReal (∫ x : Pos3, ‖mC k f x‖ ^ 2) =
          ∫⁻ x : Pos3, ENNReal.ofReal (‖mC k f x‖ ^ 2) := fun k =>
        ofReal_integral_eq_lintegral_ofReal ((hm_sq_le k f hf).1.integrable_norm_pow (by norm_num))
          (Eventually.of_forall fun _ => sq_nonneg _)
      have hchain : ENNReal.ofReal (∫ x : Pos3, ‖f x‖ ^ 2) ≤
          liminf (fun k => ENNReal.ofReal (∫ x : Pos3, ‖mC k f x‖ ^ 2)) atTop := by
        rw [hL, lintegral_congr_ae hae]
        exact hfat.trans_eq (by simp_rw [← hR])
      have hcb : IsCoboundedUnder (· ≥ ·) atTop (fun k => ∫ x : Pos3, ‖mC k f x‖ ^ 2) :=
        isCoboundedUnder_ge_of_le atTop fun k => (hm_sq_le k f hf).2
      refine le_of_forall_lt_imp_le_of_dense fun c hc => ?_
      by_cases hc0 : c < 0
      · exact le_liminf_of_le hcb (Eventually.of_forall fun k =>
          hc0.le.trans (integral_nonneg fun _ => sq_nonneg _))
      · have hlt_e : ENNReal.ofReal c <
            liminf (fun k => ENNReal.ofReal (∫ x : Pos3, ‖mC k f x‖ ^ 2)) atTop :=
          lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt (not_lt.mp hc0) hc)).mpr hc)
            hchain
        refine le_liminf_of_le hcb ?_
        filter_upwards [eventually_lt_of_lt_liminf hlt_e] with k hk
        exact ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg (not_lt.mp hc0)).mp hk).le
    have hlimsup : limsup (fun k => ∫ x : Pos3, ‖mC k f x‖ ^ 2) atTop ≤
        ∫ x : Pos3, ‖f x‖ ^ 2 :=
      limsup_le_of_le (isCoboundedUnder_le_of_le atTop fun k => integral_nonneg fun _ => sq_nonneg _)
        (Eventually.of_forall fun k => (hm_sq_le k f hf).2)
    exact tendsto_of_le_liminf_of_limsup_le hliminf hlimsup
      (isBoundedUnder_of ⟨∫ x : Pos3, ‖f x‖ ^ 2, fun k => (hm_sq_le k f hf).2⟩)
      (isBoundedUnder_of ⟨0, fun k => integral_nonneg fun _ => sq_nonneg _⟩)
  have hstep_eps : ∀ ε : ℝ, 0 < ε →
      -(1 / 2 : ℝ) * (∫ x : Pos3, ‖u x‖ ^ 2) ≤
      (1 / 2 : ℝ) * (∑ a : Fin 3, ∫ x : Pos3, ‖v a x‖ ^ 2) -
      (1 / 2 : ℝ) * (∫ x : Pos3,
        ((2 * ‖x‖ ^ 2 + 3 * ε ^ 2) / (Real.sqrt (‖x‖ ^ 2 + ε ^ 2)) ^ 3) * ‖u x‖ ^ 2) := by
    intro ε hε
    let gε : Pos3 → ℝ := fun x => (2 * ‖x‖ ^ 2 + 3 * ε ^ 2) / (Real.sqrt (‖x‖ ^ 2 + ε ^ 2)) ^ 3
    have hstep_k : ∀ k, -(1 / 2 : ℝ) * (∫ x : Pos3, ‖mC k u x‖ ^ 2) ≤
        (1 / 2 : ℝ) * (∑ a : Fin 3, ∫ x : Pos3, ‖mC k (v a) x‖ ^ 2) -
        (1 / 2 : ℝ) * (∫ x : Pos3, gε x * ‖mC k u x‖ ^ 2) := fun k => by
      have h := smooth_L2_reg_lower hε (mC k u) (hm_cd k u hu) (hm_sq_le k u hu).1
        (fun a => by simpa [hm_fderiv k a] using (hm_sq_le k (v a) (hv a)).1)
      simpa [hm_fderiv k] using h
    have hgu_int : Integrable (fun x : Pos3 => gε x * ‖u x‖ ^ 2) volume :=
      ((hu.integrable_norm_pow (by norm_num)).const_mul (3 / ε)).mono'
        ((gε_cont hε).aestronglyMeasurable.mul (hu.aestronglyMeasurable.norm.pow 2))
        (Eventually.of_forall fun x => by
          rw [Real.norm_of_nonneg (mul_nonneg (gε_bdd hε x).1 (sq_nonneg _))]
          exact mul_le_mul_of_nonneg_right (gε_bdd hε x).2 (sq_nonneg _))
    have hreord : ∀ k, ∫ x : Pos3, gε x * ‖mC k u x‖ ^ 2 ≤
        (∑ a : Fin 3, ∫ x : Pos3, ‖mC k (v a) x‖ ^ 2) + ∫ x : Pos3, ‖mC k u x‖ ^ 2 :=
      fun k => by linarith [hstep_k k]
    have hR_sum : Tendsto (fun k => ∑ a : Fin 3, ∫ x : Pos3, ‖mC k (v a) x‖ ^ 2) atTop
        (𝓝 (∑ a : Fin 3, ∫ x : Pos3, ‖v a x‖ ^ 2)) := by
      simp only [Fin.sum_univ_three]
      exact ((hnorm_tend (v 0) (hv 0)).add (hnorm_tend (v 1) (hv 1))).add (hnorm_tend (v 2) (hv 2))
    have hR := hR_sum.add (hnorm_tend u hu)
    have hR_nn : 0 ≤ (∑ a : Fin 3, ∫ x : Pos3, ‖v a x‖ ^ 2) + ∫ x : Pos3, ‖u x‖ ^ 2 :=
      add_nonneg (Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _)
        (integral_nonneg fun _ => sq_nonneg _)
    have hfat_e : ENNReal.ofReal (∫ x : Pos3, gε x * ‖u x‖ ^ 2) ≤
        liminf (fun k => ENNReal.ofReal (∫ x : Pos3, gε x * ‖mC k u x‖ ^ 2)) atTop := by
      have hae : (fun x : Pos3 => ENNReal.ofReal (gε x * ‖u x‖ ^ 2)) =ᵐ[volume]
          fun x => liminf (fun k => ENNReal.ofReal (gε x * ‖mC k u x‖ ^ 2)) atTop := by
        filter_upwards [hm_ae u hu] with x hx
        exact ((ENNReal.continuous_ofReal.tendsto _).comp
          ((hx.norm.pow 2).const_mul (gε x))).liminf_eq.symm
      have hfat := lintegral_liminf_le' (u := (atTop : Filter ℕ)) (μ := (volume : Measure Pos3))
        (f := fun k x => ENNReal.ofReal (gε x * ‖mC k u x‖ ^ 2)) fun k =>
        (((gε_cont hε).mul ((hm_cd k u hu).continuous.norm.pow 2)).measurable.aemeasurable.ennreal_ofReal)
      rw [ofReal_integral_eq_lintegral_ofReal hgu_int
        (Eventually.of_forall fun x => mul_nonneg (gε_bdd hε x).1 (sq_nonneg _)),
        lintegral_congr_ae hae]
      refine le_trans hfat (liminf_le_liminf (Eventually.of_forall fun k => ?_))
      exact (ofReal_integral_eq_lintegral_ofReal
        ((((hm_sq_le k u hu).1.integrable_norm_pow (by norm_num)).const_mul (3 / ε)).mono'
          ((gε_cont hε).aestronglyMeasurable.mul
            ((hm_cd k u hu).continuous.norm.pow 2).aestronglyMeasurable)
          (Eventually.of_forall fun x => by
            change ‖gε x * ‖mC k u x‖ ^ 2‖ ≤ (3 / ε) * ‖mC k u x‖ ^ 2
            rw [Real.norm_of_nonneg (mul_nonneg (gε_bdd hε x).1 (sq_nonneg _))]
            exact mul_le_mul_of_nonneg_right (gε_bdd hε x).2 (sq_nonneg _)))
        (Eventually.of_forall fun x => mul_nonneg (gε_bdd hε x).1 (sq_nonneg _))).ge
    have hmul_e : ENNReal.ofReal (∫ x : Pos3, gε x * ‖u x‖ ^ 2) ≤
        ENNReal.ofReal ((∑ a : Fin 3, ∫ x : Pos3, ‖v a x‖ ^ 2) + ∫ x : Pos3, ‖u x‖ ^ 2) := by
      have hR_e := (ENNReal.continuous_ofReal.tendsto _).comp hR
      calc ENNReal.ofReal (∫ x : Pos3, gε x * ‖u x‖ ^ 2)
          ≤ liminf (fun k => ENNReal.ofReal (∫ x : Pos3, gε x * ‖mC k u x‖ ^ 2)) atTop := hfat_e
        _ ≤ liminf (fun k => ENNReal.ofReal ((∑ a : Fin 3, ∫ x : Pos3, ‖mC k (v a) x‖ ^ 2) +
              ∫ x : Pos3, ‖mC k u x‖ ^ 2)) atTop :=
            liminf_le_liminf (Eventually.of_forall fun k => ENNReal.ofReal_le_ofReal (hreord k))
        _ = ENNReal.ofReal ((∑ a : Fin 3, ∫ x : Pos3, ‖v a x‖ ^ 2) + ∫ x : Pos3, ‖u x‖ ^ 2) :=
            hR_e.liminf_eq
    linarith [(ENNReal.ofReal_le_ofReal_iff hR_nn).mp hmul_e]
  have hpot_tend : Tendsto (fun n : ℕ => ∫ x : Pos3,
      ((2 * ‖x‖ ^ 2 + 3 * (1 / ((n : ℝ) + 1)) ^ 2) /
        (Real.sqrt (‖x‖ ^ 2 + (1 / ((n : ℝ) + 1)) ^ 2)) ^ 3) * ‖u x‖ ^ 2)
      atTop (𝓝 (2 * ∫ x : Pos3, ‖x‖⁻¹ * ‖u x‖ ^ 2)) := by
    have hres : Tendsto (fun n : ℕ => ∫ x : Pos3,
        ((2 * ‖x‖ ^ 2 + 3 * (1 / ((n : ℝ) + 1)) ^ 2) /
          (Real.sqrt (‖x‖ ^ 2 + (1 / ((n : ℝ) + 1)) ^ 2)) ^ 3) * ‖u x‖ ^ 2)
        atTop (𝓝 (∫ x : Pos3, 2 * (‖x‖⁻¹ * ‖u x‖ ^ 2))) :=
      tendsto_integral_of_dominated_convergence (μ := volume)
        (F := fun (n : ℕ) (x : Pos3) =>
          ((2 * ‖x‖ ^ 2 + 3 * (1 / ((n : ℝ) + 1)) ^ 2) /
            (Real.sqrt (‖x‖ ^ 2 + (1 / ((n : ℝ) + 1)) ^ 2)) ^ 3) * ‖u x‖ ^ 2)
        (f := fun x : Pos3 => 2 * (‖x‖⁻¹ * ‖u x‖ ^ 2))
        (fun x : Pos3 => 2 * (‖x‖⁻¹ * ‖u x‖ ^ 2))
        (fun n =>
          ((gε_cont (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1))).aestronglyMeasurable.mul
            (hu.aestronglyMeasurable.norm.pow 2)))
        (hpot.const_mul 2)
        (fun n => by
          have hzero : volume ({(0 : Pos3)} : Set Pos3) = 0 := measure_singleton 0
          have hne : ∀ᵐ x : Pos3 ∂volume, x ≠ 0 := by rw [ae_iff]; simpa using hzero
          filter_upwards [hne] with x hx
          have hε : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
          rw [Real.norm_of_nonneg (mul_nonneg (gε_bdd hε x).1 (sq_nonneg _))]
          have hb := reg_div_bound ‖x‖ (1 / ((n : ℝ) + 1)) (norm_pos_iff.mpr hx) hε
          calc ((2 * ‖x‖ ^ 2 + 3 * (1 / ((n : ℝ) + 1)) ^ 2) /
                (Real.sqrt (‖x‖ ^ 2 + (1 / ((n : ℝ) + 1)) ^ 2)) ^ 3) * ‖u x‖ ^ 2
              ≤ (2 / ‖x‖) * ‖u x‖ ^ 2 := mul_le_mul_of_nonneg_right hb (sq_nonneg _)
            _ = 2 * (‖x‖⁻¹ * ‖u x‖ ^ 2) := by ring)
        (by
          have hzero : volume ({(0 : Pos3)} : Set Pos3) = 0 := measure_singleton 0
          have hne : ∀ᵐ x : Pos3 ∂volume, x ≠ 0 := by rw [ae_iff]; simpa using hzero
          filter_upwards [hne] with x hx
          have hε0 : Tendsto (fun n : ℕ => (1 / ((n : ℝ) + 1) : ℝ)) atTop (𝓝 0) :=
            tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
          have hnum : Tendsto (fun n : ℕ => 2 * ‖x‖ ^ 2 + 3 * (1 / ((n : ℝ) + 1)) ^ 2)
              atTop (𝓝 (2 * ‖x‖ ^ 2)) := by
            simpa using (tendsto_const_nhds (x := 2 * ‖x‖ ^ 2)).add ((hε0.pow 2).const_mul 3)
          have hden : Tendsto (fun n : ℕ => (Real.sqrt (‖x‖ ^ 2 + (1 / ((n : ℝ) + 1)) ^ 2)) ^ 3)
              atTop (𝓝 (‖x‖ ^ 3)) := by
            have hs := (Real.continuous_sqrt.tendsto (‖x‖ ^ 2)).comp
              (by simpa using (tendsto_const_nhds (x := ‖x‖ ^ 2)).add (hε0.pow 2))
            simpa [Real.sqrt_sq (norm_nonneg x)] using hs.pow 3
          have hdiv := hnum.div hden (pow_ne_zero 3 (norm_ne_zero_iff.mpr hx))
          have heq : 2 * ‖x‖ ^ 2 / ‖x‖ ^ 3 * ‖u x‖ ^ 2 = 2 * (‖x‖⁻¹ * ‖u x‖ ^ 2) := by
            field_simp [norm_ne_zero_iff.mpr hx]
          have hfin := hdiv.mul_const (‖u x‖ ^ 2)
          rw [heq] at hfin
          simpa only [Pi.div_apply, one_div, inv_pow] using hfin)
    simpa [integral_const_mul] using hres
  have hfinal : (1 / 2 : ℝ) * (2 * ∫ x : Pos3, ‖x‖⁻¹ * ‖u x‖ ^ 2) ≤
      (1 / 2 : ℝ) * (∑ a : Fin 3, ∫ x : Pos3, ‖v a x‖ ^ 2) +
      (1 / 2 : ℝ) * (∫ x : Pos3, ‖u x‖ ^ 2) :=
    le_of_tendsto (hpot_tend.const_mul (1 / 2 : ℝ))
      (Eventually.of_forall fun n => by
        have hpos_n : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        linarith [hstep_eps (1 / ((n : ℝ) + 1)) hpos_n])
  linarith

theorem hydrogen1s_isNormalizedGroundState :
    OAI.NeutralAtom.IsNormalizedGroundState 1 hydrogen1s := by
  refine ⟨hydrogen1sGrad, h1s_formDomain, h1s_normSquared, fun χ h hfd hnorm => ?_⟩
  rw [h1s_energy]
  have hspin : ∀ σ : OAI.NeutralAtom.Spins 1,
      -(1 / 2 : ℝ) * (∫ x : OAI.NeutralAtom.Configuration 1, ‖χ σ x‖ ^ 2) ≤
      (1 / 2 : ℝ) * (∑ a : Fin 3, ∫ x : OAI.NeutralAtom.Configuration 1, ‖h σ 0 a x‖ ^ 2) -
      (∫ x : OAI.NeutralAtom.Configuration 1, ‖x 0‖⁻¹ * ‖χ σ x‖ ^ 2) := by
    intro σ
    let u : Pos3 → ℂ := fun x => χ σ (pos3EquivCfg1 x)
    let v : Fin 3 → Pos3 → ℂ := fun a x => h σ 0 a (pos3EquivCfg1 x)
    have hu : MemLp u 2 volume :=
      (hfd.2.2.1 σ).comp_measurePreserving pos3EquivCfg1_mp
    have hv : ∀ a, MemLp (v a) 2 volume := fun a =>
      (hfd.2.2.2.1 σ 0 a).comp_measurePreserving pos3EquivCfg1_mp
    have hw : ∀ a (φ : Pos3 → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ →
        (∫ x : Pos3, (fderiv ℝ φ x (EuclideanSpace.single a 1) : ℂ) * u x) =
        -(∫ x : Pos3, (φ x : ℂ) * v a x) := by
      intro a φ hφ hφC
      let φc : OAI.NeutralAtom.Configuration 1 → ℝ := fun c => φ (pos3EquivCfg1.symm c)
      have hφc : ContDiff ℝ ∞ φc := hφ.comp pos3EquivCfg1.symm.contDiff
      have hφcC : HasCompactSupport φc := hφC.comp_homeomorph pos3EquivCfg1.symm.toHomeomorph
      have hwg := hfd.2.1 σ 0 a φc hφc hφcC
      have hfd_eq : ∀ x : Pos3,
          fderiv ℝ φc (pos3EquivCfg1 x) (OAI.NeutralAtom.coordinateDirection 0 a) =
          fderiv ℝ φ x (EuclideanSpace.single a 1) := by
        intro x
        have hcomp := (hφ.contDiffAt.differentiableAt (by simp)).hasFDerivAt.comp (pos3EquivCfg1 x)
          pos3EquivCfg1.symm.toContinuousLinearMap.hasFDerivAt
        have heq_dir : pos3EquivCfg1.symm.toContinuousLinearMap
            (OAI.NeutralAtom.coordinateDirection 0 a) = EuclideanSpace.single a 1 := by
          ext j; rfl
        have := congrArg (fun L => L (OAI.NeutralAtom.coordinateDirection 0 a)) hcomp.fderiv
        rw [ContinuousLinearMap.comp_apply,
          show pos3EquivCfg1.symm.toContinuousLinearMap (OAI.NeutralAtom.coordinateDirection 0 a) =
            EuclideanSpace.single a 1 from heq_dir] at this
        exact this
      have h1 := pos3MeasCfg1_mp.integral_comp'
        (g := fun c : OAI.NeutralAtom.Configuration 1 =>
          (fderiv ℝ φc c (OAI.NeutralAtom.coordinateDirection 0 a) : ℂ) * χ σ c)
      have h2 := pos3MeasCfg1_mp.integral_comp'
        (g := fun c : OAI.NeutralAtom.Configuration 1 => (φc c : ℂ) * h σ 0 a c)
      rw [← h1, ← h2] at hwg
      have hφc_eq : ∀ x : Pos3, φc (pos3MeasCfg1 x) = φ x := fun x => by
        change φ (pos3EquivCfg1.symm (pos3EquivCfg1 x)) = φ x
        rw [pos3EquivCfg1.symm_apply_apply]
      have hfd_eq' : ∀ x : Pos3,
          fderiv ℝ φc (pos3MeasCfg1 x) (OAI.NeutralAtom.coordinateDirection 0 a) =
          fderiv ℝ φ x (EuclideanSpace.single a 1) := hfd_eq
      simp_rw [hfd_eq', hφc_eq] at hwg
      exact hwg
    have hpot : Integrable (fun x : Pos3 => ‖x‖⁻¹ * ‖u x‖ ^ 2) volume :=
      (pos3MeasCfg1_mp.integrable_comp_emb
        (g := fun c : OAI.NeutralAtom.Configuration 1 => ‖c 0‖⁻¹ * ‖χ σ c‖ ^ 2)
        pos3MeasCfg1.measurableEmbedding).mpr (hfd.2.2.2.2.1 σ 0)
    have hlo := h1s_weak_ground_lower u v hu hv hw hpot
    rw [← pos3MeasCfg1_mp.integral_comp' (g := fun c => ‖χ σ c‖ ^ 2)]
    rw [← pos3MeasCfg1_mp.integral_comp' (g := fun c => ‖c 0‖⁻¹ * ‖χ σ c‖ ^ 2)]
    have hvs : ∀ a : Fin 3,
        (∫ c : OAI.NeutralAtom.Configuration 1, ‖h σ 0 a c‖ ^ 2) =
        ∫ x : Pos3, ‖v a x‖ ^ 2 := fun a =>
      (pos3MeasCfg1_mp.integral_comp' (g := fun c => ‖h σ 0 a c‖ ^ 2)).symm
    simp_rw [hvs]
    exact hlo
  have hsum := Finset.sum_le_sum fun σ (_ : σ ∈ Finset.univ) => hspin σ
  unfold OAI.NeutralAtom.normSquared at hnorm
  rw [← Finset.mul_sum, hnorm, mul_one, Finset.sum_sub_distrib, ← Finset.mul_sum] at hsum
  unfold OAI.NeutralAtom.energy
  simp only [Fin.sum_univ_one]
  have hpot_eq : ∀ σ : OAI.NeutralAtom.Spins 1,
      (∫ x : OAI.NeutralAtom.Configuration 1,
        OAI.NeutralAtom.coulombPotential 1 x * ‖χ σ x‖ ^ 2) =
      -(∫ x : OAI.NeutralAtom.Configuration 1, ‖x 0‖⁻¹ * ‖χ σ x‖ ^ 2) := fun σ => by
    have : (fun x : OAI.NeutralAtom.Configuration 1 =>
        OAI.NeutralAtom.coulombPotential 1 x * ‖χ σ x‖ ^ 2) =
        fun x => -(‖x 0‖⁻¹ * ‖χ σ x‖ ^ 2) := by
      ext x
      have hempty : Finset.filter (fun j : Fin 1 => (0 : Fin 1) < j) {0} = ∅ := by decide
      simp [OAI.NeutralAtom.coulombPotential, hempty]
    rw [this, integral_neg]
  simp_rw [hpot_eq, Finset.sum_neg_distrib]
  linarith

register_nontrivial_witness
  OAI.NeutralAtom.Wavefunction
  PhysProof.Validation.Shards.Wave2B.hydrogen1s
  PhysProof.Validation.Shards.Wave2B.hydrogen1s_nonzero
  "normalized spin-up hydrogen 1s wavefunction pi^(-1/2) exp(-||x||)"

register_nontrivial_witness
  OAI.NeutralAtom.IsNormalizedGroundState
  PhysProof.Validation.Shards.Wave2B.hydrogen1s_isNormalizedGroundState
  PhysProof.Validation.Shards.Wave2B.hydrogen1s_nonzero
  "hydrogen 1s exact Z=1 ground state attaining energy -1/2"

end

end PremiseWitnesses

assert_sorry_thm_carriers_confined to
assert_headline_premises_witnessed

#lint only vacuousDecl sorryInDef barePropField impossibleInstance synTaut checkUnivs universeBumpWitness tierZeroHygiene in PhysProof
#lint only unusedPhysicsHyp in PhysProof

/--
info: 2 headlines probed: 0 refutable, 0 bumped-universe, 2/2 project premise heads witnessed
-/
#guard_msgs (whitespace := lax) in
#probe_headline_premises

end PhysProof.Validation.Shards.Wave2B
