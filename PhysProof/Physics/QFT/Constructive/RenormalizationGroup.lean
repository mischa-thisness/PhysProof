import PhysProof.Physics.QFT.Constructive.ContinuumLimit
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Util.AssertNoSorry
import PhysProof.Util.AssertPureKernel

/-! Renormalization Group — Block-spin RG transformation and asymptotic freedom — controlling the continuum limit a → 0. -/

noncomputable section

open Filter Topology

namespace PhysProof.Constructive

structure BlockSpinTransformation (d : ℕ) where
  blockFactor : ℕ
  blockFactor_pos : 0 < blockFactor
  effectiveCoupling : ℝ → ℝ
  effectiveCoupling_pos : ∀ g, 0 < g → 0 < effectiveCoupling g

structure RGStep (d : ℕ) where
  blocking : BlockSpinTransformation d
  coupling_in : ℝ
  coupling_out : ℝ
  flow : coupling_out = blocking.effectiveCoupling coupling_in

def betaCoefficient_SUN (N : ℕ) : ℝ :=
  11 * N / (48 * Real.pi ^ 2)

theorem betaCoefficient_SUN_pos (N : ℕ) (hN : 1 ≤ N) :
    0 < betaCoefficient_SUN N := by
  unfold betaCoefficient_SUN
  apply div_pos
  · exact mul_pos (by positivity) (Nat.cast_pos.mpr hN)
  · apply mul_pos (by positivity) (pow_pos Real.pi_pos 2)

theorem asymptotic_freedom_SUN (N : ℕ) (hN : 2 ≤ N) :
    ∃ (rg : RGFlow),
      AsymptoticFreedom rg ∧
      rg.betaFunction = fun g => -(betaCoefficient_SUN N) * g ^ 3 := by
  set β₀ := betaCoefficient_SUN N with hβ₀_def
  have hβ₀ : 0 < β₀ := betaCoefficient_SUN_pos N (Nat.one_le_iff_ne_zero.mpr (by omega))
  set coupling : ℝ → ℝ := fun a =>
    if 0 < a ∧ a < 1 then 1 / Real.sqrt (2 * β₀ * Real.log (a⁻¹)) else 1 with hcoupling_def
  have coupling_pos : ∀ a, 0 < a → 0 < coupling a := by
    intro a ha
    simp only [hcoupling_def]
    split_ifs with h
    ·
      apply div_pos one_pos
      apply Real.sqrt_pos_of_pos
      apply mul_pos (mul_pos (by positivity) hβ₀)
      rw [Real.log_pos_iff (by positivity)]
      exact one_lt_inv_iff₀.mpr ⟨ha, h.2⟩
    ·
      exact one_pos
  refine ⟨⟨coupling, coupling_pos, fun g => -β₀ * g ^ 3⟩, ?_, rfl⟩
  change Filter.Tendsto coupling (nhdsWithin 0 (Set.Ioi 0)) (nhds 0)
  have hev : coupling =ᶠ[nhdsWithin 0 (Set.Ioi 0)]
      (fun a => 1 / Real.sqrt (2 * β₀ * Real.log (a⁻¹))) := by
    apply Filter.eventually_iff_exists_mem.mpr
    refine ⟨Set.Ioi 0 ∩ Set.Iio 1, ?_, ?_⟩
    · apply Filter.inter_mem self_mem_nhdsWithin
      exact nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1))
    · intro a ha
      have ha_pos : 0 < a := ha.1
      have ha_lt : a < 1 := ha.2
      simp only [hcoupling_def, if_pos (And.intro ha_pos ha_lt)]
  apply (Filter.tendsto_congr' hev).mpr
  have h_inv_atTop : Filter.Tendsto (fun a : ℝ => a⁻¹) (nhdsWithin 0 (Set.Ioi 0)) atTop :=
    tendsto_inv_nhdsGT_zero
  have h_log_atTop : Filter.Tendsto (fun a : ℝ => Real.log (a⁻¹))
      (nhdsWithin 0 (Set.Ioi 0)) atTop :=
    Real.tendsto_log_atTop.comp h_inv_atTop
  have h_mul_atTop : Filter.Tendsto (fun a : ℝ => 2 * β₀ * Real.log (a⁻¹))
      (nhdsWithin 0 (Set.Ioi 0)) atTop :=
    Filter.Tendsto.const_mul_atTop (mul_pos (by positivity) hβ₀) h_log_atTop
  have h_sqrt_atTop : Filter.Tendsto (fun a : ℝ => Real.sqrt (2 * β₀ * Real.log (a⁻¹)))
      (nhdsWithin 0 (Set.Ioi 0)) atTop :=
    Real.tendsto_sqrt_atTop.comp h_mul_atTop
  have h_tendsto : Filter.Tendsto (fun a : ℝ => (Real.sqrt (2 * β₀ * Real.log (a⁻¹)))⁻¹)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
    h_sqrt_atTop.inv_tendsto_atTop
  exact h_tendsto.congr (fun a => by simp [one_div])

opaque BalabanPolymerRepresentation (d N : ℕ) : Prop

opaque BalabanOscillationBound (d N : ℕ) : Prop

opaque BalabanLargeFieldSuppression (d N : ℕ) : Prop

structure BalabanStructuralPackage (d N : ℕ) where
  polymer_convergence : BalabanPolymerRepresentation d N
  oscillation_bound : BalabanOscillationBound d N
  large_field_suppression : BalabanLargeFieldSuppression d N

theorem uv_stability (N : ℕ) (_hN : 2 ≤ N)
    (_bsp : BalabanStructuralPackage 4 N) :
    ∃ (g₀ : ℝ), 0 < g₀ ∧
      ∀ (g : ℝ), 0 < g → g < g₀ →
        ∃ (rg_steps : ℕ → RGStep 4),
          (rg_steps 0).coupling_in = g ∧
          (∀ k, (rg_steps (k + 1)).coupling_in = (rg_steps k).coupling_out) ∧
          ∀ k, (rg_steps k).coupling_out < (rg_steps k).coupling_in := by
  sorry

structure CouplingRecursion where
  N : ℕ
  hN : 2 ≤ N
  b₀ : ℝ
  hb₀ : b₀ = betaCoefficient_SUN N
  C_sf : ℝ
  hC_sf : 0 < C_sf
  C_lf : ℝ
  hC_lf : 0 < C_lf
  p₀ : ℝ → ℝ
  hp₀_pos : ∀ g, 0 < g → 0 < p₀ g
  g : ℕ → ℝ
  hg_pos : ∀ k, 0 < g k
  r : ℕ → ℝ
  recursion : ∀ k, (g (k + 1))⁻¹ ^ 2 = (g k)⁻¹ ^ 2 + b₀ + r k
  remainder_bound : ∀ k, |r k| ≤ C_sf * (g k) ^ 2 + C_lf * Real.exp (-p₀ (g k))

noncomputable def oneLoopCouplingRecursion (N : ℕ) (hN : 2 ≤ N) (g : ℝ) (hg : 0 < g) :
    CouplingRecursion where
  N := N
  hN := hN
  b₀ := betaCoefficient_SUN N
  hb₀ := rfl
  C_sf := 1
  hC_sf := one_pos
  C_lf := 1
  hC_lf := one_pos
  p₀ := fun _ => 1
  hp₀_pos := fun _ _ => one_pos
  g := fun k => (Real.sqrt (g⁻¹ ^ 2 + k * betaCoefficient_SUN N))⁻¹
  hg_pos := fun k => by
    have hb : 0 < betaCoefficient_SUN N := betaCoefficient_SUN_pos N (by omega)
    have h1 : (0 : ℝ) < g⁻¹ ^ 2 + k * betaCoefficient_SUN N := by positivity
    exact inv_pos.mpr (Real.sqrt_pos.mpr h1)
  r := fun _ => 0
  recursion := fun k => by
    have hb : 0 < betaCoefficient_SUN N := betaCoefficient_SUN_pos N (by omega)
    have h0 : (0 : ℝ) ≤ g⁻¹ ^ 2 + k * betaCoefficient_SUN N := by positivity
    have h1 : (0 : ℝ) ≤ g⁻¹ ^ 2 + ((k + 1 : ℕ) : ℝ) * betaCoefficient_SUN N := by
      positivity
    rw [inv_inv, inv_inv, Real.sq_sqrt h0, Real.sq_sqrt h1]
    push_cast
    ring
  remainder_bound := fun k => by
    have hb : 0 < betaCoefficient_SUN N := betaCoefficient_SUN_pos N (by omega)
    have h1 : (0 : ℝ) < g⁻¹ ^ 2 + k * betaCoefficient_SUN N := by positivity
    have hgk : 0 < (Real.sqrt (g⁻¹ ^ 2 + k * betaCoefficient_SUN N))⁻¹ :=
      inv_pos.mpr (Real.sqrt_pos.mpr h1)
    have hexp : 0 < Real.exp (-1 : ℝ) := Real.exp_pos _
    rw [abs_zero]
    nlinarith [sq_nonneg (Real.sqrt (g⁻¹ ^ 2 + k * betaCoefficient_SUN N))⁻¹]

theorem couplingRecursion_nonempty : Nonempty CouplingRecursion :=
  ⟨oneLoopCouplingRecursion 2 le_rfl 1 one_pos⟩

assert_no_sorry couplingRecursion_nonempty
assert_pure_kernel couplingRecursion_nonempty

example : (oneLoopCouplingRecursion 2 le_rfl 1 one_pos).g 0 = 1 := by
  simp only [oneLoopCouplingRecursion, Nat.cast_zero, zero_mul, add_zero, inv_one, one_pow,
    Real.sqrt_one]

theorem couplingRecursion_invSq_growth_linear (rec : CouplingRecursion) (M : ℝ)
    (hM : ∀ k, rec.b₀ + rec.r k ≤ M) :
    ∀ k, (rec.g k)⁻¹ ^ 2 ≤ (rec.g 0)⁻¹ ^ 2 + k * M := by
  intro k
  induction k with
  | zero => simp
  | succ n ih =>
    have hstep := rec.recursion n
    have hb := hM n
    push_cast
    rw [hstep]
    linarith

theorem couplingRecursion_increment_uniform_bound (rec : CouplingRecursion) (γ₀ : ℝ)
    (hγ₀ : 0 < γ₀) (hbound : ∀ k, rec.g k ≤ γ₀) :
    ∀ k, rec.b₀ + rec.r k ≤ rec.b₀ + rec.C_sf * γ₀ ^ 2 + rec.C_lf := by
  intro k
  have hrem := rec.remainder_bound k
  have hr_le : rec.r k ≤ rec.C_sf * (rec.g k) ^ 2 + rec.C_lf * Real.exp (-rec.p₀ (rec.g k)) :=
    (abs_le.mp hrem).2
  have hgk : 0 < rec.g k := rec.hg_pos k
  have hsq : (rec.g k) ^ 2 ≤ γ₀ ^ 2 := by
    have := hbound k
    nlinarith [hgk.le]
  have hexp : Real.exp (-rec.p₀ (rec.g k)) ≤ 1 := by
    have hp := rec.hp₀_pos _ hgk
    exact Real.exp_le_one_iff.mpr (by linarith)
  have hCsf := rec.hC_sf
  have hClf := rec.hC_lf
  nlinarith [hr_le, hsq, hexp, hCsf.le, hClf.le]

theorem coupling_control (rec : CouplingRecursion)
    (γ₀ : ℝ) (hγ₀ : 0 < γ₀)
    (hg₀ : rec.g 0 = γ₀)
    (hsmall : rec.C_sf * γ₀ ^ 2 + rec.C_lf * Real.exp (-rec.p₀ γ₀) < rec.b₀ / 2)
    (hrem_mono : ∀ k, rec.g k ≤ γ₀ →
      rec.C_sf * (rec.g k) ^ 2 + rec.C_lf * Real.exp (-rec.p₀ (rec.g k)) ≤
      rec.C_sf * γ₀ ^ 2 + rec.C_lf * Real.exp (-rec.p₀ γ₀)) :
    ∀ k, (rec.g k)⁻¹ ^ 2 ≥ (rec.g 0)⁻¹ ^ 2 + k * (rec.b₀ / 2) := by
  have hb₀_pos : 0 < rec.b₀ := rec.hb₀ ▸
    betaCoefficient_SUN_pos rec.N (by linarith [rec.hN])
  suffices combined : ∀ k, rec.g k ≤ γ₀ ∧
      (rec.g k)⁻¹ ^ 2 ≥ (rec.g 0)⁻¹ ^ 2 + k * (rec.b₀ / 2) from
    fun k => (combined k).2
  intro k
  induction k with
  | zero =>
    constructor
    · rw [hg₀]
    · simp
  | succ n ih =>
    obtain ⟨hgn_le, hgn_inv⟩ := ih
    have hrem := rec.remainder_bound n
    have hmono := hrem_mono n hgn_le
    have hrem_lt : |rec.r n| < rec.b₀ / 2 := lt_of_le_of_lt (le_trans hrem hmono) hsmall
    have hrec := rec.recursion n
    have hr_ge : rec.r n ≥ -(rec.b₀ / 2) := by
      rw [ge_iff_le, neg_le_iff_add_nonneg]
      linarith [neg_abs_le (rec.r n)]
    have hstep : (rec.g (n + 1))⁻¹ ^ 2 ≥ (rec.g n)⁻¹ ^ 2 + rec.b₀ / 2 := by
      rw [hrec]; linarith
    have hinv_bound : (rec.g (n + 1))⁻¹ ^ 2 ≥
        (rec.g 0)⁻¹ ^ 2 + (↑(n + 1)) * (rec.b₀ / 2) := by
      calc (rec.g (n + 1))⁻¹ ^ 2
          ≥ (rec.g n)⁻¹ ^ 2 + rec.b₀ / 2 := hstep
        _ ≥ ((rec.g 0)⁻¹ ^ 2 + ↑n * (rec.b₀ / 2)) + rec.b₀ / 2 := by linarith
        _ = (rec.g 0)⁻¹ ^ 2 + (↑n + 1) * (rec.b₀ / 2) := by ring
        _ = (rec.g 0)⁻¹ ^ 2 + (↑(n + 1)) * (rec.b₀ / 2) := by
            push_cast; ring
    have hgn1_le : rec.g (n + 1) ≤ γ₀ := by
      have hgn1_pos : (0 : ℝ) < rec.g (n + 1) := rec.hg_pos (n + 1)
      have hinv2_ge : (rec.g (n + 1))⁻¹ ^ 2 ≥ γ₀⁻¹ ^ 2 := by
        have : (rec.g (n + 1))⁻¹ ^ 2 ≥ (rec.g 0)⁻¹ ^ 2 := by
          linarith [mul_nonneg (Nat.cast_nonneg' (n + 1))
            (le_of_lt (half_pos hb₀_pos))]
        rwa [hg₀] at this
      have hinv_ge : (rec.g (n + 1))⁻¹ ≥ γ₀⁻¹ := by
        have h1 : 0 ≤ (rec.g (n + 1))⁻¹ := le_of_lt (inv_pos.mpr hgn1_pos)
        have h2 : 0 ≤ γ₀⁻¹ := le_of_lt (inv_pos.mpr hγ₀)
        nlinarith [sq_nonneg ((rec.g (n + 1))⁻¹ - γ₀⁻¹)]
      exact (inv_le_inv₀ hγ₀ hgn1_pos).mp hinv_ge
    exact ⟨hgn1_le, hinv_bound⟩

theorem coupling_tendsto_zero (rec : CouplingRecursion)
    (γ₀ : ℝ) (hγ₀ : 0 < γ₀)
    (hg₀ : rec.g 0 = γ₀)
    (hsmall : rec.C_sf * γ₀ ^ 2 + rec.C_lf * Real.exp (-rec.p₀ γ₀) < rec.b₀ / 2)
    (hrem_mono : ∀ k, rec.g k ≤ γ₀ →
      rec.C_sf * (rec.g k) ^ 2 + rec.C_lf * Real.exp (-rec.p₀ (rec.g k)) ≤
      rec.C_sf * γ₀ ^ 2 + rec.C_lf * Real.exp (-rec.p₀ γ₀)) :
    Filter.Tendsto rec.g Filter.atTop (nhds 0) := by
  have hb₀_pos : 0 < rec.b₀ := rec.hb₀ ▸
    betaCoefficient_SUN_pos rec.N (by linarith [rec.hN])
  have hcc := coupling_control rec γ₀ hγ₀ hg₀ hsmall hrem_mono
  have hA_top : Filter.Tendsto
      (fun k : ℕ => (rec.g 0)⁻¹ ^ 2 + (k : ℝ) * (rec.b₀ / 2))
      Filter.atTop Filter.atTop := by
    apply Filter.tendsto_atTop_add_const_left Filter.atTop ((rec.g 0)⁻¹ ^ 2)
    exact Filter.Tendsto.atTop_mul_const' (half_pos hb₀_pos) tendsto_natCast_atTop_atTop
  have hinvsq_top : Filter.Tendsto (fun k : ℕ => ((rec.g k) ^ 2)⁻¹)
      Filter.atTop Filter.atTop := by
    refine tendsto_atTop_mono (fun k => ?_) hA_top
    have h := hcc k
    rwa [inv_pow] at h
  have hsq : Filter.Tendsto (fun k : ℕ => (rec.g k) ^ 2) Filter.atTop (nhds 0) := by
    have h := hinvsq_top.inv_tendsto_atTop
    refine Filter.Tendsto.congr (fun k => ?_) h
    simp only [Pi.inv_apply, inv_inv]
  have hsqrt : Filter.Tendsto (fun k : ℕ => Real.sqrt ((rec.g k) ^ 2))
      Filter.atTop (nhds 0) := by
    have hc : Filter.Tendsto (fun k : ℕ => Real.sqrt ((rec.g k) ^ 2))
        Filter.atTop (nhds (Real.sqrt 0)) := (Real.continuous_sqrt.tendsto 0).comp hsq
    rwa [Real.sqrt_zero] at hc
  refine Filter.Tendsto.congr (fun k => ?_) hsqrt
  rw [Real.sqrt_sq_eq_abs, abs_of_nonneg (rec.hg_pos k).le]

assert_no_sorry coupling_tendsto_zero

theorem coupling_rate_explicit (rec : CouplingRecursion)
    (γ₀ : ℝ) (hγ₀ : 0 < γ₀)
    (hg₀ : rec.g 0 = γ₀)
    (hsmall : rec.C_sf * γ₀ ^ 2 + rec.C_lf * Real.exp (-rec.p₀ γ₀) < rec.b₀ / 2)
    (hrem_mono : ∀ k, rec.g k ≤ γ₀ →
      rec.C_sf * (rec.g k) ^ 2 + rec.C_lf * Real.exp (-rec.p₀ (rec.g k)) ≤
      rec.C_sf * γ₀ ^ 2 + rec.C_lf * Real.exp (-rec.p₀ γ₀)) :
    ∀ k : ℕ, 1 ≤ k → rec.g k ≤ Real.sqrt (2 / (rec.b₀ * (k : ℝ))) := by
  have hb₀_pos : 0 < rec.b₀ := rec.hb₀ ▸
    betaCoefficient_SUN_pos rec.N (by linarith [rec.hN])
  have hcc := coupling_control rec γ₀ hγ₀ hg₀ hsmall hrem_mono
  intro k hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hk)
  have hgk_pos : 0 < rec.g k := rec.hg_pos k
  have hgksq_pos : 0 < (rec.g k) ^ 2 := by positivity
  have hg0inv_sq_nonneg : 0 ≤ (rec.g 0)⁻¹ ^ 2 := by positivity
  have hlin : (k : ℝ) * (rec.b₀ / 2) ≤ ((rec.g k) ^ 2)⁻¹ := by
    have h := hcc k
    rw [inv_pow] at h
    linarith
  have hsq_le : (rec.g k) ^ 2 ≤ 2 / (rec.b₀ * (k : ℝ)) := by
    rw [le_div_iff₀ (mul_pos hb₀_pos hk_pos)]
    have hmul := mul_le_mul_of_nonneg_left hlin hgksq_pos.le
    rw [mul_inv_cancel₀ (ne_of_gt hgksq_pos)] at hmul
    nlinarith [hmul]
  calc rec.g k = Real.sqrt ((rec.g k) ^ 2) := (Real.sqrt_sq hgk_pos.le).symm
    _ ≤ Real.sqrt (2 / (rec.b₀ * (k : ℝ))) := Real.sqrt_le_sqrt hsq_le

assert_no_sorry coupling_rate_explicit

open Asymptotics in
theorem coupling_isBigO_inv_sqrt (rec : CouplingRecursion)
    (γ₀ : ℝ) (hγ₀ : 0 < γ₀)
    (hg₀ : rec.g 0 = γ₀)
    (hsmall : rec.C_sf * γ₀ ^ 2 + rec.C_lf * Real.exp (-rec.p₀ γ₀) < rec.b₀ / 2)
    (hrem_mono : ∀ k, rec.g k ≤ γ₀ →
      rec.C_sf * (rec.g k) ^ 2 + rec.C_lf * Real.exp (-rec.p₀ (rec.g k)) ≤
      rec.C_sf * γ₀ ^ 2 + rec.C_lf * Real.exp (-rec.p₀ γ₀)) :
    (fun k : ℕ => rec.g k) =O[Filter.atTop] (fun k : ℕ => (Real.sqrt (k : ℝ))⁻¹) := by
  have hb₀_pos : 0 < rec.b₀ := rec.hb₀ ▸
    betaCoefficient_SUN_pos rec.N (by linarith [rec.hN])
  have hrate := coupling_rate_explicit rec γ₀ hγ₀ hg₀ hsmall hrem_mono
  rw [isBigO_iff]
  refine ⟨Real.sqrt (2 / rec.b₀), ?_⟩
  rw [Filter.eventually_atTop]
  refine ⟨1, fun k hk => ?_⟩
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hk)
  have hgk_nonneg : 0 ≤ rec.g k := (rec.hg_pos k).le
  have hsqrtk_nonneg : 0 ≤ (Real.sqrt (k : ℝ))⁻¹ := by positivity
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hgk_nonneg,
      abs_of_nonneg hsqrtk_nonneg]
  have hident : Real.sqrt (2 / (rec.b₀ * (k : ℝ)))
      = Real.sqrt (2 / rec.b₀) * (Real.sqrt (k : ℝ))⁻¹ := by
    have hscalar : (2 : ℝ) / (rec.b₀ * (k : ℝ)) = 2 / rec.b₀ * (k : ℝ)⁻¹ := by
      simp only [div_eq_mul_inv, mul_inv, mul_assoc]
    rw [hscalar, Real.sqrt_mul (by positivity), Real.sqrt_inv]
  calc rec.g k ≤ Real.sqrt (2 / (rec.b₀ * (k : ℝ))) := hrate k hk
    _ = Real.sqrt (2 / rec.b₀) * (Real.sqrt (k : ℝ))⁻¹ := hident

assert_no_sorry coupling_isBigO_inv_sqrt

def latticeLinks_at_scale (d : ℕ) (vol : ℝ) (k : ℕ) : ℝ :=
  4 * vol ^ (d : ℝ) * (2 : ℝ) ^ ((d : ℤ) * (k : ℤ))

def linkDecayProduct (d : ℕ) (vol : ℝ) (k : ℕ) : ℝ :=
  latticeLinks_at_scale d vol k * (2 : ℝ) ^ (-(d : ℤ) * (k : ℤ))

theorem linkDecayProduct_independent_of_k (d : ℕ) (vol : ℝ) (k : ℕ) :
    linkDecayProduct d vol k = 4 * vol ^ (d : ℝ) := by
  unfold linkDecayProduct latticeLinks_at_scale
  have h2 : (2 : ℝ) ≠ 0 := two_ne_zero
  rw [mul_assoc, mul_assoc, ← zpow_add₀ h2]
  have : (d : ℤ) * (k : ℤ) + -(d : ℤ) * (k : ℤ) = 0 := by ring
  rw [this, zpow_zero, mul_one]

assert_pure_kernel couplingRecursion_invSq_growth_linear
assert_pure_kernel couplingRecursion_increment_uniform_bound

end PhysProof.Constructive

namespace PhysProof.Constructive
assert_no_sorry asymptotic_freedom_SUN
end PhysProof.Constructive
