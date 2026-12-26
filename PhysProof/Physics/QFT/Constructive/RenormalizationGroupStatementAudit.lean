import PhysProof.Physics.QFT.Constructive.RenormalizationGroup
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Util.AssertNoSorry
import PhysProof.Util.AssertPureKernel

/-! Renormalization Group Statement Audit — A decreasing sequence of couplings exists without any gauge theory, so it is not ultraviolet stability. `CouplingRecursion` excludes the halving sequence but admits the plain one-loop one. -/

namespace PhysProof.Constructive

namespace RenormalizationGroupStatementAudit

noncomputable def halvingBlockSpin : BlockSpinTransformation 4 where
  blockFactor := 2
  blockFactor_pos := by norm_num
  effectiveCoupling := fun x => x / 2
  effectiveCoupling_pos := fun _ hx => by positivity

noncomputable def halvingSteps (g : ℝ) : ℕ → RGStep 4 := fun k =>
  { blocking := halvingBlockSpin
    coupling_in := g / 2 ^ k
    coupling_out := g / 2 ^ (k + 1)
    flow := by
      show g / 2 ^ (k + 1) = (g / 2 ^ k) / 2
      rw [pow_succ]
      ring }

@[simp] theorem halvingSteps_coupling_in (g : ℝ) (k : ℕ) :
    (halvingSteps g k).coupling_in = g / 2 ^ k := rfl

@[simp] theorem halvingSteps_coupling_out (g : ℝ) (k : ℕ) :
    (halvingSteps g k).coupling_out = g / 2 ^ (k + 1) := rfl

theorem uv_stability_conclusion_is_gameable :
    ∃ (g₀ : ℝ), 0 < g₀ ∧
      ∀ (g : ℝ), 0 < g → g < g₀ →
        ∃ (rg_steps : ℕ → RGStep 4),
          (rg_steps 0).coupling_in = g ∧
          (∀ k, (rg_steps (k + 1)).coupling_in = (rg_steps k).coupling_out) ∧
          ∀ k, (rg_steps k).coupling_out < (rg_steps k).coupling_in := by
  refine ⟨1, one_pos, fun g hg _ => ⟨halvingSteps g, ?_, fun k => rfl, fun k => ?_⟩⟩
  · simp
  · have hpos : 0 < g / 2 ^ k := by positivity
    calc g / 2 ^ (k + 1) = (g / 2 ^ k) / 2 := by rw [pow_succ]; ring
      _ < g / 2 ^ k := half_lt_self hpos

theorem two_pow_sq (k : ℕ) : ((2 : ℝ) ^ k) ^ 2 = 4 ^ k := by
  rw [← pow_mul, pow_mul']
  norm_num

theorem halvingSteps_invSq (g : ℝ) (_hg : 0 < g) (k : ℕ) :
    ((halvingSteps g k).coupling_in)⁻¹ ^ 2 = 4 ^ k / g ^ 2 := by
  simp only [halvingSteps_coupling_in]
  rw [inv_div, div_pow, two_pow_sq]

theorem no_couplingRecursion_of_halving (g : ℝ) (hg : 0 < g) :
    ¬ ∃ rec : CouplingRecursion, rec.g = fun k => g / 2 ^ k := by
  rintro ⟨rec, hrec⟩
  have hg2 : (0 : ℝ) < g ^ 2 := by positivity
  have hval : ∀ k : ℕ, rec.g k = g / 2 ^ k := fun k => by rw [hrec]
  have hinv : ∀ k : ℕ, (rec.g k)⁻¹ ^ 2 = 4 ^ k / g ^ 2 := by
    intro k
    rw [hval k, inv_div, div_pow, two_pow_sq]
  have hr : ∀ k : ℕ, rec.r k = 3 * (4 ^ k / g ^ 2) - rec.b₀ := by
    intro k
    have hstep := rec.recursion k
    rw [hinv (k + 1), hinv k] at hstep
    have hfour : (4 : ℝ) ^ (k + 1) / g ^ 2 = 4 * (4 ^ k / g ^ 2) := by
      rw [pow_succ]; ring
    rw [hfour] at hstep
    linarith
  have hcap : ∀ k : ℕ, rec.r k ≤ rec.C_sf * g ^ 2 + rec.C_lf := by
    intro k
    have hrem := rec.remainder_bound k
    have hle : rec.r k ≤ rec.C_sf * (rec.g k) ^ 2 + rec.C_lf * Real.exp (-rec.p₀ (rec.g k)) :=
      (abs_le.mp hrem).2
    have hgk : 0 < rec.g k := rec.hg_pos k
    have hgk_le : rec.g k ≤ g := by
      rw [hval k]
      exact div_le_self hg.le (one_le_pow₀ (by norm_num))
    have hsq : (rec.g k) ^ 2 ≤ g ^ 2 := by nlinarith [hgk.le]
    have hexp : Real.exp (-rec.p₀ (rec.g k)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by linarith [rec.hp₀_pos _ hgk])
    nlinarith [hle, hsq, hexp, rec.hC_sf.le, rec.hC_lf.le]
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt
    ((rec.C_sf * g ^ 2 + rec.C_lf + rec.b₀) * g ^ 2 / 3) (by norm_num : (1 : ℝ) < 4)
  have hbound := hcap k
  rw [hr k] at hbound
  have h1 : 3 * ((4 : ℝ) ^ k / g ^ 2) ≤ rec.C_sf * g ^ 2 + rec.C_lf + rec.b₀ := by linarith
  have h1' : 3 * (4 : ℝ) ^ k / g ^ 2 ≤ rec.C_sf * g ^ 2 + rec.C_lf + rec.b₀ := by
    rw [mul_div_assoc]; exact h1
  have h2 : 3 * (4 : ℝ) ^ k ≤ (rec.C_sf * g ^ 2 + rec.C_lf + rec.b₀) * g ^ 2 :=
    (div_le_iff₀ hg2).mp h1'
  linarith

section RateBoundGaming

open Real

noncomputable def oneLoopBlockSpin (b : ℝ) (hb : 0 < b) : BlockSpinTransformation 4 where
  blockFactor := 2
  blockFactor_pos := by norm_num
  effectiveCoupling := fun x => (Real.sqrt (x⁻¹ ^ 2 + b))⁻¹
  effectiveCoupling_pos := fun x hx => by
    have h : 0 < x⁻¹ ^ 2 + b := by positivity
    exact inv_pos.mpr (Real.sqrt_pos.mpr h)

noncomputable def oneLoopSteps (b g : ℝ) (hb : 0 < b) (hg : 0 < g) : ℕ → RGStep 4 :=
  fun k =>
  { blocking := oneLoopBlockSpin b hb
    coupling_in := (Real.sqrt (g⁻¹ ^ 2 + k * b))⁻¹
    coupling_out := (Real.sqrt (g⁻¹ ^ 2 + (k + 1) * b))⁻¹
    flow := by
      show (Real.sqrt (g⁻¹ ^ 2 + (k + 1) * b))⁻¹
          = (Real.sqrt (((Real.sqrt (g⁻¹ ^ 2 + k * b))⁻¹)⁻¹ ^ 2 + b))⁻¹
      have hpos : (0 : ℝ) ≤ g⁻¹ ^ 2 + k * b := by positivity
      rw [inv_inv, Real.sq_sqrt hpos]
      ring_nf }

@[simp] theorem oneLoopSteps_coupling_in (b g : ℝ) (hb : 0 < b) (hg : 0 < g) (k : ℕ) :
    (oneLoopSteps b g hb hg k).coupling_in = (Real.sqrt (g⁻¹ ^ 2 + k * b))⁻¹ := rfl

@[simp] theorem oneLoopSteps_coupling_out (b g : ℝ) (hb : 0 < b) (hg : 0 < g) (k : ℕ) :
    (oneLoopSteps b g hb hg k).coupling_out = (Real.sqrt (g⁻¹ ^ 2 + (k + 1) * b))⁻¹ := rfl

theorem oneLoopSteps_invSq (b g : ℝ) (hb : 0 < b) (hg : 0 < g) (k : ℕ) :
    ((oneLoopSteps b g hb hg k).coupling_in)⁻¹ ^ 2 = g⁻¹ ^ 2 + k * b := by
  have hpos : (0 : ℝ) ≤ g⁻¹ ^ 2 + k * b := by positivity
  simp only [oneLoopSteps_coupling_in, inv_inv]
  exact Real.sq_sqrt hpos

theorem rate_bounded_conclusion_still_gameable (N : ℕ) (hN : 2 ≤ N) :
    ∃ (g₀ : ℝ), 0 < g₀ ∧
      ∀ (g : ℝ), 0 < g → g < g₀ →
        ∃ (rg_steps : ℕ → RGStep 4),
          (rg_steps 0).coupling_in = g ∧
          (∀ k, (rg_steps (k + 1)).coupling_in = (rg_steps k).coupling_out) ∧
          (∀ k, (rg_steps k).coupling_out < (rg_steps k).coupling_in) ∧
          (∀ k : ℕ, ((rg_steps 0).coupling_in)⁻¹ ^ 2
              + k * (betaCoefficient_SUN N / 2)
              ≤ ((rg_steps k).coupling_in)⁻¹ ^ 2) ∧
          (∃ M : ℝ, ∀ k : ℕ, ((rg_steps k).coupling_in)⁻¹ ^ 2
              ≤ ((rg_steps 0).coupling_in)⁻¹ ^ 2 + k * M) := by
  set b := betaCoefficient_SUN N with hbdef
  have hb : 0 < b := betaCoefficient_SUN_pos N (by omega)
  refine ⟨1, one_pos, fun g hg _ => ?_⟩
  have hstart : (oneLoopSteps b g hb hg 0).coupling_in = g := by
    simp only [oneLoopSteps_coupling_in, Nat.cast_zero, zero_mul, add_zero]
    rw [Real.sqrt_sq_eq_abs, abs_of_pos (inv_pos.mpr hg), inv_inv]
  refine ⟨oneLoopSteps b g hb hg, hstart, fun k => ?_, fun k => ?_, fun k => ?_, ⟨b, fun k => ?_⟩⟩
  ·
    simp only [oneLoopSteps_coupling_in, oneLoopSteps_coupling_out]
    push_cast
    ring_nf
  ·
    have h1 : (0 : ℝ) < g⁻¹ ^ 2 + k * b := by positivity
    have h2 : g⁻¹ ^ 2 + (k : ℝ) * b < g⁻¹ ^ 2 + ((k : ℝ) + 1) * b := by nlinarith
    have hs : Real.sqrt (g⁻¹ ^ 2 + k * b) < Real.sqrt (g⁻¹ ^ 2 + ((k : ℝ) + 1) * b) :=
      Real.sqrt_lt_sqrt h1.le h2
    have hsp : 0 < Real.sqrt (g⁻¹ ^ 2 + k * b) := Real.sqrt_pos.mpr h1
    have hlt := one_div_lt_one_div_of_lt hsp hs
    rw [one_div, one_div] at hlt
    simpa only [oneLoopSteps_coupling_in, oneLoopSteps_coupling_out] using hlt
  ·
    rw [oneLoopSteps_invSq, oneLoopSteps_invSq]
    push_cast
    have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    nlinarith
  ·
    rw [oneLoopSteps_invSq, oneLoopSteps_invSq]
    push_cast
    linarith

theorem oneLoop_flow_admits_couplingRecursion (N : ℕ) (hN : 2 ≤ N)
    (g : ℝ) (hg : 0 < g) :
    ∃ rec : CouplingRecursion,
      rec.N = N ∧
      rec.g = fun k => (oneLoopSteps (betaCoefficient_SUN N) g
        (betaCoefficient_SUN_pos N (by omega)) hg k).coupling_in := by
  set b := betaCoefficient_SUN N with hbdef
  have hb : 0 < b := betaCoefficient_SUN_pos N (by omega)
  refine ⟨{ N := N, hN := hN
            b₀ := b, hb₀ := hbdef
            C_sf := 1, hC_sf := one_pos
            C_lf := 1, hC_lf := one_pos
            p₀ := fun _ => 1, hp₀_pos := fun _ _ => one_pos
            g := fun k => (oneLoopSteps b g hb hg k).coupling_in
            hg_pos := fun k => ?_
            r := fun _ => 0
            recursion := fun k => ?_
            remainder_bound := fun k => ?_ }, rfl, rfl⟩
  ·
    have h1 : (0 : ℝ) < g⁻¹ ^ 2 + k * b := by positivity
    exact inv_pos.mpr (Real.sqrt_pos.mpr h1)
  ·
    rw [oneLoopSteps_invSq, oneLoopSteps_invSq]
    push_cast; ring
  ·
    have h1 : (0 : ℝ) < g⁻¹ ^ 2 + k * b := by positivity
    have hgk : 0 < (oneLoopSteps b g hb hg k).coupling_in :=
      inv_pos.mpr (Real.sqrt_pos.mpr h1)
    have hexp : 0 < Real.exp (-1 : ℝ) := Real.exp_pos _
    simp only [abs_zero]
    nlinarith [sq_nonneg ((oneLoopSteps b g hb hg k).coupling_in)]

example : (oneLoopSteps 1 1 one_pos one_pos 1).coupling_in
    < (oneLoopSteps 1 1 one_pos one_pos 0).coupling_in := by
  have h1 : (0 : ℝ) < (1 : ℝ)⁻¹ ^ 2 + (0 : ℕ) * 1 := by norm_num
  have h2 : ((1 : ℝ)⁻¹ ^ 2 + (0 : ℕ) * 1 : ℝ) < (1 : ℝ)⁻¹ ^ 2 + (1 : ℕ) * 1 := by norm_num
  have hs := Real.sqrt_lt_sqrt h1.le h2
  have hsp : 0 < Real.sqrt ((1 : ℝ)⁻¹ ^ 2 + (0 : ℕ) * 1) := Real.sqrt_pos.mpr h1
  have hlt := one_div_lt_one_div_of_lt hsp hs
  rw [one_div, one_div] at hlt
  simpa only [oneLoopSteps_coupling_in] using hlt

end RateBoundGaming

example : (halvingSteps (1 / 3 : ℝ) 0).coupling_in = 1 / 3 := by simp

example : (halvingSteps (1 / 3 : ℝ) 2).coupling_out < (halvingSteps (1 / 3 : ℝ) 2).coupling_in := by
  simp only [halvingSteps_coupling_in, halvingSteps_coupling_out]
  norm_num

end RenormalizationGroupStatementAudit

end PhysProof.Constructive

namespace PhysProof.Constructive
assert_no_sorry RenormalizationGroupStatementAudit.uv_stability_conclusion_is_gameable
assert_no_sorry RenormalizationGroupStatementAudit.no_couplingRecursion_of_halving
assert_no_sorry RenormalizationGroupStatementAudit.halvingSteps_invSq
assert_no_sorry RenormalizationGroupStatementAudit.rate_bounded_conclusion_still_gameable
assert_no_sorry RenormalizationGroupStatementAudit.oneLoop_flow_admits_couplingRecursion
assert_no_sorry RenormalizationGroupStatementAudit.oneLoopSteps_invSq
end PhysProof.Constructive

namespace PhysProof.Constructive.RenormalizationGroupStatementAudit
assert_pure_kernel uv_stability_conclusion_is_gameable
assert_pure_kernel no_couplingRecursion_of_halving
assert_pure_kernel halvingSteps_invSq
assert_pure_kernel rate_bounded_conclusion_still_gameable
assert_pure_kernel oneLoop_flow_admits_couplingRecursion
assert_pure_kernel oneLoopSteps_invSq
end PhysProof.Constructive.RenormalizationGroupStatementAudit
