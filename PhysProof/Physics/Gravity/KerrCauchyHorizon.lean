import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Order.Filter.AtTopBot.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Util.AssertNoSorry
import PhysProof.Foundations.Holography.KerrAreaSpinBridge
import PhysProof.Util.AssertPureKernel

/-! Kerr Cauchy Horizon Instability — Sub-extremal horizon ordering, surface-gravity dominance κ_- > κ_+, and blue-shift divergence. -/

set_option linter.style.longLine false

namespace PhysProof.Physics.Gravity.KerrCauchyHorizon

noncomputable section

def kerrDelta (M a r : ℝ) : ℝ :=
  r ^ 2 - 2 * M * r + a ^ 2

def rPlus (M a : ℝ) : ℝ :=
  M + Real.sqrt (M ^ 2 - a ^ 2)

def rMinus (M a : ℝ) : ℝ :=
  M - Real.sqrt (M ^ 2 - a ^ 2)

def kappaPlus (M a : ℝ) : ℝ :=
  (rPlus M a - rMinus M a) / (2 * (rPlus M a ^ 2 + a ^ 2))

def kappaMinus (M a : ℝ) : ℝ :=
  (rPlus M a - rMinus M a) / (2 * (rMinus M a ^ 2 + a ^ 2))

def kerrOuterArea (M a : ℝ) : ℝ :=
  4 * Real.pi * (rPlus M a ^ 2 + a ^ 2)

def kerrInnerArea (M a : ℝ) : ℝ :=
  4 * Real.pi * (rMinus M a ^ 2 + a ^ 2)

private theorem sq_sub_sq_nonneg_of_abs_le {M a : ℝ} (hle : |a| ≤ M) :
    0 ≤ M ^ 2 - a ^ 2 := by
  have hsq : a ^ 2 ≤ M ^ 2 := by
    rw [← sq_abs a]
    nlinarith [abs_nonneg a]
  linarith

private theorem sq_sub_sq_pos_of_abs_lt {M a : ℝ} (hsub : |a| < M) :
    0 < M ^ 2 - a ^ 2 := by
  have hsq : a ^ 2 < M ^ 2 := by
    rw [← sq_abs a]
    nlinarith [abs_nonneg a]
  linarith

theorem rPlus_add_rMinus (M a : ℝ) :
    rPlus M a + rMinus M a = 2 * M := by
  unfold rPlus rMinus
  ring

theorem rPlus_sub_rMinus (M a : ℝ) :
    rPlus M a - rMinus M a = 2 * Real.sqrt (M ^ 2 - a ^ 2) := by
  unfold rPlus rMinus
  ring

theorem rPlus_mul_rMinus {M a : ℝ} (hle : |a| ≤ M) :
    rPlus M a * rMinus M a = a ^ 2 := by
  unfold rPlus rMinus
  have hsq : Real.sqrt (M ^ 2 - a ^ 2) ^ 2 = M ^ 2 - a ^ 2 :=
    Real.sq_sqrt (sq_sub_sq_nonneg_of_abs_le hle)
  have halg : (M + Real.sqrt (M ^ 2 - a ^ 2)) * (M - Real.sqrt (M ^ 2 - a ^ 2)) =
      M ^ 2 - Real.sqrt (M ^ 2 - a ^ 2) ^ 2 := by
    ring
  rw [halg, hsq]
  ring

theorem kerrDelta_rPlus {M a : ℝ} (hle : |a| ≤ M) :
    kerrDelta M a (rPlus M a) = 0 := by
  unfold kerrDelta rPlus
  have hsq : Real.sqrt (M ^ 2 - a ^ 2) ^ 2 = M ^ 2 - a ^ 2 :=
    Real.sq_sqrt (sq_sub_sq_nonneg_of_abs_le hle)
  have halg : (M + Real.sqrt (M ^ 2 - a ^ 2)) ^ 2 - 2 * M * (M + Real.sqrt (M ^ 2 - a ^ 2)) +
      a ^ 2 = Real.sqrt (M ^ 2 - a ^ 2) ^ 2 - (M ^ 2 - a ^ 2) := by
    ring
  rw [halg, hsq]
  ring

theorem kerrDelta_rMinus {M a : ℝ} (hle : |a| ≤ M) :
    kerrDelta M a (rMinus M a) = 0 := by
  unfold kerrDelta rMinus
  have hsq : Real.sqrt (M ^ 2 - a ^ 2) ^ 2 = M ^ 2 - a ^ 2 :=
    Real.sq_sqrt (sq_sub_sq_nonneg_of_abs_le hle)
  have halg : (M - Real.sqrt (M ^ 2 - a ^ 2)) ^ 2 - 2 * M * (M - Real.sqrt (M ^ 2 - a ^ 2)) +
      a ^ 2 = Real.sqrt (M ^ 2 - a ^ 2) ^ 2 - (M ^ 2 - a ^ 2) := by
    ring
  rw [halg, hsq]
  ring

theorem rPlus_sq_add_a_sq {M a : ℝ} (hle : |a| ≤ M) :
    rPlus M a ^ 2 + a ^ 2 = 2 * M * rPlus M a := by
  have h := kerrDelta_rPlus hle
  unfold kerrDelta at h
  linarith

theorem rMinus_sq_add_a_sq {M a : ℝ} (hle : |a| ≤ M) :
    rMinus M a ^ 2 + a ^ 2 = 2 * M * rMinus M a := by
  have h := kerrDelta_rMinus hle
  unfold kerrDelta at h
  linarith

theorem kerr_horizon_ordering {M a : ℝ} (ha : 0 < |a|) (hsub : |a| < M) :
    0 < rMinus M a ∧ rMinus M a < M ∧ M < rPlus M a ∧ rPlus M a < 2 * M := by
  have hM : 0 < M := lt_trans ha hsub
  have ha2 : 0 < a ^ 2 := by
    rw [← sq_abs a]
    exact sq_pos_of_pos ha
  have hdisc_pos : 0 < M ^ 2 - a ^ 2 := sq_sub_sq_pos_of_abs_lt hsub
  have hrt_pos : 0 < Real.sqrt (M ^ 2 - a ^ 2) := Real.sqrt_pos.mpr hdisc_pos
  have hrt_lt : Real.sqrt (M ^ 2 - a ^ 2) < M := (Real.sqrt_lt' hM).mpr (by linarith)
  unfold rMinus rPlus
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

theorem kappaPlus_pos {M a : ℝ} (hsub : |a| < M) :
    0 < kappaPlus M a := by
  have hM : 0 < M := lt_of_le_of_lt (abs_nonneg a) hsub
  have hdisc : 0 < M ^ 2 - a ^ 2 := sq_sub_sq_pos_of_abs_lt hsub
  have hnum : 0 < rPlus M a - rMinus M a := by
    rw [rPlus_sub_rMinus]
    exact mul_pos two_pos (Real.sqrt_pos.mpr hdisc)
  have hrp : 0 < rPlus M a := by
    unfold rPlus
    linarith [Real.sqrt_nonneg (M ^ 2 - a ^ 2)]
  have hden : 0 < 2 * (rPlus M a ^ 2 + a ^ 2) := by
    nlinarith [sq_nonneg a]
  exact div_pos hnum hden

theorem kappa_cauchy_dominates_event {M a : ℝ} (ha : 0 < |a|) (hsub : |a| < M) :
    0 < kappaPlus M a ∧ kappaPlus M a < kappaMinus M a := by
  have hord := kerr_horizon_ordering ha hsub
  have hM : 0 < M := lt_trans ha hsub
  have hnum : 0 < rPlus M a - rMinus M a := by linarith [hord.2.1, hord.2.2.1]
  have hden_m : 0 < 2 * (rMinus M a ^ 2 + a ^ 2) := by
    rw [rMinus_sq_add_a_sq hsub.le]
    nlinarith [hord.1]
  have hden_lt : 2 * (rMinus M a ^ 2 + a ^ 2) < 2 * (rPlus M a ^ 2 + a ^ 2) := by
    rw [rMinus_sq_add_a_sq hsub.le, rPlus_sq_add_a_sq hsub.le]
    nlinarith [hord.2.1, hord.2.2.1]
  exact ⟨kappaPlus_pos hsub, div_lt_div_of_pos_left hnum hden_m hden_lt⟩

theorem kappaMinus_div_kappaPlus {M a : ℝ} (ha : 0 < |a|) (hsub : |a| < M) :
    kappaMinus M a / kappaPlus M a = rPlus M a / rMinus M a ∧
    1 < kappaMinus M a / kappaPlus M a := by
  have hord := kerr_horizon_ordering ha hsub
  have hM : 0 < M := lt_trans ha hsub
  have hrp_pos : 0 < rPlus M a := lt_trans hM hord.2.2.1
  have hrm_pos : 0 < rMinus M a := hord.1
  have hm_eq : kappaMinus M a * (4 * M * rMinus M a) = rPlus M a - rMinus M a := by
    unfold kappaMinus
    rw [rMinus_sq_add_a_sq hsub.le]
    have hden : 2 * (2 * M * rMinus M a) = 4 * M * rMinus M a := by ring
    rw [hden, div_mul_cancel₀ _ (by positivity)]
  have hp_eq : kappaPlus M a * (4 * M * rPlus M a) = rPlus M a - rMinus M a := by
    unfold kappaPlus
    rw [rPlus_sq_add_a_sq hsub.le]
    have hden : 2 * (2 * M * rPlus M a) = 4 * M * rPlus M a := by ring
    rw [hden, div_mul_cancel₀ _ (by positivity)]
  have hcross : kappaMinus M a * rMinus M a = rPlus M a * kappaPlus M a := by
    have h4M : (4 * M : ℝ) ≠ 0 := by positivity
    have hmul : (4 * M) * (kappaMinus M a * rMinus M a) =
        (4 * M) * (rPlus M a * kappaPlus M a) := by
      calc
        (4 * M) * (kappaMinus M a * rMinus M a)
          = kappaMinus M a * (4 * M * rMinus M a) := by ring
        _ = kappaPlus M a * (4 * M * rPlus M a) := by rw [hm_eq, hp_eq]
        _ = (4 * M) * (rPlus M a * kappaPlus M a) := by ring
    exact mul_left_cancel₀ h4M hmul
  have hratio : kappaMinus M a / kappaPlus M a = rPlus M a / rMinus M a :=
    (div_eq_div_iff (kappaPlus_pos hsub).ne' hrm_pos.ne').mpr hcross
  refine ⟨hratio, ?_⟩
  rw [hratio, one_lt_div hrm_pos]
  linarith [hord.2.1, hord.2.2.1]

theorem kappa_area_product_conservation {M a : ℝ} (ha : 0 < |a|) (hsub : |a| < M) :
    kappaPlus M a * kerrOuterArea M a = kappaMinus M a * kerrInnerArea M a ∧
    kerrOuterArea M a * kerrInnerArea M a = (8 * Real.pi * M * a) ^ 2 := by
  have hord := kerr_horizon_ordering ha hsub
  have hM : 0 < M := lt_trans ha hsub
  have hrp_pos : 0 < rPlus M a ^ 2 + a ^ 2 := by
    rw [rPlus_sq_add_a_sq hsub.le]
    nlinarith [hord.2.2.1]
  have hrm_pos : 0 < rMinus M a ^ 2 + a ^ 2 := by
    rw [rMinus_sq_add_a_sq hsub.le]
    nlinarith [hord.1]
  constructor
  · have h1 : kappaPlus M a * kerrOuterArea M a = 2 * Real.pi * (rPlus M a - rMinus M a) := by
      unfold kappaPlus kerrOuterArea
      have hfac : 4 * Real.pi * (rPlus M a ^ 2 + a ^ 2) =
          (2 * (rPlus M a ^ 2 + a ^ 2)) * (2 * Real.pi) := by ring
      rw [hfac, ← mul_assoc, div_mul_cancel₀ _ (by positivity), mul_comm]
    have h2 : kappaMinus M a * kerrInnerArea M a = 2 * Real.pi * (rPlus M a - rMinus M a) := by
      unfold kappaMinus kerrInnerArea
      have hfac : 4 * Real.pi * (rMinus M a ^ 2 + a ^ 2) =
          (2 * (rMinus M a ^ 2 + a ^ 2)) * (2 * Real.pi) := by ring
      rw [hfac, ← mul_assoc, div_mul_cancel₀ _ (by positivity), mul_comm]
    rw [h1, h2]
  · unfold kerrOuterArea kerrInnerArea
    rw [rPlus_sq_add_a_sq hsub.le, rMinus_sq_add_a_sq hsub.le]
    have hmul : rPlus M a * rMinus M a = a ^ 2 := rPlus_mul_rMinus hsub.le
    calc
      4 * Real.pi * (2 * M * rPlus M a) * (4 * Real.pi * (2 * M * rMinus M a))
        = 64 * Real.pi ^ 2 * M ^ 2 * (rPlus M a * rMinus M a) := by ring
      _ = 64 * Real.pi ^ 2 * M ^ 2 * a ^ 2 := by rw [hmul]
      _ = (8 * Real.pi * M * a) ^ 2 := by ring

theorem kerrOuterArea_eq_kerrAreaPhysical {M a : ℝ} (hM : 0 < M) (hle : |a| ≤ M) :
    kerrOuterArea M a =
      PhysProof.Holography.KerrAreaSpinBridge.kerrAreaPhysical 1 1 M (a / M) := by
  unfold kerrOuterArea PhysProof.Holography.KerrAreaSpinBridge.kerrAreaPhysical
  rw [rPlus_sq_add_a_sq hle]
  have hrt : Real.sqrt (M ^ 2 - a ^ 2) = M * Real.sqrt (1 - (a / M) ^ 2) := by
    have hfac : M ^ 2 - a ^ 2 = M ^ 2 * (1 - (a / M) ^ 2) := by
      rw [div_pow, mul_sub, mul_one, mul_comm (M ^ 2),
        div_mul_cancel₀ _ (pow_ne_zero 2 hM.ne')]
    rw [hfac, Real.sqrt_mul (sq_nonneg M), Real.sqrt_sq hM.le]
  unfold rPlus
  rw [hrt]
  ring

theorem cauchy_blueshift_beats_price_tail {M a : ℝ} (ha : 0 < |a|) (hsub : |a| < M) (p : ℕ) :
    Filter.Tendsto (fun v : ℝ => Real.exp (kappaMinus M a * v) / v ^ p)
      Filter.atTop Filter.atTop := by
  have hdom := kappa_cauchy_dominates_event ha hsub
  have hκ : 0 < kappaMinus M a := lt_trans hdom.1 hdom.2
  have hmul : Filter.Tendsto (fun v : ℝ => kappaMinus M a * v) Filter.atTop Filter.atTop :=
    Filter.tendsto_id.const_mul_atTop hκ
  have hcore : Filter.Tendsto
      (fun v : ℝ =>
        kappaMinus M a ^ p * (Real.exp (kappaMinus M a * v) / (kappaMinus M a * v) ^ p))
      Filter.atTop Filter.atTop :=
    ((Real.tendsto_exp_div_pow_atTop p).comp hmul).const_mul_atTop (pow_pos hκ p)
  refine hcore.congr fun v => ?_
  have hκp : kappaMinus M a ^ p ≠ 0 := pow_ne_zero p hκ.ne'
  rw [mul_pow, ← mul_div_assoc, mul_div_mul_left _ _ hκp]

theorem extremal_kerr_cauchy_collapse {M a : ℝ} (hM : 0 < M) (hext : |a| = M) :
    rPlus M a = M ∧
    rMinus M a = M ∧
    0 < 2 * (rMinus M a ^ 2 + a ^ 2) ∧
    kappaPlus M a = 0 ∧
    kappaMinus M a = 0 ∧
    ∀ v : ℝ, Real.exp (kappaMinus M a * v) = 1 := by
  have ha2 : a ^ 2 = M ^ 2 := by
    rw [← sq_abs a, hext]
  have hdisc : M ^ 2 - a ^ 2 = 0 := by linarith
  have hrp : rPlus M a = M := by
    unfold rPlus
    rw [hdisc, Real.sqrt_zero, add_zero]
  have hrm : rMinus M a = M := by
    unfold rMinus
    rw [hdisc, Real.sqrt_zero, sub_zero]
  have hden : 0 < 2 * (rMinus M a ^ 2 + a ^ 2) := by
    rw [hrm, ha2]
    nlinarith
  have hkp : kappaPlus M a = 0 := by
    unfold kappaPlus
    rw [hrp, hrm, sub_self, zero_div]
  have hkm : kappaMinus M a = 0 := by
    unfold kappaMinus
    rw [hrp, hrm, sub_self, zero_div]
  refine ⟨hrp, hrm, hden, hkp, hkm, fun v => ?_⟩
  rw [hkm, zero_mul, Real.exp_zero]

theorem kerr_cauchy_horizon_scc_blueshift_instability :
    (∀ M a : ℝ, 0 < |a| → |a| < M →
      0 < rMinus M a ∧ rMinus M a < M ∧ M < rPlus M a ∧ rPlus M a < 2 * M ∧
      kerrDelta M a (rPlus M a) = 0 ∧ kerrDelta M a (rMinus M a) = 0) ∧
    (∀ M a : ℝ, 0 < |a| → |a| < M →
      0 < kappaPlus M a ∧ kappaPlus M a < kappaMinus M a ∧
      kappaMinus M a / kappaPlus M a = rPlus M a / rMinus M a) ∧
    (∀ M a : ℝ, 0 < |a| → |a| < M →
      kappaPlus M a * kerrOuterArea M a = kappaMinus M a * kerrInnerArea M a ∧
      kerrOuterArea M a * kerrInnerArea M a = (8 * Real.pi * M * a) ^ 2) ∧
    (∀ M a : ℝ, 0 < |a| → |a| < M → ∀ p : ℕ,
      Filter.Tendsto (fun v : ℝ => Real.exp (kappaMinus M a * v) / v ^ p)
        Filter.atTop Filter.atTop) ∧
    (∀ M a : ℝ, 0 < M → |a| ≤ M →
      kerrOuterArea M a =
        PhysProof.Holography.KerrAreaSpinBridge.kerrAreaPhysical 1 1 M (a / M)) ∧
    (∀ M a : ℝ, 0 < M → |a| = M →
      rPlus M a = M ∧ rMinus M a = M ∧ kappaMinus M a = 0 ∧
      ∀ v : ℝ, Real.exp (kappaMinus M a * v) = 1) := by
  refine ⟨fun M a ha hsub => ?_, fun M a ha hsub => ?_,
    fun _ _ ha hsub => kappa_area_product_conservation ha hsub,
    fun _ _ ha hsub p => cauchy_blueshift_beats_price_tail ha hsub p,
    fun _ _ hM hle => kerrOuterArea_eq_kerrAreaPhysical hM hle,
    fun _ _ hM hext => ?_⟩
  · have hord := kerr_horizon_ordering ha hsub
    exact ⟨hord.1, hord.2.1, hord.2.2.1, hord.2.2.2,
      kerrDelta_rPlus hsub.le, kerrDelta_rMinus hsub.le⟩
  · have hdom := kappa_cauchy_dominates_event ha hsub
    exact ⟨hdom.1, hdom.2, (kappaMinus_div_kappaPlus ha hsub).1⟩
  · have he := extremal_kerr_cauchy_collapse hM hext
    exact ⟨he.1, he.2.1, he.2.2.2.2.1, he.2.2.2.2.2⟩

end

end PhysProof.Physics.Gravity.KerrCauchyHorizon

assert_no_sorry PhysProof.Physics.Gravity.KerrCauchyHorizon.kerr_horizon_ordering
assert_pure_kernel PhysProof.Physics.Gravity.KerrCauchyHorizon.kerr_horizon_ordering
assert_no_sorry PhysProof.Physics.Gravity.KerrCauchyHorizon.kappa_cauchy_dominates_event
assert_pure_kernel PhysProof.Physics.Gravity.KerrCauchyHorizon.kappa_cauchy_dominates_event
assert_no_sorry PhysProof.Physics.Gravity.KerrCauchyHorizon.kappaMinus_div_kappaPlus
assert_pure_kernel PhysProof.Physics.Gravity.KerrCauchyHorizon.kappaMinus_div_kappaPlus
assert_no_sorry PhysProof.Physics.Gravity.KerrCauchyHorizon.kappa_area_product_conservation
assert_pure_kernel PhysProof.Physics.Gravity.KerrCauchyHorizon.kappa_area_product_conservation
assert_no_sorry PhysProof.Physics.Gravity.KerrCauchyHorizon.kerrOuterArea_eq_kerrAreaPhysical
assert_pure_kernel PhysProof.Physics.Gravity.KerrCauchyHorizon.kerrOuterArea_eq_kerrAreaPhysical
assert_no_sorry PhysProof.Physics.Gravity.KerrCauchyHorizon.cauchy_blueshift_beats_price_tail
assert_pure_kernel PhysProof.Physics.Gravity.KerrCauchyHorizon.cauchy_blueshift_beats_price_tail
assert_no_sorry PhysProof.Physics.Gravity.KerrCauchyHorizon.extremal_kerr_cauchy_collapse
assert_pure_kernel PhysProof.Physics.Gravity.KerrCauchyHorizon.extremal_kerr_cauchy_collapse
assert_no_sorry PhysProof.Physics.Gravity.KerrCauchyHorizon.kerr_cauchy_horizon_scc_blueshift_instability
assert_pure_kernel PhysProof.Physics.Gravity.KerrCauchyHorizon.kerr_cauchy_horizon_scc_blueshift_instability
