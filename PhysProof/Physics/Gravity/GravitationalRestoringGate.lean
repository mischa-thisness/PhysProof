import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic
import PhysProof.Physics.Gravity.SoftenedNewtonianCompleteness
import PhysProof.Foundations.Metatheory.StatementCoupling
import PhysProof.Util.AssertPureKernel

/-! Gravitational Restoring Gate — Softened Newtonian pairwise input coupling plus bias drives an assumed 1D bistable switch-hold NAND model with uniform error across depth; blind mass contrast separates gravity from mass-blind mimics. -/

namespace PhysProof.Physics.Gravity.GravitationalRestoringGate

open PhysProof.Physics.Gravity.SoftenedNewtonianCompleteness

noncomputable section

def bitSign (b : Bool) : ℝ :=
  if b then 1 else -1

def nandBool (a b : Bool) : Bool :=
  !(a && b)

def mkVec3 (x y z : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 fun k : Fin 3 =>
    if k = 0 then x else if k = 1 then y else z

def gateMasses (m : ℝ) : Fin 3 → ℝ :=
  fun _ => m

def gateConfig (d L s₁ s₂ : ℝ) : Config 3 3 :=
  fun i =>
    if i = 0 then 0
    else if i = 1 then mkVec3 (-s₁ * d) L 0
    else mkVec3 (-s₂ * d) (-L) 0

def gravCoupling (G m d L r_min s : ℝ) : ℝ :=
  G * m * (s * d) / (Real.sqrt ((s * d) ^ 2 + L ^ 2 + r_min ^ 2)) ^ 3

def gravGateDrive (G m d L r_min s₁ s₂ : ℝ) : ℝ :=
  gravCoupling G m d L r_min (-s₁) + gravCoupling G m d L r_min (-s₂) +
    gravCoupling G m d L r_min 1

private lemma fin3_two_ne_zero : (2 : Fin 3) ≠ 0 := by decide

private lemma fin3_two_ne_one : (2 : Fin 3) ≠ 1 := by decide

private lemma fin3_zero_ne_one : (0 : Fin 3) ≠ 1 := by decide

private lemma fin3_zero_ne_two : (0 : Fin 3) ≠ 2 := by decide

private lemma mkVec3_apply_zero (x y z : ℝ) : (mkVec3 x y z).ofLp 0 = x := by
  simp [mkVec3]

private lemma mkVec3_apply_one (x y z : ℝ) : (mkVec3 x y z).ofLp 1 = y := by
  simp [mkVec3]

private lemma mkVec3_apply_two (x y z : ℝ) : (mkVec3 x y z).ofLp 2 = z := by
  simp [mkVec3, fin3_two_ne_zero, fin3_two_ne_one]

private lemma norm_sq_mkVec3 (x y z : ℝ) :
    ‖mkVec3 x y z‖ ^ 2 = x ^ 2 + y ^ 2 + z ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  have h0 : mkVec3 x y z (0 : Fin 3) = x := mkVec3_apply_zero x y z
  have h1 : mkVec3 x y z (1 : Fin 3) = y := mkVec3_apply_one x y z
  have h2 : mkVec3 x y z (2 : Fin 3) = z := mkVec3_apply_two x y z
  rw [h0, h1, h2]

private lemma gateConfig_zero (d L s₁ s₂ : ℝ) :
    gateConfig d L s₁ s₂ 0 = 0 := by
  simp [gateConfig]

private lemma gateConfig_one (d L s₁ s₂ : ℝ) :
    gateConfig d L s₁ s₂ 1 = mkVec3 (-s₁ * d) L 0 := by
  simp [gateConfig]

private lemma gateConfig_two (d L s₁ s₂ : ℝ) :
    gateConfig d L s₁ s₂ 2 = mkVec3 (-s₂ * d) (-L) 0 := by
  simp [gateConfig, fin3_two_ne_zero, fin3_two_ne_one]

private lemma softenedDist_gateConfig_one (d L r_min s₁ s₂ : ℝ) :
    softenedDist r_min (gateConfig d L s₁ s₂ 0 - gateConfig d L s₁ s₂ 1) =
      Real.sqrt (((-s₁) * d) ^ 2 + L ^ 2 + r_min ^ 2) := by
  unfold softenedDist
  rw [gateConfig_zero, gateConfig_one, zero_sub, norm_neg, norm_sq_mkVec3]
  congr 1
  ring

private lemma softenedDist_gateConfig_two (d L r_min s₁ s₂ : ℝ) :
    softenedDist r_min (gateConfig d L s₁ s₂ 0 - gateConfig d L s₁ s₂ 2) =
      Real.sqrt (((-s₂) * d) ^ 2 + L ^ 2 + r_min ^ 2) := by
  unfold softenedDist
  rw [gateConfig_zero, gateConfig_two, zero_sub, norm_neg, norm_sq_mkVec3]
  congr 1
  ring

private lemma softenedDist_pos_of_rmin {n : ℕ} {r_min : ℝ} (hr : 0 < r_min)
    (v : EuclideanSpace ℝ (Fin n)) : 0 < softenedDist r_min v := by
  unfold softenedDist
  exact Real.sqrt_pos.mpr (by positivity)

private lemma gravCoupling_neg (G m d L r_min s : ℝ) :
    gravCoupling G m d L r_min (-s) = -gravCoupling G m d L r_min s := by
  unfold gravCoupling
  have hsq : ((-s) * d) ^ 2 + L ^ 2 + r_min ^ 2 = (s * d) ^ 2 + L ^ 2 + r_min ^ 2 := by ring
  rw [hsq]
  ring

private lemma gravCoupling_zero (G m d L r_min : ℝ) :
    gravCoupling G m d L r_min 0 = 0 := by
  unfold gravCoupling
  simp

private lemma bitSign_cases (b : Bool) : bitSign b = 1 ∨ bitSign b = -1 := by
  cases b <;> simp [bitSign]

theorem softenedAccel_x_eq_gravCoupling_sum
    (G m d L r_min s₁ s₂ : ℝ) (hr : 0 < r_min) :
    (softenedAccel G (gateMasses m) r_min (gateConfig d L s₁ s₂) 0).ofLp 0 =
      gravCoupling G m d L r_min (-s₁) + gravCoupling G m d L r_min (-s₂) ∧
    (softenedAccel G (gateMasses m) r_min (gateConfig d L s₁ s₂) 0).ofLp 0 =
      -(gravCoupling G m d L r_min s₁ + gravCoupling G m d L r_min s₂) ∧
    0 < softenedDist r_min (gateConfig d L s₁ s₂ 0 - gateConfig d L s₁ s₂ 1) ∧
    0 < softenedDist r_min (gateConfig d L s₁ s₂ 0 - gateConfig d L s₁ s₂ 2) := by
  have hsum : (softenedAccel G (gateMasses m) r_min (gateConfig d L s₁ s₂) 0).ofLp 0 =
      gravCoupling G m d L r_min (-s₁) + gravCoupling G m d L r_min (-s₂) := by
    unfold softenedAccel
    rw [WithLp.ofLp_sum, Finset.sum_apply, Fin.sum_univ_three]
    have h0 : (softenedPairAccel G (gateMasses m) r_min (gateConfig d L s₁ s₂) 0 0).ofLp 0 = 0 := by
      unfold softenedPairAccel
      simp
    have h1 : (softenedPairAccel G (gateMasses m) r_min (gateConfig d L s₁ s₂) 0 1).ofLp 0 =
        gravCoupling G m d L r_min (-s₁) := by
      unfold softenedPairAccel gateMasses gravCoupling
      rw [ite_eq_right fin3_zero_ne_one, softenedDist_gateConfig_one,
        WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
        WithLp.ofLp_sub, Pi.sub_apply, gateConfig_zero, gateConfig_one,
        WithLp.ofLp_zero, Pi.zero_apply, mkVec3_apply_zero]
      ring
    have h2 : (softenedPairAccel G (gateMasses m) r_min (gateConfig d L s₁ s₂) 0 2).ofLp 0 =
        gravCoupling G m d L r_min (-s₂) := by
      unfold softenedPairAccel gateMasses gravCoupling
      rw [ite_eq_right fin3_zero_ne_two, softenedDist_gateConfig_two,
        WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
        WithLp.ofLp_sub, Pi.sub_apply, gateConfig_zero, gateConfig_two,
        WithLp.ofLp_zero, Pi.zero_apply, mkVec3_apply_zero]
      ring
    rw [h0, h1, h2, zero_add]
  refine ⟨hsum, ?_, softenedDist_pos_of_rmin hr _, softenedDist_pos_of_rmin hr _⟩
  rw [hsum, gravCoupling_neg, gravCoupling_neg]
  ring

private lemma gravCoupling_bracket_pos {d W s : ℝ}
    (hd : 0 < d) (hW : 4 * d ^ 2 ≤ W) (hs2 : s ^ 2 ≤ 25 / 16) :
    0 < W ^ 3 - 3 * s ^ 2 * d ^ 4 * W - s ^ 2 * (s ^ 2 + 1) * d ^ 6 := by
  have hd2 : 0 < d ^ 2 := by positivity
  have hd4 : 0 < d ^ 4 := by positivity
  have hd6 : 0 < d ^ 6 := by positivity
  have hW_pos : 0 < W := by linarith
  have hW2 : 16 * d ^ 4 ≤ W ^ 2 := by nlinarith
  have hmid : (181 / 16 : ℝ) * d ^ 4 ≤ W ^ 2 - 3 * s ^ 2 * d ^ 4 := by nlinarith
  have hmul : (4 * d ^ 2) * ((181 / 16 : ℝ) * d ^ 4) ≤ W * (W ^ 2 - 3 * s ^ 2 * d ^ 4) :=
    mul_le_mul hW hmid (by positivity) hW_pos.le
  have hss : s ^ 2 * (s ^ 2 + 1) ≤ 1025 / 256 := by nlinarith [sq_nonneg s]
  have htail : s ^ 2 * (s ^ 2 + 1) * d ^ 6 ≤ (1025 / 256 : ℝ) * d ^ 6 :=
    mul_le_mul_of_nonneg_right hss hd6.le
  have hW3 : W * (W ^ 2 - 3 * s ^ 2 * d ^ 4) = W ^ 3 - 3 * s ^ 2 * d ^ 4 * W := by ring
  have hnum : (4 * d ^ 2) * ((181 / 16 : ℝ) * d ^ 4) = (181 / 4 : ℝ) * d ^ 6 := by ring
  linarith

private lemma gravCoupling_band_pos
    {G m d L ε s : ℝ} (r_min : ℝ)
    (hG : 0 < G) (hm : 0 < m) (hd : 0 < d) (hL : 2 * d ≤ L)
    (hε_le : ε ≤ 1 / 4) (hs : |s - 1| ≤ ε) :
    0 < gravCoupling G m d L r_min 1 ∧
    (1 - ε) * gravCoupling G m d L r_min 1 ≤ gravCoupling G m d L r_min s ∧
    gravCoupling G m d L r_min s ≤ (1 + ε) * gravCoupling G m d L r_min 1 := by
  have hε_nonneg : 0 ≤ ε := (abs_nonneg _).trans hs
  have hs_lo : 1 - ε ≤ s := by linarith [(abs_le.mp hs).1]
  have hs_hi : s ≤ 1 + ε := by linarith [(abs_le.mp hs).2]
  have hs_pos : 0 < s := by linarith
  have hs_sq_le : s ^ 2 ≤ 25 / 16 := by
    have hle54 : s ≤ 5 / 4 := by linarith
    have hmul : s * s ≤ (5 / 4 : ℝ) * (5 / 4) := mul_le_mul hle54 hle54 hs_pos.le (by norm_num)
    linarith [sq s]
  set W : ℝ := L ^ 2 + r_min ^ 2
  have hW_ge : 4 * d ^ 2 ≤ W := by
    have hL2 : 4 * d ^ 2 ≤ L ^ 2 := by nlinarith
    dsimp only [W]
    linarith [sq_nonneg r_min]
  set D₁ : ℝ := d ^ 2 + W
  set Dₛ : ℝ := (s * d) ^ 2 + W
  have hD₁_pos : 0 < D₁ := by
    dsimp only [D₁]
    linarith [sq_pos_of_pos hd, hW_ge]
  have hDₛ_pos : 0 < Dₛ := by
    dsimp only [Dₛ]
    linarith [sq_nonneg (s * d), sq_pos_of_pos hd, hW_ge]
  set r₁ : ℝ := Real.sqrt D₁
  set rₛ : ℝ := Real.sqrt Dₛ
  have hr₁_pos : 0 < r₁ := Real.sqrt_pos.mpr hD₁_pos
  have hrₛ_pos : 0 < rₛ := Real.sqrt_pos.mpr hDₛ_pos
  have hr₁_sq : r₁ ^ 2 = D₁ := Real.sq_sqrt hD₁_pos.le
  have hrₛ_sq : rₛ ^ 2 = Dₛ := Real.sq_sqrt hDₛ_pos.le
  have h1_arg : (1 * d) ^ 2 + L ^ 2 + r_min ^ 2 = D₁ := by
    dsimp only [D₁, W]
    ring
  have hs_arg : (s * d) ^ 2 + L ^ 2 + r_min ^ 2 = Dₛ := by
    dsimp only [Dₛ, W]
    ring
  have hf₀_eq : gravCoupling G m d L r_min 1 = G * m * d / r₁ ^ 3 := by
    unfold gravCoupling
    rw [h1_arg, one_mul]
  have hfs_eq : gravCoupling G m d L r_min s = G * m * (s * d) / rₛ ^ 3 := by
    unfold gravCoupling
    rw [hs_arg]
  have hf₀_pos : 0 < gravCoupling G m d L r_min 1 := by
    rw [hf₀_eq]
    positivity
  have hB_pos := gravCoupling_bracket_pos hd hW_ge hs_sq_le
  have hpoly : Dₛ ^ 3 - s ^ 2 * D₁ ^ 3 =
      (1 - s ^ 2) * (W ^ 3 - 3 * s ^ 2 * d ^ 4 * W - s ^ 2 * (s ^ 2 + 1) * d ^ 6) := by
    dsimp only [Dₛ, D₁]
    ring
  have hGmd : 0 < G * m * d := by positivity
  refine ⟨hf₀_pos, ?_⟩
  rcases le_or_gt s 1 with hs1 | hs1
  · have hs2_le1 : s ^ 2 ≤ 1 := by
      have hmul : s * s ≤ 1 * 1 := mul_le_mul hs1 hs1 hs_pos.le zero_le_one
      linarith [sq s]
    have h1ms : 0 ≤ 1 - s ^ 2 := by linarith
    have hprod_nn : 0 ≤ (1 - s ^ 2) *
        (W ^ 3 - 3 * s ^ 2 * d ^ 4 * W - s ^ 2 * (s ^ 2 + 1) * d ^ 6) :=
      mul_nonneg h1ms hB_pos.le
    have hDs_ge : s ^ 2 * D₁ ^ 3 ≤ Dₛ ^ 3 := by linarith [hpoly, hprod_nn]
    have hsq_le : (s * r₁ ^ 3) ^ 2 ≤ (rₛ ^ 3) ^ 2 := by
      calc
        (s * r₁ ^ 3) ^ 2 = s ^ 2 * (r₁ ^ 2) ^ 3 := by ring
        _ = s ^ 2 * D₁ ^ 3 := by rw [hr₁_sq]
        _ ≤ Dₛ ^ 3 := hDs_ge
        _ = (rₛ ^ 2) ^ 3 := by rw [hrₛ_sq]
        _ = (rₛ ^ 3) ^ 2 := by ring
    have hr_le : s * r₁ ^ 3 ≤ rₛ ^ 3 :=
      (le_abs_self _).trans (abs_le_of_sq_le_sq hsq_le (pow_pos hrₛ_pos 3).le)
    have hfs_le_f0 : gravCoupling G m d L r_min s ≤ gravCoupling G m d L r_min 1 := by
      rw [hfs_eq, hf₀_eq, div_le_div_iff₀ (pow_pos hrₛ_pos 3) (pow_pos hr₁_pos 3)]
      calc
        G * m * (s * d) * r₁ ^ 3 = G * m * d * (s * r₁ ^ 3) := by ring
        _ ≤ G * m * d * rₛ ^ 3 := mul_le_mul_of_nonneg_left hr_le hGmd.le
    have hsd2_le : (s * d) ^ 2 ≤ d ^ 2 := by
      rw [mul_pow]
      exact mul_le_of_le_one_left (sq_nonneg d) hs2_le1
    have hDs_le : Dₛ ≤ D₁ := by
      dsimp only [Dₛ, D₁]
      linarith
    have hrs_le_r1 : rₛ ≤ r₁ := Real.sqrt_le_sqrt hDs_le
    have hrs3_le : rₛ ^ 3 ≤ r₁ ^ 3 := pow_le_pow_left₀ hrₛ_pos.le hrs_le_r1 3
    have hs_f0_le : s * gravCoupling G m d L r_min 1 ≤ gravCoupling G m d L r_min s := by
      rw [hfs_eq, hf₀_eq, mul_div_assoc', div_le_div_iff₀ (pow_pos hr₁_pos 3) (pow_pos hrₛ_pos 3)]
      calc
        s * (G * m * d) * rₛ ^ 3 ≤ s * (G * m * d) * r₁ ^ 3 :=
          mul_le_mul_of_nonneg_left hrs3_le (mul_pos hs_pos hGmd).le
        _ = G * m * (s * d) * r₁ ^ 3 := by ring
    have hf0_le_up : gravCoupling G m d L r_min 1 ≤ (1 + ε) * gravCoupling G m d L r_min 1 := by
      have hmul := mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ 1 + ε by linarith) hf₀_pos.le
      linarith
    exact ⟨(mul_le_mul_of_nonneg_right hs_lo hf₀_pos.le).trans hs_f0_le,
      hfs_le_f0.trans hf0_le_up⟩
  · have h1_le_s2 : 1 ≤ s ^ 2 := by
      have hmul : (1 : ℝ) * 1 ≤ s * s := mul_le_mul hs1.le hs1.le zero_le_one hs_pos.le
      linarith [sq s]
    have h1ms : 1 - s ^ 2 ≤ 0 := by linarith
    have hprod_np : (1 - s ^ 2) *
        (W ^ 3 - 3 * s ^ 2 * d ^ 4 * W - s ^ 2 * (s ^ 2 + 1) * d ^ 6) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg h1ms hB_pos.le
    have hDs_le_s2 : Dₛ ^ 3 ≤ s ^ 2 * D₁ ^ 3 := by linarith [hpoly, hprod_np]
    have hsq_le : (rₛ ^ 3) ^ 2 ≤ (s * r₁ ^ 3) ^ 2 := by
      calc
        (rₛ ^ 3) ^ 2 = (rₛ ^ 2) ^ 3 := by ring
        _ = Dₛ ^ 3 := by rw [hrₛ_sq]
        _ ≤ s ^ 2 * D₁ ^ 3 := hDs_le_s2
        _ = s ^ 2 * (r₁ ^ 2) ^ 3 := by rw [hr₁_sq]
        _ = (s * r₁ ^ 3) ^ 2 := by ring
    have hr_le : rₛ ^ 3 ≤ s * r₁ ^ 3 :=
      (le_abs_self _).trans (abs_le_of_sq_le_sq hsq_le (mul_pos hs_pos (pow_pos hr₁_pos 3)).le)
    have hf0_le_fs : gravCoupling G m d L r_min 1 ≤ gravCoupling G m d L r_min s := by
      rw [hf₀_eq, hfs_eq, div_le_div_iff₀ (pow_pos hr₁_pos 3) (pow_pos hrₛ_pos 3)]
      calc
        G * m * d * rₛ ^ 3 ≤ G * m * d * (s * r₁ ^ 3) :=
          mul_le_mul_of_nonneg_left hr_le hGmd.le
        _ = G * m * (s * d) * r₁ ^ 3 := by ring
    have hd2_le_sd2 : d ^ 2 ≤ (s * d) ^ 2 := by
      rw [mul_pow]
      exact le_mul_of_one_le_left (sq_nonneg d) h1_le_s2
    have hD1_le : D₁ ≤ Dₛ := by
      dsimp only [Dₛ, D₁]
      linarith
    have hr1_le_rs : r₁ ≤ rₛ := Real.sqrt_le_sqrt hD1_le
    have hr13_le : r₁ ^ 3 ≤ rₛ ^ 3 := pow_le_pow_left₀ hr₁_pos.le hr1_le_rs 3
    have hfs_le_sf0 : gravCoupling G m d L r_min s ≤ s * gravCoupling G m d L r_min 1 := by
      rw [hfs_eq, hf₀_eq, mul_div_assoc', div_le_div_iff₀ (pow_pos hrₛ_pos 3) (pow_pos hr₁_pos 3)]
      calc
        G * m * (s * d) * r₁ ^ 3 = s * (G * m * d) * r₁ ^ 3 := by ring
        _ ≤ s * (G * m * d) * rₛ ^ 3 :=
          mul_le_mul_of_nonneg_left hr13_le (mul_pos hs_pos hGmd).le
    have hlo_le_f0 : (1 - ε) * gravCoupling G m d L r_min 1 ≤ gravCoupling G m d L r_min 1 := by
      have hmul := mul_le_mul_of_nonneg_right (show 1 - ε ≤ 1 by linarith) hf₀_pos.le
      linarith
    exact ⟨hlo_le_f0.trans hf0_le_fs,
      hfs_le_sf0.trans (mul_le_mul_of_nonneg_right hs_hi hf₀_pos.le)⟩

private lemma gravCoupling_band_bit
    {G m d L ε s : ℝ} (r_min : ℝ) {b : Bool}
    (hG : 0 < G) (hm : 0 < m) (hd : 0 < d) (hL : 2 * d ≤ L)
    (hε_le : ε ≤ 1 / 4) (hs : |s - bitSign b| ≤ ε) :
    0 < gravCoupling G m d L r_min 1 ∧
    (if b then -(1 + ε) else 1 - ε) * gravCoupling G m d L r_min 1 ≤
      gravCoupling G m d L r_min (-s) ∧
    gravCoupling G m d L r_min (-s) ≤
      (if b then -(1 - ε) else 1 + ε) * gravCoupling G m d L r_min 1 := by
  cases b
  · have hneg : |(-s) - 1| ≤ ε := by
      have heq : (-s) - 1 = -(s - (-1)) := by ring
      rw [heq, abs_neg]
      simpa [bitSign] using hs
    have hb := gravCoupling_band_pos r_min hG hm hd hL hε_le hneg
    simpa using hb
  · have hpos : |s - 1| ≤ ε := by simpa [bitSign] using hs
    have hb := gravCoupling_band_pos r_min hG hm hd hL hε_le hpos
    refine ⟨hb.1, ?_, ?_⟩
    · simp only [ite_true]
      rw [gravCoupling_neg]
      linarith [hb.2.2]
    · simp only [ite_true]
      rw [gravCoupling_neg]
      linarith [hb.2.1]

theorem gravGateDrive_nand_margin
    (G m d L r_min ε s₁ s₂ : ℝ) (a b : Bool)
    (hG : 0 < G) (hm : 0 < m) (hd : 0 < d) (hL : 2 * d ≤ L)
    (hε_le : ε ≤ 1 / 4)
    (hs₁ : |s₁ - bitSign a| ≤ ε) (hs₂ : |s₂ - bitSign b| ≤ ε) :
    0 < gravCoupling G m d L r_min 1 ∧
    |gravGateDrive G m d L r_min s₁ s₂| ≤ (7 / 2 : ℝ) * gravCoupling G m d L r_min 1 ∧
    (nandBool a b = true →
      (1 / 2 : ℝ) * gravCoupling G m d L r_min 1 ≤ gravGateDrive G m d L r_min s₁ s₂) ∧
    (nandBool a b = false →
      gravGateDrive G m d L r_min s₁ s₂ ≤ -(1 / 2 : ℝ) * gravCoupling G m d L r_min 1) := by
  have hε_nonneg : 0 ≤ ε := (abs_nonneg _).trans hs₁
  have hb1 := gravCoupling_band_bit r_min hG hm hd hL hε_le hs₁
  have hb2 := gravCoupling_band_bit r_min hG hm hd hL hε_le hs₂
  set f₀ : ℝ := gravCoupling G m d L r_min 1
  have hf₀ : 0 < f₀ := hb1.1
  have hεf_lo : 0 ≤ ε * f₀ := mul_nonneg hε_nonneg hf₀.le
  have hεf_hi : ε * f₀ ≤ (1 / 4 : ℝ) * f₀ := mul_le_mul_of_nonneg_right hε_le hf₀.le
  have h1m : (1 - ε) * f₀ = f₀ - ε * f₀ := by ring
  have h1p : (1 + ε) * f₀ = f₀ + ε * f₀ := by ring
  have hn1p : (-(1 + ε)) * f₀ = -f₀ - ε * f₀ := by ring
  have hn1m : (-(1 - ε)) * f₀ = -f₀ + ε * f₀ := by ring
  unfold gravGateDrive
  cases a <;> cases b
  · have h1_lo : f₀ - ε * f₀ ≤ gravCoupling G m d L r_min (-s₁) := by
      have h := hb1.2.1
      change (1 - ε) * f₀ ≤ _ at h
      linarith
    have h1_hi : gravCoupling G m d L r_min (-s₁) ≤ f₀ + ε * f₀ := by
      have h := hb1.2.2
      change _ ≤ (1 + ε) * f₀ at h
      linarith
    have h2_lo : f₀ - ε * f₀ ≤ gravCoupling G m d L r_min (-s₂) := by
      have h := hb2.2.1
      change (1 - ε) * f₀ ≤ _ at h
      linarith
    have h2_hi : gravCoupling G m d L r_min (-s₂) ≤ f₀ + ε * f₀ := by
      have h := hb2.2.2
      change _ ≤ (1 + ε) * f₀ at h
      linarith
    refine ⟨hf₀, abs_le.mpr ⟨by linarith, by linarith⟩,
      fun _ => by linarith, fun h => Bool.noConfusion h⟩
  · have h1_lo : f₀ - ε * f₀ ≤ gravCoupling G m d L r_min (-s₁) := by
      have h := hb1.2.1
      change (1 - ε) * f₀ ≤ _ at h
      linarith
    have h1_hi : gravCoupling G m d L r_min (-s₁) ≤ f₀ + ε * f₀ := by
      have h := hb1.2.2
      change _ ≤ (1 + ε) * f₀ at h
      linarith
    have h2_lo : -f₀ - ε * f₀ ≤ gravCoupling G m d L r_min (-s₂) := by
      have h := hb2.2.1
      change (-(1 + ε)) * f₀ ≤ _ at h
      linarith
    have h2_hi : gravCoupling G m d L r_min (-s₂) ≤ -f₀ + ε * f₀ := by
      have h := hb2.2.2
      change _ ≤ (-(1 - ε)) * f₀ at h
      linarith
    refine ⟨hf₀, abs_le.mpr ⟨by linarith, by linarith⟩,
      fun _ => by linarith, fun h => Bool.noConfusion h⟩
  · have h1_lo : -f₀ - ε * f₀ ≤ gravCoupling G m d L r_min (-s₁) := by
      have h := hb1.2.1
      change (-(1 + ε)) * f₀ ≤ _ at h
      linarith
    have h1_hi : gravCoupling G m d L r_min (-s₁) ≤ -f₀ + ε * f₀ := by
      have h := hb1.2.2
      change _ ≤ (-(1 - ε)) * f₀ at h
      linarith
    have h2_lo : f₀ - ε * f₀ ≤ gravCoupling G m d L r_min (-s₂) := by
      have h := hb2.2.1
      change (1 - ε) * f₀ ≤ _ at h
      linarith
    have h2_hi : gravCoupling G m d L r_min (-s₂) ≤ f₀ + ε * f₀ := by
      have h := hb2.2.2
      change _ ≤ (1 + ε) * f₀ at h
      linarith
    refine ⟨hf₀, abs_le.mpr ⟨by linarith, by linarith⟩,
      fun _ => by linarith, fun h => Bool.noConfusion h⟩
  · have h1_lo : -f₀ - ε * f₀ ≤ gravCoupling G m d L r_min (-s₁) := by
      have h := hb1.2.1
      change (-(1 + ε)) * f₀ ≤ _ at h
      linarith
    have h1_hi : gravCoupling G m d L r_min (-s₁) ≤ -f₀ + ε * f₀ := by
      have h := hb1.2.2
      change _ ≤ (-(1 - ε)) * f₀ at h
      linarith
    have h2_lo : -f₀ - ε * f₀ ≤ gravCoupling G m d L r_min (-s₂) := by
      have h := hb2.2.1
      change (-(1 + ε)) * f₀ ≤ _ at h
      linarith
    have h2_hi : gravCoupling G m d L r_min (-s₂) ≤ -f₀ + ε * f₀ := by
      have h := hb2.2.2
      change _ ≤ (-(1 - ε)) * f₀ at h
      linarith
    refine ⟨hf₀, abs_le.mpr ⟨by linarith, by linarith⟩,
      fun h => Bool.noConfusion h, fun _ => by linarith⟩

def IsSwitchTrajectory (α F T : ℝ) (x : ℝ → ℝ) : Prop :=
  ∀ t ∈ Set.Icc (0 : ℝ) T, HasDerivAt x (α * x t * (1 - x t ^ 2) + F) t

def IsHoldTrajectory (α T : ℝ) (x : ℝ → ℝ) : Prop :=
  ∀ t ∈ Set.Icc (0 : ℝ) T, HasDerivAt x (α * x t * (1 - x t ^ 2)) t

def holdSol (α x₀ t : ℝ) : ℝ :=
  x₀ / Real.sqrt (x₀ ^ 2 + (1 - x₀ ^ 2) * Real.exp (-2 * α * t))

private lemma lower_barrier_of_hasDerivAt
    {f f' : ℝ → ℝ} {t₀ t₁ a : ℝ}
    (hf : ∀ t ∈ Set.Icc t₀ t₁, HasDerivAt f (f' t) t)
    (h0 : a ≤ f t₀)
    (hpos : ∀ t ∈ Set.Icc t₀ t₁, f t = a → 0 < f' t) :
    ∀ t ∈ Set.Icc t₀ t₁, a ≤ f t := by
  intro t₂ ht₂
  by_contra hlt
  push Not at hlt
  let S : Set ℝ := Set.Icc t₀ t₂ ∩ f ⁻¹' Set.Ici a
  have hSne : S.Nonempty := ⟨t₀, ⟨le_rfl, ht₂.1⟩, h0⟩
  have hSbdd : BddAbove S := ⟨t₂, fun t ht => ht.1.2⟩
  have hcont : ContinuousOn f (Set.Icc t₀ t₂) :=
    fun t ht => (hf t ⟨ht.1, ht.2.trans ht₂.2⟩).continuousAt.continuousWithinAt
  have hSclosed : IsClosed S :=
    hcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  set ts : ℝ := sSup S
  have hts_mem : ts ∈ S := hSclosed.csSup_mem hSne hSbdd
  have hts_ge : a ≤ f ts := hts_mem.2
  have hts_Icc : ts ∈ Set.Icc t₀ t₁ := ⟨hts_mem.1.1, hts_mem.1.2.trans ht₂.2⟩
  have hts_lt : ts < t₂ :=
    lt_of_le_of_ne hts_mem.1.2 fun heq => by
      rw [heq] at hts_ge
      linarith
  have hbelow : ∀ t ∈ Set.Ioo ts t₂, f t < a := by
    intro t ht
    by_contra hge
    push Not at hge
    have htS : t ∈ S := ⟨⟨hts_mem.1.1.trans ht.1.le, ht.2.le⟩, hge⟩
    have hle : t ≤ ts := le_csSup hSbdd htS
    linarith [ht.1]
  have hfts_eq : f ts = a := by
    refine le_antisymm ?_ hts_ge
    by_contra hgt
    push Not at hgt
    obtain ⟨δ, hδ_pos, hδ⟩ :=
      Metric.continuousAt_iff.mp (hf ts hts_Icc).continuousAt (f ts - a) (sub_pos.mpr hgt)
    set hstep : ℝ := min (δ / 2) ((t₂ - ts) / 2)
    have hh_pos : 0 < hstep := lt_min (half_pos hδ_pos) (half_pos (sub_pos.mpr hts_lt))
    have hh_le_δ : hstep ≤ δ / 2 := min_le_left _ _
    have hh_le_gap : hstep ≤ (t₂ - ts) / 2 := min_le_right _ _
    have hdist : dist (ts + hstep) ts < δ := by
      rw [Real.dist_eq, show ts + hstep - ts = hstep by ring, abs_of_pos hh_pos]
      linarith
    have hfdist := hδ hdist
    rw [Real.dist_eq] at hfdist
    have hlt_a := hbelow (ts + hstep) ⟨by linarith, by linarith⟩
    linarith [(abs_lt.mp hfdist).1]
  have hfp : 0 < f' ts := hpos ts hts_Icc hfts_eq
  have hslope := (hf ts hts_Icc).tendsto_slope_zero_right
  obtain ⟨δ, hδ_pos, hδ⟩ :=
    Metric.tendsto_nhdsWithin_nhds.mp hslope (f' ts / 2) (half_pos hfp)
  set h : ℝ := min (δ / 2) ((t₂ - ts) / 2)
  have hh_pos : 0 < h := lt_min (half_pos hδ_pos) (half_pos (sub_pos.mpr hts_lt))
  have hh_le_δ : h ≤ δ / 2 := min_le_left _ _
  have hh_le_gap : h ≤ (t₂ - ts) / 2 := min_le_right _ _
  have hh_dist : dist h 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hh_pos]
    linarith
  have hsd : |h⁻¹ * (f (ts + h) - f ts) - f' ts| < f' ts / 2 := by
    have hsd0 : dist (h⁻¹ • (f (ts + h) - f ts)) (f' ts) < f' ts / 2 := hδ hh_pos hh_dist
    rwa [Real.dist_eq, smul_eq_mul] at hsd0
  have hgt_zero : 0 < h⁻¹ * (f (ts + h) - f ts) := by linarith [(abs_lt.mp hsd).1]
  have hft_gt : f ts < f (ts + h) := by
    have hmul := mul_pos hh_pos hgt_zero
    have hcancel : h * (h⁻¹ * (f (ts + h) - f ts)) = f (ts + h) - f ts := by
      field_simp [hh_pos.ne']
    linarith
  have hlt_a := hbelow (ts + h) ⟨by linarith, by linarith⟩
  linarith [hfts_eq]

private lemma upper_barrier_of_hasDerivAt
    {f f' : ℝ → ℝ} {t₀ t₁ a : ℝ}
    (hf : ∀ t ∈ Set.Icc t₀ t₁, HasDerivAt f (f' t) t)
    (h0 : f t₀ ≤ a)
    (hneg : ∀ t ∈ Set.Icc t₀ t₁, f t = a → f' t < 0) :
    ∀ t ∈ Set.Icc t₀ t₁, f t ≤ a := by
  have hlow := lower_barrier_of_hasDerivAt (f := fun t => -f t) (f' := fun t => -f' t)
    (t₀ := t₀) (t₁ := t₁) (a := -a)
    (fun t ht => (hf t ht).fun_neg)
    (by linarith)
    (fun t ht h => by
      have heq : f t = a := by linarith
      linarith [hneg t ht heq])
  intro t ht
  linarith [hlow t ht]

private lemma cubic_drive_ge_tenth {y : ℝ} (hy_hi : y ≤ 1) :
    (1 / 10 : ℝ) ≤ y * (1 - y ^ 2) + 1 / 2 := by
  by_cases hy0 : 0 ≤ y
  · have h1 : 0 ≤ y * (1 - y ^ 2) := mul_nonneg hy0 (by nlinarith)
    linarith
  · push Not at hy0
    set u : ℝ := -y
    have hu : 0 < u := by linarith
    have hid : y * (1 - y ^ 2) + 1 / 2 - 1 / 10 =
        (u - 7 / 12) ^ 2 * (u + 7 / 6) + (1 / 48) * u + 13 / 4320 := by
      dsimp only [u]
      ring
    have hsq : 0 ≤ (u - 7 / 12) ^ 2 * (u + 7 / 6) :=
      mul_nonneg (sq_nonneg _) (by linarith)
    linarith

theorem bistable_switch_and_invariant_band
    (α F T s : ℝ) (x : ℝ → ℝ)
    (hs : s = 1 ∨ s = -1)
    (hF_lo : (1 / 2 : ℝ) * α ≤ s * F) (hF_hi : s * F ≤ (7 / 2 : ℝ) * α)
    (hT : 30 ≤ α * T)
    (hx : IsSwitchTrajectory α F T x) (hx0 : x 0 ∈ Set.Icc (-2 : ℝ) 2) :
    (∀ t ∈ Set.Icc (0 : ℝ) T, x t ∈ Set.Icc (-2 : ℝ) 2) ∧
    s * x T ∈ Set.Icc (1 : ℝ) 2 := by
  have hα_nonneg : 0 ≤ α := by linarith
  have hα_ne : α ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hT
    linarith
  have hα : 0 < α := lt_of_le_of_ne hα_nonneg hα_ne.symm
  have hT_pos : 0 < T := by nlinarith
  have hF_lo_raw : -(7 / 2 : ℝ) * α ≤ F := by
    rcases hs with rfl | rfl <;> linarith
  have hF_hi_raw : F ≤ (7 / 2 : ℝ) * α := by
    rcases hs with rfl | rfl <;> linarith
  have hband : ∀ t ∈ Set.Icc (0 : ℝ) T, x t ∈ Set.Icc (-2 : ℝ) 2 := by
    have hlo := lower_barrier_of_hasDerivAt hx hx0.1 fun t _ hxt => by
      rw [hxt]
      linarith
    have hhi := upper_barrier_of_hasDerivAt hx hx0.2 fun t _ hxt => by
      rw [hxt]
      linarith
    exact fun t ht => ⟨hlo t ht, hhi t ht⟩
  refine ⟨hband, ?_⟩
  let y : ℝ → ℝ := fun t => s * x t
  have hy_deriv : ∀ t ∈ Set.Icc (0 : ℝ) T, HasDerivAt y (α * y t * (1 - y t ^ 2) + s * F) t := by
    intro t ht
    have hd := (hx t ht).const_mul s
    convert hd using 1
    dsimp only [y]
    rcases hs with rfl | rfl <;> ring
  have hy0_lo : -2 ≤ y 0 := by
    dsimp only [y]
    rcases hs with rfl | rfl <;> linarith [hx0.1, hx0.2]
  have hyT_hi : y T ≤ 2 := by
    have hT_band := hband T ⟨hT_pos.le, le_rfl⟩
    dsimp only [y]
    rcases hs with rfl | rfl <;> linarith [hT_band.1, hT_band.2]
  refine ⟨?_, hyT_hi⟩
  by_contra hyT_lt
  push Not at hyT_lt
  have hall_lt : ∀ t ∈ Set.Icc (0 : ℝ) T, y t < 1 := by
    intro t₀ ht₀
    by_contra ht₀_ge
    push Not at ht₀_ge
    have hstay := lower_barrier_of_hasDerivAt
      (f := y) (f' := fun t => α * y t * (1 - y t ^ 2) + s * F) (t₀ := t₀) (t₁ := T) (a := 1)
      (fun t ht => hy_deriv t ⟨ht₀.1.trans ht.1, ht.2⟩)
      ht₀_ge
      (fun t _ hyt => by
        rw [hyt]
        linarith)
    have h1 := hstay T ⟨ht₀.2, le_rfl⟩
    linarith
  have hcont : ContinuousOn y (Set.Icc (0 : ℝ) T) :=
    fun t ht => (hy_deriv t ht).continuousAt.continuousWithinAt
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope y
    (fun t => α * y t * (1 - y t ^ 2) + s * F)
    hT_pos hcont (fun t ht => hy_deriv t (Set.Ioo_subset_Icc_self ht))
  have hyc_le : y c ≤ 1 := (hall_lt c (Set.Ioo_subset_Icc_self hc)).le
  have hcubic := cubic_drive_ge_tenth hyc_le
  have hvel : (1 / 10 : ℝ) * α ≤ α * y c * (1 - y c ^ 2) + s * F := by
    have h1 := mul_le_mul_of_nonneg_left hcubic hα.le
    linarith
  rw [hslope, sub_zero, le_div_iff₀ hT_pos] at hvel
  nlinarith

private def clamp2 (x : ℝ) : ℝ :=
  max (-2) (min 2 x)

private def clampedSwitchField (α F x : ℝ) : ℝ :=
  α * clamp2 x * (1 - clamp2 x ^ 2) + F

private lemma clamp2_mem (x : ℝ) : clamp2 x ∈ Set.Icc (-2 : ℝ) 2 := by
  unfold clamp2
  exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

private lemma clamp2_eq_self {x : ℝ} (hx : x ∈ Set.Icc (-2 : ℝ) 2) : clamp2 x = x := by
  unfold clamp2
  rw [min_eq_right hx.2, max_eq_right hx.1]

private lemma abs_clamp2_sub_le (x y : ℝ) : |clamp2 x - clamp2 y| ≤ |x - y| := by
  have hmono : ∀ a b : ℝ, a ≤ b → clamp2 a ≤ clamp2 b :=
    fun a b hab => max_le_max_left (-2) (min_le_min_left 2 hab)
  have hsub : ∀ a b : ℝ, a ≤ b → clamp2 b - clamp2 a ≤ b - a := by
    intro a b hab
    by_cases hb : b ≤ -2
    · have ha : a ≤ -2 := hab.trans hb
      have hca : clamp2 a = -2 := by
        unfold clamp2
        rw [min_eq_right (by linarith), max_eq_left ha]
      have hcb : clamp2 b = -2 := by
        unfold clamp2
        rw [min_eq_right (by linarith), max_eq_left hb]
      linarith
    · push Not at hb
      by_cases ha2 : 2 ≤ a
      · have hb2 : 2 ≤ b := ha2.trans hab
        have hca : clamp2 a = 2 := by
          unfold clamp2
          rw [min_eq_left ha2, max_eq_right (by norm_num)]
        have hcb : clamp2 b = 2 := by
          unfold clamp2
          rw [min_eq_left hb2, max_eq_right (by norm_num)]
        linarith
      · push Not at ha2
        have hcb_le : clamp2 b ≤ b := by
          unfold clamp2
          exact max_le hb.le (min_le_right 2 b)
        have hca_ge : a ≤ clamp2 a := by
          unfold clamp2
          exact le_max_of_le_right (le_min ha2.le le_rfl)
        linarith
  rcases le_total x y with hxy | hyx
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (hmono x y hxy)),
      abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hxy)]
    exact hsub x y hxy
  · rw [abs_of_nonneg (sub_nonneg.mpr (hmono y x hyx)),
      abs_of_nonneg (sub_nonneg.mpr hyx)]
    exact hsub y x hyx

private lemma lipschitzWith_clampedSwitchField {α F : ℝ} (hα : 0 < α) :
    LipschitzWith ⟨11 * α, by positivity⟩ (clampedSwitchField α F) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [Real.dist_eq, Real.dist_eq]
  set u : ℝ := clamp2 x
  set v : ℝ := clamp2 y
  have hu := clamp2_mem x
  have hv := clamp2_mem y
  have hdiff : clampedSwitchField α F x - clampedSwitchField α F y =
      α * (u - v) * (1 - (u ^ 2 + u * v + v ^ 2)) := by
    unfold clampedSwitchField
    dsimp only [u, v]
    ring
  have hquad_lo : 0 ≤ u ^ 2 + u * v + v ^ 2 := by
    nlinarith [sq_nonneg (u + v / 2), sq_nonneg v]
  have hquad_hi : u ^ 2 + u * v + v ^ 2 ≤ 12 := by
    have huv : u * v ≤ 4 := by nlinarith [hu.1, hu.2, hv.1, hv.2, sq_nonneg (u - v)]
    nlinarith [hu.1, hu.2, hv.1, hv.2]
  have hfac : |1 - (u ^ 2 + u * v + v ^ 2)| ≤ 11 :=
    abs_le.mpr ⟨by linarith, by linarith⟩
  rw [hdiff, abs_mul, abs_mul, abs_of_pos hα]
  change α * |u - v| * |1 - (u ^ 2 + u * v + v ^ 2)| ≤ (11 * α) * |x - y|
  calc
    α * |u - v| * |1 - (u ^ 2 + u * v + v ^ 2)|
      ≤ α * |u - v| * 11 := mul_le_mul_of_nonneg_left hfac (by positivity)
    _ = (11 * α) * |u - v| := by ring
    _ ≤ (11 * α) * |x - y| := mul_le_mul_of_nonneg_left (abs_clamp2_sub_le x y) (by positivity)

private lemma norm_clampedSwitchField_le {α F : ℝ} (hα : 0 < α) (hF : |F| ≤ (7 / 2 : ℝ) * α)
    (x : ℝ) : ‖clampedSwitchField α F x‖ ≤ ‖x‖ + (19 / 2 : ℝ) * α := by
  rw [Real.norm_eq_abs, Real.norm_eq_abs]
  set u : ℝ := clamp2 x
  have hu := clamp2_mem x
  have hcu : |u * (1 - u ^ 2)| ≤ 6 := by
    have hu_abs : |u| ≤ 2 := abs_le.mpr hu
    have h1u2 : |1 - u ^ 2| ≤ 3 := abs_le.mpr ⟨by nlinarith [hu.1, hu.2], by nlinarith [sq_nonneg u]⟩
    rw [abs_mul]
    nlinarith [abs_nonneg u, abs_nonneg (1 - u ^ 2)]
  have h1 : |clampedSwitchField α F x| ≤ 6 * α + |F| := by
    unfold clampedSwitchField
    have htri := abs_add_le (α * u * (1 - u ^ 2)) F
    have hmul : |α * u * (1 - u ^ 2)| = α * |u * (1 - u ^ 2)| := by
      rw [mul_assoc, abs_mul, abs_of_pos hα]
    have h2 : α * |u * (1 - u ^ 2)| ≤ 6 * α := by nlinarith
    dsimp only [u] at h2 hmul htri
    linarith
  linarith [abs_nonneg x]

private lemma exists_local_ode_step_real
    {V : ℝ → ℝ} {K : NNReal} {M : ℝ}
    (hK : LipschitzWith K V) (hM : 0 ≤ M) (hgrow : ∀ z : ℝ, ‖V z‖ ≤ ‖z‖ + M)
    (t₀ z₀ : ℝ) :
    ∃ α : ℝ → ℝ, α t₀ = z₀ ∧
      ∀ t ∈ Set.Ioo (t₀ - 1 / 2) (t₀ + 1 / 2), HasDerivAt α (V (α t)) t := by
  set aVal : ℝ := ‖z₀‖ + M + 1
  have ha_nonneg : 0 ≤ aVal := by positivity
  set a : NNReal := ⟨aVal, ha_nonneg⟩
  set L : NNReal := ⟨2 * aVal, by positivity⟩
  have ht₀ : t₀ ∈ Set.Icc (t₀ - 1 / 2) (t₀ + 1 / 2) := ⟨by linarith, by linarith⟩
  have hpl : IsPicardLindelof (fun _ => V) (⟨t₀, ht₀⟩ : Set.Icc (t₀ - 1 / 2) (t₀ + 1 / 2))
      z₀ a 0 L K := by
    apply IsPicardLindelof.of_time_independent
    · intro z hz
      rw [Metric.mem_closedBall, dist_eq_norm] at hz
      have hzn : ‖z‖ ≤ ‖z - z₀‖ + ‖z₀‖ := norm_le_norm_sub_add z z₀
      have hza : ‖z - z₀‖ ≤ aVal := hz
      have hVz := hgrow z
      change ‖V z‖ ≤ 2 * aVal
      dsimp only [aVal] at hza ⊢
      linarith
    · exact hK.lipschitzOnWith
    · change (2 * aVal) * max ((t₀ + 1 / 2) - t₀) (t₀ - (t₀ - 1 / 2)) ≤ aVal - 0
      have hmax : max ((t₀ + 1 / 2) - t₀) (t₀ - (t₀ - 1 / 2)) = 1 / 2 := by
        have h1 : (t₀ + 1 / 2) - t₀ = 1 / 2 := by ring
        have h2 : t₀ - (t₀ - 1 / 2) = 1 / 2 := by ring
        rw [h1, h2, max_self]
      rw [hmax]
      linarith
  obtain ⟨α, hα0, hαd⟩ := hpl.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  refine ⟨α, hα0, fun t ht => ?_⟩
  exact (hαd t (Set.Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)

private lemma exists_ode_solution_Ioo_nat_real
    {V : ℝ → ℝ} {K : NNReal} {M : ℝ}
    (hK : LipschitzWith K V) (hM : 0 ≤ M) (hgrow : ∀ z : ℝ, ‖V z‖ ≤ ‖z‖ + M)
    (z₀ : ℝ) :
    ∀ N : ℕ, ∃ α : ℝ → ℝ, α 0 = z₀ ∧
      ∀ t ∈ Set.Ioo (-((N : ℝ) / 4 + 1 / 2)) ((N : ℝ) / 4 + 1 / 2),
        HasDerivAt α (V (α t)) t := by
  intro N
  induction N with
  | zero =>
    simpa using exists_local_ode_step_real hK hM hgrow 0 z₀
  | succ N ih =>
    obtain ⟨α, hα0, hαd⟩ := ih
    set R : ℝ := (N : ℝ) / 4 + 1 / 2 with hR_def
    have hR : (1 / 2 : ℝ) ≤ R := by
      have hN0 : (0 : ℝ) ≤ (N : ℝ) / 4 := by positivity
      linarith [hR_def]
    set tR : ℝ := R - 1 / 4 with htR_def
    set tL : ℝ := -R + 1 / 4 with htL_def
    obtain ⟨βR, hβR0, hβRd⟩ := exists_local_ode_step_real hK hM hgrow tR (α tR)
    obtain ⟨βL, hβL0, hβLd⟩ := exists_local_ode_step_real hK hM hgrow tL (α tL)
    have hR_eq : Set.EqOn α βR (Set.Ioo (max (-R) (R - 3 / 4)) R) := by
      apply ODE_solution_unique_of_mem_Ioo (v := fun _ => V) (s := fun _ => Set.univ) (K := K)
        (t₀ := tR)
      · intro _ _
        exact hK.lipschitzOnWith
      · constructor
        · exact max_lt (by linarith [htR_def, hR]) (by linarith [htR_def])
        · linarith [htR_def]
      · intro t ht
        exact ⟨hαd t ⟨lt_of_le_of_lt (le_max_left _ _) ht.1, ht.2⟩, trivial⟩
      · intro t ht
        refine ⟨hβRd t ⟨?_, ?_⟩, trivial⟩
        · have : R - 3 / 4 < t := lt_of_le_of_lt (le_max_right _ _) ht.1
          linarith [htR_def]
        · linarith [htR_def, ht.2]
      · exact hβR0.symm
    have hL_eq : Set.EqOn α βL (Set.Ioo (-R) (min R (-R + 3 / 4))) := by
      apply ODE_solution_unique_of_mem_Ioo (v := fun _ => V) (s := fun _ => Set.univ) (K := K)
        (t₀ := tL)
      · intro _ _
        exact hK.lipschitzOnWith
      · constructor
        · linarith [htL_def]
        · exact lt_min (by linarith [htL_def, hR]) (by linarith [htL_def])
      · intro t ht
        exact ⟨hαd t ⟨ht.1, lt_of_lt_of_le ht.2 (min_le_left _ _)⟩, trivial⟩
      · intro t ht
        refine ⟨hβLd t ⟨?_, ?_⟩, trivial⟩
        · linarith [htL_def, ht.1]
        · have : t < -R + 3 / 4 := lt_of_lt_of_le ht.2 (min_le_right _ _)
          linarith [htL_def]
      · exact hβL0.symm
    let γ : ℝ → ℝ := fun s => if s ≤ tL then βL s else if s < tR then α s else βR s
    refine ⟨γ, ?_, ?_⟩
    · dsimp only [γ]
      have h0L : ¬ (0 : ℝ) ≤ tL := by linarith [htL_def, hR]
      have h0R : (0 : ℝ) < tR := by linarith [htR_def, hR]
      rw [ite_eq_right h0L, ite_eq_left h0R]
      exact hα0
    · intro t ht
      have hR_succ : ((N + 1 : ℕ) : ℝ) / 4 + 1 / 2 = R + 1 / 4 := by
        push_cast
        linarith [hR_def]
      rw [hR_succ] at ht
      by_cases htM : tL < t ∧ t < tR
      · have heq : γ =ᶠ[nhds t] α := by
          filter_upwards [isOpen_Ioo.mem_nhds htM] with s hs
          dsimp only [γ]
          rw [ite_eq_right (not_le.mpr hs.1), ite_eq_left hs.2]
        have hd := hαd t ⟨by linarith [htL_def, htM.1], by linarith [htR_def, htM.2]⟩
        rw [heq.eq_of_nhds]
        exact hd.congr_of_eventuallyEq heq
      · rcases le_or_gt t tL with htL | htLgt
        · have htU : t ∈ Set.Ioo (-(R + 1 / 4)) (min tR (-R + 3 / 4)) :=
            ⟨ht.1, lt_min (by linarith [htL_def, htR_def, hR, htL])
              (by linarith [htL_def, htL])⟩
          have heq : γ =ᶠ[nhds t] βL := by
            filter_upwards [isOpen_Ioo.mem_nhds htU] with s hs
            dsimp only [γ]
            by_cases hsL : s ≤ tL
            · rw [ite_eq_left hsL]
            · have hsR : s < tR := lt_of_lt_of_le hs.2 (min_le_left _ _)
              rw [ite_eq_right hsL, ite_eq_left hsR]
              have hsO : s ∈ Set.Ioo (-R) (min R (-R + 3 / 4)) :=
                ⟨by linarith [htL_def, not_le.mp hsL],
                  lt_min (by linarith [htR_def, hsR])
                    (lt_of_lt_of_le hs.2 (min_le_right _ _))⟩
              exact hL_eq hsO
          have hd := hβLd t ⟨by linarith [htL_def, ht.1], by linarith [htL_def, htL]⟩
          rw [heq.eq_of_nhds]
          exact hd.congr_of_eventuallyEq heq
        · have htR : tR ≤ t := not_lt.mp fun hlt => htM ⟨htLgt, hlt⟩
          have htU : t ∈ Set.Ioo (max tL (R - 3 / 4)) (R + 1 / 4) :=
            ⟨max_lt (by linarith [htL_def, htR_def, hR, htR])
              (by linarith [htR_def, htR]), ht.2⟩
          have heq : γ =ᶠ[nhds t] βR := by
            filter_upwards [isOpen_Ioo.mem_nhds htU] with s hs
            dsimp only [γ]
            have hsL : ¬ s ≤ tL := not_le.mpr (lt_of_le_of_lt (le_max_left _ _) hs.1)
            rw [ite_eq_right hsL]
            by_cases hsR : s < tR
            · rw [ite_eq_left hsR]
              have hsO : s ∈ Set.Ioo (max (-R) (R - 3 / 4)) R :=
                ⟨max_lt (by linarith [htL_def, not_le.mp hsL])
                  (lt_of_le_of_lt (le_max_right _ _) hs.1),
                  by linarith [htR_def, hsR]⟩
              exact hR_eq hsO
            · rw [ite_eq_right hsR]
          have hd := hβRd t ⟨by linarith [htR_def, htR], by linarith [htR_def, ht.2]⟩
          rw [heq.eq_of_nhds]
          exact hd.congr_of_eventuallyEq heq

private lemma exists_global_ode_solution_real
    {V : ℝ → ℝ} {K : NNReal} {M : ℝ}
    (hK : LipschitzWith K V) (hM : 0 ≤ M) (hgrow : ∀ z : ℝ, ‖V z‖ ≤ ‖z‖ + M)
    (z₀ : ℝ) :
    ∃ f : ℝ → ℝ, f 0 = z₀ ∧ ∀ t : ℝ, HasDerivAt f (V (f t)) t := by
  have hN := exists_ode_solution_Ioo_nat_real hK hM hgrow z₀
  choose α hα0 hαd using hN
  have hcompat : ∀ M₁ M₂ : ℕ, M₁ ≤ M₂ →
      ∀ s ∈ Set.Ioo (-((M₁ : ℝ) / 4 + 1 / 2)) ((M₁ : ℝ) / 4 + 1 / 2), α M₁ s = α M₂ s := by
    intro M₁ M₂ hle s hs
    have hM12 : (M₁ : ℝ) ≤ (M₂ : ℝ) := Nat.cast_le.mpr hle
    exact ODE_solution_unique_of_mem_Ioo (v := fun _ => V) (s := fun _ => Set.univ) (K := K)
      (t₀ := 0)
      (fun _ _ => hK.lipschitzOnWith)
      ⟨by linarith [show (0 : ℝ) ≤ (M₁ : ℝ) / 4 by positivity], by positivity⟩
      (fun t ht => ⟨hαd M₁ t ht, trivial⟩)
      (fun t ht => ⟨hαd M₂ t ⟨by linarith [ht.1], by linarith [ht.2]⟩, trivial⟩)
      ((hα0 M₁).trans (hα0 M₂).symm) hs
  let idx : ℝ → ℕ := fun t => 4 * (Nat.ceil |t| + 1)
  have hidx_gt : ∀ t : ℝ, |t| + 1 < (idx t : ℝ) / 4 + 1 / 2 := by
    intro t
    dsimp only [idx]
    push_cast
    have hceil : |t| ≤ (Nat.ceil |t| : ℝ) := Nat.le_ceil |t|
    linarith
  let f : ℝ → ℝ := fun t => α (idx t) t
  refine ⟨f, ?_, ?_⟩
  · dsimp only [f]
    exact hα0 (idx 0)
  · intro t
    set N := idx t
    have hNgt : |t| + 1 < (N : ℝ) / 4 + 1 / 2 := hidx_gt t
    have heq : f =ᶠ[nhds t] α N := by
      filter_upwards [isOpen_Ioo.mem_nhds
        (show t ∈ Set.Ioo (t - 1 / 2) (t + 1 / 2) by constructor <;> linarith)] with s hs
      dsimp only [f]
      have hs_abs : |s| < |t| + 1 := by
        rw [abs_lt]
        have ht_le : -|t| ≤ t ∧ t ≤ |t| := ⟨neg_abs_le t, le_abs_self t⟩
        constructor <;> linarith [hs.1, hs.2]
      have hsN : s ∈ Set.Ioo (-((N : ℝ) / 4 + 1 / 2)) ((N : ℝ) / 4 + 1 / 2) :=
        abs_lt.mp (lt_trans hs_abs hNgt)
      have hsS : s ∈ Set.Ioo (-((idx s : ℝ) / 4 + 1 / 2)) ((idx s : ℝ) / 4 + 1 / 2) :=
        abs_lt.mp (lt_trans (by linarith [abs_nonneg s]) (hidx_gt s))
      rcases le_total (idx s) N with hle | hle
      · exact hcompat (idx s) N hle s hsS
      · exact (hcompat N (idx s) hle s hsN).symm
    have htN : t ∈ Set.Ioo (-((N : ℝ) / 4 + 1 / 2)) ((N : ℝ) / 4 + 1 / 2) :=
      abs_lt.mp (lt_trans (by linarith [abs_nonneg t]) hNgt)
    have hd := hαd N t htN
    rw [heq.eq_of_nhds]
    exact hd.congr_of_eventuallyEq heq

theorem bistable_switch_trajectory_exists
    (α F T x₀ : ℝ)
    (hF : |F| ≤ (7 / 2 : ℝ) * α)
    (hx₀ : x₀ ∈ Set.Icc (-2 : ℝ) 2) :
    ∃ x : ℝ → ℝ,
      x 0 = x₀ ∧
      IsSwitchTrajectory α F T x ∧
      ∀ t ∈ Set.Icc (0 : ℝ) T, x t ∈ Set.Icc (-2 : ℝ) 2 := by
  have hα_nonneg : 0 ≤ α := by linarith [abs_nonneg F]
  rcases eq_or_lt_of_le hα_nonneg with hα0 | hα
  · subst hα0
    have hF0 : F = 0 := abs_nonpos_iff.mp (by linarith)
    subst hF0
    refine ⟨fun _ => x₀, rfl, fun t _ => ?_, fun _ _ => hx₀⟩
    simpa using hasDerivAt_const t x₀
  · have hF_bounds := abs_le.mp hF
    obtain ⟨x, hx0_eq, hxd⟩ := exists_global_ode_solution_real
      (lipschitzWith_clampedSwitchField (F := F) hα)
      (by positivity : 0 ≤ (19 / 2 : ℝ) * α)
      (norm_clampedSwitchField_le hα hF) x₀
    have hband : ∀ t ∈ Set.Icc (0 : ℝ) T, x t ∈ Set.Icc (-2 : ℝ) 2 := by
      have hlo := lower_barrier_of_hasDerivAt
        (f := x) (f' := fun t => clampedSwitchField α F (x t)) (t₀ := 0) (t₁ := T) (a := -2)
        (fun t _ => hxd t)
        (hx0_eq ▸ hx₀.1)
        (fun t _ hxt => by
          unfold clampedSwitchField
          rw [hxt, clamp2_eq_self (by norm_num : (-2 : ℝ) ∈ Set.Icc (-2 : ℝ) 2)]
          linarith [hF_bounds.1])
      have hhi := upper_barrier_of_hasDerivAt
        (f := x) (f' := fun t => clampedSwitchField α F (x t)) (t₀ := 0) (t₁ := T) (a := 2)
        (fun t _ => hxd t)
        (hx0_eq ▸ hx₀.2)
        (fun t _ hxt => by
          unfold clampedSwitchField
          rw [hxt, clamp2_eq_self (by norm_num : (2 : ℝ) ∈ Set.Icc (-2 : ℝ) 2)]
          linarith [hF_bounds.2])
      exact fun t ht => ⟨hlo t ht, hhi t ht⟩
    refine ⟨x, hx0_eq, fun t ht => ?_, hband⟩
    have hcl : clampedSwitchField α F (x t) = α * x t * (1 - x t ^ 2) + F := by
      unfold clampedSwitchField
      rw [clamp2_eq_self (hband t ht)]
    simpa only [hcl] using hxd t

theorem bistable_hold_exact_solution_and_contraction
    (α T : ℝ) (hα : 0 < α) :
    (∀ x₀ : ℝ,
      IsHoldTrajectory α T (holdSol α x₀) ∧
      holdSol α x₀ 0 = x₀ ∧
      ∀ t ∈ Set.Icc (0 : ℝ) T, 0 < x₀ ^ 2 + (1 - x₀ ^ 2) * Real.exp (-2 * α * t)) ∧
    (∀ s : ℝ, (s = 1 ∨ s = -1) →
      ∀ x : ℝ → ℝ, IsHoldTrajectory α T x → s * x 0 ∈ Set.Icc (1 / 2 : ℝ) 2 →
        ∀ t ∈ Set.Icc (0 : ℝ) T,
          s * x t ∈ Set.Icc (1 / 2 : ℝ) 2 ∧
          (x t - s) ^ 2 ≤ Real.exp (-(3 / 2 : ℝ) * α * t) * (x 0 - s) ^ 2) := by
  constructor
  · intro x₀
    have hD_pos : ∀ t ∈ Set.Icc (0 : ℝ) T,
        0 < x₀ ^ 2 + (1 - x₀ ^ 2) * Real.exp (-2 * α * t) := by
      intro t ht
      have hexp_le : Real.exp (-2 * α * t) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [ht.1])
      have hexp_pos : 0 < Real.exp (-2 * α * t) := Real.exp_pos _
      have hrew : x₀ ^ 2 + (1 - x₀ ^ 2) * Real.exp (-2 * α * t) =
          x₀ ^ 2 * (1 - Real.exp (-2 * α * t)) + Real.exp (-2 * α * t) := by ring
      rw [hrew]
      nlinarith [sq_nonneg x₀]
    refine ⟨?_, ?_, hD_pos⟩
    · intro t ht
      set D : ℝ → ℝ := fun τ => x₀ ^ 2 + (1 - x₀ ^ 2) * Real.exp (-2 * α * τ)
      have hDt_pos : 0 < D t := hD_pos t ht
      have hRt_pos : 0 < Real.sqrt (D t) := Real.sqrt_pos.mpr hDt_pos
      have hRt_sq : Real.sqrt (D t) ^ 2 = D t := Real.sq_sqrt hDt_pos.le
      have hlin : HasDerivAt (fun τ : ℝ => -2 * α * τ) (-2 * α) t := by
        simpa using (hasDerivAt_id t).const_mul (-2 * α)
      have hexp : HasDerivAt (fun τ : ℝ => Real.exp (-2 * α * τ))
          (Real.exp (-2 * α * t) * (-2 * α)) t :=
        (Real.hasDerivAt_exp (-2 * α * t)).comp t hlin
      have hD : HasDerivAt D ((1 - x₀ ^ 2) * (Real.exp (-2 * α * t) * (-2 * α))) t :=
        (hexp.const_mul (1 - x₀ ^ 2)).const_add (x₀ ^ 2)
      have hR : HasDerivAt (fun τ => Real.sqrt (D τ))
          (1 / (2 * Real.sqrt (D t)) *
            ((1 - x₀ ^ 2) * (Real.exp (-2 * α * t) * (-2 * α)))) t :=
        (Real.hasDerivAt_sqrt hDt_pos.ne').comp t hD
      have hinv := (hR.inv hRt_pos.ne').const_mul x₀
      have hfun : holdSol α x₀ = fun τ => x₀ * (Real.sqrt (D τ))⁻¹ := by
        ext τ
        unfold holdSol
        dsimp only [D]
        rw [div_eq_mul_inv]
      rw [hfun]
      convert hinv using 1
      have hlhs : α * (x₀ * (Real.sqrt (D t))⁻¹) * (1 - (x₀ * (Real.sqrt (D t))⁻¹) ^ 2) =
          α * x₀ * (D t - x₀ ^ 2) / Real.sqrt (D t) ^ 3 := by
        field_simp [hRt_pos.ne']
        rw [hRt_sq]
      have hrhs : x₀ * (-(1 / (2 * Real.sqrt (D t)) *
          ((1 - x₀ ^ 2) * (Real.exp (-2 * α * t) * (-2 * α)))) / Real.sqrt (D t) ^ 2) =
          α * x₀ * (D t - x₀ ^ 2) / Real.sqrt (D t) ^ 3 := by
        have hD_sub : D t - x₀ ^ 2 = (1 - x₀ ^ 2) * Real.exp (-2 * α * t) := by
          dsimp only [D]
          ring
        rw [hD_sub]
        field_simp [hRt_pos.ne']
      rw [hlhs, hrhs]
    · unfold holdSol
      simp
  · intro s hs x hx hx0
    let y : ℝ → ℝ := fun t => s * x t
    have hy_deriv : ∀ t ∈ Set.Icc (0 : ℝ) T, HasDerivAt y (α * y t * (1 - y t ^ 2)) t := by
      intro t ht
      have hd := (hx t ht).const_mul s
      convert hd using 1
      dsimp only [y]
      rcases hs with rfl | rfl <;> ring
    have hy_band : ∀ t ∈ Set.Icc (0 : ℝ) T, y t ∈ Set.Icc (1 / 2 : ℝ) 2 := by
      have hlo := lower_barrier_of_hasDerivAt hy_deriv hx0.1 fun t _ hyt => by
        rw [hyt]
        linarith
      have hhi := upper_barrier_of_hasDerivAt hy_deriv hx0.2 fun t _ hyt => by
        rw [hyt]
        linarith
      exact fun t ht => ⟨hlo t ht, hhi t ht⟩
    let W : ℝ → ℝ := fun τ => Real.exp ((3 / 2 : ℝ) * α * τ) * (x τ - s) ^ 2
    let W' : ℝ → ℝ := fun τ =>
      Real.exp ((3 / 2 : ℝ) * α * τ) * α * (x τ - s) ^ 2 *
        (3 / 2 - 2 * y τ * (y τ + 1))
    have hW_deriv : ∀ τ ∈ Set.Icc (0 : ℝ) T, HasDerivAt W (W' τ) τ := by
      intro τ hτ
      have hlin : HasDerivAt (fun u : ℝ => (3 / 2 : ℝ) * α * u) ((3 / 2 : ℝ) * α) τ := by
        simpa using (hasDerivAt_id τ).const_mul ((3 / 2 : ℝ) * α)
      have h1 : HasDerivAt (fun u : ℝ => Real.exp ((3 / 2 : ℝ) * α * u))
          (Real.exp ((3 / 2 : ℝ) * α * τ) * ((3 / 2 : ℝ) * α)) τ :=
        (Real.hasDerivAt_exp ((3 / 2 : ℝ) * α * τ)).comp τ hlin
      have h2 : HasDerivAt (fun u : ℝ => (x u - s) ^ 2)
          (2 * (x τ - s) * (α * x τ * (1 - x τ ^ 2))) τ := by
        simpa using ((hx τ hτ).sub_const s).fun_pow 2
      have hprod := h1.fun_mul h2
      convert hprod using 1
      dsimp only [W', y]
      rcases hs with rfl | rfl <;> ring
    have hW_nonpos : ∀ τ ∈ Set.Icc (0 : ℝ) T, W' τ ≤ 0 := by
      intro τ hτ
      dsimp only [W']
      have hyτ := (hy_band τ hτ).1
      have hfac : 3 / 2 - 2 * y τ * (y τ + 1) ≤ 0 := by nlinarith
      have hpref : 0 ≤ Real.exp ((3 / 2 : ℝ) * α * τ) * α * (x τ - s) ^ 2 := by positivity
      exact mul_nonpos_of_nonneg_of_nonpos hpref hfac
    have hanti : AntitoneOn W (Set.Icc (0 : ℝ) T) :=
      antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 T)
        (fun τ hτ => (hW_deriv τ hτ).continuousAt.continuousWithinAt)
        (fun τ hτ => (hW_deriv τ (interior_subset hτ)).hasDerivWithinAt)
        (fun τ hτ => hW_nonpos τ (interior_subset hτ))
    intro t ht
    refine ⟨hy_band t ht, ?_⟩
    have hWt : W t ≤ W 0 := hanti ⟨le_rfl, ht.1.trans ht.2⟩ ht ht.1
    dsimp only [W] at hWt
    simp only [mul_zero, Real.exp_zero, one_mul] at hWt
    have hmul := mul_le_mul_of_nonneg_left hWt (Real.exp_pos (-(3 / 2 : ℝ) * α * t)).le
    have hcancel : Real.exp (-(3 / 2 : ℝ) * α * t) *
        (Real.exp ((3 / 2 : ℝ) * α * t) * (x t - s) ^ 2) = (x t - s) ^ 2 := by
      rw [← mul_assoc, ← Real.exp_add,
        show -(3 / 2 : ℝ) * α * t + (3 / 2 : ℝ) * α * t = 0 by ring, Real.exp_zero, one_mul]
    linarith

set_option genInjectivity false in
set_option genSizeOfSpec false in
inductive NandCircuit (n : ℕ) : Type
  | input (i : Fin n) : NandCircuit n
  | nand (l r : NandCircuit n) : NandCircuit n

def evalCircuit {n : ℕ} (env : Fin n → Bool) : NandCircuit n → Bool
  | .input i => env i
  | .nand l r => nandBool (evalCircuit env l) (evalCircuit env r)

def GravGateStep (G m d L r_min T_sw T_hd : ℝ) (s₁ s₂ x₀ x_out : ℝ) : Prop :=
  x₀ ∈ Set.Icc (-2 : ℝ) 2 ∧
  ∃ (x_sw x_hd : ℝ → ℝ),
    x_sw 0 = x₀ ∧
    IsSwitchTrajectory (gravCoupling G m d L r_min 1)
      (gravGateDrive G m d L r_min s₁ s₂) T_sw x_sw ∧
    x_hd 0 = x_sw T_sw ∧
    IsHoldTrajectory (gravCoupling G m d L r_min 1) T_hd x_hd ∧
    x_hd T_hd = x_out

def GravCircuitEval {n : ℕ} (G m d L r_min T_sw T_hd : ℝ)
    (inputs : Fin n → ℝ) : NandCircuit n → ℝ → Prop
  | .input i, x_out => x_out = inputs i
  | .nand l r, x_out =>
      ∃ s₁ s₂ x₀ : ℝ,
        GravCircuitEval G m d L r_min T_sw T_hd inputs l s₁ ∧
        GravCircuitEval G m d L r_min T_sw T_hd inputs r s₂ ∧
        GravGateStep G m d L r_min T_sw T_hd s₁ s₂ x₀ x_out

private lemma switch_hold_step_exists_and_contract
    {α F T_sw T_hd ε s x₀ : ℝ}
    (hα : 0 < α) (hs : s = 1 ∨ s = -1)
    (hF_lo : (1 / 2 : ℝ) * α ≤ s * F) (hF_hi : s * F ≤ (7 / 2 : ℝ) * α)
    (hε_nonneg : 0 ≤ ε) (hε_le : ε ≤ 1 / 4)
    (hT_sw : 30 ≤ α * T_sw)
    (hT_hd : 1 ≤ ε ^ 2 * Real.exp ((3 / 2 : ℝ) * α * T_hd))
    (hx₀ : x₀ ∈ Set.Icc (-2 : ℝ) 2) :
    (∃ x_sw x_hd : ℝ → ℝ,
      x_sw 0 = x₀ ∧
      IsSwitchTrajectory α F T_sw x_sw ∧
      x_hd 0 = x_sw T_sw ∧
      IsHoldTrajectory α T_hd x_hd) ∧
    (∀ x_sw x_hd : ℝ → ℝ,
      x_sw 0 = x₀ →
      IsSwitchTrajectory α F T_sw x_sw →
      x_hd 0 = x_sw T_sw →
      IsHoldTrajectory α T_hd x_hd →
      |x_hd T_hd - s| ≤ ε) := by
  have hT_hd_pos : 0 < T_hd := by
    by_contra hle
    push Not at hle
    have hexp_le : Real.exp ((3 / 2 : ℝ) * α * T_hd) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith)
    have hε2 : ε ^ 2 ≤ 1 / 16 := by nlinarith
    have hprod : ε ^ 2 * Real.exp ((3 / 2 : ℝ) * α * T_hd) ≤ 1 / 16 := by
      nlinarith [sq_nonneg ε, Real.exp_pos ((3 / 2 : ℝ) * α * T_hd)]
    linarith
  have hF_abs : |F| ≤ (7 / 2 : ℝ) * α := by
    rcases hs with rfl | rfl <;> exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hhold := bistable_hold_exact_solution_and_contraction α T_hd hα
  constructor
  · obtain ⟨x_sw, hx_sw0, hx_sw, _⟩ := bistable_switch_trajectory_exists α F T_sw x₀ hF_abs hx₀
    have hsol := hhold.1 (x_sw T_sw)
    exact ⟨x_sw, holdSol α (x_sw T_sw), hx_sw0, hx_sw, hsol.2.1, hsol.1⟩
  · intro x_sw x_hd hx_sw0 hx_sw hx_hd0 hx_hd
    have hsw := bistable_switch_and_invariant_band α F T_sw s x_sw hs hF_lo hF_hi hT_sw hx_sw
      (hx_sw0.symm ▸ hx₀)
    have hmid_mem : s * x_hd 0 ∈ Set.Icc (1 / 2 : ℝ) 2 := by
      rw [hx_hd0]
      exact ⟨by linarith [hsw.2.1], hsw.2.2⟩
    have hmid_sq : (x_hd 0 - s) ^ 2 ≤ 1 := by
      rw [hx_hd0]
      have h1 := hsw.2.1
      have h2 := hsw.2.2
      rcases hs with rfl | rfl <;> nlinarith
    have hcontr :=
      (hhold.2 s hs x_hd hx_hd hmid_mem T_hd ⟨hT_hd_pos.le, le_rfl⟩).2
    have hexp_neg_le : Real.exp (-(3 / 2 : ℝ) * α * T_hd) ≤ ε ^ 2 := by
      have hmul := mul_le_mul_of_nonneg_left hT_hd
        (Real.exp_pos (-(3 / 2 : ℝ) * α * T_hd)).le
      have hcancel : Real.exp (-(3 / 2 : ℝ) * α * T_hd) *
          (ε ^ 2 * Real.exp ((3 / 2 : ℝ) * α * T_hd)) = ε ^ 2 := by
        rw [mul_left_comm, ← Real.exp_add,
          show -(3 / 2 : ℝ) * α * T_hd + (3 / 2 : ℝ) * α * T_hd = 0 by ring,
          Real.exp_zero, mul_one]
      linarith
    have hsq_le : (x_hd T_hd - s) ^ 2 ≤ ε ^ 2 := by
      calc
        (x_hd T_hd - s) ^ 2
          ≤ Real.exp (-(3 / 2 : ℝ) * α * T_hd) * (x_hd 0 - s) ^ 2 := hcontr
        _ ≤ Real.exp (-(3 / 2 : ℝ) * α * T_hd) * 1 :=
            mul_le_mul_of_nonneg_left hmid_sq (Real.exp_pos _).le
        _ = Real.exp (-(3 / 2 : ℝ) * α * T_hd) := mul_one _
        _ ≤ ε ^ 2 := hexp_neg_le
    exact abs_le_of_sq_le_sq hsq_le hε_nonneg

private lemma gravGateStep_exists_and_contract
    {G m d L r_min ε T_sw T_hd s₁ s₂ x₀ : ℝ} {a b : Bool}
    (hG : 0 < G) (hm : 0 < m) (hd : 0 < d) (hL : 2 * d ≤ L)
    (hε_le : ε ≤ 1 / 4)
    (hT_sw : 30 ≤ gravCoupling G m d L r_min 1 * T_sw)
    (hT_hd : 1 ≤ ε ^ 2 * Real.exp ((3 / 2 : ℝ) * gravCoupling G m d L r_min 1 * T_hd))
    (hs₁ : |s₁ - bitSign a| ≤ ε) (hs₂ : |s₂ - bitSign b| ≤ ε)
    (hx₀ : x₀ ∈ Set.Icc (-2 : ℝ) 2) :
    (∃ x_out : ℝ, GravGateStep G m d L r_min T_sw T_hd s₁ s₂ x₀ x_out) ∧
    (∀ x_out : ℝ, GravGateStep G m d L r_min T_sw T_hd s₁ s₂ x₀ x_out →
      |x_out - bitSign (nandBool a b)| ≤ ε) := by
  have hε_nonneg : 0 ≤ ε := (abs_nonneg _).trans hs₁
  have hmgn := gravGateDrive_nand_margin G m d L r_min ε s₁ s₂ a b hG hm hd hL hε_le hs₁ hs₂
  have hF_lo : (1 / 2 : ℝ) * gravCoupling G m d L r_min 1 ≤
      bitSign (nandBool a b) * gravGateDrive G m d L r_min s₁ s₂ := by
    cases h : nandBool a b
    · rw [show bitSign false = -1 from rfl]
      linarith [hmgn.2.2.2 h]
    · rw [show bitSign true = 1 from rfl]
      linarith [hmgn.2.2.1 h]
  have hF_hi : bitSign (nandBool a b) * gravGateDrive G m d L r_min s₁ s₂ ≤
      (7 / 2 : ℝ) * gravCoupling G m d L r_min 1 := by
    have habs := abs_le.mp hmgn.2.1
    cases h : nandBool a b
    · rw [show bitSign false = -1 from rfl]
      linarith [habs.1]
    · rw [show bitSign true = 1 from rfl]
      linarith [habs.2]
  have hstep := switch_hold_step_exists_and_contract hmgn.1 (bitSign_cases (nandBool a b))
    hF_lo hF_hi hε_nonneg hε_le hT_sw hT_hd hx₀
  constructor
  · obtain ⟨x_sw, x_hd, hx_sw0, hx_sw, hx_hd0, hx_hd⟩ := hstep.1
    exact ⟨x_hd T_hd, hx₀, x_sw, x_hd, hx_sw0, hx_sw, hx_hd0, hx_hd, rfl⟩
  · intro x_out ⟨_, x_sw, x_hd, hx_sw0, hx_sw, hx_hd0, hx_hd, hout⟩
    rw [← hout]
    exact hstep.2 x_sw x_hd hx_sw0 hx_sw hx_hd0 hx_hd

theorem gravitational_two_child_fanout_restored
    (G m d L r_min ε T_sw T_hd : ℝ)
    (hG : 0 < G) (hm : 0 < m) (hd : 0 < d) (hL : 2 * d ≤ L)
    (hε_le : ε ≤ 1 / 4)
    (hT_sw : 30 ≤ gravCoupling G m d L r_min 1 * T_sw)
    (hT_hd : 1 ≤ ε ^ 2 * Real.exp ((3 / 2 : ℝ) * gravCoupling G m d L r_min 1 * T_hd)) :
    ∀ (a b c d_bit : Bool) (sa sb sc sd xP0 xL0 xR0 : ℝ),
      |sa - bitSign a| ≤ ε →
      |sb - bitSign b| ≤ ε →
      |sc - bitSign c| ≤ ε →
      |sd - bitSign d_bit| ≤ ε →
      xP0 ∈ Set.Icc (-2 : ℝ) 2 →
      xL0 ∈ Set.Icc (-2 : ℝ) 2 →
      xR0 ∈ Set.Icc (-2 : ℝ) 2 →
      (∃ xP xL xR : ℝ,
        GravGateStep G m d L r_min T_sw T_hd sa sb xP0 xP ∧
        GravGateStep G m d L r_min T_sw T_hd xP sc xL0 xL ∧
        GravGateStep G m d L r_min T_sw T_hd xP sd xR0 xR) ∧
      (∀ xP xL xR : ℝ,
        GravGateStep G m d L r_min T_sw T_hd sa sb xP0 xP →
        GravGateStep G m d L r_min T_sw T_hd xP sc xL0 xL →
        GravGateStep G m d L r_min T_sw T_hd xP sd xR0 xR →
        |xP - bitSign (nandBool a b)| ≤ ε ∧
        |xL - bitSign (nandBool (nandBool a b) c)| ≤ ε ∧
        |xR - bitSign (nandBool (nandBool a b) d_bit)| ≤ ε) := by
  intro a b c d_bit sa sb sc sd xP0 xL0 xR0 hsa hsb hsc hsd hxP0 hxL0 hxR0
  have hP := gravGateStep_exists_and_contract hG hm hd hL hε_le hT_sw hT_hd hsa hsb hxP0
  constructor
  · obtain ⟨xP, hstepP⟩ := hP.1
    have herrP : |xP - bitSign (nandBool a b)| ≤ ε := hP.2 xP hstepP
    obtain ⟨xL, hstepL⟩ :=
      (gravGateStep_exists_and_contract hG hm hd hL hε_le hT_sw hT_hd herrP hsc hxL0).1
    obtain ⟨xR, hstepR⟩ :=
      (gravGateStep_exists_and_contract hG hm hd hL hε_le hT_sw hT_hd herrP hsd hxR0).1
    exact ⟨xP, xL, xR, hstepP, hstepL, hstepR⟩
  · intro xP xL xR hstepP hstepL hstepR
    have herrP : |xP - bitSign (nandBool a b)| ≤ ε := hP.2 xP hstepP
    have herrL : |xL - bitSign (nandBool (nandBool a b) c)| ≤ ε :=
      (gravGateStep_exists_and_contract hG hm hd hL hε_le hT_sw hT_hd herrP hsc hxL0).2 xL hstepL
    have herrR : |xR - bitSign (nandBool (nandBool a b) d_bit)| ≤ ε :=
      (gravGateStep_exists_and_contract hG hm hd hL hε_le hT_sw hT_hd herrP hsd hxR0).2 xR hstepR
    exact ⟨herrP, herrL, herrR⟩

theorem gravitational_nand_circuit_uniform_error
    {n : ℕ} (G m d L r_min ε T_sw T_hd : ℝ)
    (hG : 0 < G) (hm : 0 < m) (hd : 0 < d) (hL : 2 * d ≤ L)
    (hε_le : ε ≤ 1 / 4)
    (hT_sw : 30 ≤ gravCoupling G m d L r_min 1 * T_sw)
    (hT_hd : 1 ≤ ε ^ 2 * Real.exp ((3 / 2 : ℝ) * gravCoupling G m d L r_min 1 * T_hd))
    (C : NandCircuit n) (env : Fin n → Bool) (inputs : Fin n → ℝ)
    (hinputs : ∀ i : Fin n, |inputs i - bitSign (env i)| ≤ ε) :
    (∃ x_out : ℝ, GravCircuitEval G m d L r_min T_sw T_hd inputs C x_out) ∧
    (∀ x_out : ℝ, GravCircuitEval G m d L r_min T_sw T_hd inputs C x_out →
      |x_out - bitSign (evalCircuit env C)| ≤ ε) := by
  induction C with
  | input i =>
    refine ⟨⟨inputs i, rfl⟩, fun x_out hx => ?_⟩
    rw [show x_out = inputs i from hx]
    exact hinputs i
  | nand l r ihl ihr =>
    constructor
    · obtain ⟨s₁, hs₁_eval⟩ := ihl.1
      obtain ⟨s₂, hs₂_eval⟩ := ihr.1
      have hs₁_err := ihl.2 s₁ hs₁_eval
      have hs₂_err := ihr.2 s₂ hs₂_eval
      have h0_mem : (0 : ℝ) ∈ Set.Icc (-2 : ℝ) 2 := by norm_num
      obtain ⟨x_out, hstep⟩ := (gravGateStep_exists_and_contract hG hm hd hL hε_le
        hT_sw hT_hd hs₁_err hs₂_err h0_mem).1
      exact ⟨x_out, s₁, s₂, 0, hs₁_eval, hs₂_eval, hstep⟩
    · intro x_out ⟨s₁, s₂, x₀, hs₁_eval, hs₂_eval, hstep⟩
      have hs₁_err := ihl.2 s₁ hs₁_eval
      have hs₂_err := ihr.2 s₂ hs₂_eval
      exact (gravGateStep_exists_and_contract hG hm hd hL hε_le
        hT_sw hT_hd hs₁_err hs₂_err hstep.1).2 x_out hstep

def mimicDrive (f_ext s₁ s₂ : ℝ) : ℝ :=
  f_ext * (-s₁ - s₂ + 1)

def MimicGateStep (m d L r_min f_ext T_sw T_hd : ℝ) (s₁ s₂ x₀ x_out : ℝ) : Prop :=
  x₀ ∈ Set.Icc (-2 : ℝ) 2 ∧
  ∃ (x_sw x_hd : ℝ → ℝ),
    x_sw 0 = x₀ ∧
    IsSwitchTrajectory f_ext
      (gravGateDrive 0 m d L r_min s₁ s₂ + mimicDrive f_ext s₁ s₂) T_sw x_sw ∧
    x_hd 0 = x_sw T_sw ∧
    IsHoldTrajectory f_ext T_hd x_hd ∧
    x_hd T_hd = x_out

def singleShellAccelX (G m d L r_min s : ℝ) : ℝ :=
  (softenedAccel G (gateMasses m) r_min (gateConfig d L s 0) 0).ofLp 0

theorem zero_gravity_accel_vanishes (m d L r_min s₁ s₂ s : ℝ) (hr : 0 < r_min) :
    softenedAccel 0 (gateMasses m) r_min (gateConfig d L s₁ s₂) 0 = 0 ∧
    gravCoupling 0 m d L r_min s = 0 ∧
    gravGateDrive 0 m d L r_min s₁ s₂ = 0 ∧
    0 < softenedDist r_min (gateConfig d L s₁ s₂ 0 - gateConfig d L s₁ s₂ 1) ∧
    0 < softenedDist r_min (gateConfig d L s₁ s₂ 0 - gateConfig d L s₁ s₂ 2) := by
  refine ⟨?_, ?_, ?_, softenedDist_pos_of_rmin hr _, softenedDist_pos_of_rmin hr _⟩
  · unfold softenedAccel
    apply Finset.sum_eq_zero
    intro j _
    unfold softenedPairAccel
    split_ifs <;> simp
  · unfold gravCoupling
    simp
  · unfold gravGateDrive gravCoupling
    simp

private lemma mimicGateStep_exists_and_contract
    {m d L r_min f_ext ε T_sw T_hd s₁ s₂ x₀ : ℝ} {a b : Bool}
    (hf : 0 < f_ext) (hε_le : ε ≤ 1 / 4)
    (hT_sw : 30 ≤ f_ext * T_sw)
    (hT_hd : 1 ≤ ε ^ 2 * Real.exp ((3 / 2 : ℝ) * f_ext * T_hd))
    (hs₁ : |s₁ - bitSign a| ≤ ε) (hs₂ : |s₂ - bitSign b| ≤ ε)
    (hx₀ : x₀ ∈ Set.Icc (-2 : ℝ) 2) :
    (∃ x_out : ℝ, MimicGateStep m d L r_min f_ext T_sw T_hd s₁ s₂ x₀ x_out) ∧
    (∀ x_out : ℝ, MimicGateStep m d L r_min f_ext T_sw T_hd s₁ s₂ x₀ x_out →
      |x_out - bitSign (nandBool a b)| ≤ ε) := by
  have hε_nonneg : 0 ≤ ε := (abs_nonneg _).trans hs₁
  have hzero_drive : gravGateDrive 0 m d L r_min s₁ s₂ = 0 := by
    unfold gravGateDrive gravCoupling
    simp
  have h1 := abs_le.mp hs₁
  have h2 := abs_le.mp hs₂
  have hbf : bitSign false = -1 := rfl
  have hbt : bitSign true = 1 := rfl
  have hF_lo : (1 / 2 : ℝ) * f_ext ≤
      bitSign (nandBool a b) * (gravGateDrive 0 m d L r_min s₁ s₂ + mimicDrive f_ext s₁ s₂) := by
    rw [hzero_drive, zero_add]
    unfold mimicDrive
    cases a <;> cases b <;> simp only [nandBool, Bool.and_false, Bool.and_true,
      Bool.not_false, Bool.not_true, hbf, hbt] at h1 h2 ⊢ <;> nlinarith
  have hF_hi : bitSign (nandBool a b) *
      (gravGateDrive 0 m d L r_min s₁ s₂ + mimicDrive f_ext s₁ s₂) ≤ (7 / 2 : ℝ) * f_ext := by
    rw [hzero_drive, zero_add]
    unfold mimicDrive
    cases a <;> cases b <;> simp only [nandBool, Bool.and_false, Bool.and_true,
      Bool.not_false, Bool.not_true, hbf, hbt] at h1 h2 ⊢ <;> nlinarith
  have hstep := switch_hold_step_exists_and_contract hf (bitSign_cases (nandBool a b))
    hF_lo hF_hi hε_nonneg hε_le hT_sw hT_hd hx₀
  constructor
  · obtain ⟨x_sw, x_hd, hx_sw0, hx_sw, hx_hd0, hx_hd⟩ := hstep.1
    exact ⟨x_hd T_hd, hx₀, x_sw, x_hd, hx_sw0, hx_sw, hx_hd0, hx_hd, rfl⟩
  · intro x_out ⟨_, x_sw, x_hd, hx_sw0, hx_sw, hx_hd0, hx_hd, hout⟩
    rw [← hout]
    exact hstep.2 x_sw x_hd hx_sw0 hx_sw hx_hd0 hx_hd

theorem mimic_indistinguishable_on_fanout_truth_table
    (m d L r_min f_ext ε T_sw T_hd : ℝ)
    (hr : 0 < r_min) (hf : 0 < f_ext) (hε_le : ε ≤ 1 / 4)
    (hT_sw : 30 ≤ f_ext * T_sw)
    (hT_hd : 1 ≤ ε ^ 2 * Real.exp ((3 / 2 : ℝ) * f_ext * T_hd)) :
    (∀ s₁ s₂ : ℝ,
      softenedAccel 0 (gateMasses m) r_min (gateConfig d L s₁ s₂) 0 = 0 ∧
      0 < softenedDist r_min (gateConfig d L s₁ s₂ 0 - gateConfig d L s₁ s₂ 1) ∧
      0 < softenedDist r_min (gateConfig d L s₁ s₂ 0 - gateConfig d L s₁ s₂ 2)) ∧
    ∀ (a b c d_bit : Bool) (sa sb sc sd xP0 xL0 xR0 : ℝ),
      |sa - bitSign a| ≤ ε →
      |sb - bitSign b| ≤ ε →
      |sc - bitSign c| ≤ ε →
      |sd - bitSign d_bit| ≤ ε →
      xP0 ∈ Set.Icc (-2 : ℝ) 2 →
      xL0 ∈ Set.Icc (-2 : ℝ) 2 →
      xR0 ∈ Set.Icc (-2 : ℝ) 2 →
      (∃ xP xL xR : ℝ,
        MimicGateStep m d L r_min f_ext T_sw T_hd sa sb xP0 xP ∧
        MimicGateStep m d L r_min f_ext T_sw T_hd xP sc xL0 xL ∧
        MimicGateStep m d L r_min f_ext T_sw T_hd xP sd xR0 xR) ∧
      (∀ xP xL xR : ℝ,
        MimicGateStep m d L r_min f_ext T_sw T_hd sa sb xP0 xP →
        MimicGateStep m d L r_min f_ext T_sw T_hd xP sc xL0 xL →
        MimicGateStep m d L r_min f_ext T_sw T_hd xP sd xR0 xR →
        |xP - bitSign (nandBool a b)| ≤ ε ∧
        |xL - bitSign (nandBool (nandBool a b) c)| ≤ ε ∧
        |xR - bitSign (nandBool (nandBool a b) d_bit)| ≤ ε) := by
  constructor
  · intro s₁ s₂
    have hz := zero_gravity_accel_vanishes m d L r_min s₁ s₂ 0 hr
    exact ⟨hz.1, hz.2.2.2.1, hz.2.2.2.2⟩
  · intro a b c d_bit sa sb sc sd xP0 xL0 xR0 hsa hsb hsc hsd hxP0 hxL0 hxR0
    have hP := mimicGateStep_exists_and_contract (m := m) (d := d) (L := L) (r_min := r_min)
      hf hε_le hT_sw hT_hd hsa hsb hxP0
    constructor
    · obtain ⟨xP, hstepP⟩ := hP.1
      have herrP : |xP - bitSign (nandBool a b)| ≤ ε := hP.2 xP hstepP
      obtain ⟨xL, hstepL⟩ := (mimicGateStep_exists_and_contract (m := m) (d := d) (L := L)
        (r_min := r_min) hf hε_le hT_sw hT_hd herrP hsc hxL0).1
      obtain ⟨xR, hstepR⟩ := (mimicGateStep_exists_and_contract (m := m) (d := d) (L := L)
        (r_min := r_min) hf hε_le hT_sw hT_hd herrP hsd hxR0).1
      exact ⟨xP, xL, xR, hstepP, hstepL, hstepR⟩
    · intro xP xL xR hstepP hstepL hstepR
      have herrP : |xP - bitSign (nandBool a b)| ≤ ε := hP.2 xP hstepP
      have herrL : |xL - bitSign (nandBool (nandBool a b) c)| ≤ ε :=
        (mimicGateStep_exists_and_contract (m := m) (d := d) (L := L) (r_min := r_min)
          hf hε_le hT_sw hT_hd herrP hsc hxL0).2 xL hstepL
      have herrR : |xR - bitSign (nandBool (nandBool a b) d_bit)| ≤ ε :=
        (mimicGateStep_exists_and_contract (m := m) (d := d) (L := L) (r_min := r_min)
          hf hε_le hT_sw hT_hd herrP hsd hxR0).2 xR hstepR
      exact ⟨herrP, herrL, herrR⟩

theorem blind_mass_inversion_separates_gravity_from_mimic
    (G d L r_min s m₁ m₂ : ℝ)
    (hG : 0 < G) (hd : 0 < d) (hr : 0 < r_min) (hs : s ≠ 0) (hm : m₁ ≠ m₂) :
    (∀ F_ext : ℝ → ℝ,
      (singleShellAccelX 0 m₂ d L r_min s + F_ext s) -
        (singleShellAccelX 0 m₁ d L r_min s + F_ext s) = 0) ∧
    (∀ F_ext : ℝ → ℝ,
      (singleShellAccelX G m₂ d L r_min s + F_ext s) -
        (singleShellAccelX G m₁ d L r_min s + F_ext s) =
        gravCoupling G (m₂ - m₁) d L r_min (-s)) ∧
    (Real.sqrt ((s * d) ^ 2 + L ^ 2 + r_min ^ 2)) ^ 3 *
      (singleShellAccelX G m₂ d L r_min s - singleShellAccelX G m₁ d L r_min s) =
      -(G * (m₂ - m₁) * (s * d)) ∧
    singleShellAccelX G m₂ d L r_min s - singleShellAccelX G m₁ d L r_min s ≠ 0 ∧
    0 < softenedDist r_min (gateConfig d L s 0 0 - gateConfig d L s 0 1) ∧
    0 < softenedDist r_min (gateConfig d L s 0 0 - gateConfig d L s 0 2) := by
  have hsingle : ∀ G' m' : ℝ, singleShellAccelX G' m' d L r_min s =
      gravCoupling G' m' d L r_min (-s) := by
    intro G' m'
    unfold singleShellAccelX
    have h := (softenedAccel_x_eq_gravCoupling_sum G' m' d L r_min s 0 hr).1
    rw [h, neg_zero, gravCoupling_zero, add_zero]
  have hdiff_eq : singleShellAccelX G m₂ d L r_min s - singleShellAccelX G m₁ d L r_min s =
      gravCoupling G (m₂ - m₁) d L r_min (-s) := by
    rw [hsingle, hsingle]
    unfold gravCoupling
    ring
  have hden_pos : 0 < (Real.sqrt ((s * d) ^ 2 + L ^ 2 + r_min ^ 2)) ^ 3 := by
    have harg : 0 < (s * d) ^ 2 + L ^ 2 + r_min ^ 2 := by positivity
    exact pow_pos (Real.sqrt_pos.mpr harg) 3
  have hprod : (Real.sqrt ((s * d) ^ 2 + L ^ 2 + r_min ^ 2)) ^ 3 *
      (singleShellAccelX G m₂ d L r_min s - singleShellAccelX G m₁ d L r_min s) =
      -(G * (m₂ - m₁) * (s * d)) := by
    rw [hdiff_eq]
    unfold gravCoupling
    have hsq : ((-s) * d) ^ 2 + L ^ 2 + r_min ^ 2 = (s * d) ^ 2 + L ^ 2 + r_min ^ 2 := by ring
    rw [hsq]
    field_simp [hden_pos.ne']
  have hne : singleShellAccelX G m₂ d L r_min s - singleShellAccelX G m₁ d L r_min s ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hprod
    have hprod_ne : -(G * (m₂ - m₁) * (s * d)) ≠ 0 :=
      neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero hG.ne' (sub_ne_zero.mpr hm.symm))
        (mul_ne_zero hs hd.ne'))
    exact hprod_ne hprod.symm
  have hdists := softenedAccel_x_eq_gravCoupling_sum G m₁ d L r_min s 0 hr
  refine ⟨?_, ?_, hprod, hne, hdists.2.2.1, hdists.2.2.2⟩
  · intro F_ext
    rw [hsingle, hsingle]
    unfold gravCoupling
    ring
  · intro F_ext
    rw [show (singleShellAccelX G m₂ d L r_min s + F_ext s) -
      (singleShellAccelX G m₁ d L r_min s + F_ext s) =
      singleShellAccelX G m₂ d L r_min s - singleShellAccelX G m₁ d L r_min s by ring]
    exact hdiff_eq

def witnessScaleF0 : ℝ :=
  gravCoupling 1 1 1 2 1 1

def witnessSwitchTime : ℝ :=
  180 * Real.sqrt 6

def witnessHoldTime : ℝ :=
  12 * Real.sqrt 6

def witnessCircuit : NandCircuit 3 :=
  .nand (.nand (.input 0) (.input 1)) (.nand (.input 0) (.input 2))

def witnessEnv : Fin 3 → Bool :=
  fun i => if i = 0 then true else if i = 1 then false else true

theorem gravitational_restoring_gate_witness :
    0 < witnessScaleF0 ∧
    6 * Real.sqrt 6 * witnessScaleF0 = 1 ∧
    witnessScaleF0 * witnessSwitchTime = 30 ∧
    witnessScaleF0 * witnessHoldTime = 2 ∧
    (1 : ℝ) ≤ (1 / 4 : ℝ) ^ 2 * Real.exp ((3 / 2 : ℝ) * witnessScaleF0 * witnessHoldTime) ∧
    (∀ (a b c d_bit : Bool),
      ∃ xP xL xR : ℝ,
        GravGateStep 1 1 1 2 1 witnessSwitchTime witnessHoldTime (bitSign a) (bitSign b) 0 xP ∧
        GravGateStep 1 1 1 2 1 witnessSwitchTime witnessHoldTime xP (bitSign c) 0 xL ∧
        GravGateStep 1 1 1 2 1 witnessSwitchTime witnessHoldTime xP (bitSign d_bit) 0 xR ∧
        |xP - bitSign (nandBool a b)| ≤ 1 / 4 ∧
        |xL - bitSign (nandBool (nandBool a b) c)| ≤ 1 / 4 ∧
        |xR - bitSign (nandBool (nandBool a b) d_bit)| ≤ 1 / 4) ∧
    (∃ x_out : ℝ,
      GravCircuitEval 1 1 1 2 1 witnessSwitchTime witnessHoldTime
        (fun i => bitSign (witnessEnv i)) witnessCircuit x_out ∧
      |x_out - bitSign (evalCircuit witnessEnv witnessCircuit)| ≤ 1 / 4) ∧
    (∀ (a b c d_bit : Bool),
      ∃ xP xL xR : ℝ,
        MimicGateStep 1 1 2 1 witnessScaleF0 witnessSwitchTime witnessHoldTime
          (bitSign a) (bitSign b) 0 xP ∧
        MimicGateStep 1 1 2 1 witnessScaleF0 witnessSwitchTime witnessHoldTime
          xP (bitSign c) 0 xL ∧
        MimicGateStep 1 1 2 1 witnessScaleF0 witnessSwitchTime witnessHoldTime
          xP (bitSign d_bit) 0 xR ∧
        |xP - bitSign (nandBool a b)| ≤ 1 / 4 ∧
        |xL - bitSign (nandBool (nandBool a b) c)| ≤ 1 / 4 ∧
        |xR - bitSign (nandBool (nandBool a b) d_bit)| ≤ 1 / 4) ∧
    (singleShellAccelX 1 2 1 2 1 1 - singleShellAccelX 1 1 1 2 1 1 = -witnessScaleF0 ∧
      singleShellAccelX 1 2 1 2 1 1 - singleShellAccelX 1 1 1 2 1 1 ≠ 0) := by
  have h6 : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  have h6pos : 0 < Real.sqrt 6 := Real.sqrt_pos.mpr (by norm_num)
  have h6cube : Real.sqrt 6 ^ 3 = 6 * Real.sqrt 6 := by
    calc
      Real.sqrt 6 ^ 3 = Real.sqrt 6 ^ 2 * Real.sqrt 6 := by ring
      _ = 6 * Real.sqrt 6 := by rw [h6]
  have hf₀_val : witnessScaleF0 = 1 / (6 * Real.sqrt 6) := by
    unfold witnessScaleF0 gravCoupling
    rw [show ((1 : ℝ) * 1) ^ 2 + 2 ^ 2 + 1 ^ 2 = 6 by norm_num, h6cube]
    ring
  have hf₀_pos : 0 < witnessScaleF0 := by
    rw [hf₀_val]
    positivity
  have hf₀_prod : 6 * Real.sqrt 6 * witnessScaleF0 = 1 := by
    rw [hf₀_val]
    field_simp [h6pos.ne']
  have hsw_eq : witnessScaleF0 * witnessSwitchTime = 30 := by
    unfold witnessSwitchTime
    linarith [show witnessScaleF0 * (180 * Real.sqrt 6) =
      30 * (6 * Real.sqrt 6 * witnessScaleF0) by ring]
  have hhd_eq : witnessScaleF0 * witnessHoldTime = 2 := by
    unfold witnessHoldTime
    linarith [show witnessScaleF0 * (12 * Real.sqrt 6) =
      2 * (6 * Real.sqrt 6 * witnessScaleF0) by ring]
  have hexp3_arg : (3 / 2 : ℝ) * witnessScaleF0 * witnessHoldTime = 3 := by
    linarith [show (3 / 2 : ℝ) * witnessScaleF0 * witnessHoldTime =
      (3 / 2 : ℝ) * (witnessScaleF0 * witnessHoldTime) by ring]
  have h16_le : (16 : ℝ) ≤ Real.exp 3 := by
    have h1 : (23 / 20 : ℝ) ≤ Real.exp (3 / 20) := by
      linarith [Real.add_one_le_exp (3 / 20 : ℝ)]
    have h2 : (23 / 20 : ℝ) ^ 20 ≤ Real.exp (3 / 20) ^ 20 :=
      pow_le_pow_left₀ (by norm_num) h1 20
    have h3 : Real.exp (3 / 20) ^ 20 = Real.exp 3 := by
      rw [← Real.exp_natCast_mul]
      congr 1
      norm_num
    have h4 : (16 : ℝ) ≤ (23 / 20 : ℝ) ^ 20 := by norm_num
    linarith
  have hT_hd_cond :
      (1 : ℝ) ≤ (1 / 4 : ℝ) ^ 2 * Real.exp ((3 / 2 : ℝ) * witnessScaleF0 * witnessHoldTime) := by
    rw [hexp3_arg]
    linarith
  have hsw_cond : 30 ≤ gravCoupling 1 1 1 2 1 1 * witnessSwitchTime := by
    change 30 ≤ witnessScaleF0 * witnessSwitchTime
    linarith [hsw_eq]
  have h0_mem : (0 : ℝ) ∈ Set.Icc (-2 : ℝ) 2 := by norm_num
  have hfan := gravitational_two_child_fanout_restored 1 1 1 2 1 (1 / 4)
    witnessSwitchTime witnessHoldTime
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl
    hsw_cond hT_hd_cond
  have hcirc := gravitational_nand_circuit_uniform_error 1 1 1 2 1 (1 / 4)
    witnessSwitchTime witnessHoldTime
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl
    hsw_cond hT_hd_cond witnessCircuit witnessEnv (fun i => bitSign (witnessEnv i))
    (fun i => by simp)
  have hmim := mimic_indistinguishable_on_fanout_truth_table 1 1 2 1 witnessScaleF0 (1 / 4)
    witnessSwitchTime witnessHoldTime
    (by norm_num) hf₀_pos le_rfl (by linarith [hsw_eq]) hT_hd_cond
  have hinv := blind_mass_inversion_separates_gravity_from_mimic 1 1 2 1 1 1 2
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨hf₀_pos, hf₀_prod, hsw_eq, hhd_eq, hT_hd_cond, ?_, ?_, ?_, ?_⟩
  · intro a b c d_bit
    have hcase := hfan a b c d_bit (bitSign a) (bitSign b) (bitSign c) (bitSign d_bit) 0 0 0
      (by simp) (by simp) (by simp) (by simp)
      h0_mem h0_mem h0_mem
    obtain ⟨xP, xL, xR, hP, hL, hR⟩ := hcase.1
    obtain ⟨eP, eL, eR⟩ := hcase.2 xP xL xR hP hL hR
    exact ⟨xP, xL, xR, hP, hL, hR, eP, eL, eR⟩
  · obtain ⟨x_out, hx_eval⟩ := hcirc.1
    exact ⟨x_out, hx_eval, hcirc.2 x_out hx_eval⟩
  · intro a b c d_bit
    have hcase := hmim.2 a b c d_bit (bitSign a) (bitSign b) (bitSign c) (bitSign d_bit) 0 0 0
      (by simp) (by simp) (by simp) (by simp)
      h0_mem h0_mem h0_mem
    obtain ⟨xP, xL, xR, hP, hL, hR⟩ := hcase.1
    obtain ⟨eP, eL, eR⟩ := hcase.2 xP xL xR hP hL hR
    exact ⟨xP, xL, xR, hP, hL, hR, eP, eL, eR⟩
  · refine ⟨?_, hinv.2.2.2.1⟩
    have hdiff := hinv.2.1 (fun _ => 0)
    simp only [add_zero] at hdiff
    unfold witnessScaleF0
    rw [hdiff, show (2 : ℝ) - 1 = 1 by norm_num, gravCoupling_neg]

assert_pure_kernel softenedAccel_x_eq_gravCoupling_sum
assert_pure_kernel gravGateDrive_nand_margin
assert_pure_kernel bistable_switch_and_invariant_band
assert_pure_kernel bistable_switch_trajectory_exists
assert_pure_kernel bistable_hold_exact_solution_and_contraction
assert_pure_kernel gravitational_two_child_fanout_restored
assert_pure_kernel gravitational_nand_circuit_uniform_error
assert_pure_kernel zero_gravity_accel_vanishes
assert_pure_kernel mimic_indistinguishable_on_fanout_truth_table
assert_pure_kernel blind_mass_inversion_separates_gravity_from_mimic
assert_pure_kernel gravitational_restoring_gate_witness

assert_statement_coupled softenedAccel_x_eq_gravCoupling_sum
  [softenedAccel, gateMasses, gateConfig, gravCoupling, softenedDist]
assert_statement_coupled gravGateDrive_nand_margin
  [gravCoupling, gravGateDrive, bitSign, nandBool]
assert_statement_coupled bistable_switch_and_invariant_band
  [IsSwitchTrajectory]
assert_statement_coupled bistable_switch_trajectory_exists
  [IsSwitchTrajectory]
assert_statement_coupled bistable_hold_exact_solution_and_contraction
  [IsHoldTrajectory, holdSol]
assert_statement_coupled gravitational_two_child_fanout_restored
  [GravGateStep, gravCoupling, bitSign, nandBool]
assert_statement_coupled gravitational_nand_circuit_uniform_error
  [GravCircuitEval, NandCircuit, evalCircuit, gravCoupling, bitSign]
assert_statement_coupled zero_gravity_accel_vanishes
  [softenedAccel, gateMasses, gateConfig, gravCoupling, gravGateDrive, softenedDist]
assert_statement_coupled mimic_indistinguishable_on_fanout_truth_table
  [softenedAccel, gateMasses, gateConfig, softenedDist, MimicGateStep, bitSign, nandBool]
assert_statement_coupled blind_mass_inversion_separates_gravity_from_mimic
  [singleShellAccelX, gravCoupling, softenedDist, gateConfig]
assert_statement_coupled gravitational_restoring_gate_witness
  [witnessScaleF0, witnessSwitchTime, witnessHoldTime, witnessCircuit, witnessEnv,
    gravCoupling, GravGateStep, GravCircuitEval, MimicGateStep, singleShellAccelX,
    NandCircuit, evalCircuit, bitSign, nandBool]

end

end PhysProof.Physics.Gravity.GravitationalRestoringGate
