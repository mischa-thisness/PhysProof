import PhysProof.Foundations.Pregeometry.FourDimensionalConcentration
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-! Limit of the flat 3+1D layer mean in one spatial direction: for a smooth field in null coordinates that vanishes beyond a square, the mean with weight `(p - q)²` tends to `2 ∂q² + 2 ∂p² - 8 ∂p∂q` at the tip. -/

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ContDiff

namespace PhysProof.Pregeometry.FourDimensionalLayer

def dP (f : ℝ × ℝ → ℝ) (x : ℝ × ℝ) : ℝ := fderiv ℝ f x (1, 0)

def dQ (f : ℝ × ℝ → ℝ) (x : ℝ × ℝ) : ℝ := fderiv ℝ f x (0, 1)

theorem contDiff_dP {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (dP f) :=
  (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

theorem contDiff_dQ {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (dQ f) :=
  (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

theorem hasDerivAt_dP {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (p q : ℝ) :
    HasDerivAt (fun p' => f (p', q)) (dP f (p, q)) p := by
  have h1 : HasDerivAt (fun p' : ℝ => (p', q)) (1, 0) p :=
    (hasDerivAt_id p).prodMk (hasDerivAt_const p q)
  exact ((hf.differentiable (by simp)) (p, q)).hasFDerivAt.comp_hasDerivAt p h1

theorem hasDerivAt_dQ {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (p q : ℝ) :
    HasDerivAt (fun q' => f (p, q')) (dQ f (p, q)) q := by
  have h1 : HasDerivAt (fun q' : ℝ => (p, q')) (0, 1) q :=
    (hasDerivAt_const q p).prodMk (hasDerivAt_id q)
  exact ((hf.differentiable (by simp)) (p, q)).hasFDerivAt.comp_hasDerivAt q h1

def VanishBeyond (R : ℝ) (f : ℝ × ℝ → ℝ) : Prop :=
  ∀ p q : ℝ, 0 ≤ p → 0 ≤ q → (R ≤ p ∨ R ≤ q) → f =ᶠ[𝓝 (p, q)] fun _ => 0

theorem VanishBeyond.dP {R : ℝ} {f : ℝ × ℝ → ℝ} (h : VanishBeyond R f) :
    VanishBeyond R (dP f) := fun p q hp hq hR => by
  filter_upwards [(h p q hp hq hR).fderiv (𝕜 := ℝ)] with x hx
  simp [FourDimensionalLayer.dP, hx]

theorem VanishBeyond.dQ {R : ℝ} {f : ℝ × ℝ → ℝ} (h : VanishBeyond R f) :
    VanishBeyond R (dQ f) := fun p q hp hq hR => by
  filter_upwards [(h p q hp hq hR).fderiv (𝕜 := ℝ)] with x hx
  simp [FourDimensionalLayer.dQ, hx]

theorem VanishBeyond.eq_zero {R : ℝ} {f : ℝ × ℝ → ℝ} (h : VanishBeyond R f) {p q : ℝ}
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hR : R ≤ p ∨ R ≤ q) : f (p, q) = 0 :=
  (h p q hp hq hR).eq_of_nhds

attribute [local irreducible] dP dQ

theorem parts_zero {u u' v v' : ℝ → ℝ} {R : ℝ} (hu : ∀ x, HasDerivAt u (u' x) x)
    (hv : ∀ x, HasDerivAt v (v' x) x) (cu : Continuous u') (cv : Continuous v')
    (hR : u R = 0) (h0 : v 0 = 0) :
    (∫ x in (0 : ℝ)..R, u x * v' x) = -∫ x in (0 : ℝ)..R, u' x * v x := by
  rw [intervalIntegral.integral_mul_deriv_eq_deriv_mul (fun x _ => hu x) (fun x _ => hv x)
    (cu.intervalIntegrable _ _) (cv.intervalIntegrable _ _), hR, h0]
  ring

theorem continuous_primOne (N p : ℝ) : Continuous (primOne N p) := by
  unfold primOne
  fun_prop

theorem continuous_primTwo (N p : ℝ) : Continuous (primTwo N p) := by
  unfold primTwo
  fun_prop

theorem continuous_crossTwo (N p : ℝ) : Continuous (crossTwo N p) := by
  unfold crossTwo
  fun_prop

theorem square_parts {f0 f1 f2 f3 : ℝ → ℝ} {R : ℝ} (h0 : ∀ x, HasDerivAt f0 (f1 x) x)
    (h1 : ∀ x, HasDerivAt f1 (f2 x) x) (h2 : ∀ x, HasDerivAt f2 (f3 x) x)
    (c1 : Continuous f1) (c2 : Continuous f2) (c3 : Continuous f3)
    (z0 : f0 R = 0) (z1 : f1 R = 0) (z2 : f2 R = 0) (N p : ℝ) :
    (∫ q in (0 : ℝ)..R, f0 q * (p ^ 2 * nullK (N * p * q))) =
      -∫ q in (0 : ℝ)..R, f3 q * primThree N p q := by
  have ck : Continuous fun q : ℝ => p ^ 2 * nullK (N * p * q) :=
    continuous_const.mul (continuous_nullK.comp (by fun_prop))
  rw [parts_zero h0 (hasDerivAt_primOne N p) c1 ck z0 (by simp [primOne]),
    parts_zero h1 (hasDerivAt_primTwo N p) c2 (continuous_primOne N p) z1 (by simp [primTwo]),
    parts_zero h2 (hasDerivAt_primThree N p) c3 (continuous_primTwo N p) z2
      (by simp [primThree])]
  ring

def nullMean (Ψ : ℝ × ℝ → ℝ) (R N : ℝ) : ℝ :=
  -Ψ (0, 0) + 6 * N ^ 2 * ∫ p in (0 : ℝ)..R, ∫ q in (0 : ℝ)..R,
    (p - q) ^ 2 * Ψ (p, q) * nullK (N * p * q)

theorem square_term_q {Ψ : ℝ × ℝ → ℝ} (hΨ : ContDiff ℝ ∞ Ψ) {R : ℝ} (hR : 0 ≤ R)
    (hz : VanishBeyond R Ψ) (N : ℝ) :
    6 * N ^ 3 * (∫ p in (0 : ℝ)..R, ∫ q in (0 : ℝ)..R, Ψ (p, q) * (p ^ 2 * nullK (N * p * q))) =
      -coneMass squareWeight (dQ (dQ (dQ Ψ))) R N := by
  have h1 := contDiff_dQ hΨ
  have h2 := contDiff_dQ h1
  have h3 := contDiff_dQ h2
  have hin : ∀ p ∈ uIcc 0 R, (∫ q in (0 : ℝ)..R, Ψ (p, q) * (p ^ 2 * nullK (N * p * q))) =
      -∫ q in (0 : ℝ)..R, dQ (dQ (dQ Ψ)) (p, q) * primThree N p q := fun p hp => by
    rw [uIcc_of_le hR] at hp
    exact square_parts (fun x => hasDerivAt_dQ hΨ p x) (fun x => hasDerivAt_dQ h1 p x)
      (fun x => hasDerivAt_dQ h2 p x) (h1.continuous.comp (by fun_prop))
      (h2.continuous.comp (by fun_prop)) (h3.continuous.comp (by fun_prop))
      (hz.eq_zero hp.1 hR (Or.inr le_rfl)) (hz.dQ.eq_zero hp.1 hR (Or.inr le_rfl))
      (hz.dQ.dQ.eq_zero hp.1 hR (Or.inr le_rfl)) N p
  rw [intervalIntegral.integral_congr hin, coneMass, intervalIntegral.integral_neg, mul_neg,
    ← intervalIntegral.integral_const_mul]
  congr 1
  refine intervalIntegral.integral_congr fun p _ => ?_
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun q _ => ?_
  simp only [primThree, squareWeight]
  ring

theorem square_term_p {Ψ : ℝ × ℝ → ℝ} (hΨ : ContDiff ℝ ∞ Ψ) {R : ℝ} (hR : 0 ≤ R)
    (hz : VanishBeyond R Ψ) (N : ℝ) :
    6 * N ^ 3 * (∫ p in (0 : ℝ)..R, ∫ q in (0 : ℝ)..R, Ψ (p, q) * (q ^ 2 * nullK (N * p * q))) =
      -coneMass squareWeight (fun x => dP (dP (dP Ψ)) (x.2, x.1)) R N := by
  have h1 := contDiff_dP hΨ
  have h2 := contDiff_dP h1
  have h3 := contDiff_dP h2
  have hsw := square_swap (F := fun p q => Ψ (p, q) * (q ^ 2 * nullK (N * p * q))) (by
    change Continuous fun x : ℝ × ℝ => Ψ (x.1, x.2) * (x.2 ^ 2 * nullK (N * x.1 * x.2))
    exact (hΨ.continuous.comp (by fun_prop)).mul ((by fun_prop : Continuous fun x : ℝ × ℝ =>
      x.2 ^ 2).mul (continuous_nullK.comp (by fun_prop)))) R
  have hin : ∀ q ∈ uIcc 0 R, (∫ p in (0 : ℝ)..R, Ψ (p, q) * (q ^ 2 * nullK (N * p * q))) =
      -∫ p in (0 : ℝ)..R, dP (dP (dP Ψ)) (p, q) * primThree N q p := fun q hq => by
    rw [uIcc_of_le hR] at hq
    have h := square_parts (fun x => hasDerivAt_dP hΨ x q) (fun x => hasDerivAt_dP h1 x q)
      (fun x => hasDerivAt_dP h2 x q) (h1.continuous.comp (by fun_prop))
      (h2.continuous.comp (by fun_prop)) (h3.continuous.comp (by fun_prop))
      (hz.eq_zero hR hq.1 (Or.inl le_rfl)) (hz.dP.eq_zero hR hq.1 (Or.inl le_rfl))
      (hz.dP.dP.eq_zero hR hq.1 (Or.inl le_rfl)) N q
    rw [← h]
    refine intervalIntegral.integral_congr fun p _ => ?_
    rw [show N * p * q = N * q * p by ring]
  rw [hsw, intervalIntegral.integral_congr hin, coneMass, intervalIntegral.integral_neg, mul_neg,
    ← intervalIntegral.integral_const_mul]
  congr 1
  refine intervalIntegral.integral_congr fun p _ => ?_
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun q _ => ?_
  simp only [primThree, squareWeight]
  ring

theorem cross_scale (Ψ : ℝ × ℝ → ℝ) (R N : ℝ) :
    (∫ p in (0 : ℝ)..R, ∫ q in (0 : ℝ)..R,
    Ψ (p, q) * (N ^ 2 * (p * q) * nullK (N * p * q))) =
    N ^ 2 * ∫ p in (0 : ℝ)..R, ∫ q in (0 : ℝ)..R, Ψ (p, q) * (p * q * nullK (N * p * q)) := by
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun p _ => ?_
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun q _ => ?_
  ring

theorem coneMass_cross (F : ℝ × ℝ → ℝ) (R N : ℝ) :
    coneMass crossWeight F R N =
    N * ∫ p in (0 : ℝ)..R, ∫ q in (0 : ℝ)..R, F (p, q) * crossThree N p q := by
  rw [coneMass, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun p _ => ?_
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun q _ => ?_
  simp only [crossThree, crossWeight]
  ring

theorem cross_term {Ψ : ℝ × ℝ → ℝ} (hΨ : ContDiff ℝ ∞ Ψ) {R : ℝ} (hR : 0 ≤ R)
    (hz : VanishBeyond R Ψ) (N : ℝ) :
    N ^ 3 * (∫ p in (0 : ℝ)..R, ∫ q in (0 : ℝ)..R, Ψ (p, q) * (p * q * nullK (N * p * q))) =
      -(N * Ψ (0, 0) / 12) - coneMass crossWeight (dQ (dP (dQ Ψ))) R N := by
  have h1 := contDiff_dQ hΨ
  have h2 := contDiff_dP h1
  have h3 := contDiff_dQ h2
  have c0 : Continuous fun x : ℝ × ℝ => crossOne N x.1 x.2 := by
    unfold crossOne
    fun_prop
  have c2 : Continuous fun x : ℝ × ℝ => crossTwo N x.1 x.2 := by
    unfold crossTwo
    fun_prop
  have hin : ∀ p ∈ uIcc 0 R,
      (∫ q in (0 : ℝ)..R, Ψ (p, q) * (N ^ 2 * (p * q) * nullK (N * p * q))) =
      -∫ q in (0 : ℝ)..R, dQ Ψ (p, q) * crossOne N p q := fun p hp => by
    rw [uIcc_of_le hR] at hp
    refine parts_zero (fun x => hasDerivAt_dQ hΨ p x) (hasDerivAt_crossOne N p)
      (h1.continuous.comp (by fun_prop)) ?_ (hz.eq_zero hp.1 hR (Or.inr le_rfl))
      (by simp [crossOne])
    exact (by fun_prop : Continuous fun q : ℝ => N ^ 2 * (p * q)).mul
      (continuous_nullK.comp (by fun_prop))
  have hsw := square_swap (F := fun p q => dQ Ψ (p, q) * crossOne N p q)
    ((h1.continuous.comp (by fun_prop : Continuous fun x : ℝ × ℝ => (x.1, x.2))).mul c0) R
  have hmid : ∀ q ∈ uIcc 0 R, (∫ p in (0 : ℝ)..R, dQ Ψ (p, q) * crossOne N p q) =
      -(1 / 12) * dQ Ψ (0, q) - ∫ p in (0 : ℝ)..R, dP (dQ Ψ) (p, q) * crossTwo N p q :=
    fun q hq => by
    rw [uIcc_of_le hR] at hq
    rw [intervalIntegral.integral_mul_deriv_eq_deriv_mul (fun x _ => hasDerivAt_dP h1 x q)
      (fun x _ => hasDerivAt_crossTwo_left N x q)
      ((h2.continuous.comp (by fun_prop : Continuous fun x : ℝ => (x, q))).intervalIntegrable _ _)
      ((c0.comp (by fun_prop : Continuous fun x : ℝ => (x, q))).intervalIntegrable _ _),
      hz.dQ.eq_zero hR hq.1 (Or.inl le_rfl)]
    simp only [crossTwo]
    norm_num
    ring
  have hsw2 := square_swap (F := fun p q => dP (dQ Ψ) (p, q) * crossTwo N p q)
    ((h2.continuous.comp (by fun_prop : Continuous fun x : ℝ × ℝ => (x.1, x.2))).mul c2) R
  have hlast : ∀ p ∈ uIcc 0 R, (∫ q in (0 : ℝ)..R, dP (dQ Ψ) (p, q) * crossTwo N p q) =
      -∫ q in (0 : ℝ)..R, dQ (dP (dQ Ψ)) (p, q) * crossThree N p q := fun p hp => by
    rw [uIcc_of_le hR] at hp
    exact parts_zero (fun x => hasDerivAt_dQ h2 p x) (hasDerivAt_crossThree N p)
      (h3.continuous.comp (by fun_prop)) (continuous_crossTwo N p)
      (hz.dQ.dP.eq_zero hp.1 hR (Or.inr le_rfl)) (by simp [crossThree])
  have hedge : (∫ q in (0 : ℝ)..R, dQ Ψ (0, q)) = -Ψ (0, 0) := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hasDerivAt_dQ hΨ 0 x)
      ((h1.continuous.comp (by fun_prop : Continuous fun x : ℝ => ((0 : ℝ), x))).intervalIntegrable
        _ _), hz.eq_zero le_rfl hR (Or.inr le_rfl), zero_sub]
  have i1 : IntervalIntegrable (fun q : ℝ => -(1 / 12) * dQ Ψ (0, q)) volume 0 R :=
    (continuous_const.mul (h1.continuous.comp
      (by fun_prop : Continuous fun x : ℝ => ((0 : ℝ), x)))).intervalIntegrable _ _
  have i2 : IntervalIntegrable (fun q : ℝ => ∫ p in (0 : ℝ)..R,
      dP (dQ Ψ) (p, q) * crossTwo N p q) volume 0 R := by
    have hs : Continuous fun x : ℝ × ℝ => (x.2, x.1) := by fun_prop
    have j1 : Continuous fun x : ℝ × ℝ => dP (dQ Ψ) (x.2, x.1) := h2.continuous.comp hs
    have j2 : Continuous fun x : ℝ × ℝ => crossTwo N x.2 x.1 := by
      unfold crossTwo
      fun_prop
    exact (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun q p => dP (dQ Ψ) (p, q) * crossTwo N p q) (j1.mul j2) 0 R).intervalIntegrable _ _
  have hA : (∫ p in (0 : ℝ)..R, ∫ q in (0 : ℝ)..R,
      Ψ (p, q) * (N ^ 2 * (p * q) * nullK (N * p * q))) =
      -(Ψ (0, 0) / 12) - ∫ p in (0 : ℝ)..R, ∫ q in (0 : ℝ)..R,
        dQ (dP (dQ Ψ)) (p, q) * crossThree N p q := by
    rw [intervalIntegral.integral_congr hin, intervalIntegral.integral_neg, hsw,
      intervalIntegral.integral_congr hmid, intervalIntegral.integral_sub i1 i2,
      intervalIntegral.integral_const_mul, hedge, ← hsw2, intervalIntegral.integral_congr hlast,
      intervalIntegral.integral_neg]
    ring
  rw [coneMass_cross]
  have h := (cross_scale Ψ R N).symm.trans hA
  linear_combination N * h

theorem nullMean_eq {Ψ : ℝ × ℝ → ℝ} (hΨ : ContDiff ℝ ∞ Ψ) {R : ℝ} (hR : 0 ≤ R)
    (hz : VanishBeyond R Ψ) (N : ℝ) :
    N * nullMean Ψ R N = 12 * coneMass crossWeight (dQ (dP (dQ Ψ))) R N -
      coneMass squareWeight (dQ (dQ (dQ Ψ))) R N -
      coneMass squareWeight (fun x => dP (dP (dP Ψ)) (x.2, x.1)) R N := by
  have hc : ∀ g : ℝ × ℝ → ℝ, Continuous g → Continuous fun x : ℝ × ℝ =>
      Ψ (x.1, x.2) * (g x * nullK (N * x.1 * x.2)) := fun g hg =>
    (hΨ.continuous.comp (by fun_prop)).mul (hg.mul (continuous_nullK.comp (by fun_prop)))
  have ca := hc (fun x => x.1 ^ 2) (by fun_prop)
  have cb := hc (fun x => x.2 ^ 2) (by fun_prop)
  have cd := hc (fun x => x.1 * x.2) (by fun_prop)
  have hinner : ∀ {g : ℝ × ℝ → ℝ}, Continuous g → ∀ p : ℝ,
      IntervalIntegrable (fun q => g (p, q)) volume 0 R := fun hg p =>
    (hg.comp (by fun_prop : Continuous fun q : ℝ => (p, q))).intervalIntegrable _ _
  have houter : ∀ {g : ℝ × ℝ → ℝ}, Continuous g →
      IntervalIntegrable (fun p => ∫ q in (0 : ℝ)..R, g (p, q)) volume 0 R := fun {g} hg =>
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun p q => g (p, q)) (hg.comp (by fun_prop : Continuous fun x : ℝ × ℝ => (x.1, x.2)))
      0 R).intervalIntegrable _ _
  have hsplit : (∫ p in (0 : ℝ)..R, ∫ q in (0 : ℝ)..R,
      (p - q) ^ 2 * Ψ (p, q) * nullK (N * p * q)) =
      (∫ p in (0 : ℝ)..R, ∫ q in (0 : ℝ)..R, Ψ (p, q) * (p ^ 2 * nullK (N * p * q))) +
      (∫ p in (0 : ℝ)..R, ∫ q in (0 : ℝ)..R, Ψ (p, q) * (q ^ 2 * nullK (N * p * q))) -
      2 * ∫ p in (0 : ℝ)..R, ∫ q in (0 : ℝ)..R, Ψ (p, q) * (p * q * nullK (N * p * q)) := by
    rw [← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add (houter ca) (houter cb),
      ← intervalIntegral.integral_sub ((houter ca).add (houter cb)) ((houter cd).const_mul 2)]
    refine intervalIntegral.integral_congr fun p _ => ?_
    rw [← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add (hinner ca p) (hinner cb p),
      ← intervalIntegral.integral_sub ((hinner ca p).add (hinner cb p))
        ((hinner cd p).const_mul 2)]
    refine intervalIntegral.integral_congr fun q _ => ?_
    ring
  have e1 := square_term_q hΨ hR hz N
  have e2 := square_term_p hΨ hR hz N
  have e3 := cross_term hΨ hR hz N
  rw [nullMean, hsplit]
  linear_combination e1 + e2 - 12 * e3

theorem abs_mul_nullMean_le {Ψ : ℝ × ℝ → ℝ} (hΨ : ContDiff ℝ ∞ Ψ) {R N B : ℝ} (hR : 0 ≤ R)
    (hN : 0 < N) (hz : VanishBeyond R Ψ)
    (b1 : ∀ p q, 0 ≤ p → p ≤ R → 0 ≤ q → q ≤ R → |dQ (dP (dQ Ψ)) (p, q)| ≤ B)
    (b2 : ∀ p q, 0 ≤ p → p ≤ R → 0 ≤ q → q ≤ R → |dQ (dQ (dQ Ψ)) (p, q)| ≤ B)
    (b3 : ∀ p q, 0 ≤ p → p ≤ R → 0 ≤ q → q ≤ R → |dP (dP (dP Ψ)) (p, q)| ≤ B) :
    |N * nullMean Ψ R N| ≤ 3 / 2 * √Real.pi * B * R := by
  have k1 := abs_coneMass_le hR hN (contDiff_dQ (contDiff_dP (contDiff_dQ hΨ))).continuous
    continuous_crossWeight integrable_crossWeight.integrableOn crossWeight_nonneg b1
  have k2 := abs_coneMass_le hR hN (contDiff_dQ (contDiff_dQ (contDiff_dQ hΨ))).continuous
    continuous_squareWeight integrable_squareWeight.integrableOn squareWeight_nonneg b2
  have k3 := abs_coneMass_le (F := fun x => dP (dP (dP Ψ)) (x.2, x.1)) hR hN
    ((contDiff_dP (contDiff_dP (contDiff_dP hΨ))).continuous.comp (by fun_prop))
    continuous_squareWeight integrable_squareWeight.integrableOn squareWeight_nonneg
    (fun p q h1 h2 h3 h4 => b3 q p h3 h4 h1 h2)
  rw [integral_crossWeight] at k1
  rw [integral_squareWeight] at k2 k3
  rw [nullMean_eq hΨ hR hz N, abs_le]
  rw [abs_le] at k1 k2 k3
  constructor <;> linarith [k1.1, k1.2, k2.1, k2.2, k3.1, k3.2]

theorem tendsto_nullMean {Ψ : ℝ × ℝ → ℝ} (hΨ : ContDiff ℝ ∞ Ψ) {R : ℝ} (hR : 0 < R)
    (hz : VanishBeyond R Ψ) :
    Tendsto (fun N : ℝ => 8 / √Real.pi * (N * nullMean Ψ R N)) atTop
      (𝓝 (2 * dQ (dQ Ψ) (0, 0) + 2 * dP (dP Ψ) (0, 0) - 8 * dP (dQ Ψ) (0, 0))) := by
  have hq1 := contDiff_dQ hΨ
  have hp1 := contDiff_dP hΨ
  have hqq := contDiff_dQ hq1
  have hpp := contDiff_dP hp1
  have hpq := contDiff_dP hq1
  have t1 := tendsto_coneMass hR (contDiff_dQ hpq).continuous
    continuous_crossWeight integrable_crossWeight.integrableOn crossWeight_nonneg
  have t2 := tendsto_coneMass hR (contDiff_dQ hqq).continuous
    continuous_squareWeight integrable_squareWeight.integrableOn squareWeight_nonneg
  have t3 := tendsto_coneMass (F := fun x => dP (dP (dP Ψ)) (x.2, x.1)) hR
    ((contDiff_dP hpp).continuous.comp (by fun_prop))
    continuous_squareWeight integrable_squareWeight.integrableOn squareWeight_nonneg
  have e1 : (∫ q in (0 : ℝ)..R, dQ (dP (dQ Ψ)) (0, q)) = -dP (dQ Ψ) (0, 0) := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hasDerivAt_dQ hpq 0 x)
      (((contDiff_dQ hpq).continuous.comp
        (by fun_prop : Continuous fun x : ℝ => ((0 : ℝ), x))).intervalIntegrable _ _),
      hz.dQ.dP.eq_zero le_rfl hR.le (Or.inr le_rfl), zero_sub]
  have e2 : (∫ q in (0 : ℝ)..R, dQ (dQ (dQ Ψ)) (0, q)) = -dQ (dQ Ψ) (0, 0) := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hasDerivAt_dQ hqq 0 x)
      (((contDiff_dQ hqq).continuous.comp
        (by fun_prop : Continuous fun x : ℝ => ((0 : ℝ), x))).intervalIntegrable _ _),
      hz.dQ.dQ.eq_zero le_rfl hR.le (Or.inr le_rfl), zero_sub]
  have e3 : (∫ q in (0 : ℝ)..R, dP (dP (dP Ψ)) (q, 0)) = -dP (dP Ψ) (0, 0) := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hasDerivAt_dP hpp x 0)
      (((contDiff_dP hpp).continuous.comp
        (by fun_prop : Continuous fun x : ℝ => (x, (0 : ℝ)))).intervalIntegrable _ _),
      hz.dP.dP.eq_zero hR.le le_rfl (Or.inl le_rfl), zero_sub]
  dsimp only at t3
  rw [integral_crossWeight, e1] at t1
  rw [integral_squareWeight, e2] at t2
  rw [integral_squareWeight, e3] at t3
  have hπ : √Real.pi ≠ 0 := (Real.sqrt_pos.2 Real.pi_pos).ne'
  have t := (((t1.const_mul 12).sub t2).sub t3).const_mul (8 / √Real.pi)
  have hfun : (fun N : ℝ => 8 / √Real.pi * (N * nullMean Ψ R N)) = fun N =>
      8 / √Real.pi * (12 * coneMass crossWeight (dQ (dP (dQ Ψ))) R N -
        coneMass squareWeight (dQ (dQ (dQ Ψ))) R N -
        coneMass squareWeight (fun x => dP (dP (dP Ψ)) (x.2, x.1)) R N) :=
    funext fun N => by rw [nullMean_eq hΨ hR.le hz N]
  rw [hfun]
  convert t using 2
  field_simp
  ring

end PhysProof.Pregeometry.FourDimensionalLayer
