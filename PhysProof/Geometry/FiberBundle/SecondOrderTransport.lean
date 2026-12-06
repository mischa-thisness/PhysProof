import PhysProof.Geometry.FiberBundle.UnitaryBundleLift
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Util.AssertNoSorry
import PhysProof.Util.AssertPureKernel

/-! The transport expanded to second order — the Dyson term — road-002 U6b-i — the transport's SECOND-order expansion, the brick the road names as "the prodErr tower one order deeper". -/

namespace PhysProof
namespace UnitaryBundleLift

open Set MeasureTheory

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸]
  [StarRing 𝔸] [StarModule ℝ 𝔸] [ContinuousStar 𝔸]

noncomputable def dysonSecond (A : ℝ → 𝔸) (T : ℝ) : 𝔸 :=
  ∫ t in (0 : ℝ)..T, A t * (∫ u in (0 : ℝ)..t, A u)

theorem dysonSecond_const (a : 𝔸) (T : ℝ) :
    dysonSecond (fun _ => a) T = (T ^ 2 / 2) • (a * a) := by
  have hinner : ∀ t : ℝ, (∫ _u in (0 : ℝ)..t, a) = t • a := by
    intro t; rw [intervalIntegral.integral_const]; simp
  have : dysonSecond (fun _ => a) T = ∫ t in (0 : ℝ)..T, t • (a * a) := by
    rw [dysonSecond]
    refine intervalIntegral.integral_congr (fun t _ => ?_)
    rw [hinner t, mul_smul_comm]
  rw [this, intervalIntegral.integral_smul_const]
  congr 1
  rw [integral_id]
  ring

theorem const_second_order_model (a : 𝔸) (T : ℝ) :
    (1 : 𝔸) - (∫ _t in (0 : ℝ)..T, a) + dysonSecond (fun _ => a) T
      = 1 - T • a + (2⁻¹ : ℝ) • ((T • a) * (T • a)) := by
  have hsq : (T • a) * (T • a) = (T ^ 2) • (a * a) := by
    rw [smul_mul_assoc, mul_smul_comm, smul_smul, ← pow_two]
  rw [dysonSecond_const, intervalIntegral.integral_const, hsq, smul_smul]
  simp only [sub_zero]
  congr 2
  ring

theorem norm_transport_sub_second_order_le {T C : ℝ} (hT : 0 ≤ T) (hCnn : 0 ≤ C)
    {A g : ℝ → 𝔸} (hA : Continuous A)
    (hC : ∀ t ∈ Icc (0 : ℝ) T, ‖A t‖ ≤ C)
    (hg0 : g 0 = 1)
    (hg : ∀ t ∈ Icc (0 : ℝ) T,
      HasDerivWithinAt g (-(A t * g t)) (Icc (0 : ℝ) T) t) :
    ‖g T - (1 - (∫ t in (0 : ℝ)..T, A t) + dysonSecond A T)‖
      ≤ C ^ 3 * (‖(1 : 𝔸)‖ * Real.exp (C * T)) * T ^ 3 := by
  set M : ℝ := ‖(1 : 𝔸)‖ * Real.exp (C * T) with hMdef
  have hMnn : 0 ≤ M := by positivity
  have hgcont : ContinuousOn g (Icc 0 T) := HasDerivWithinAt.continuousOn hg
  have hprim : Continuous (fun t : ℝ => ∫ u in (0 : ℝ)..t, A u) :=
    intervalIntegral.continuous_primitive
      (fun a b => (hA.intervalIntegrable a b)) 0
  have hi1 : IntervalIntegrable (fun t => A t * g t) volume 0 T := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hT]; exact hA.continuousOn.mul hgcont
  have hi2 : IntervalIntegrable A volume 0 T := hA.intervalIntegrable 0 T
  have hi3 : IntervalIntegrable
      (fun t => A t * (∫ u in (0 : ℝ)..t, A u)) volume 0 T :=
    (hA.mul hprim).intervalIntegrable 0 T
  have hi12 : IntervalIntegrable (fun t => A t * g t - A t) volume 0 T :=
    hi1.sub hi2
  set R : ℝ → 𝔸 :=
    fun t => A t * (g t - (1 - ∫ u in (0 : ℝ)..t, A u)) with hRdef
  have hRpt : ∀ t : ℝ,
      R t = (A t * g t - A t) + A t * (∫ u in (0 : ℝ)..t, A u) := by
    intro t; rw [hRdef]; simp only []; noncomm_ring
  have hRint : (∫ t in (0 : ℝ)..T, R t)
      = ((∫ t in (0 : ℝ)..T, A t * g t) - ∫ t in (0 : ℝ)..T, A t)
        + dysonSecond A T := by
    have hcongr : (∫ t in (0 : ℝ)..T, R t)
        = ∫ t in (0 : ℝ)..T,
            ((A t * g t - A t) + A t * (∫ u in (0 : ℝ)..t, A u)) :=
      intervalIntegral.integral_congr (fun t _ => hRpt t)
    rw [hcongr, intervalIntegral.integral_add hi12 hi3,
      intervalIntegral.integral_sub hi1 hi2, dysonSecond]
  have hIF : g T = 1 - ∫ t in (0 : ℝ)..T, A t * g t :=
    transport_integral_form hT hA.continuousOn hg0 hg
  have htarget : g T - (1 - (∫ t in (0 : ℝ)..T, A t) + dysonSecond A T)
      = -∫ t in (0 : ℝ)..T, R t := by
    rw [hIF, hRint]; abel
  rw [htarget, norm_neg]
  have hbound : ∀ t ∈ Set.uIoc (0 : ℝ) T, ‖R t‖ ≤ C ^ 3 * M * T ^ 2 := by
    intro t ht
    have htIcc : t ∈ Icc (0 : ℝ) T := by
      rw [Set.uIoc_of_le hT] at ht; exact ⟨ht.1.le, ht.2⟩
    have hsub : Icc (0 : ℝ) t ⊆ Icc (0 : ℝ) T :=
      Set.Icc_subset_Icc le_rfl htIcc.2
    have hgt : ∀ s ∈ Icc (0 : ℝ) t,
        HasDerivWithinAt g (-(A s * g s)) (Icc (0 : ℝ) t) s :=
      fun s hs => (hg s (hsub hs)).mono hsub
    have hinner := norm_transport_sub_first_order_le (T := t) (C := C)
      htIcc.1 hCnn hA.continuousOn (fun s hs => hC s (hsub hs)) hg0 hgt
    have hexpmono : Real.exp (C * t) ≤ Real.exp (C * T) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left htIcc.2 hCnn)
    have hMt : ‖(1 : 𝔸)‖ * Real.exp (C * t) ≤ M := by
      rw [hMdef]; exact mul_le_mul_of_nonneg_left hexpmono (norm_nonneg _)
    have hstep : ‖g t - (1 - ∫ u in (0 : ℝ)..t, A u)‖ ≤ C ^ 2 * M * T ^ 2 := by
      refine hinner.trans ?_
      have ht2 : t ^ 2 ≤ T ^ 2 := by nlinarith [htIcc.1, htIcc.2]
      have key : (‖(1 : 𝔸)‖ * Real.exp (C * t)) * t ^ 2 ≤ M * T ^ 2 :=
        mul_le_mul hMt ht2 (by positivity) hMnn
      calc C * (C * (‖(1 : 𝔸)‖ * Real.exp (C * t)) * t) * t
          = C ^ 2 * ((‖(1 : 𝔸)‖ * Real.exp (C * t)) * t ^ 2) := by ring
        _ ≤ C ^ 2 * (M * T ^ 2) := mul_le_mul_of_nonneg_left key (sq_nonneg C)
        _ = C ^ 2 * M * T ^ 2 := by ring
    calc ‖R t‖ ≤ ‖A t‖ * ‖g t - (1 - ∫ u in (0 : ℝ)..t, A u)‖ :=
          norm_mul_le _ _
      _ ≤ C * (C ^ 2 * M * T ^ 2) :=
          mul_le_mul (hC t htIcc) hstep (norm_nonneg _) hCnn
      _ = C ^ 3 * M * T ^ 2 := by ring
  have := intervalIntegral.norm_integral_le_of_norm_le_const hbound
  rw [sub_zero, abs_of_nonneg hT] at this
  calc ‖∫ t in (0 : ℝ)..T, R t‖ ≤ C ^ 3 * M * T ^ 2 * T := this
    _ = C ^ 3 * M * T ^ 3 := by ring

noncomputable def dysonSecondRev (A : ℝ → 𝔸) (T : ℝ) : 𝔸 :=
  ∫ t in (0 : ℝ)..T, (∫ u in (0 : ℝ)..t, A u) * A t

theorem star_dysonSecond [NormedStarGroup 𝔸] {A : ℝ → 𝔸} (hA : Continuous A)
    (hanti : ∀ t, star (A t) = -A t) (T : ℝ) :
    star (dysonSecond A T) = dysonSecondRev A T := by
  have hprim : Continuous (fun t : ℝ => ∫ u in (0 : ℝ)..t, A u) :=
    intervalIntegral.continuous_primitive
      (fun a b => (hA.intervalIntegrable a b)) 0
  have hi : IntervalIntegrable
      (fun t => A t * (∫ u in (0 : ℝ)..t, A u)) volume 0 T :=
    (hA.mul hprim).intervalIntegrable 0 T
  rw [dysonSecond, star_intervalIntegral _ hi, dysonSecondRev]
  refine intervalIntegral.integral_congr (fun t _ => ?_)
  have hstarPrim : star (∫ u in (0 : ℝ)..t, A u) = -∫ u in (0 : ℝ)..t, A u := by
    rw [star_intervalIntegral A (hA.intervalIntegrable 0 t)]
    simp only [hanti]
    rw [intervalIntegral.integral_neg]
  rw [star_mul, hstarPrim, hanti t, neg_mul_neg]

theorem norm_star_transport_sub_second_order_le [NormedStarGroup 𝔸]
    {T C : ℝ} (hT : 0 ≤ T) (hCnn : 0 ≤ C)
    {A g : ℝ → 𝔸} (hA : Continuous A)
    (hC : ∀ t ∈ Icc (0 : ℝ) T, ‖A t‖ ≤ C)
    (hanti : ∀ t, star (A t) = -A t)
    (hg0 : g 0 = 1)
    (hg : ∀ t ∈ Icc (0 : ℝ) T,
      HasDerivWithinAt g (-(A t * g t)) (Icc (0 : ℝ) T) t) :
    ‖star (g T) - (1 + (∫ t in (0 : ℝ)..T, A t) + dysonSecondRev A T)‖
      ≤ C ^ 3 * (‖(1 : 𝔸)‖ * Real.exp (C * T)) * T ^ 3 := by
  have hAint : IntervalIntegrable A volume 0 T := hA.intervalIntegrable 0 T
  have hflip : star (1 - (∫ t in (0 : ℝ)..T, A t) + dysonSecond A T)
      = 1 + (∫ t in (0 : ℝ)..T, A t) + dysonSecondRev A T := by
    rw [star_add, star_sub, star_one, star_intervalIntegral A hAint,
      star_dysonSecond hA hanti T]
    simp only [hanti]
    rw [intervalIntegral.integral_neg, sub_neg_eq_add]
  rw [← hflip, ← star_sub, norm_star]
  exact norm_transport_sub_second_order_le hT hCnn hA hC hg0 hg

theorem dysonSecond_sub_rev [NormedStarGroup 𝔸] {A : ℝ → 𝔸}
    (hA : Continuous A) (T : ℝ) :
    dysonSecond A T - dysonSecondRev A T
      = ∫ t in (0 : ℝ)..T, ⁅A t, ∫ u in (0 : ℝ)..t, A u⁆ := by
  have hprim : Continuous (fun t : ℝ => ∫ u in (0 : ℝ)..t, A u) :=
    intervalIntegral.continuous_primitive
      (fun a b => (hA.intervalIntegrable a b)) 0
  have hi1 : IntervalIntegrable
      (fun t => A t * (∫ u in (0 : ℝ)..t, A u)) volume 0 T :=
    (hA.mul hprim).intervalIntegrable 0 T
  have hi2 : IntervalIntegrable
      (fun t => (∫ u in (0 : ℝ)..t, A u) * A t) volume 0 T :=
    (hprim.mul hA).intervalIntegrable 0 T
  rw [dysonSecond, dysonSecondRev, ← intervalIntegral.integral_sub hi1 hi2]
  refine intervalIntegral.integral_congr (fun t _ => ?_)
  rw [Ring.lie_def]

theorem dysonSecond_eq_rev_const [NormedStarGroup 𝔸] (a : 𝔸) (T : ℝ) :
    dysonSecond (fun _ => a) T = dysonSecondRev (fun _ => a) T := by
  have h := dysonSecond_sub_rev (A := fun _ : ℝ => a) continuous_const T
  have hzero : (∫ t in (0 : ℝ)..T, ⁅a, ∫ _u in (0 : ℝ)..t, a⁆) = 0 := by
    have : ∀ t : ℝ, ⁅a, ∫ _u in (0 : ℝ)..t, a⁆ = 0 := by
      intro t
      rw [intervalIntegral.integral_const]
      simp only [sub_zero]
      rw [Ring.lie_def, mul_smul_comm, smul_mul_assoc, sub_self]
    rw [intervalIntegral.integral_congr (fun t _ => this t)]
    simp
  rw [hzero] at h
  exact sub_eq_zero.mp h

theorem dysonSecond_add_rev {A : ℝ → 𝔸} (hA : Continuous A) (T : ℝ) :
    dysonSecond A T + dysonSecondRev A T
      = (∫ t in (0 : ℝ)..T, A t) * (∫ t in (0 : ℝ)..T, A t) := by
  set P : ℝ → 𝔸 := fun s => ∫ u in (0 : ℝ)..s, A u with hP
  have hPderiv : ∀ t : ℝ, HasDerivAt P (A t) t := by
    intro t
    exact intervalIntegral.integral_hasDerivAt_right
      (hA.intervalIntegrable 0 t) (hA.stronglyMeasurableAtFilter _ _)
      hA.continuousAt
  have hPcont : Continuous P :=
    intervalIntegral.continuous_primitive
      (fun a b => (hA.intervalIntegrable a b)) 0
  have hsq : ∀ t : ℝ, HasDerivAt (fun s => P s * P s) (A t * P t + P t * A t) t := by
    intro t
    convert (hPderiv t).mul (hPderiv t) using 1 <;> rfl
  have hint : IntervalIntegrable (fun t => A t * P t + P t * A t) volume 0 T :=
    ((hA.mul hPcont).add (hPcont.mul hA)).intervalIntegrable 0 T
  have hftc : (∫ t in (0 : ℝ)..T, (A t * P t + P t * A t))
      = P T * P T - P 0 * P 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hsq t) hint
  have hP0 : P 0 = 0 := by rw [hP]; simp
  have hsplit : (∫ t in (0 : ℝ)..T, (A t * P t + P t * A t))
      = dysonSecond A T + dysonSecondRev A T := by
    rw [dysonSecond, dysonSecondRev]
    exact intervalIntegral.integral_add
      ((hA.mul hPcont).intervalIntegrable 0 T)
      ((hPcont.mul hA).intervalIntegrable 0 T)
  rw [← hsplit, hftc, hP0, mul_zero, sub_zero]

theorem crossSum_decomp (L U R B : 𝔸) :
    L * U + L * R + L * B + U * R + U * B + R * B
      = ⁅R, B⁆ - R * R - B * B
        + ⁅U + B, R⁆ + (L + R) * (U + B) + (L + R) * R + (U + B) * B := by
  simp only [Ring.lie_def]
  noncomm_ring

theorem secondOrder_model_collapses (L U R B : 𝔸) :
    (R * R + B * B) + (L * U + L * R + L * B + U * R + U * B + R * B)
      = ⁅R, B⁆
        + (⁅U + B, R⁆ + (L + R) * (U + B) + (L + R) * R + (U + B) * B) := by
  rw [crossSum_decomp]; abel

theorem norm_primitive_sub_le {A A' : ℝ → 𝔸} {D T : ℝ} (hT : 0 ≤ T)
    (hA : Continuous A) (hA' : Continuous A')
    (hD : ∀ u ∈ Icc (0 : ℝ) T, ‖A u - A' u‖ ≤ D)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    ‖(∫ u in (0 : ℝ)..t, A u) - ∫ u in (0 : ℝ)..t, A' u‖ ≤ D * T := by
  rw [← intervalIntegral.integral_sub (hA.intervalIntegrable 0 t)
    (hA'.intervalIntegrable 0 t)]
  have h := intervalIntegral.norm_integral_le_of_norm_le_const
    (f := fun u => A u - A' u) (a := (0 : ℝ)) (b := t)
    (fun u hu => by
      rw [Set.uIoc_of_le ht.1] at hu
      exact hD u ⟨hu.1.le, hu.2.trans ht.2⟩)
  rw [sub_zero, abs_of_nonneg ht.1] at h
  exact h.trans (mul_le_mul_of_nonneg_left ht.2
    ((norm_nonneg _).trans (hD 0 ⟨le_rfl, hT⟩)))

theorem norm_dysonSecond_sub_le {A A' : ℝ → 𝔸} {C C' D T : ℝ} (hT : 0 ≤ T)
    (hA : Continuous A) (hA' : Continuous A')
    (hC : ∀ t, ‖A t‖ ≤ C) (hC' : ∀ t, ‖A' t‖ ≤ C')
    (hD : ∀ t ∈ Icc (0 : ℝ) T, ‖A t - A' t‖ ≤ D) :
    ‖dysonSecond A T - dysonSecond A' T‖ ≤ (C + C') * D * T ^ 2 := by
  have hCnn : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  have hC'nn : 0 ≤ C' := (norm_nonneg _).trans (hC' 0)
  have hDnn : 0 ≤ D := (norm_nonneg _).trans (hD 0 ⟨le_rfl, hT⟩)
  have hPc : Continuous (fun t : ℝ => ∫ u in (0 : ℝ)..t, A u) :=
    intervalIntegral.continuous_primitive (fun a b => hA.intervalIntegrable a b) 0
  have hP'c : Continuous (fun t : ℝ => ∫ u in (0 : ℝ)..t, A' u) :=
    intervalIntegral.continuous_primitive (fun a b => hA'.intervalIntegrable a b) 0
  have hsplit : dysonSecond A T - dysonSecond A' T
      = ∫ t in (0 : ℝ)..T,
          (A t * (∫ u in (0 : ℝ)..t, A u)
            - A' t * (∫ u in (0 : ℝ)..t, A' u)) :=
    (intervalIntegral.integral_sub ((hA.mul hPc).intervalIntegrable 0 T)
      ((hA'.mul hP'c).intervalIntegrable 0 T)).symm
  have hpt : ∀ t ∈ Set.uIoc (0 : ℝ) T,
      ‖A t * (∫ u in (0 : ℝ)..t, A u) - A' t * (∫ u in (0 : ℝ)..t, A' u)‖
        ≤ (C + C') * D * T := by
    intro t ht
    have htIcc : t ∈ Icc (0 : ℝ) T := by
      rw [Set.uIoc_of_le hT] at ht; exact ⟨ht.1.le, ht.2⟩
    have hfac : A t * (∫ u in (0 : ℝ)..t, A u) - A' t * (∫ u in (0 : ℝ)..t, A' u)
        = (A t - A' t) * (∫ u in (0 : ℝ)..t, A u)
          + A' t * ((∫ u in (0 : ℝ)..t, A u) - ∫ u in (0 : ℝ)..t, A' u) := by
      noncomm_ring
    have hPb : ‖∫ u in (0 : ℝ)..t, A u‖ ≤ C * T := by
      have h := intervalIntegral.norm_integral_le_of_norm_le_const
        (f := A) (a := (0 : ℝ)) (b := t) (fun u _ => hC u)
      rw [sub_zero, abs_of_nonneg htIcc.1] at h
      exact h.trans (mul_le_mul_of_nonneg_left htIcc.2 hCnn)
    have hPd : ‖(∫ u in (0 : ℝ)..t, A u) - ∫ u in (0 : ℝ)..t, A' u‖ ≤ D * T :=
      norm_primitive_sub_le hT hA hA' hD htIcc
    rw [hfac]
    calc ‖(A t - A' t) * (∫ u in (0 : ℝ)..t, A u)
            + A' t * ((∫ u in (0 : ℝ)..t, A u) - ∫ u in (0 : ℝ)..t, A' u)‖
        ≤ ‖(A t - A' t) * (∫ u in (0 : ℝ)..t, A u)‖
          + ‖A' t * ((∫ u in (0 : ℝ)..t, A u) - ∫ u in (0 : ℝ)..t, A' u)‖ :=
          norm_add_le _ _
      _ ≤ D * (C * T) + C' * (D * T) := by
          gcongr
          · exact (norm_mul_le _ _).trans
              (mul_le_mul (hD t htIcc) hPb (norm_nonneg _) hDnn)
          · exact (norm_mul_le _ _).trans
              (mul_le_mul (hC' t) hPd (norm_nonneg _) hC'nn)
      _ = (C + C') * D * T := by ring
  rw [hsplit]
  have h := intervalIntegral.norm_integral_le_of_norm_le_const hpt
  rw [sub_zero, abs_of_nonneg hT] at h
  exact h.trans (le_of_eq (by ring))

theorem norm_dysonPair_sub_sq_le {A A' : ℝ → 𝔸} {C C' D T : ℝ} (hT : 0 ≤ T)
    (hA : Continuous A) (hA' : Continuous A')
    (hC : ∀ t, ‖A t‖ ≤ C) (hC' : ∀ t, ‖A' t‖ ≤ C')
    (hD : ∀ t ∈ Icc (0 : ℝ) T, ‖A t - A' t‖ ≤ D) :
    ‖dysonSecondRev A T + dysonSecond A' T
        - (∫ t in (0 : ℝ)..T, A t) * (∫ t in (0 : ℝ)..T, A t)‖
      ≤ (C + C') * D * T ^ 2 := by
  have hsum := dysonSecond_add_rev hA T
  have hkey : dysonSecondRev A T + dysonSecond A' T
      - (∫ t in (0 : ℝ)..T, A t) * (∫ t in (0 : ℝ)..T, A t)
      = dysonSecond A' T - dysonSecond A T := by
    rw [← hsum]; abel
  rw [hkey]
  have := norm_dysonSecond_sub_le (A := A') (A' := A) hT hA' hA hC' hC
    (fun t ht => by
      have h := hD t ht
      rw [← norm_neg, neg_sub] at h
      exact h)
  exact this.trans (le_of_eq (by ring))

noncomputable def sinShift : ℝ → ℝ → ℝ := fun s t => Real.sin (s * t)

theorem sinShift_continuous : Continuous (Function.uncurry sinShift) :=
  Real.continuous_sin.comp (continuous_fst.mul continuous_snd)

theorem sinShift_bounded (s t : ℝ) : ‖sinShift s t‖ ≤ 1 := by
  rw [sinShift, Real.norm_eq_abs]
  exact Real.abs_sin_le_one _

theorem sinShift_no_global_modulus {ε : ℝ} (hε : 0 < ε) :
    ∃ t : ℝ, ‖sinShift 0 t - sinShift ε t‖ = 1 := by
  refine ⟨Real.pi / (2 * ε), ?_⟩
  have h : ε * (Real.pi / (2 * ε)) = Real.pi / 2 := by
    field_simp
  rw [sinShift, sinShift, h, zero_mul, Real.sin_zero, Real.sin_pi_div_two,
    zero_sub, norm_neg, Real.norm_eq_abs, abs_one]

theorem sinShift_window_modulus {ε : ℝ} (hε : 0 ≤ ε) :
    ∀ t ∈ Set.Icc (0 : ℝ) ε, ‖sinShift 0 t - sinShift ε t‖ ≤ ε ^ 2 := by
  intro t ht
  rw [sinShift, sinShift, zero_mul, Real.sin_zero, zero_sub, norm_neg,
    Real.norm_eq_abs]
  calc |Real.sin (ε * t)| ≤ |ε * t| := Real.abs_sin_le_abs
    _ = ε * t := by rw [abs_of_nonneg (mul_nonneg hε ht.1)]
    _ ≤ ε * ε := mul_le_mul_of_nonneg_left ht.2 hε
    _ = ε ^ 2 := by ring

theorem secondOrder_model_collapses_star (L U R B : 𝔸) :
    (L * L + U * U) + (L * U + L * R + L * B + U * R + U * B + R * B)
      = (⁅R, B⁆
          + (⁅U + B, R⁆ + (L + R) * (U + B) + (L + R) * R + (U + B) * B))
        + (((L + R) * L + L * (L + R) - (L + R) * (L + R))
            + ((U + B) * U + U * (U + B) - (U + B) * (U + B))) := by
  rw [← secondOrder_model_collapses L U R B]
  noncomm_ring

theorem norm_dysonSecond_le {A : ℝ → 𝔸} {C T : ℝ} (hT : 0 ≤ T) (hCnn : 0 ≤ C)
    (_hA : Continuous A) (hC : ∀ t, ‖A t‖ ≤ C) :
    ‖dysonSecond A T‖ ≤ C ^ 2 * T ^ 2 := by
  have hinner : ∀ t ∈ Set.uIoc (0 : ℝ) T,
      ‖A t * (∫ u in (0 : ℝ)..t, A u)‖ ≤ C ^ 2 * T := by
    intro t ht
    have ht' : t ∈ Ioc (0 : ℝ) T := by rwa [Set.uIoc_of_le hT] at ht
    have hprim : ‖∫ u in (0 : ℝ)..t, A u‖ ≤ C * T := by
      have h := intervalIntegral.norm_integral_le_of_norm_le_const
        (f := A) (a := (0 : ℝ)) (b := t) (fun u _ => hC u)
      rw [sub_zero, abs_of_pos ht'.1] at h
      exact h.trans (mul_le_mul_of_nonneg_left ht'.2 hCnn)
    calc ‖A t * (∫ u in (0 : ℝ)..t, A u)‖
        ≤ ‖A t‖ * ‖∫ u in (0 : ℝ)..t, A u‖ := norm_mul_le _ _
      _ ≤ C * (C * T) := mul_le_mul (hC t) hprim (norm_nonneg _) hCnn
      _ = C ^ 2 * T := by ring
  have h := intervalIntegral.norm_integral_le_of_norm_le_const
    (f := fun t => A t * (∫ u in (0 : ℝ)..t, A u)) (a := (0 : ℝ)) (b := T) hinner
  rw [sub_zero, abs_of_nonneg hT] at h
  calc ‖dysonSecond A T‖ = ‖∫ t in (0 : ℝ)..T, A t * (∫ u in (0 : ℝ)..t, A u)‖ := by
        rw [dysonSecond]
    _ ≤ C ^ 2 * T * T := h
    _ = C ^ 2 * T ^ 2 := by ring

theorem norm_dysonSecondRev_le {A : ℝ → 𝔸} {C T : ℝ} (hT : 0 ≤ T) (hCnn : 0 ≤ C)
    (_hA : Continuous A) (hC : ∀ t, ‖A t‖ ≤ C) :
    ‖dysonSecondRev A T‖ ≤ C ^ 2 * T ^ 2 := by
  have hinner : ∀ t ∈ Set.uIoc (0 : ℝ) T,
      ‖(∫ u in (0 : ℝ)..t, A u) * A t‖ ≤ C ^ 2 * T := by
    intro t ht
    have ht' : t ∈ Ioc (0 : ℝ) T := by rwa [Set.uIoc_of_le hT] at ht
    have hprim : ‖∫ u in (0 : ℝ)..t, A u‖ ≤ C * T := by
      have h := intervalIntegral.norm_integral_le_of_norm_le_const
        (f := A) (a := (0 : ℝ)) (b := t) (fun u _ => hC u)
      rw [sub_zero, abs_of_pos ht'.1] at h
      exact h.trans (mul_le_mul_of_nonneg_left ht'.2 hCnn)
    calc ‖(∫ u in (0 : ℝ)..t, A u) * A t‖
        ≤ ‖∫ u in (0 : ℝ)..t, A u‖ * ‖A t‖ := norm_mul_le _ _
      _ ≤ (C * T) * C := mul_le_mul hprim (hC t) (norm_nonneg _) (by positivity)
      _ = C ^ 2 * T := by ring
  have h := intervalIntegral.norm_integral_le_of_norm_le_const
    (f := fun t => (∫ u in (0 : ℝ)..t, A u) * A t) (a := (0 : ℝ)) (b := T) hinner
  rw [sub_zero, abs_of_nonneg hT] at h
  calc ‖dysonSecondRev A T‖ = ‖∫ t in (0 : ℝ)..T, (∫ u in (0 : ℝ)..t, A u) * A t‖ := by
        rw [dysonSecondRev]
    _ ≤ C ^ 2 * T * T := h
    _ = C ^ 2 * T ^ 2 := by ring

example (A : ℝ → 𝔸) : dysonSecond A 0 = 0 := by
  rw [dysonSecond, intervalIntegral.integral_same]

end UnitaryBundleLift
end PhysProof

namespace PhysProof.UnitaryBundleLift
assert_no_sorry dysonSecond_const
assert_no_sorry const_second_order_model
assert_no_sorry norm_transport_sub_second_order_le
assert_no_sorry star_dysonSecond
assert_no_sorry norm_star_transport_sub_second_order_le
assert_no_sorry dysonSecond_sub_rev
assert_no_sorry dysonSecond_eq_rev_const
assert_no_sorry dysonSecond_add_rev
assert_no_sorry crossSum_decomp
assert_no_sorry secondOrder_model_collapses
assert_no_sorry norm_primitive_sub_le
assert_no_sorry norm_dysonSecond_sub_le
assert_no_sorry norm_dysonPair_sub_sq_le
assert_no_sorry sinShift_no_global_modulus
assert_no_sorry sinShift_window_modulus
assert_no_sorry norm_dysonSecond_le
assert_no_sorry norm_dysonSecondRev_le
assert_no_sorry secondOrder_model_collapses_star
end PhysProof.UnitaryBundleLift

namespace PhysProof.UnitaryBundleLift
assert_pure_kernel dysonSecond_const
assert_pure_kernel const_second_order_model
assert_pure_kernel norm_transport_sub_second_order_le
assert_pure_kernel star_dysonSecond
assert_pure_kernel norm_star_transport_sub_second_order_le
assert_pure_kernel dysonSecond_sub_rev
assert_pure_kernel dysonSecond_eq_rev_const
assert_pure_kernel dysonSecond_add_rev
assert_pure_kernel crossSum_decomp
assert_pure_kernel secondOrder_model_collapses
assert_pure_kernel norm_primitive_sub_le
assert_pure_kernel norm_dysonSecond_sub_le
assert_pure_kernel norm_dysonPair_sub_sq_le
assert_pure_kernel sinShift_no_global_modulus
assert_pure_kernel sinShift_window_modulus
assert_pure_kernel norm_dysonSecond_le
assert_pure_kernel norm_dysonSecondRev_le
assert_pure_kernel secondOrder_model_collapses_star
end PhysProof.UnitaryBundleLift
