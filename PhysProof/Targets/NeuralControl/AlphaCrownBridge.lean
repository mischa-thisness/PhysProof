import PhysProof.Targets.NeuralControl.RealBridge
import PhysProof.Targets.NeuralControl.KernelReplay.AlphaCrown
import PhysProof.Util.AssertPureKernel

/-! Alpha-CROWN Real Soundness Bridge — Soundness of asymmetric `affReLUWithAlpha` over ℝ. -/

namespace PhysProof.NeuralControl

open PhysProof.NeuralControl.KernelReplay

noncomputable def affEvalReal (a : Aff2) (dx dv : ℝ) : ℝ :=
  toReal a.c0 + toReal a.cx * dx + toReal a.cv * dv

def Aff2BoundsContains (b : Aff2Bounds) (dx dv y : ℝ) : Prop :=
  0 ≤ b.lo.err ∧ 0 ≤ b.hi.err ∧
  affEvalReal b.lo dx dv - toReal b.lo.err ≤ y ∧
  y ≤ affEvalReal b.hi dx dv + toReal b.hi.err

theorem aff2Bounds_ofAff2_sound {a : Aff2} {dx dv y : ℝ}
    (ha : Aff2Contains a dx dv y) (herr : 0 ≤ a.err) :
    Aff2BoundsContains (Aff2Bounds.ofAff2 a) dx dv y := by
  have habs := abs_le.mp ha
  refine ⟨herr, herr, ?_, ?_⟩ <;> dsimp [Aff2Bounds.ofAff2, affEvalReal] <;> linarith

theorem aff2Bounds_const_sound (c : Int) (dx dv : ℝ) :
    Aff2BoundsContains (Aff2Bounds.const c) dx dv (toReal c) := by
  refine ⟨le_rfl, le_rfl, ?_, ?_⟩ <;> simp [Aff2Bounds.const, affConst, affEvalReal, toReal_zero]

theorem aff2Bounds_lower_sound {b : Aff2Bounds} {rx rv : Int} {dx dv y : ℝ}
    (hb : Aff2BoundsContains b dx dv y) (hdx : |dx| ≤ toReal rx) (hdv : |dv| ≤ toReal rv) :
    toReal (b.lower rx rv) ≤ y := by
  unfold Aff2Bounds.lower affLower
  rw [toReal_sub, toReal_sub]
  have hlin := (abs_le.mp (affLinRadius_bound (a := b.lo) hdx hdv)).1
  have hlo := hb.2.2.1
  unfold affEvalReal at hlo
  linarith

theorem aff2Bounds_upper_sound {b : Aff2Bounds} {rx rv : Int} {dx dv y : ℝ}
    (hb : Aff2BoundsContains b dx dv y) (hdx : |dx| ≤ toReal rx) (hdv : |dv| ≤ toReal rv) :
    y ≤ toReal (b.upper rx rv) := by
  unfold Aff2Bounds.upper affUpper
  rw [toReal_add, toReal_add]
  have hlin := (abs_le.mp (affLinRadius_bound (a := b.hi) hdx hdv)).2
  have hhi := hb.2.2.2
  unfold affEvalReal at hhi
  linarith

private theorem edivCeil_nonneg_of_nonneg {a b : Int} (ha : 0 ≤ a) (hb : 0 < b) :
    0 ≤ edivCeil a b := by
  have h := le_edivCeil_mul a b hb
  nlinarith

private theorem affRoundingSlack_nonneg {rx rv : Int} (hrx : 0 ≤ rx) (hrv : 0 ≤ rv) :
    0 ≤ affRoundingSlack rx rv := by
  unfold affRoundingSlack
  have h1 := edivCeil_nonneg_of_nonneg hrx qScale_pos
  have h2 := edivCeil_nonneg_of_nonneg hrv qScale_pos
  omega

private theorem affScale_err_nonneg {rx rv k : Int} {a : Aff2}
    (hrx : 0 ≤ rx) (hrv : 0 ≤ rv) (ha : 0 ≤ a.err) :
    0 ≤ (affScale rx rv k a).err := by
  unfold affScale
  dsimp only
  have hiabs : 0 ≤ iabs k := by unfold iabs; split_ifs <;> omega
  have h1 := edivCeil_nonneg_of_nonneg (mul_nonneg hiabs ha) qScale_pos
  have h2 := affRoundingSlack_nonneg hrx hrv
  omega

theorem affBoundsAdd_sound {a b : Aff2Bounds} {dx dv y1 y2 : ℝ}
    (ha : Aff2BoundsContains a dx dv y1) (hb : Aff2BoundsContains b dx dv y2) :
    Aff2BoundsContains (affBoundsAdd a b) dx dv (y1 + y2) := by
  obtain ⟨ha1, ha2, ha3, ha4⟩ := ha
  obtain ⟨hb1, hb2, hb3, hb4⟩ := hb
  refine ⟨add_nonneg ha1 hb1, add_nonneg ha2 hb2, ?_, ?_⟩
  · unfold affBoundsAdd affAdd affEvalReal at *
    dsimp only at *
    rw [toReal_add, toReal_add, toReal_add, toReal_add]
    linarith
  · unfold affBoundsAdd affAdd affEvalReal at *
    dsimp only at *
    rw [toReal_add, toReal_add, toReal_add, toReal_add]
    linarith

theorem affBoundsAddConst_sound {a : Aff2Bounds} {dx dv y : ℝ} (k : Int)
    (ha : Aff2BoundsContains a dx dv y) :
    Aff2BoundsContains (affBoundsAddConst a k) dx dv (y + toReal k) := by
  obtain ⟨ha1, ha2, ha3, ha4⟩ := ha
  refine ⟨ha1, ha2, ?_, ?_⟩
  · unfold affBoundsAddConst affAddConst affEvalReal at *
    dsimp only at *
    rw [toReal_add]
    linarith
  · unfold affBoundsAddConst affAddConst affEvalReal at *
    dsimp only at *
    rw [toReal_add]
    linarith

theorem affReLUWithAlpha_sound {rx rv α : Int} {b out : Aff2Bounds} {dx dv y : ℝ}
    (hb : Aff2BoundsContains b dx dv y)
    (hdx : |dx| ≤ toReal rx) (hdv : |dv| ≤ toReal rv)
    (hok : affReLUWithAlpha rx rv b α = some out) :
    Aff2BoundsContains out dx dv (max y 0) := by
  have hrx0 : (0 : Int) ≤ rx := by
    have h0 : (0 : ℝ) ≤ toReal rx := le_trans (abs_nonneg dx) hdx
    unfold toReal at h0
    have hq := qScale_real_pos
    have hrxR : (0 : ℝ) ≤ (rx : ℝ) := by
      have hmul : (0 : ℝ) ≤ (rx : ℝ) / (qScale : ℝ) * (qScale : ℝ) :=
        mul_nonneg h0 hq.le
      rwa [div_mul_cancel₀ _ hq.ne'] at hmul
    exact_mod_cast hrxR
  have hrv0 : (0 : Int) ≤ rv := by
    have h0 : (0 : ℝ) ≤ toReal rv := le_trans (abs_nonneg dv) hdv
    unfold toReal at h0
    have hq := qScale_real_pos
    have hrvR : (0 : ℝ) ≤ (rv : ℝ) := by
      have hmul : (0 : ℝ) ≤ (rv : ℝ) / (qScale : ℝ) * (qScale : ℝ) :=
        mul_nonneg h0 hq.le
      rwa [div_mul_cancel₀ _ hq.ne'] at hmul
    exact_mod_cast hrvR
  have hl_le_y : toReal (b.lower rx rv) ≤ y := aff2Bounds_lower_sound hb hdx hdv
  have hy_le_u : y ≤ toReal (b.upper rx rv) := aff2Bounds_upper_sound hb hdx hdv
  unfold affReLUWithAlpha at hok
  by_cases hvalid : isValidAlphaSlope α = true
  · simp only [hvalid, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok
    have hα_int : 0 ≤ α ∧ α ≤ qScale := of_decide_eq_true hvalid
    set l := b.lower rx rv
    set u := b.upper rx rv
    by_cases hl0 : 0 ≤ l
    · simp only [hl0, ↓reduceIte, Option.some.injEq] at hok
      subst hok
      have hy0 : 0 ≤ y := le_trans (by simpa [toReal_zero] using toReal_mono hl0) hl_le_y
      rwa [max_eq_left hy0]
    · simp only [hl0, ↓reduceIte] at hok
      by_cases hu0 : u ≤ 0
      · simp only [hu0, ↓reduceIte, Option.some.injEq] at hok
        subst hok
        have hy0 : y ≤ 0 := le_trans hy_le_u (by simpa [toReal_zero] using toReal_mono hu0)
        rw [max_eq_right hy0, ← toReal_zero]
        exact aff2Bounds_const_sound 0 dx dv
      · simp only [hu0, ↓reduceIte, Option.some.injEq] at hok
        subst hok
        have hl_neg : l < 0 := by omega
        have hu_pos : 0 < u := by omega
        have hdenom_pos : 0 < u - l := by omega
        have hlo_err : 0 ≤ (affScale rx rv α b.lo).err := affScale_err_nonneg hrx0 hrv0 hb.1
        have hlam_def : edivFloor (u * qScale) (u - l) ≤ qScale ∧
            0 ≤ edivFloor (u * qScale) (u - l) := by
          have h1 := edivFloor_mul_le (u * qScale) (u - l) hdenom_pos
          have h2 := edivFloor_lt_add_one (u * qScale) (u - l) hdenom_pos
          have hq : 0 < qScale := qScale_pos
          constructor <;> nlinarith
        have hscaled_err :
            0 ≤ (affScale rx rv (edivFloor (u * qScale) (u - l)) b.hi).err :=
          affScale_err_nonneg hrx0 hrv0 hb.2.1
        have hslack_nn : 0 ≤ edivCeil u qScale :=
          edivCeil_nonneg_of_nonneg (by omega) qScale_pos
        refine ⟨hlo_err, add_nonneg hscaled_err hslack_nn, ?_, ?_⟩
        · set ylo := affEvalReal b.lo dx dv - toReal b.lo.err
          have hlo_err_r : 0 ≤ toReal b.lo.err := by
            simpa [toReal_zero] using toReal_mono hb.1
          have hcont_lo : Aff2Contains b.lo dx dv ylo := by
            unfold Aff2Contains
            have hsub : ylo - (toReal b.lo.c0 + toReal b.lo.cx * dx + toReal b.lo.cv * dv) =
                -toReal b.lo.err := by
              dsimp only [ylo, affEvalReal]; ring
            rw [hsub, abs_neg, abs_of_nonneg hlo_err_r]
          have hsc := abs_le.mp (affScale_sound α hcont_lo hdx hdv)
          have hα0 : 0 ≤ toReal α := by
            simpa [toReal_zero] using toReal_mono hα_int.1
          have hα1 : toReal α ≤ 1 := by
            simpa [toReal_qScale] using toReal_mono hα_int.2
          have hαy : toReal α * ylo ≤ toReal α * y :=
            mul_le_mul_of_nonneg_left hb.2.2.1 hα0
          have hrelu : toReal α * y ≤ max y 0 := by
            by_cases hy0 : 0 ≤ y
            · rw [max_eq_left hy0]
              nlinarith
            · rw [max_eq_right (le_of_not_ge hy0)]
              nlinarith
          dsimp only [affEvalReal] at hsc ⊢
          linarith
        · set lam := edivFloor (u * qScale) (u - l)
          set secIntercept := edivCeil (-l * u) (u - l)
          set lamSlack := edivCeil u qScale
          set yhi := affEvalReal b.hi dx dv + toReal b.hi.err
          have hhi_err_r : 0 ≤ toReal b.hi.err := by
            simpa [toReal_zero] using toReal_mono hb.2.1
          have hcont_hi : Aff2Contains b.hi dx dv yhi := by
            unfold Aff2Contains
            have hsub : yhi - (toReal b.hi.c0 + toReal b.hi.cx * dx + toReal b.hi.cv * dv) =
                toReal b.hi.err := by
              dsimp only [yhi, affEvalReal]; ring
            rw [hsub, abs_of_nonneg hhi_err_r]
          have hsc := abs_le.mp (affScale_sound lam hcont_hi hdx hdv)
          have hlam0 : 0 ≤ toReal lam := by
            simpa [toReal_zero] using toReal_mono hlam_def.2
          have hlam_y : toReal lam * y ≤ toReal lam * yhi :=
            mul_le_mul_of_nonneg_left hb.2.2.2 hlam0
          have hq : (0 : ℝ) < (qScale : ℝ) := qScale_real_pos
          have hlR : toReal l < 0 := by simpa [toReal_zero] using toReal_strictMono hl_neg
          have huR : 0 < toReal u := by simpa [toReal_zero] using toReal_strictMono hu_pos
          have hdR : 0 < toReal u - toReal l := by linarith
          set lamTrue := toReal u / (toReal u - toReal l)
          have hlam_le_true : toReal lam ≤ lamTrue := by
            have h1 : ((u - l : Int) : ℝ) * (lam : ℝ) ≤ ((u * qScale : Int) : ℝ) := by
              exact_mod_cast edivFloor_mul_le (u * qScale) (u - l) hdenom_pos
            push_cast at h1
            dsimp only [lamTrue, toReal]
            rw [div_le_div_iff₀ hq (by
              have : (0 : ℝ) < ((u : ℝ) - (l : ℝ)) / (qScale : ℝ) := by
                have hd : (0 : ℝ) < (u : ℝ) - (l : ℝ) := by exact_mod_cast hdenom_pos
                exact div_pos hd hq
              linarith [show (u : ℝ) / (qScale : ℝ) - (l : ℝ) / (qScale : ℝ) =
                ((u : ℝ) - (l : ℝ)) / (qScale : ℝ) by ring])]
            have hsub : (u : ℝ) / (qScale : ℝ) - (l : ℝ) / (qScale : ℝ) =
                ((u : ℝ) - (l : ℝ)) / (qScale : ℝ) := by ring
            rw [hsub]
            have hmul : (lam : ℝ) * (((u : ℝ) - (l : ℝ)) / (qScale : ℝ)) =
                (((u : ℝ) - (l : ℝ)) * (lam : ℝ)) / (qScale : ℝ) := by ring
            have hrhs : (u : ℝ) / (qScale : ℝ) * (qScale : ℝ) = (u : ℝ) :=
              div_mul_cancel₀ _ hq.ne'
            rw [hmul, hrhs, div_le_iff₀ hq]
            linarith
          have hlam_gap : lamTrue - toReal lam ≤ 1 / (qScale : ℝ) := by
            have h2 : ((u * qScale : Int) : ℝ) < ((u - l : Int) : ℝ) * ((lam : ℝ) + 1) := by
              exact_mod_cast edivFloor_lt_add_one (u * qScale) (u - l) hdenom_pos
            push_cast at h2
            have hd : (0 : ℝ) < (u : ℝ) - (l : ℝ) := by exact_mod_cast hdenom_pos
            have htrue_eq : lamTrue = (u : ℝ) / ((u : ℝ) - (l : ℝ)) := by
              dsimp only [lamTrue, toReal]
              field_simp [hq.ne']
            rw [htrue_eq]
            unfold toReal
            rw [sub_le_iff_le_add, div_le_iff₀ hd]
            have hrhs : (1 / (qScale : ℝ) + (lam : ℝ) / (qScale : ℝ)) * ((u : ℝ) - (l : ℝ)) =
                (((u : ℝ) - (l : ℝ)) * ((lam : ℝ) + 1)) / (qScale : ℝ) := by ring
            rw [hrhs, le_div_iff₀ hq]
            linarith
          have hsec_ge : (-toReal l * toReal u) / (toReal u - toReal l) ≤ toReal secIntercept := by
            have h3 : ((-l * u : Int) : ℝ) ≤ ((u - l : Int) : ℝ) * (secIntercept : ℝ) := by
              exact_mod_cast le_edivCeil_mul (-l * u) (u - l) hdenom_pos
            push_cast at h3
            have hd : (0 : ℝ) < (u : ℝ) - (l : ℝ) := by exact_mod_cast hdenom_pos
            have hlhs : (-toReal l * toReal u) / (toReal u - toReal l) =
                (-(l : ℝ) * (u : ℝ)) / (((u : ℝ) - (l : ℝ)) * (qScale : ℝ)) := by
              unfold toReal
              field_simp [hq.ne', hd.ne']
            rw [hlhs]
            unfold toReal
            rw [div_le_div_iff₀ (mul_pos hd hq) hq]
            nlinarith
          have hslack_ge : (1 / (qScale : ℝ)) * toReal u ≤ toReal lamSlack := by
            have hmul : (1 / (qScale : ℝ)) * toReal u =
                (u : ℝ) / ((qScale : ℝ) * (qScale : ℝ)) := by
              unfold toReal; ring
            rw [hmul]
            exact div_qScale_sq_le_toReal_edivCeil u
          have hslack_r_nn : 0 ≤ toReal lamSlack := by
            simpa [toReal_zero] using toReal_mono hslack_nn
          have hpointwise :
              max y 0 ≤ toReal lam * y + toReal secIntercept + toReal lamSlack := by
            by_cases hy0 : 0 ≤ y
            · rw [max_eq_left hy0]
              have hsec_relu :
                  y ≤ lamTrue * y + (-toReal l * toReal u) / (toReal u - toReal l) := by
                have hdiff :
                    lamTrue * y + (-toReal l * toReal u) / (toReal u - toReal l) - y =
                      (-toReal l) * (toReal u - y) / (toReal u - toReal l) := by
                  dsimp only [lamTrue]
                  field_simp [hdR.ne']
                  ring
                have hnn : 0 ≤ (-toReal l) * (toReal u - y) / (toReal u - toReal l) :=
                  div_nonneg (mul_nonneg (by linarith) (by linarith)) hdR.le
                linarith
              have hgap_y : (lamTrue - toReal lam) * y ≤ (1 / (qScale : ℝ)) * toReal u := by
                calc (lamTrue - toReal lam) * y
                  _ ≤ (1 / (qScale : ℝ)) * y := mul_le_mul_of_nonneg_right hlam_gap hy0
                  _ ≤ (1 / (qScale : ℝ)) * toReal u :=
                      mul_le_mul_of_nonneg_left hy_le_u (by positivity)
              linarith
            · have hy_neg : y ≤ 0 := le_of_not_ge hy0
              rw [max_eq_right hy_neg]
              have hlam_l : lamTrue * toReal l ≤ toReal lam * y := by
                have h1 : lamTrue * y ≤ toReal lam * y := by nlinarith
                have hlamTrue_nn : 0 ≤ lamTrue := div_nonneg huR.le hdR.le
                have h2 : lamTrue * toReal l ≤ lamTrue * y :=
                  mul_le_mul_of_nonneg_left hl_le_y hlamTrue_nn
                linarith
              have hcancel :
                  lamTrue * toReal l + (-toReal l * toReal u) / (toReal u - toReal l) = 0 := by
                dsimp only [lamTrue]
                field_simp [hdR.ne']
                ring
              linarith
          unfold affReLUUpperSecant affEvalReal
          dsimp only at hsc ⊢
          rw [toReal_add, toReal_add]
          linarith
  · simp only [Bool.not_eq_true] at hvalid
    simp [hvalid] at hok

theorem checkAlphaReLUWitness_sound {rx rv α minLo maxHi : Int} {b : Aff2Bounds} {dx dv y : ℝ}
    (hb : Aff2BoundsContains b dx dv y)
    (hdx : |dx| ≤ toReal rx) (hdv : |dv| ≤ toReal rv)
    (hok : checkAlphaReLUWitness rx rv b α minLo maxHi = true) :
    toReal minLo ≤ max y 0 ∧ max y 0 ≤ toReal maxHi := by
  unfold checkAlphaReLUWitness at hok
  cases hres : affReLUWithAlpha rx rv b α with
  | none => simp [hres] at hok
  | some out =>
      simp only [hres, decide_eq_true_eq] at hok
      have hout := affReLUWithAlpha_sound hb hdx hdv hres
      exact ⟨le_trans (toReal_mono hok.1) (aff2Bounds_lower_sound hout hdx hdv),
        le_trans (aff2Bounds_upper_sound hout hdx hdv) (toReal_mono hok.2)⟩

assert_pure_kernel aff2Bounds_ofAff2_sound
assert_pure_kernel aff2Bounds_const_sound
assert_pure_kernel aff2Bounds_lower_sound
assert_pure_kernel aff2Bounds_upper_sound
assert_pure_kernel affBoundsAdd_sound
assert_pure_kernel affBoundsAddConst_sound
assert_pure_kernel affReLUWithAlpha_sound
assert_pure_kernel checkAlphaReLUWitness_sound

end PhysProof.NeuralControl
