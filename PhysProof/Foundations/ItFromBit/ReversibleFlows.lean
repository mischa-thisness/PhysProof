import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Normed.Operator.Mul

/-! Flows that keep a set — Generators of linear flows that keep a closed set are closed under sums, multiples and commutators, and a continuous one-parameter group of linear maps has a generator. Standard facts (Lie, Trotter). -/

namespace PhysProof.ItFromBit

open NormedSpace Filter Topology

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]

theorem norm_exp_le_exp [NormOneClass A] (X : A) : ‖exp X‖ ≤ Real.exp ‖X‖ := by
  have h := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) X
  have h2 := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) ‖X‖
  rw [← Real.exp_eq_exp_ℝ] at h2
  refine h.norm_le_of_bounded h2 fun n => ?_
  rw [norm_smul, smul_eq_mul, norm_inv, RCLike.norm_natCast]
  gcongr
  exact norm_pow_le X n

omit [NormedAlgebra ℝ A] [CompleteSpace A] in
theorem norm_pow_sub_pow_le [NormOneClass A] {S T : A} {c : ℝ} (hc : 1 ≤ c) (hS : ‖S‖ ≤ c)
    (hT : ‖T‖ ≤ c) (n : ℕ) : ‖S ^ n - T ^ n‖ ≤ n * c ^ n * ‖S - T‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    have e : S ^ (n + 1) - T ^ (n + 1) = S ^ n * (S - T) + (S ^ n - T ^ n) * T := by
      rw [pow_succ, pow_succ]; noncomm_ring
    have h1 : ‖S ^ n‖ ≤ c ^ n := (norm_pow_le S n).trans (pow_le_pow_left₀ (norm_nonneg _) hS n)
    have h2 : c ^ n ≤ c ^ (n + 1) := pow_le_pow_right₀ hc n.le_succ
    have h0 : 0 ≤ c ^ n := by positivity
    calc ‖S ^ (n + 1) - T ^ (n + 1)‖ ≤ ‖S ^ n‖ * ‖S - T‖ + ‖S ^ n - T ^ n‖ * ‖T‖ := by
          rw [e]; exact (norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
      _ ≤ c ^ n * ‖S - T‖ + (n * c ^ n * ‖S - T‖) * c := by gcongr
      _ ≤ c ^ (n + 1) * ‖S - T‖ + (n * c ^ n * ‖S - T‖) * c := by gcongr
      _ = ((n + 1 : ℕ) : ℝ) * c ^ (n + 1) * ‖S - T‖ := by push_cast; ring

theorem tendsto_trotter [NormOneClass A] (X Y : A) :
    Tendsto (fun n : ℕ => (exp ((n : ℝ)⁻¹ • X) * exp ((n : ℝ)⁻¹ • Y)) ^ n) atTop
      (𝓝 (exp (X + Y))) := by
  have hd : HasDerivAt (fun h : ℝ => exp (h • (X + Y)) - exp (h • X) * exp (h • Y)) 0 0 := by
    have h1 := hasDerivAt_exp_smul_const (𝕂 := ℝ) (X + Y) (0 : ℝ)
    have h2 := HasDerivAt.mul (hasDerivAt_exp_smul_const (𝕂 := ℝ) X (0 : ℝ))
      (hasDerivAt_exp_smul_const (𝕂 := ℝ) Y (0 : ℝ))
    refine (HasDerivAt.sub h1 h2).congr_deriv ?_
    simp
  have hs := HasDerivAt.tendsto_slope_zero hd
  have hinv : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨tendsto_inv_atTop_nhds_zero_nat, ?_⟩
    filter_upwards [eventually_gt_atTop 0] with n hn
    simpa using hn.ne'
  have hs' := (hs.comp hinv).norm
  simp only [Function.comp_def, zero_add, zero_smul, exp_zero, mul_one, sub_self, sub_zero,
    inv_inv, norm_zero, norm_smul] at hs'
  set c := ‖X‖ + ‖Y‖ with hcdef
  have hc : 0 ≤ c := by positivity
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hlim := hs'.const_mul (Real.exp c)
  rw [mul_zero] at hlim
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hlim
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hnn : 0 ≤ (n : ℝ)⁻¹ := by positivity
  have e1 : exp (X + Y) = exp ((n : ℝ)⁻¹ • (X + Y)) ^ n := by
    let _ : NormedAlgebra ℚ A := NormedAlgebra.restrictScalars ℚ ℝ A
    rw [← exp_nsmul, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, mul_inv_cancel₀ hn', one_smul]
  have b1 : ‖exp ((n : ℝ)⁻¹ • (X + Y))‖ ≤ Real.exp ((n : ℝ)⁻¹ * c) := by
    refine (norm_exp_le_exp _).trans (Real.exp_le_exp.2 ?_)
    rw [norm_smul, Real.norm_of_nonneg hnn]
    gcongr
    exact norm_add_le _ _
  have b2 : ‖exp ((n : ℝ)⁻¹ • X) * exp ((n : ℝ)⁻¹ • Y)‖ ≤ Real.exp ((n : ℝ)⁻¹ * c) := by
    refine (norm_mul_le _ _).trans ?_
    rw [hcdef, mul_add, Real.exp_add]
    gcongr <;> refine (norm_exp_le_exp _).trans (Real.exp_le_exp.2 ?_) <;>
      rw [norm_smul, Real.norm_of_nonneg hnn]
  have h1 : 1 ≤ Real.exp ((n : ℝ)⁻¹ * c) := Real.one_le_exp (by positivity)
  have h2 : Real.exp ((n : ℝ)⁻¹ * c) ^ n = Real.exp c := by
    rw [← Real.exp_natCast_mul, ← mul_assoc, mul_inv_cancel₀ hn', one_mul]
  have := norm_pow_sub_pow_le h1 b2 b1 n
  rw [h2, norm_sub_rev (exp ((n : ℝ)⁻¹ • X) * _)] at this
  rw [e1]
  refine this.trans (le_of_eq ?_)
  rw [RCLike.norm_natCast]
  ring

theorem exists_generator {F : ℝ → A} (h0 : F 0 = 1) (hadd : ∀ s t, F (s + t) = F s * F t)
    (hF : Continuous F) : ∃ X : A, ∀ t : ℝ, F t = exp (t • X) := by
  have hint : ∀ a b, IntervalIntegrable F MeasureTheory.volume a b := fun a b =>
    hF.intervalIntegrable a b
  let G : ℝ → A := fun h => ∫ s in (0 : ℝ)..h, F s
  have hG : ∀ t, HasDerivAt G (F t) t := fun t =>
    intervalIntegral.integral_hasDerivAt_right (hint _ _)
      (hF.stronglyMeasurableAtFilter _ _) hF.continuousAt
  have hs := HasDerivAt.tendsto_slope_zero (hG 0)
  simp only [zero_add, h0, G, intervalIntegral.integral_same, sub_zero] at hs
  have hopen : ∀ᶠ x in 𝓝 (1 : A), IsUnit x := Units.isOpen.mem_nhds isUnit_one
  obtain ⟨h, hh, hne⟩ := ((hs.eventually hopen).and self_mem_nhdsWithin).exists
  have hu : IsUnit (G h) := by
    have : G h = algebraMap ℝ A h * (h⁻¹ • G h) := by
      rw [← Algebra.smul_def, smul_smul, mul_inv_cancel₀ hne, one_smul]
    rw [this]
    exact ((isUnit_iff_ne_zero.2 hne).map _).mul hh
  obtain ⟨u, hu⟩ := hu
  have key : ∀ t, F t * G h = G (t + h) - G t := by
    intro t
    simp only [G]
    rw [intervalIntegral.integral_interval_sub_left (hint _ _) (hint _ _)]
    have := intervalIntegral.integral_comp_add_left (fun s => F s) (a := 0) (b := h) t
    rw [add_zero] at this
    rw [← this]
    simp only [hadd]
    exact (((ContinuousLinearMap.mul ℝ A (F t)).intervalIntegral_comp_comm (hint 0 h))).symm
  have hdF : ∀ t, HasDerivAt F ((F (t + h) - F t) * ↑u⁻¹) t := by
    intro t
    have h1 : HasDerivAt (fun t => (G (t + h) - G t) * ↑u⁻¹) ((F (t + h) - F t) * ↑u⁻¹) t :=
      HasDerivAt.mul_const (HasDerivAt.sub (HasDerivAt.comp_add_const t h (hG (t + h))) (hG t)) _
    refine h1.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
    change F s = (G (s + h) - G s) * ↑u⁻¹
    rw [← key, ← hu, mul_assoc, Units.mul_inv, mul_one]
  refine ⟨(F h - 1) * ↑u⁻¹, fun t => ?_⟩
  set X := (F h - 1) * ↑u⁻¹ with hX
  have hdF' : ∀ t, HasDerivAt F (F t * X) t := fun t => by
    refine (hdF t).congr_deriv ?_
    rw [hX, hadd, ← mul_assoc, mul_sub, mul_one]
  have hd : ∀ t, HasDerivAt (fun s : ℝ => F s * exp (s • -X)) 0 t := fun t => by
    refine (HasDerivAt.mul (hdF' t) (hasDerivAt_exp_smul_const' (𝕂 := ℝ) (-X) t)).congr_deriv ?_
    noncomm_ring
  have hconst := is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt)
    (fun t => (hd t).deriv) t 0
  simp only [h0, zero_smul, exp_zero, mul_one] at hconst
  let _ : NormedAlgebra ℚ A := NormedAlgebra.restrictScalars ℚ ℝ A
  have hinv : exp (t • -X) * exp (t • X) = 1 := by
    rw [← exp_add_of_commute (by rw [smul_neg]; exact (Commute.refl _).neg_left), smul_neg,
      neg_add_cancel, exp_zero]
  calc F t = F t * (exp (t • -X) * exp (t • X)) := by rw [hinv, mul_one]
    _ = exp (t • X) := by rw [← mul_assoc, hconst, one_mul]

section Keeps

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

def Keeps (K : Set V) (X : V →L[ℝ] V) : Prop := ∀ t : ℝ, ∀ w ∈ K, exp (t • X) w ∈ K

variable {K : Set V} {X Y : V →L[ℝ] V}

omit [CompleteSpace V] in
theorem Keeps.smul (hX : Keeps K X) (c : ℝ) : Keeps K (c • X) := fun t w hw => by
  rw [smul_smul]; exact hX _ w hw

omit [CompleteSpace V] in
theorem Keeps.neg (hX : Keeps K X) : Keeps K (-X) := by
  simpa using hX.smul (-1)

theorem keeps_of_tendsto (hK : IsClosed K) {ι : Type*} {l : Filter ι} [l.NeBot]
    {Z : ι → V →L[ℝ] V} (hZ : ∀ᶠ i in l, Keeps K (Z i)) (h : Tendsto Z l (𝓝 X)) : Keeps K X := by
  intro t w hw
  let _ : NormedAlgebra ℚ (V →L[ℝ] V) := NormedAlgebra.restrictScalars ℚ ℝ _
  have h1 : Tendsto (fun i => exp (t • Z i) w) l (𝓝 (exp (t • X) w)) :=
    ((ContinuousLinearMap.apply ℝ V w).continuous.tendsto _).comp
      ((exp_continuous.tendsto _).comp (h.const_smul t))
  exact hK.mem_of_tendsto h1 (hZ.mono fun i hi => hi t w hw)

theorem Keeps.add (hK : IsClosed K) (hX : Keeps K X) (hY : Keeps K Y) : Keeps K (X + Y) := by
  intro t w hw
  rcases subsingleton_or_nontrivial V with hV | hV
  · rwa [Subsingleton.elim (exp (t • (X + Y)) w) w]
  have h := tendsto_trotter (t • X) (t • Y)
  rw [← smul_add] at h
  refine hK.mem_of_tendsto (((ContinuousLinearMap.apply ℝ V w).continuous.tendsto _).comp h)
    (Eventually.of_forall fun n => ?_)
  have hstep : ∀ v ∈ K, (exp ((n : ℝ)⁻¹ • t • X) * exp ((n : ℝ)⁻¹ • t • Y)) v ∈ K := by
    intro v hv
    rw [smul_smul, smul_smul]
    exact hX _ _ (hY _ _ hv)
  have : ∀ m : ℕ, ((exp ((n : ℝ)⁻¹ • t • X) * exp ((n : ℝ)⁻¹ • t • Y)) ^ m) w ∈ K := by
    intro m
    induction m with
    | zero => simpa using hw
    | succ m ih => rw [pow_succ']; exact hstep _ ih
  exact this n

theorem Keeps.conj (hX : Keeps K X) (hY : Keeps K Y) (s : ℝ) :
    Keeps K (exp (s • X) * Y * exp (-(s • X))) := by
  let _ : NormedAlgebra ℚ (V →L[ℝ] V) := NormedAlgebra.restrictScalars ℚ ℝ _
  have h1 : exp (s • X) * exp (-(s • X)) = 1 := by
    rw [← exp_add_of_commute (Commute.refl _).neg_right, add_neg_cancel, exp_zero]
  have h2 : exp (-(s • X)) * exp (s • X) = 1 := by
    rw [← exp_add_of_commute (Commute.refl _).neg_left, neg_add_cancel, exp_zero]
  let u : (V →L[ℝ] V)ˣ := ⟨exp (s • X), exp (-(s • X)), h1, h2⟩
  intro t w hw
  have e : t • (exp (s • X) * Y * exp (-(s • X))) = u * (t • Y) * ↑u⁻¹ := by
    simp [u, mul_assoc]
  rw [e, exp_units_conj]
  refine hX s _ (hY t _ ?_)
  have := hX (-s) w hw
  rwa [neg_smul] at this

theorem Keeps.commutator (hK : IsClosed K) (hX : Keeps K X) (hY : Keeps K Y) :
    Keeps K (X * Y - Y * X) := by
  have hd : HasDerivAt (fun s : ℝ => exp (s • X) * Y * exp (s • -X)) (X * Y - Y * X) 0 := by
    refine (HasDerivAt.mul (HasDerivAt.mul_const (hasDerivAt_exp_smul_const (𝕂 := ℝ) X (0 : ℝ)) Y)
      (hasDerivAt_exp_smul_const (𝕂 := ℝ) (-X) (0 : ℝ))).congr_deriv ?_
    simp [sub_eq_add_neg]
  refine keeps_of_tendsto hK (Eventually.of_forall fun s => ?_) (HasDerivAt.tendsto_slope_zero hd)
  simp only [zero_add, zero_smul, exp_zero, one_mul, mul_one]
  rw [sub_eq_add_neg, smul_neg]
  exact ((hX.conj hY s).add hK hY.neg).smul _

theorem exp_mem_of_mapsTo (L : Submodule ℝ V) (hL : IsClosed (L : Set V))
    (h : ∀ w ∈ L, X w ∈ L) (t : ℝ) {w : V} (hw : w ∈ L) : exp (t • X) w ∈ L := by
  have hs := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (t • X)).mapL
    (ContinuousLinearMap.apply ℝ V w)
  refine hL.mem_of_tendsto hs (Eventually.of_forall fun s => ?_)
  refine L.sum_mem fun n _ => ?_
  have hp : ∀ n : ℕ, (X ^ n) w ∈ L := fun n => by
    induction n with
    | zero => simpa using hw
    | succ n ih => rw [pow_succ']; exact h _ ih
  simp only [ContinuousLinearMap.apply_apply, smul_pow]
  exact L.smul_mem _ (L.smul_mem _ (hp n))

theorem second_order {f : ℝ → ℝ} {c₁ c₂ : ℝ} (hf : ∀ t, 0 ≤ f t)
    (h : (fun t => f t - (c₁ * t + c₂ * t ^ 2)) =o[𝓝 0] fun t => t ^ 2) : c₁ = 0 ∧ 0 ≤ c₂ := by
  have hsmall : ∀ e > 0, ∃ d > 0, ∀ t, |t| < d → |f t - (c₁ * t + c₂ * t ^ 2)| ≤ e * t ^ 2 := by
    intro e he
    have := (Asymptotics.isLittleO_iff.1 h) he
    obtain ⟨d, hd, hb⟩ := Metric.eventually_nhds_iff.1 this
    refine ⟨d, hd, fun t ht => ?_⟩
    have := hb (y := t) (by simpa using ht)
    simpa [abs_of_nonneg (sq_nonneg t)] using this
  have h1 : c₁ = 0 := by
    by_contra hne
    obtain ⟨d, hd, hb⟩ := hsmall 1 one_pos
    have hc : 0 < |c₁| := abs_pos.2 hne
    set s := min (d / 2) (|c₁| / (2 * (|c₂| + 1))) with hs
    have hspos : 0 < s := by positivity
    have hsd : s < d := (min_le_left _ _).trans_lt (by linarith)
    have hs2 : s * (2 * (|c₂| + 1)) ≤ |c₁| := by
      rw [← le_div_iff₀ (by positivity)]; exact min_le_right _ _
    have hsg : ∃ t, |t| = s ∧ c₁ * t = -(|c₁| * s) := by
      rcases abs_cases c₁ with ⟨h, -⟩ | ⟨h, -⟩
      · exact ⟨-s, by rw [abs_neg, abs_of_pos hspos], by rw [h]; ring⟩
      · exact ⟨s, abs_of_pos hspos, by rw [h]; ring⟩
    obtain ⟨t, ht, htc⟩ := hsg
    have h2 := (abs_le.1 (hb t (by rw [ht]; exact hsd))).2
    have h3 := hf t
    have ht2 : t ^ 2 = s ^ 2 := by rw [← ht, sq_abs]
    rw [htc, ht2] at h2
    have h4 : c₂ * s ^ 2 ≤ |c₂| * s ^ 2 := by gcongr; exact le_abs_self _
    nlinarith
  refine ⟨h1, ?_⟩
  by_contra hneg
  push Not at hneg
  obtain ⟨d, hd, hb⟩ := hsmall (-c₂ / 2) (by linarith)
  have h2 := (abs_le.1 (hb (d / 2) (by rw [abs_of_pos (by linarith)]; linarith))).2
  have h3 := hf (d / 2)
  rw [h1] at h2
  have : 0 < (d / 2) ^ 2 := by positivity
  nlinarith

theorem second_order_exp (X : V →L[ℝ] V) (w : V) (φ₀ φ₁ φ₂ : V →L[ℝ] ℝ)
    (h : ∀ t : ℝ, 0 ≤ φ₀ (exp (t • X) w) + t * φ₁ (exp (t • X) w) + t ^ 2 * φ₂ (exp (t • X) w))
    (h0 : φ₀ w = 0) :
    φ₀ (X w) + φ₁ w = 0 ∧ 0 ≤ φ₀ (X (X w)) / 2 + φ₁ (X w) + φ₂ w := by
  have hR : (fun t : ℝ => exp (t • X) w - (w + t • X w + (t ^ 2 / 2) • X (X w)))
      =o[𝓝 0] fun t => t ^ 2 := by
    have h1 := (exp_hasFPowerSeriesAt_zero (𝕂 := ℝ) (𝔸 := V →L[ℝ] V)).isBigO_sub_partialSum_pow 3
    have ht : Tendsto (fun t : ℝ => t • X) (𝓝 0) (𝓝 0) := by
      have : Continuous fun t : ℝ => t • X := continuous_id.smul continuous_const
      simpa using this.tendsto 0
    have h2 := h1.comp_tendsto ht
    have h3 : (fun t : ℝ => exp (t • X) w - (w + t • X w + (t ^ 2 / 2) • X (X w)))
        =O[𝓝 0] fun t : ℝ => ‖t • X‖ ^ 3 := by
      refine Asymptotics.IsBigO.trans ?_ h2
      refine Asymptotics.IsBigO.of_bound ‖w‖ (Eventually.of_forall fun t => ?_)
      have e : exp (t • X) w - (w + t • X w + (t ^ 2 / 2) • X (X w)) =
          (exp (0 + t • X) - (expSeries ℝ (V →L[ℝ] V)).partialSum 3 (t • X)) w := by
        rw [zero_add, FormalMultilinearSeries.partialSum]
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, expSeries_apply_eq, zero_add]
        simp [smul_pow, pow_two, smul_smul, Nat.factorial]
        ring_nf
      rw [e, mul_comm]
      exact ContinuousLinearMap.le_opNorm _ _
    refine h3.trans_isLittleO ?_
    simp only [norm_smul, mul_pow]
    have h4 : (fun t : ℝ => t ^ 3) =o[𝓝 0] fun t => t ^ 2 :=
      Asymptotics.isLittleO_pow_pow (by norm_num)
    have h5 := (h4.norm_left).const_mul_left (‖X‖ ^ 3)
    refine h5.congr_left fun t => ?_
    rw [norm_pow]; ring
  have key : (fun t : ℝ => (φ₀ (exp (t • X) w) + t * φ₁ (exp (t • X) w) +
      t ^ 2 * φ₂ (exp (t • X) w)) - ((φ₀ (X w) + φ₁ w) * t +
        (φ₀ (X (X w)) / 2 + φ₁ (X w) + φ₂ w) * t ^ 2)) =o[𝓝 0] fun t => t ^ 2 := by
    set R : ℝ → V := fun t => exp (t • X) w - (w + t • X w + (t ^ 2 / 2) • X (X w)) with hRdef
    have e : ∀ t, exp (t • X) w = R t + (w + t • X w + (t ^ 2 / 2) • X (X w)) := fun t => by
      simp [hRdef]
    have a0 := (φ₀.isBigO_comp R (𝓝 0)).trans_isLittleO hR
    have b1 : (fun t : ℝ => t) =O[𝓝 0] fun _ => (1 : ℝ) :=
      (continuous_id.tendsto (0 : ℝ)).isBigO_one ℝ
    have b2 : (fun t : ℝ => t ^ 2) =O[𝓝 0] fun _ => (1 : ℝ) :=
      ((continuous_pow 2).tendsto (0 : ℝ)).isBigO_one ℝ
    have a1 := b1.mul_isLittleO ((φ₁.isBigO_comp R (𝓝 0)).trans_isLittleO hR)
    have a2 := b2.mul_isLittleO ((φ₂.isBigO_comp R (𝓝 0)).trans_isLittleO hR)
    have c3 : (fun t : ℝ => t ^ 3) =o[𝓝 0] fun t => t ^ 2 :=
      Asymptotics.isLittleO_pow_pow (by norm_num)
    have c4 : (fun t : ℝ => t ^ 4) =o[𝓝 0] fun t => t ^ 2 :=
      Asymptotics.isLittleO_pow_pow (by norm_num)
    simp only [one_mul] at a1 a2
    refine (((a0.add a1).add a2).add ((c3.const_mul_left (φ₁ (X (X w)) / 2 + φ₂ (X w))).add
      (c4.const_mul_left (φ₂ (X (X w)) / 2)))).congr_left fun t => ?_
    rw [e t]
    simp only [map_add, map_smul, smul_eq_mul, h0]
    ring
  exact second_order h key

end Keeps

end PhysProof.ItFromBit
