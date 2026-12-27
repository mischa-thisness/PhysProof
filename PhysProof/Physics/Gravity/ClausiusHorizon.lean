import PhysProof.Linter
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Util.AssertNoSorry
import PhysProof.Util.AssertPureKernel

/-! Clausius Relation on a Null Generator — Heat equals temperature times entropy change to leading order iff R(k,k) = (2π/ħη) T(k,k) at a point, for a generator obeying Raychaudhuri's equation with zero expansion and shear there. -/

noncomputable section

open Set Filter Topology Asymptotics MeasureTheory

namespace PhysProof.ClausiusHorizon

set_option genInjectivity false in
set_option genSizeOfSpec false in
structure Generator (r t : ℝ → ℝ) (δ : ℝ) where
  expansion : ℝ → ℝ
  shearMinusTwistSq : ℝ → ℝ
  area : ℝ → ℝ
  pos : 0 < δ
  raychaudhuri : ∀ l ∈ Ioo (-δ) δ,
    HasDerivAt expansion (-(expansion l ^ 2 / 2) - shearMinusTwistSq l - r l) l
  area_deriv : ∀ l ∈ Ioo (-δ) δ, HasDerivAt area (expansion l * area l) l
  expansion_zero : expansion 0 = 0
  shear_twist_zero : shearMinusTwistSq 0 = 0
  area_zero : area 0 = 1
  energy_continuous : ContinuousOn t (Ioo (-δ) δ)

def heatFlux (κ : ℝ) (t : ℝ → ℝ) (ε : ℝ) : ℝ := ∫ l in (-ε)..0, -κ * l * t l

def unruhTemperature (ħ κ : ℝ) : ℝ := ħ * κ / (2 * Real.pi)

variable {r t : ℝ → ℝ} {δ : ℝ}

def Generator.entropyChange (H : Generator r t δ) (η ε : ℝ) : ℝ :=
  η * (H.area 0 - H.area (-ε))

def Generator.ClausiusLeadingOrder (H : Generator r t δ) (ħ κ η : ℝ) : Prop :=
  (fun ε => heatFlux κ t ε - unruhTemperature ħ κ * H.entropyChange η ε)
    =o[𝓝[>] 0] fun ε => ε ^ 2

theorem isLittleO_sq_of_deriv {f f' : ℝ → ℝ} {δ : ℝ} (hδ : 0 < δ) (h0 : f 0 = 0)
    (hd : ∀ l ∈ Ioo (-δ) δ, HasDerivAt f (f' l) l) (hf' : f' =o[𝓝 0] fun l => l) :
    f =o[𝓝 0] fun l => l ^ 2 := by
  rw [isLittleO_iff] at hf' ⊢
  intro c hc
  have hnear := (hf' hc).and (Ioo_mem_nhds (neg_lt_zero.mpr hδ) hδ)
  obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff.mp hnear
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hρ] with l hl
  have hl' : |l| < ρ := by simpa [Real.dist_eq] using hl
  have hsub : ∀ s ∈ uIcc 0 l, |s| ≤ |l| := by
    intro s hs
    rcases le_total 0 l with h | h
    · rw [uIcc_of_le h] at hs
      rw [abs_of_nonneg hs.1, abs_of_nonneg h]; exact hs.2
    · rw [uIcc_of_ge h] at hs
      rw [abs_of_nonpos hs.2, abs_of_nonpos h]; linarith [hs.1]
  have hin : ∀ s ∈ uIcc 0 l, ‖f' s‖ ≤ c * ‖s‖ ∧ s ∈ Ioo (-δ) δ := fun s hs =>
    hball (by simpa [Real.dist_eq] using (hsub s hs).trans_lt hl')
  have hmv := (convex_uIcc (0 : ℝ) l).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := f) (f' := f') (C := c * |l|)
    (fun s hs => (hd s (hin s hs).2).hasDerivWithinAt)
    (fun s hs => (hin s hs).1.trans (mul_le_mul_of_nonneg_left (hsub s hs) hc.le))
    left_mem_uIcc right_mem_uIcc
  rw [h0, sub_zero, sub_zero] at hmv
  calc ‖f l‖ ≤ c * |l| * ‖l‖ := hmv
    _ = c * ‖l ^ 2‖ := by rw [norm_pow, Real.norm_eq_abs]; ring

theorem Generator.expansion_isLittleO (H : Generator r t δ) :
    (fun l => H.expansion l + r 0 * l) =o[𝓝 0] fun l => l := by
  have h := H.raychaudhuri 0 ⟨neg_lt_zero.mpr H.pos, H.pos⟩
  rw [H.expansion_zero, H.shear_twist_zero] at h
  have h' := h.isLittleO
  simp only [H.expansion_zero, sub_zero, smul_eq_mul] at h'
  refine h'.congr_left fun l => ?_
  ring

theorem Generator.area_isLittleO (H : Generator r t δ) :
    (fun l => H.area l - 1 + r 0 / 2 * l ^ 2) =o[𝓝 0] fun l => l ^ 2 := by
  refine isLittleO_sq_of_deriv (f' := fun l => H.expansion l * H.area l + r 0 * l) H.pos
    (by simp [H.area_zero]) (fun l hl => ?_) ?_
  · have h1 : HasDerivAt (fun l : ℝ => r 0 / 2 * l ^ 2) (r 0 * l) l := by
      have := (hasDerivAt_pow 2 l).const_mul (r 0 / 2)
      convert this using 1
      push_cast
      ring
    exact ((H.area_deriv l hl).sub_const 1).add h1
  · have h0 : (0 : ℝ) ∈ Ioo (-δ) δ := ⟨neg_lt_zero.mpr H.pos, H.pos⟩
    have hA : Tendsto H.area (𝓝 0) (𝓝 1) := by
      have := (H.area_deriv 0 h0).continuousAt.tendsto
      rwa [H.area_zero] at this
    have hA1 : (fun l => H.area l - 1) =o[𝓝 0] fun _ => (1 : ℝ) := by
      rw [isLittleO_one_iff]
      simpa using hA.sub_const 1
    have h1 : (fun l => (H.expansion l + r 0 * l) * H.area l) =o[𝓝 0] fun l => l := by
      have := H.expansion_isLittleO.mul_isBigO (hA.isBigO_one ℝ)
      simpa using this
    have h2 : (fun l => r 0 * l * (H.area l - 1)) =o[𝓝 0] fun l => l := by
      have := ((isBigO_refl (fun l : ℝ => l) (𝓝 0)).const_mul_left (r 0)).mul_isLittleO hA1
      simpa using this
    refine (h1.sub h2).congr_left fun l => ?_
    ring

theorem Generator.heatFlux_isLittleO (H : Generator r t δ) (κ : ℝ) :
    (fun ε => heatFlux κ t ε - κ * t 0 / 2 * ε ^ 2) =o[𝓝[>] 0] fun ε => ε ^ 2 := by
  have h0 : (0 : ℝ) ∈ Ioo (-δ) δ := ⟨neg_lt_zero.mpr H.pos, H.pos⟩
  have hcont : ContinuousAt t 0 := H.energy_continuous.continuousAt (isOpen_Ioo.mem_nhds h0)
  rw [isLittleO_iff]
  intro c hc
  have hκ : 0 < |κ| + 1 := by positivity
  have hq : 0 < c / (|κ| + 1) := div_pos hc hκ
  obtain ⟨ρ, hρ, hball⟩ := Metric.continuousAt_iff.mp hcont (c / (|κ| + 1)) hq
  have hmem : Ioo (0 : ℝ) (min ρ δ) ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT (lt_min hρ H.pos)
  filter_upwards [hmem] with ε hε
  have hε0 : 0 < ε := hε.1
  have hερ : ε < ρ := hε.2.trans_le (min_le_left _ _)
  have hεδ : ε < δ := hε.2.trans_le (min_le_right _ _)
  have hint : IntervalIntegrable (fun l => -κ * l * t l) volume (-ε) 0 := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le (by linarith)]
    refine (continuousOn_const.mul continuousOn_id).mul (H.energy_continuous.mono fun s hs => ?_)
    exact ⟨by linarith [hs.1], by linarith [hs.2, H.pos]⟩
  have hint2 : IntervalIntegrable (fun l => -κ * l * t 0) volume (-ε) 0 := by
    apply Continuous.intervalIntegrable
    fun_prop
  have hmain : ∫ l in (-ε)..0, -κ * l * t 0 = κ * t 0 / 2 * ε ^ 2 := by
    have : (fun l : ℝ => -κ * l * t 0) = fun l => (-κ * t 0) * l := by ext l; ring
    rw [this, intervalIntegral.integral_const_mul, integral_id]
    ring
  have hdiff : heatFlux κ t ε - κ * t 0 / 2 * ε ^ 2 =
      ∫ l in (-ε)..0, -κ * l * (t l - t 0) := by
    rw [heatFlux, ← hmain, ← intervalIntegral.integral_sub hint hint2]
    congr 1
    ext l
    ring
  rw [hdiff]
  have hbound : ∀ l ∈ uIoc (-ε) 0, ‖-κ * l * (t l - t 0)‖ ≤ c * ε := by
    intro l hl
    rw [uIoc_of_le (by linarith)] at hl
    have hlε : |l| ≤ ε := abs_le.mpr ⟨hl.1.le, hl.2.trans hε0.le⟩
    have ht : |t l - t 0| ≤ c / (|κ| + 1) := by
      have := hball (x := l) (by rw [Real.dist_eq, sub_zero]; exact hlε.trans_lt hερ)
      rw [Real.dist_eq] at this
      exact this.le
    rw [norm_mul, norm_mul, norm_neg, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs]
    calc |κ| * |l| * |t l - t 0| ≤ (|κ| + 1) * ε * (c / (|κ| + 1)) := by
          gcongr
          linarith
      _ = c * ε := by field_simp
  have hI := intervalIntegral.norm_integral_le_of_norm_le_const hbound
  calc ‖∫ l in (-ε)..0, -κ * l * (t l - t 0)‖ ≤ c * ε * |0 - -ε| := hI
    _ = c * ‖ε ^ 2‖ := by
      rw [zero_sub, neg_neg, abs_of_pos hε0, norm_pow, Real.norm_eq_abs, abs_of_pos hε0]
      ring

theorem Generator.entropyChange_isLittleO (H : Generator r t δ) (η : ℝ) :
    (fun ε => H.entropyChange η ε - η * r 0 / 2 * ε ^ 2) =o[𝓝[>] 0] fun ε => ε ^ 2 := by
  have hneg : Tendsto (fun ε : ℝ => -ε) (𝓝[>] 0) (𝓝 0) := by
    have : Tendsto (fun ε : ℝ => -ε) (𝓝 0) (𝓝 (-0)) := continuous_neg.tendsto 0
    rw [neg_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  have h := (H.area_isLittleO.comp_tendsto hneg).const_mul_left (-η)
  refine (h.congr_left fun ε => ?_).congr_right fun ε => ?_
  · simp only [Function.comp_apply, entropyChange, H.area_zero]
    ring
  · simp

theorem not_isLittleO_sq {c : ℝ} (h : (fun ε : ℝ => c * ε ^ 2) =o[𝓝[>] 0] fun ε => ε ^ 2) :
    c = 0 := by
  have hne : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε ^ 2 ≠ 0 := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact pow_ne_zero 2 (ne_of_gt hε)
  have h1 := h.tendsto_div_nhds_zero
  have h2 : Tendsto (fun ε : ℝ => c * ε ^ 2 / ε ^ 2) (𝓝[>] 0) (𝓝 c) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hne] with ε hε
    exact (mul_div_cancel_right₀ c hε).symm
  exact tendsto_nhds_unique h2 h1

theorem Generator.clausius_iff (H : Generator r t δ) {ħ κ η : ℝ} (hħ : 0 < ħ) (hκ : 0 < κ)
    (hη : 0 < η) :
    H.ClausiusLeadingOrder ħ κ η ↔ r 0 = 2 * Real.pi / (ħ * η) * t 0 := by
  have hsum : (fun ε => (heatFlux κ t ε - unruhTemperature ħ κ * H.entropyChange η ε) -
      (κ * t 0 / 2 - unruhTemperature ħ κ * (η * r 0 / 2)) * ε ^ 2)
        =o[𝓝[>] 0] fun ε => ε ^ 2 := by
    refine ((H.heatFlux_isLittleO κ).sub
      ((H.entropyChange_isLittleO η).const_mul_left (unruhTemperature ħ κ))).congr_left
        fun ε => ?_
    ring
  have hcoef : κ * t 0 / 2 - unruhTemperature ħ κ * (η * r 0 / 2) = 0 ↔
      r 0 = 2 * Real.pi / (ħ * η) * t 0 := by
    unfold unruhTemperature
    have hπ := Real.pi_pos
    constructor
    · intro h
      field_simp at h ⊢
      rw [mul_zero] at h
      linarith [(mul_eq_zero.mp h).resolve_left hκ.ne']
    · intro h
      rw [h]
      field_simp
      ring
  rw [← hcoef]
  constructor
  · intro h
    refine not_isLittleO_sq ((h.sub hsum).congr_left fun ε => ?_)
    ring
  · intro h
    refine hsum.congr_left fun ε => ?_
    rw [h]
    ring

end PhysProof.ClausiusHorizon

assert_no_sorry PhysProof.ClausiusHorizon.Generator.clausius_iff
assert_pure_kernel PhysProof.ClausiusHorizon.Generator.clausius_iff
