import PhysProof.Linter
import PhysProof.Physics.Gravity.ClausiusHorizon
import PhysProof.Physics.Gravity.CovariantEntropyBound
import PhysProof.Util.AssertPureKernel
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Util.AssertNoSorry

/-! Raychaudhuri Focusing — Scalar Raychaudhuri ODE along a single generator (Penrose, Hawking, Bousso, Jacobson analogues); not a spacetime singularity or area theorem. -/

noncomputable section

open Set Filter Topology Asymptotics MeasureTheory

namespace PhysProof.Physics.Gravity.RaychaudhuriFocusing

structure NullRaychaudhuriOn (n : ℕ) (S : Set ℝ) (θ σSq ricKK : ℝ → ℝ) : Prop where
  dim_pos : 0 < (n : ℝ)
  ode : ∀ l ∈ S, HasDerivAt θ (-(θ l ^ 2 / (n : ℝ)) - σSq l - ricKK l) l
  shear_nonneg : ∀ l ∈ S, 0 ≤ σSq l

def areaRoot (n : ℕ) (A : ℝ → ℝ) (l : ℝ) : ℝ :=
  (A l) ^ ((n : ℝ)⁻¹)

private theorem NullRaychaudhuriOn.continuousOn {n : ℕ} {S : Set ℝ} {θ σSq ricKK : ℝ → ℝ}
    (h : NullRaychaudhuriOn n S θ σSq ricKK) : ContinuousOn θ S :=
  fun l hl => (h.ode l hl).continuousAt.continuousWithinAt

private theorem concaveOn_of_antitone_hasDerivAt {a b : ℝ} {f f' : ℝ → ℝ}
    (hcont : ContinuousOn f (Icc a b))
    (hderiv : ∀ l ∈ Ioo a b, HasDerivAt f (f' l) l)
    (hanti : AntitoneOn f' (Ioo a b)) :
    ConcaveOn ℝ (Icc a b) f := by
  refine ⟨convex_Icc a b, ?_⟩
  have hle : ∀ ⦃x y : ℝ⦄, x ∈ Icc a b → y ∈ Icc a b → x ≤ y →
      ∀ ⦃p q : ℝ⦄, 0 ≤ p → 0 ≤ q → p + q = 1 →
        p * f x + q * f y ≤ f (p * x + q * y) := by
    intro x y hx hy hxy p q hp hq hpq
    rcases hxy.eq_or_lt with rfl | hxy_lt
    · have : p * x + q * x = x := by linear_combination x * hpq
      rw [this]
      linear_combination f x * hpq
    · rcases hp.eq_or_lt with rfl | hp_pos
      · have hq1 : q = 1 := by linarith
        simp [hq1]
      · rcases hq.eq_or_lt with rfl | hq_pos
        · have hp1 : p = 1 := by linarith
          simp [hp1]
        · set z : ℝ := p * x + q * y
          have hxz : x < z := by
            have : z - x = q * (y - x) := by
              dsimp [z]; linear_combination x * hpq
            nlinarith
          have hzy : z < y := by
            have : y - z = p * (y - x) := by
              dsimp [z]; linear_combination -y * hpq
            nlinarith
          have hsub1 : Icc x z ⊆ Icc a b :=
            Icc_subset_Icc hx.1 (hzy.le.trans hy.2)
          have hsub2 : Icc z y ⊆ Icc a b :=
            Icc_subset_Icc (hx.1.trans hxz.le) hy.2
          obtain ⟨c₁, hc₁, hslope₁⟩ := exists_hasDerivAt_eq_slope f f' hxz
            (hcont.mono hsub1)
            (fun l hl => hderiv l ⟨hx.1.trans_lt hl.1, hl.2.trans (hzy.trans_le hy.2)⟩)
          obtain ⟨c₂, hc₂, hslope₂⟩ := exists_hasDerivAt_eq_slope f f' hzy
            (hcont.mono hsub2)
            (fun l hl => hderiv l ⟨(hx.1.trans_lt hxz).trans hl.1, hl.2.trans_le hy.2⟩)
          have hc₁_mem : c₁ ∈ Ioo a b :=
            ⟨hx.1.trans_lt hc₁.1, hc₁.2.trans (hzy.trans_le hy.2)⟩
          have hc₂_mem : c₂ ∈ Ioo a b :=
            ⟨(hx.1.trans_lt hxz).trans hc₂.1, hc₂.2.trans_le hy.2⟩
          have hcmp : (f y - f z) / (y - z) ≤ (f z - f x) / (z - x) := by
            rw [← hslope₁, ← hslope₂]
            exact hanti hc₁_mem hc₂_mem (hc₁.2.trans hc₂.1).le
          have hzx_pos : 0 < z - x := sub_pos.2 hxz
          have hyz_pos : 0 < y - z := sub_pos.2 hzy
          have hmul : (f y - f z) * (z - x) ≤ (f z - f x) * (y - z) := by
            rwa [div_le_div_iff₀ hyz_pos hzx_pos] at hcmp
          have hzx_eq : z - x = q * (y - x) := by
            dsimp [z]; linear_combination x * hpq
          have hyz_eq : y - z = p * (y - x) := by
            dsimp [z]; linear_combination -y * hpq
          rw [hzx_eq, hyz_eq] at hmul
          have hyx_pos : 0 < y - x := sub_pos.2 hxy_lt
          have hcancel : (f y - f z) * q ≤ (f z - f x) * p :=
            le_of_mul_le_mul_right (by linarith : (f y - f z) * q * (y - x) ≤
              (f z - f x) * p * (y - x)) hyx_pos
          have hres : p * f x + q * f y ≤ (p + q) * f z := by linarith
          rwa [hpq, one_mul] at hres
  intro x hx y hy p q hp hq hpq
  simp only [smul_eq_mul]
  rcases le_total x y with hxy | hyx
  · exact hle hx hy hxy hp hq hpq
  · have := hle hy hx hyx hq hp (by linarith)
    simpa [add_comm] using this

section AreaIntegratingFactor

theorem area_eq_mul_exp_integral {a b : ℝ} {θ A : ℝ → ℝ}
    (hθ : ContinuousOn θ (Icc a b))
    (hA : ∀ l ∈ Icc a b, HasDerivAt A (θ l * A l) l) :
    ∀ l ∈ Icc a b, A l = A a * Real.exp (∫ s in a..l, θ s) := by
  intro l hl
  have hab : a ≤ b := hl.1.trans hl.2
  let clamp : ℝ → ℝ := fun s => max a (min b s)
  have hclamp_cont : Continuous clamp :=
    continuous_const.max (continuous_const.min continuous_id)
  have hclamp_mem : ∀ s : ℝ, clamp s ∈ Icc a b := fun s => by
    refine ⟨le_max_left _ _, max_le hab (min_le_left _ _)⟩
  have hclamp_eq : ∀ s ∈ Icc a b, clamp s = s := fun s hs => by
    dsimp [clamp]
    rw [min_eq_right hs.2, max_eq_right hs.1]
  let θc : ℝ → ℝ := fun s => θ (clamp s)
  have hθc_cont : Continuous θc := hθ.comp_continuous hclamp_cont hclamp_mem
  let F : ℝ → ℝ := fun t => ∫ s in a..t, θc s
  have hF_deriv : ∀ t : ℝ, HasDerivAt F (θc t) t := fun t =>
    intervalIntegral.integral_hasDerivAt_right
      (hθc_cont.intervalIntegrable a t)
      (hθc_cont.stronglyMeasurableAtFilter volume (𝓝 t))
      hθc_cont.continuousAt
  let G : ℝ → ℝ := fun t => A t * Real.exp (-F t)
  have hG_deriv : ∀ t ∈ Icc a b, HasDerivAt G 0 t := by
    intro t ht
    have h1 := (hA t ht).mul ((hF_deriv t).neg.exp)
    refine h1.congr_deriv ?_
    have hct : θc t = θ t := by dsimp [θc]; rw [hclamp_eq t ht]
    rw [hct]
    ring
  have hG_cont : ContinuousOn G (Icc a b) :=
    fun t ht => (hG_deriv t ht).continuousAt.continuousWithinAt
  have hG_mono : MonotoneOn G (Icc a b) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a b) hG_cont
      (fun t ht => (hG_deriv t (interior_subset ht)).hasDerivWithinAt)
      (fun _ _ => le_rfl)
  have hG_anti : AntitoneOn G (Icc a b) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc a b) hG_cont
      (fun t ht => (hG_deriv t (interior_subset ht)).hasDerivWithinAt)
      (fun _ _ => le_rfl)
  have ha_mem : a ∈ Icc a b := left_mem_Icc.2 hab
  have hG_eq : G l = G a := le_antisymm (hG_anti ha_mem hl hl.1) (hG_mono ha_mem hl hl.1)
  have hFa : F a = 0 := by dsimp [F]; exact intervalIntegral.integral_same
  have hFl : F l = ∫ s in a..l, θ s := by
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [uIcc_of_le hl.1] at hs
    dsimp [θc]
    rw [hclamp_eq s ⟨hs.1, hs.2.trans hl.2⟩]
  have hmul : A l * Real.exp (-F l) = A a := by
    simpa [G, hFa] using hG_eq
  calc A l = (A l * Real.exp (-F l)) * Real.exp (F l) := by
        rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    _ = A a * Real.exp (∫ s in a..l, θ s) := by rw [hmul, hFl]

theorem area_pos_of_deriv_eq_mul {a b : ℝ} {θ A : ℝ → ℝ}
    (hθ : ContinuousOn θ (Icc a b))
    (hA : ∀ l ∈ Icc a b, HasDerivAt A (θ l * A l) l)
    (hA0 : 0 < A a) :
    ∀ l ∈ Icc a b, 0 < A l := by
  intro l hl
  rw [area_eq_mul_exp_integral hθ hA l hl]
  exact mul_pos hA0 (Real.exp_pos _)

end AreaIntegratingFactor

section PenroseAndHawking

theorem expansion_antitoneOn {n : ℕ} {L : ℝ} {θ σSq ricKK : ℝ → ℝ}
    (h : NullRaychaudhuriOn n (Icc 0 L) θ σSq ricKK)
    (hnec : ∀ l ∈ Icc 0 L, 0 ≤ ricKK l) :
    AntitoneOn θ (Icc 0 L) := by
  refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 L) h.continuousOn
    (fun l hl => (h.ode l (interior_subset hl)).hasDerivWithinAt) ?_
  intro l hl
  have hmem : l ∈ Icc 0 L := interior_subset hl
  have h1 : 0 ≤ θ l ^ 2 / (n : ℝ) := div_nonneg (sq_nonneg _) h.dim_pos.le
  have h2 := h.shear_nonneg l hmem
  have h3 := hnec l hmem
  linarith

theorem expansion_neg_on_interval {n : ℕ} {L : ℝ} {θ σSq ricKK : ℝ → ℝ}
    (h : NullRaychaudhuriOn n (Icc 0 L) θ σSq ricKK)
    (hnec : ∀ l ∈ Icc 0 L, 0 ≤ ricKK l)
    (hθ0 : θ 0 < 0) :
    ∀ l ∈ Icc 0 L, θ l ≤ θ 0 ∧ θ l < 0 := by
  have hanti := expansion_antitoneOn h hnec
  intro l hl
  have h0_mem : (0 : ℝ) ∈ Icc 0 L := left_mem_Icc.2 (hl.1.trans hl.2)
  have hle : θ l ≤ θ 0 := hanti h0_mem hl hl.1
  exact ⟨hle, hle.trans_lt hθ0⟩

theorem hasDerivAt_inv_expansion {n : ℕ} {S : Set ℝ} {θ σSq ricKK ψ : ℝ → ℝ}
    (h : NullRaychaudhuriOn n S θ σSq ricKK) {l : ℝ} (hl : l ∈ S) (hθl : θ l ≠ 0)
    (hψ : ∀ s, θ s ≠ 0 → ψ s * θ s = 1) :
    0 < (n : ℝ) ∧
    HasDerivAt ψ (1 / (n : ℝ) + (σSq l + ricKK l) / θ l ^ 2) l := by
  refine ⟨h.dim_pos, ?_⟩
  have hd := (h.ode l hl).inv hθl
  have hrew : HasDerivAt (fun s => (θ s)⁻¹)
      (1 / (n : ℝ) + (σSq l + ricKK l) / θ l ^ 2) l := by
    refine hd.congr_deriv ?_
    have hn : (n : ℝ) ≠ 0 := h.dim_pos.ne'
    field_simp [hθl, hn]
    ring
  have hev : ψ =ᶠ[𝓝 l] fun s => (θ s)⁻¹ := by
    filter_upwards [(h.ode l hl).continuousAt.eventually_ne hθl] with s hs
    exact eq_inv_of_mul_eq_one_left (hψ s hs)
  exact hrew.congr_of_eventuallyEq hev

theorem penrose_riccati_comparison {n : ℕ} {L : ℝ} {θ σSq ricKK : ℝ → ℝ}
    (h : NullRaychaudhuriOn n (Icc 0 L) θ σSq ricKK)
    (hnec : ∀ l ∈ Icc 0 L, 0 ≤ ricKK l)
    (hθ0 : θ 0 < 0) :
    ∀ l ∈ Icc 0 L,
      0 < (n : ℝ) ∧
      θ l < 0 ∧
      (θ 0)⁻¹ + l / (n : ℝ) ≤ (θ l)⁻¹ ∧
      (-θ 0) * l < (n : ℝ) ∧
      0 < 1 + θ 0 * l / (n : ℝ) ∧
      θ l ≤ θ 0 / (1 + θ 0 * l / (n : ℝ)) := by
  have hn_pos : 0 < (n : ℝ) := h.dim_pos
  have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
  have hneg := expansion_neg_on_interval h hnec hθ0
  let g : ℝ → ℝ := fun l => (θ l)⁻¹ - l / (n : ℝ)
  have hg_deriv : ∀ l ∈ Icc 0 L,
      HasDerivAt g ((σSq l + ricKK l) / θ l ^ 2) l := by
    intro l hl
    have hinv := (hasDerivAt_inv_expansion h hl (hneg l hl).2.ne
      (fun _ hs => inv_mul_cancel₀ hs)).2
    have hlin : HasDerivAt (fun s : ℝ => s / (n : ℝ)) (1 / (n : ℝ)) l :=
      (hasDerivAt_id l).div_const (n : ℝ)
    refine (hinv.sub hlin).congr_deriv ?_
    ring
  have hg_cont : ContinuousOn g (Icc 0 L) :=
    fun l hl => (hg_deriv l hl).continuousAt.continuousWithinAt
  have hg_mono : MonotoneOn g (Icc 0 L) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 L) hg_cont
      (fun l hl => (hg_deriv l (interior_subset hl)).hasDerivWithinAt) ?_
    intro l hl
    have hmem : l ∈ Icc 0 L := interior_subset hl
    exact div_nonneg (add_nonneg (h.shear_nonneg l hmem) (hnec l hmem)) (sq_nonneg _)
  intro l hl
  have h0_mem : (0 : ℝ) ∈ Icc 0 L := left_mem_Icc.2 (hl.1.trans hl.2)
  have hθl_neg : θ l < 0 := (hneg l hl).2
  have hgle : g 0 ≤ g l := hg_mono h0_mem hl hl.1
  have hinv_le : (θ 0)⁻¹ + l / (n : ℝ) ≤ (θ l)⁻¹ := by
    dsimp [g] at hgle
    simp only [zero_div, sub_zero] at hgle
    linarith
  have hinv_neg : (θ l)⁻¹ < 0 := inv_neg_iff.2 hθl_neg
  have hlhs_neg : (θ 0)⁻¹ + l / (n : ℝ) < 0 := hinv_le.trans_lt hinv_neg
  have hprod_lt : (-θ 0) * l < (n : ℝ) := by
    have hmul : (n : ℝ) * (-θ 0) * ((θ 0)⁻¹ + l / (n : ℝ)) < 0 :=
      mul_neg_of_pos_of_neg (mul_pos hn_pos (neg_pos.2 hθ0)) hlhs_neg
    have hsimp : (n : ℝ) * (-θ 0) * ((θ 0)⁻¹ + l / (n : ℝ)) = (-θ 0) * l - (n : ℝ) := by
      field_simp [hθ0.ne, hn_ne]
      ring
    linarith
  have hfac_pos : 0 < 1 + θ 0 * l / (n : ℝ) := by
    have hdiv : (-θ 0) * l / (n : ℝ) < 1 := (div_lt_one hn_pos).2 hprod_lt
    have hrew : (-θ 0) * l / (n : ℝ) = -(θ 0 * l / (n : ℝ)) := by ring
    linarith
  have hupper : θ l ≤ θ 0 / (1 + θ 0 * l / (n : ℝ)) := by
    have hprod_pos : 0 < (-θ l) * (-θ 0) := mul_pos (neg_pos.2 hθl_neg) (neg_pos.2 hθ0)
    have hmul := mul_le_mul_of_nonneg_left hinv_le hprod_pos.le
    have hlhs : (-θ l) * (-θ 0) * ((θ 0)⁻¹ + l / (n : ℝ)) =
        θ l * (1 + θ 0 * l / (n : ℝ)) := by
      field_simp [hθ0.ne, hn_ne]
    have hrhs : (-θ l) * (-θ 0) * (θ l)⁻¹ = θ 0 := by
      field_simp [hθl_neg.ne]
    rw [hlhs, hrhs] at hmul
    exact (le_div_iff₀ hfac_pos).2 hmul
  exact ⟨hn_pos, hθl_neg, hinv_le, hprod_lt, hfac_pos, hupper⟩

theorem penrose_caustic_strict_bound {n : ℕ} {L : ℝ} (hL : 0 ≤ L)
    {θ σSq ricKK : ℝ → ℝ}
    (h : NullRaychaudhuriOn n (Icc 0 L) θ σSq ricKK)
    (hnec : ∀ l ∈ Icc 0 L, 0 ≤ ricKK l)
    (hθ0 : θ 0 < 0) :
    (∀ l ∈ Icc 0 L, θ l < 0) ∧
    (-θ 0) * L < (n : ℝ) ∧
    0 < -θ 0 ∧
    L < (n : ℝ) / (-θ 0) := by
  have hcmp := penrose_riccati_comparison h hnec hθ0
  have hL_mem : L ∈ Icc 0 L := right_mem_Icc.2 hL
  have hprod : (-θ 0) * L < (n : ℝ) := (hcmp L hL_mem).2.2.2.1
  have hneg_pos : 0 < -θ 0 := neg_pos.2 hθ0
  have hdiv : L < (n : ℝ) / (-θ 0) := by
    rw [lt_div_iff₀ hneg_pos]
    linarith
  exact ⟨fun l hl => (hcmp l hl).2.1, hprod, hneg_pos, hdiv⟩

theorem penrose_no_smooth_solution_to_caustic {d : ℕ} (hd : 3 ≤ d) {L : ℝ}
    {θ σSq ricKK : ℝ → ℝ}
    (hnec : ∀ l ∈ Icc 0 L, 0 ≤ ricKK l)
    (hθ0 : θ 0 < 0)
    (hL_ge : ((d - 2 : ℕ) : ℝ) ≤ (-θ 0) * L) :
    ¬ NullRaychaudhuriOn (d - 2) (Icc 0 L) θ σSq ricKK := by
  intro h
  have hneg_pos : 0 < -θ 0 := neg_pos.2 hθ0
  have hL_nonneg : 0 ≤ L := by
    have hn_pos : (0 : ℝ) < ((d - 2 : ℕ) : ℝ) := Nat.cast_pos.2 (by omega)
    nlinarith
  have hstrict := (penrose_caustic_strict_bound hL_nonneg h hnec hθ0).2.1
  linarith

theorem hawking_future_complete_expansion_nonneg {n : ℕ}
    {θ σSq ricKK : ℝ → ℝ}
    (h : NullRaychaudhuriOn n (Ici 0) θ σSq ricKK)
    (hnec : ∀ l ∈ Ici 0, 0 ≤ ricKK l) :
    ∀ l ∈ Ici 0, 0 ≤ θ l := by
  intro l₀ hl₀
  by_contra hlt
  push Not at hlt
  have hneg_pos : 0 < -θ l₀ := neg_pos.2 hlt
  set L : ℝ := (n : ℝ) / (-θ l₀)
  have hL_pos : 0 < L := div_pos h.dim_pos hneg_pos
  let θ₁ : ℝ → ℝ := fun s => θ (l₀ + s)
  let σSq₁ : ℝ → ℝ := fun s => σSq (l₀ + s)
  let ricKK₁ : ℝ → ℝ := fun s => ricKK (l₀ + s)
  have hshift : NullRaychaudhuriOn n (Icc 0 L) θ₁ σSq₁ ricKK₁ := by
    refine ⟨h.dim_pos, ?_, ?_⟩
    · intro s hs
      have hmem : l₀ + s ∈ Ici 0 := by
        change 0 ≤ l₀ + s
        linarith [Set.mem_Ici.1 hl₀, hs.1]
      exact (h.ode (l₀ + s) hmem).comp_const_add l₀
    · intro s hs
      exact h.shear_nonneg (l₀ + s) (by change 0 ≤ l₀ + s; linarith [Set.mem_Ici.1 hl₀, hs.1])
  have hnec₁ : ∀ s ∈ Icc 0 L, 0 ≤ ricKK₁ s := fun s hs =>
    hnec (l₀ + s) (by change 0 ≤ l₀ + s; linarith [Set.mem_Ici.1 hl₀, hs.1])
  have hθ₁0 : θ₁ 0 < 0 := by simpa [θ₁] using hlt
  have hbound := (penrose_caustic_strict_bound hL_pos.le hshift hnec₁ hθ₁0).2.2.2
  have hself : L = (n : ℝ) / (-θ₁ 0) := by simp [L, θ₁]
  linarith

theorem hawking_area_nondecrease {n : ℕ}
    {A θ σSq ricKK : ℝ → ℝ}
    (h : NullRaychaudhuriOn n (Ici 0) θ σSq ricKK)
    (hnec : ∀ l ∈ Ici 0, 0 ≤ ricKK l)
    (hA0 : 0 < A 0)
    (hA_deriv : ∀ l ∈ Ici 0, HasDerivAt A (θ l * A l) l) :
    (∀ l ∈ Ici 0, 0 ≤ θ l ∧ 0 < A l) ∧
    MonotoneOn A (Ici 0) ∧
    (∀ l₁ l₂ : ℝ, 0 ≤ l₁ → l₁ ≤ l₂ → A l₁ ≤ A l₂) := by
  have hθ_nn := hawking_future_complete_expansion_nonneg h hnec
  have hA_pos : ∀ l ∈ Ici 0, 0 < A l := by
    intro l hl
    have hsub : Icc 0 l ⊆ Ici 0 := fun s hs => hs.1
    exact area_pos_of_deriv_eq_mul (h.continuousOn.mono hsub)
      (fun s hs => hA_deriv s (hsub hs)) hA0 l (right_mem_Icc.2 hl)
  have hA_cont : ContinuousOn A (Ici 0) :=
    fun l hl => (hA_deriv l hl).continuousAt.continuousWithinAt
  have hA_mono : MonotoneOn A (Ici 0) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0) hA_cont
      (fun l hl => (hA_deriv l (interior_subset hl)).hasDerivWithinAt) ?_
    intro l hl
    have hmem : l ∈ Ici 0 := interior_subset hl
    exact mul_nonneg (hθ_nn l hmem) (hA_pos l hmem).le
  exact ⟨fun l hl => ⟨hθ_nn l hl, hA_pos l hl⟩, hA_mono,
    fun l₁ l₂ h₁ h₁₂ => hA_mono h₁ (h₁.trans h₁₂) h₁₂⟩

end PenroseAndHawking

section AreaRootConcavityAndBousso

theorem hasDerivAt_areaRoot {n : ℕ} {A θ : ℝ → ℝ} {l : ℝ}
    (hn : 0 < (n : ℝ)) (hAl : 0 < A l) (hA : HasDerivAt A (θ l * A l) l) :
    HasDerivAt (fun s => (n : ℝ) * areaRoot n A s) (θ l * areaRoot n A l) l := by
  have hr := (hA.rpow_const (p := (n : ℝ)⁻¹) (Or.inl hAl.ne')).const_mul (n : ℝ)
  refine hr.congr_deriv ?_
  have hpow : (A l) ^ ((n : ℝ)⁻¹ - 1) * A l = (A l) ^ ((n : ℝ)⁻¹) := by
    calc (A l) ^ ((n : ℝ)⁻¹ - 1) * A l
        = (A l) ^ ((n : ℝ)⁻¹ - 1) * (A l) ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = (A l) ^ (((n : ℝ)⁻¹ - 1) + 1) := (Real.rpow_add hAl _ _).symm
      _ = (A l) ^ ((n : ℝ)⁻¹) := by ring_nf
  calc (n : ℝ) * (θ l * A l * (n : ℝ)⁻¹ * (A l) ^ ((n : ℝ)⁻¹ - 1))
      = ((n : ℝ) * (n : ℝ)⁻¹) * (θ l * ((A l) ^ ((n : ℝ)⁻¹ - 1) * A l)) := by ring
    _ = θ l * areaRoot n A l := by rw [mul_inv_cancel₀ hn.ne', one_mul, hpow]; rfl

private theorem hasDerivAt_areaRoot_div {n : ℕ} {A θ : ℝ → ℝ} {l : ℝ}
    (hn : 0 < (n : ℝ)) (hAl : 0 < A l) (hA : HasDerivAt A (θ l * A l) l) :
    HasDerivAt (areaRoot n A) ((θ l / (n : ℝ)) * areaRoot n A l) l := by
  have h1 := (hasDerivAt_areaRoot hn hAl hA).div_const (n : ℝ)
  have heq : (fun s => (n : ℝ) * areaRoot n A s / (n : ℝ)) = areaRoot n A := by
    funext s; exact mul_div_cancel_left₀ _ hn.ne'
  rw [heq] at h1
  refine h1.congr_deriv ?_
  ring

theorem hasDerivAt_deriv_areaRoot {n : ℕ} {S : Set ℝ} {A θ σSq ricKK : ℝ → ℝ}
    (h : NullRaychaudhuriOn n S θ σSq ricKK) {l : ℝ} (hl : l ∈ S)
    (hAl : 0 < A l) (hA : HasDerivAt A (θ l * A l) l) :
    0 < (n : ℝ) ∧
    HasDerivAt (fun s => (θ s / (n : ℝ)) * areaRoot n A s)
      (-((σSq l + ricKK l) / (n : ℝ)) * areaRoot n A l) l := by
  refine ⟨h.dim_pos, ?_⟩
  have h1 := ((h.ode l hl).div_const (n : ℝ)).mul (hasDerivAt_areaRoot_div h.dim_pos hAl hA)
  refine h1.congr_deriv ?_
  have hn : (n : ℝ) ≠ 0 := h.dim_pos.ne'
  field_simp [hn]
  ring

theorem areaRoot_pow_eq {n : ℕ} {A : ℝ → ℝ} {l : ℝ} (hn : 0 < (n : ℝ)) (hAl : 0 < A l) :
    areaRoot n A l ^ n = A l := by
  unfold areaRoot
  rw [← Real.rpow_natCast, ← Real.rpow_mul hAl.le, inv_mul_cancel₀ hn.ne', Real.rpow_one]

theorem areaRoot_concaveOn {n : ℕ} {L : ℝ} {A θ σSq ricKK : ℝ → ℝ}
    (h : NullRaychaudhuriOn n (Icc 0 L) θ σSq ricKK)
    (hnec : ∀ l ∈ Icc 0 L, 0 ≤ ricKK l)
    (hA0 : 0 < A 0)
    (hA_deriv : ∀ l ∈ Icc 0 L, HasDerivAt A (θ l * A l) l) :
    0 < (n : ℝ) ∧
    (∀ l ∈ Icc 0 L, 0 < A l) ∧
    AntitoneOn (fun l => (θ l / (n : ℝ)) * areaRoot n A l) (Icc 0 L) ∧
    ConcaveOn ℝ (Icc 0 L) (areaRoot n A) := by
  have hA_pos : ∀ l ∈ Icc 0 L, 0 < A l :=
    area_pos_of_deriv_eq_mul h.continuousOn hA_deriv hA0
  have hd1 : ∀ l ∈ Icc 0 L, HasDerivAt (areaRoot n A) ((θ l / (n : ℝ)) * areaRoot n A l) l :=
    fun l hl => hasDerivAt_areaRoot_div h.dim_pos (hA_pos l hl) (hA_deriv l hl)
  have hd2 : ∀ l ∈ Icc 0 L, HasDerivAt (fun s => (θ s / (n : ℝ)) * areaRoot n A s)
      (-((σSq l + ricKK l) / (n : ℝ)) * areaRoot n A l) l :=
    fun l hl => (hasDerivAt_deriv_areaRoot h hl (hA_pos l hl) (hA_deriv l hl)).2
  have hcont1 : ContinuousOn (areaRoot n A) (Icc 0 L) :=
    fun l hl => (hd1 l hl).continuousAt.continuousWithinAt
  have hcont2 : ContinuousOn (fun l => (θ l / (n : ℝ)) * areaRoot n A l) (Icc 0 L) :=
    fun l hl => (hd2 l hl).continuousAt.continuousWithinAt
  have hanti_d : AntitoneOn (fun l => (θ l / (n : ℝ)) * areaRoot n A l) (Icc 0 L) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 L) hcont2
      (fun l hl => (hd2 l (interior_subset hl)).hasDerivWithinAt) ?_
    intro l hl
    have hmem : l ∈ Icc 0 L := interior_subset hl
    have hrt_pos : 0 < areaRoot n A l := Real.rpow_pos_of_pos (hA_pos l hmem) _
    have hnum_nn : 0 ≤ (σSq l + ricKK l) / (n : ℝ) :=
      div_nonneg (add_nonneg (h.shear_nonneg l hmem) (hnec l hmem)) h.dim_pos.le
    nlinarith
  have hconc : ConcaveOn ℝ (Icc 0 L) (areaRoot n A) :=
    concaveOn_of_antitone_hasDerivAt hcont1
      (fun l hl => hd1 l (Ioo_subset_Icc_self hl))
      (hanti_d.mono Ioo_subset_Icc_self)
  exact ⟨h.dim_pos, hA_pos, hanti_d, hconc⟩

theorem bousso_lightsheet_area_bound {n : ℕ} {L : ℝ} (hL : 0 ≤ L)
    {A θ σSq ricKK : ℝ → ℝ}
    (h : NullRaychaudhuriOn n (Icc 0 L) θ σSq ricKK)
    (hnec : ∀ l ∈ Icc 0 L, 0 ≤ ricKK l)
    (hA0 : 0 < A 0)
    (hA_deriv : ∀ l ∈ Icc 0 L, HasDerivAt A (θ l * A l) l)
    (hθ0 : θ 0 ≤ 0) :
    0 < (n : ℝ) ∧
    AntitoneOn A (Icc 0 L) ∧
    ConcaveOn ℝ (Icc 0 L) (areaRoot n A) ∧
    (∀ l ∈ Icc 0 L,
      0 < A l ∧
      A l ≤ A 0 ∧
      0 < 1 + θ 0 * l / (n : ℝ) ∧
      areaRoot n A l ≤ areaRoot n A 0 * (1 + θ 0 * l / (n : ℝ)) ∧
      A l ≤ A 0 * (1 + θ 0 * l / (n : ℝ)) ^ n) ∧
    (θ 0 < 0 →
      0 < -θ 0 ∧
      L < (n : ℝ) / (-θ 0) ∧
      A 0 * (1 + θ 0 * ((n : ℝ) / (-θ 0)) / (n : ℝ)) ^ n = 0) := by
  obtain ⟨hn_pos, hA_pos, hanti_d, hconc⟩ := areaRoot_concaveOn h hnec hA0 hA_deriv
  have hn_nat_ne : n ≠ 0 := by
    intro h0; subst h0; simp at hn_pos
  have hθ_anti := expansion_antitoneOn h hnec
  have h0_mem : (0 : ℝ) ∈ Icc 0 L := left_mem_Icc.2 hL
  have hθ_np : ∀ l ∈ Icc 0 L, θ l ≤ 0 := fun l hl =>
    (hθ_anti h0_mem hl hl.1).trans hθ0
  have hA_cont : ContinuousOn A (Icc 0 L) :=
    fun l hl => (hA_deriv l hl).continuousAt.continuousWithinAt
  have hA_anti : AntitoneOn A (Icc 0 L) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 L) hA_cont
      (fun l hl => (hA_deriv l (interior_subset hl)).hasDerivWithinAt) ?_
    intro l hl
    have hmem : l ∈ Icc 0 L := interior_subset hl
    exact mul_nonpos_of_nonpos_of_nonneg (hθ_np l hmem) (hA_pos l hmem).le
  let q : ℝ → ℝ := fun l =>
    areaRoot n A l - (θ 0 / (n : ℝ)) * areaRoot n A 0 * l
  have hq_deriv : ∀ l ∈ Icc 0 L,
      HasDerivAt q ((θ l / (n : ℝ)) * areaRoot n A l -
        (θ 0 / (n : ℝ)) * areaRoot n A 0) l := by
    intro l hl
    have h1 := hasDerivAt_areaRoot_div hn_pos (hA_pos l hl) (hA_deriv l hl)
    have h2 := (hasDerivAt_id' l).const_mul ((θ 0 / (n : ℝ)) * areaRoot n A 0)
    simpa [q] using h1.fun_sub h2
  have hq_cont : ContinuousOn q (Icc 0 L) :=
    fun l hl => (hq_deriv l hl).continuousAt.continuousWithinAt
  have hq_anti : AntitoneOn q (Icc 0 L) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 L) hq_cont
      (fun l hl => (hq_deriv l (interior_subset hl)).hasDerivWithinAt) ?_
    intro l hl
    have hmem : l ∈ Icc 0 L := interior_subset hl
    have hle := hanti_d h0_mem hmem hmem.1
    linarith
  refine ⟨hn_pos, hA_anti, hconc, ?_, ?_⟩
  · intro l hl
    have hAl_pos : 0 < A l := hA_pos l hl
    have hAl_le : A l ≤ A 0 := hA_anti h0_mem hl hl.1
    have hqle : q l ≤ q 0 := hq_anti h0_mem hl hl.1
    have hrt_le : areaRoot n A l ≤ areaRoot n A 0 * (1 + θ 0 * l / (n : ℝ)) := by
      dsimp [q] at hqle
      simp only [mul_zero, sub_zero] at hqle
      have hrew : areaRoot n A 0 + θ 0 / (n : ℝ) * areaRoot n A 0 * l =
          areaRoot n A 0 * (1 + θ 0 * l / (n : ℝ)) := by ring
      linarith
    have hrt_pos : 0 < areaRoot n A l := Real.rpow_pos_of_pos hAl_pos _
    have hrt0_pos : 0 < areaRoot n A 0 := Real.rpow_pos_of_pos hA0 _
    have hfac_pos : 0 < 1 + θ 0 * l / (n : ℝ) := by
      by_contra hnp
      push Not at hnp
      have : areaRoot n A 0 * (1 + θ 0 * l / (n : ℝ)) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hrt0_pos.le hnp
      linarith
    have hApow : A l ≤ A 0 * (1 + θ 0 * l / (n : ℝ)) ^ n := by
      have hpow := pow_le_pow_left₀ hrt_pos.le hrt_le n
      rw [areaRoot_pow_eq hn_pos hAl_pos, mul_pow, areaRoot_pow_eq hn_pos hA0] at hpow
      exact hpow
    exact ⟨hAl_pos, hAl_le, hfac_pos, hrt_le, hApow⟩
  · intro hθ0_neg
    have hpen := penrose_caustic_strict_bound hL h hnec hθ0_neg
    refine ⟨hpen.2.2.1, hpen.2.2.2, ?_⟩
    have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
    have hzero : 1 + θ 0 * ((n : ℝ) / (-θ 0)) / (n : ℝ) = 0 := by
      field_simp [hn_ne, hθ0_neg.ne]
      ring
    rw [hzero, zero_pow hn_nat_ne, mul_zero]

theorem fmw_lightsheet_caustic_and_area_bound {GN Λ : ℝ} {A θ σSq T s : ℝ → ℝ}
    (h : CovariantEntropyBound.IsFMWGenerator GN Λ A θ σSq T s) :
    (∀ l ∈ Icc 0 Λ, 0 ≤ 1 + θ 0 * l / 2 ∧ A l ≤ (1 + θ 0 * l / 2) ^ 2) ∧
    (θ 0 < 0 → 0 < -θ 0 ∧ Λ ≤ 2 / (-θ 0)) := by
  have hsqrt_le : ∀ l ∈ Icc 0 Λ, √(A l) ≤ 1 + θ 0 * l / 2 := by
    intro l hl
    have hstep : ∀ b ∈ Ioo 0 Λ, √(A b) ≤ 1 + θ 0 * b / 2 := by
      intro b hb
      have hslope_anti : AntitoneOn (fun t => θ t / 2 * √(A t)) (Ico 0 Λ) := by
        refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ico 0 Λ)
          h.continuousOn_deriv_sqrt_area
          (f' := fun t => -(4 * Real.pi * GN * T t + σSq t / 2) * √(A t))
          (fun t ht => ?_) ?_
        · rw [interior_Ico] at ht
          exact (h.hasDerivAt_deriv_sqrt_area ht).hasDerivWithinAt
        · intro t ht
          rw [interior_Ico] at ht
          linarith [h.focusing_nonneg ht]
      let g : ℝ → ℝ := fun t => √(A t) - (1 + θ 0 * t / 2)
      have hg_cont : ContinuousOn g (Icc 0 b) :=
        (h.continuousOn_sqrt_area.mono (Icc_subset_Icc_right hb.2.le)).sub
          (by fun_prop)
      have hg_anti : AntitoneOn g (Icc 0 b) := by
        refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 b) hg_cont
          (f' := fun t => θ t / 2 * √(A t) - θ 0 / 2) ?_ ?_
        · intro t ht
          rw [interior_Icc] at ht
          have hmem : t ∈ Ioo 0 Λ := ⟨ht.1, ht.2.trans hb.2⟩
          have hlin : HasDerivAt (fun x : ℝ => 1 + θ 0 * x / 2) (θ 0 / 2) t := by
            have := ((hasDerivAt_id t).const_mul (θ 0)).div_const 2
            simpa using this.const_add 1
          exact ((h.hasDerivAt_sqrt_area hmem).sub hlin).hasDerivWithinAt
        · intro t ht
          rw [interior_Icc] at ht
          have hle := hslope_anti (left_mem_Ico.2 h.length_pos)
            ⟨ht.1.le, ht.2.trans hb.2⟩ ht.1.le
          have hA0_sqrt : √(A 0) = 1 := by rw [h.area_zero, Real.sqrt_one]
          simp only [hA0_sqrt, mul_one] at hle
          linarith
      have hgle := hg_anti (left_mem_Icc.2 hb.1.le) (right_mem_Icc.2 hb.1.le) hb.1.le
      dsimp [g] at hgle
      rw [h.area_zero, Real.sqrt_one] at hgle
      linarith
    rcases hl.1.eq_or_lt with rfl | hl_pos
    · simp [h.area_zero]
    · rcases hl.2.eq_or_lt with hEq | hl_lt
      · rw [hEq]
        have hc1 : Tendsto (fun t => √(A t)) (𝓝[Ioo 0 Λ] Λ) (𝓝 (√(A Λ))) :=
          (h.continuousOn_sqrt_area Λ (right_mem_Icc.2 h.length_pos.le)).mono Ioo_subset_Icc_self
        have hc2 : Tendsto (fun t => 1 + θ 0 * t / 2) (𝓝[Ioo 0 Λ] Λ) (𝓝 (1 + θ 0 * Λ / 2)) :=
          ((continuous_const.add ((continuous_const.mul continuous_id).div_const 2)).tendsto
            Λ).mono_left nhdsWithin_le_nhds
        have : (𝓝[Ioo 0 Λ] Λ).NeBot := by
          rw [nhdsWithin_Ioo_eq_nhdsLT h.length_pos]
          infer_instance
        exact le_of_tendsto_of_tendsto hc1 hc2 (eventually_nhdsWithin_of_forall hstep)
      · exact hstep l ⟨hl_pos, hl_lt⟩
  refine ⟨?_, ?_⟩
  · intro l hl
    have hs := hsqrt_le l hl
    have hnn : 0 ≤ √(A l) := Real.sqrt_nonneg _
    have hfac_nn : 0 ≤ 1 + θ 0 * l / 2 := hnn.trans hs
    have hsq : A l ≤ (1 + θ 0 * l / 2) ^ 2 := by
      have hp := pow_le_pow_left₀ hnn hs 2
      rwa [Real.sq_sqrt (h.area_nonneg hl)] at hp
    exact ⟨hfac_nn, hsq⟩
  · intro hθ0
    have hneg_pos : 0 < -θ 0 := neg_pos.2 hθ0
    have hfac : 0 ≤ 1 + θ 0 * Λ / 2 :=
      (Real.sqrt_nonneg _).trans (hsqrt_le Λ (right_mem_Icc.2 h.length_pos.le))
    refine ⟨hneg_pos, ?_⟩
    rw [le_div_iff₀ hneg_pos]
    linarith

end AreaRootConcavityAndBousso

section JacobsonODEBridge

theorem jacobson_area_first_deriv_zero {δ : ℝ} (hδ : 0 < δ)
    {A θ : ℝ → ℝ}
    (hA_deriv : ∀ l ∈ Ioo (-δ) δ, HasDerivAt A (θ l * A l) l)
    (hθ0 : θ 0 = 0) :
    HasDerivAt A 0 0 ∧ deriv A 0 = 0 := by
  have h0 : (0 : ℝ) ∈ Ioo (-δ) δ := ⟨neg_lt_zero.2 hδ, hδ⟩
  have hd : HasDerivAt A 0 0 := by
    simpa [hθ0] using hA_deriv 0 h0
  exact ⟨hd, hd.deriv⟩

theorem jacobson_area_second_deriv_exact {n : ℕ} {δ : ℝ} (hδ : 0 < δ)
    {A θ σSq ricKK : ℝ → ℝ}
    (h : NullRaychaudhuriOn n (Ioo (-δ) δ) θ σSq ricKK)
    (hA_deriv : ∀ l ∈ Ioo (-δ) δ, HasDerivAt A (θ l * A l) l)
    (hθ0 : θ 0 = 0) (hσ0 : σSq 0 = 0) :
    HasDerivAt θ (-ricKK 0) 0 ∧
    HasDerivAt (fun l => θ l * A l) (-ricKK 0 * A 0) 0 ∧
    HasDerivAt (deriv A) (-ricKK 0 * A 0) 0 ∧
    deriv (deriv A) 0 = -ricKK 0 * A 0 := by
  have h0 : (0 : ℝ) ∈ Ioo (-δ) δ := ⟨neg_lt_zero.2 hδ, hδ⟩
  have hθ_d0 : HasDerivAt θ (-ricKK 0) 0 := by
    have hd := h.ode 0 h0
    simp only [hθ0, hσ0, zero_pow (by norm_num : 2 ≠ 0), zero_div, neg_zero, sub_zero,
      zero_sub] at hd
    exact hd
  have hA_d0 : HasDerivAt A 0 0 := by
    simpa [hθ0] using hA_deriv 0 h0
  have hprod : HasDerivAt (fun l => θ l * A l) (-ricKK 0 * A 0) 0 := by
    simpa [hθ0] using hθ_d0.fun_mul hA_d0
  have hev : deriv A =ᶠ[𝓝 0] fun l => θ l * A l := by
    filter_upwards [Ioo_mem_nhds (neg_lt_zero.2 hδ) hδ] with l hl
    exact (hA_deriv l hl).deriv
  have hd2 : HasDerivAt (deriv A) (-ricKK 0 * A 0) 0 := hprod.congr_of_eventuallyEq hev
  exact ⟨hθ_d0, hprod, hd2, hd2.deriv⟩

theorem jacobson_area_deficit_taylor_exact {n : ℕ} {δ : ℝ} (hδ : 0 < δ)
    {A θ σSq ricKK : ℝ → ℝ}
    (h : NullRaychaudhuriOn n (Ioo (-δ) δ) θ σSq ricKK)
    (hA_deriv : ∀ l ∈ Ioo (-δ) δ, HasDerivAt A (θ l * A l) l)
    (hθ0 : θ 0 = 0) (hσ0 : σSq 0 = 0) :
    HasDerivAt A 0 0 ∧
    HasDerivAt (deriv A) (-ricKK 0 * A 0) 0 ∧
    deriv (deriv A) 0 = -ricKK 0 * A 0 ∧
    (fun ε => A ε - A 0 + (ε ^ 2 / 2) * ricKK 0 * A 0) =o[𝓝 0] fun ε => ε ^ 2 := by
  have hA0_d := jacobson_area_first_deriv_zero hδ hA_deriv hθ0
  obtain ⟨-, hprod, hd2, hdd2⟩ := jacobson_area_second_deriv_exact hδ h hA_deriv hθ0 hσ0
  have hlin_o : (fun l => θ l * A l + ricKK 0 * A 0 * l) =o[𝓝 0] fun l => l := by
    have ho := hprod.isLittleO
    simp only [hθ0, zero_mul, sub_zero, smul_eq_mul] at ho
    refine ho.congr_left fun l => ?_
    ring
  have htaylor : (fun ε => A ε - A 0 + (ε ^ 2 / 2) * ricKK 0 * A 0) =o[𝓝 0]
      fun ε => ε ^ 2 := by
    refine ClausiusHorizon.isLittleO_sq_of_deriv
      (f' := fun l => θ l * A l + ricKK 0 * A 0 * l) hδ (by ring) (fun l hl => ?_) hlin_o
    have hq : HasDerivAt (fun x : ℝ => x ^ 2 / 2 * ricKK 0 * A 0)
        (ricKK 0 * A 0 * l) l := by
      have h1 := ((hasDerivAt_pow 2 l).div_const 2).mul_const (ricKK 0) |>.mul_const (A 0)
      refine h1.congr_deriv ?_
      push_cast
      ring
    exact ((hA_deriv l hl).sub_const (A 0)).add hq
  exact ⟨hA0_d.1, hd2, hdd2, htaylor⟩

theorem jacobson_clausius_bridge_4d {δ ħ κ η : ℝ} (hδ : 0 < δ)
    (hħ : 0 < ħ) (hκ : 0 < κ) (hη : 0 < η)
    {A θ σSq ricKK T : ℝ → ℝ}
    (h : NullRaychaudhuriOn 2 (Ioo (-δ) δ) θ σSq ricKK)
    (hA_deriv : ∀ l ∈ Ioo (-δ) δ, HasDerivAt A (θ l * A l) l)
    (hθ0 : θ 0 = 0) (hσ0 : σSq 0 = 0) (hA0 : A 0 = 1)
    (hT_cont : ContinuousOn T (Ioo (-δ) δ)) :
    ∃ H : ClausiusHorizon.Generator ricKK T δ,
      H.area = A ∧
      H.expansion = θ ∧
      (H.ClausiusLeadingOrder ħ κ η ↔ ricKK 0 = 2 * Real.pi / (ħ * η) * T 0) := by
  let H : ClausiusHorizon.Generator ricKK T δ :=
    { expansion := θ
      shearMinusTwistSq := σSq
      area := A
      pos := hδ
      raychaudhuri := fun l hl => by simpa using h.ode l hl
      area_deriv := hA_deriv
      expansion_zero := hθ0
      shear_twist_zero := hσ0
      area_zero := hA0
      energy_continuous := hT_cont }
  exact ⟨H, rfl, rfl, H.clausius_iff hħ hκ hη⟩

end JacobsonODEBridge

section WitnessesAndNegativeControls

def flatConeExpansion (n : ℕ) (L₀ l : ℝ) : ℝ :=
  -(n : ℝ) / (L₀ - l)

def flatConeArea (n : ℕ) (L₀ A₀ l : ℝ) : ℝ :=
  A₀ * (1 - l / L₀) ^ n

theorem flat_converging_null_cone_sharp_witness {d : ℕ} (hd : 3 ≤ d)
    {L₀ A₀ : ℝ} (hL₀ : 0 < L₀) (hA₀ : 0 < A₀) :
    let n : ℕ := d - 2
    let θ : ℝ → ℝ := flatConeExpansion n L₀
    let A : ℝ → ℝ := flatConeArea n L₀ A₀
    0 < (n : ℝ) ∧
    θ 0 < 0 ∧
    0 < -θ 0 ∧
    (n : ℝ) / (-θ 0) = L₀ ∧
    (∀ L : ℝ, 0 ≤ L → L < L₀ →
      NullRaychaudhuriOn n (Icc 0 L) θ (fun _ => 0) (fun _ => 0) ∧
      (∀ l ∈ Icc 0 L,
        HasDerivAt A (θ l * A l) l ∧
        0 < A l ∧
        0 < 1 + θ 0 * l / (n : ℝ) ∧
        θ l = θ 0 / (1 + θ 0 * l / (n : ℝ)) ∧
        A l = A 0 * (1 + θ 0 * l / (n : ℝ)) ^ n)) ∧
    Tendsto A (𝓝[<] L₀) (𝓝 0) ∧
    Tendsto θ (𝓝[<] L₀) atBot := by
  intro n θ A
  have hn_pos_nat : 0 < n := by omega
  have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.2 hn_pos_nat
  have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
  have hθ0_eq : θ 0 = -(n : ℝ) / L₀ := by simp [θ, flatConeExpansion]
  have hθ0_neg : θ 0 < 0 := by
    rw [hθ0_eq]
    exact div_neg_of_neg_of_pos (neg_lt_zero.2 hn_pos) hL₀
  have hneg_pos : 0 < -θ 0 := neg_pos.2 hθ0_neg
  have hcaustic : (n : ℝ) / (-θ 0) = L₀ := by
    rw [hθ0_eq]
    field_simp [hn_ne, hL₀.ne']
  have hA0_eq : A 0 = A₀ := by simp [A, flatConeArea]
  have hcone : ∀ L : ℝ, 0 ≤ L → L < L₀ →
      NullRaychaudhuriOn n (Icc 0 L) θ (fun _ => 0) (fun _ => 0) ∧
      (∀ l ∈ Icc 0 L,
        HasDerivAt A (θ l * A l) l ∧
        0 < A l ∧
        0 < 1 + θ 0 * l / (n : ℝ) ∧
        θ l = θ 0 / (1 + θ 0 * l / (n : ℝ)) ∧
        A l = A 0 * (1 + θ 0 * l / (n : ℝ)) ^ n) := by
    intro L _ hL_lt
    have hdiff_pos : ∀ l ∈ Icc 0 L, 0 < L₀ - l := fun l hl => by linarith [hl.2]
    have hray : NullRaychaudhuriOn n (Icc 0 L) θ (fun _ => 0) (fun _ => 0) := by
      refine ⟨hn_pos, ?_, fun _ _ => le_rfl⟩
      intro l hl
      have hne : L₀ - l ≠ 0 := (hdiff_pos l hl).ne'
      have hd_sub : HasDerivAt (fun s : ℝ => L₀ - s) (-1) l :=
        (hasDerivAt_id' l).const_sub L₀
      have hd_inv : HasDerivAt (fun s : ℝ => (L₀ - s)⁻¹) (-(-1) / (L₀ - l) ^ 2) l :=
        hd_sub.inv hne
      have hd_θ : HasDerivAt θ (-(n : ℝ) * (-(-1) / (L₀ - l) ^ 2)) l := by
        have hmul := hd_inv.const_mul (-(n : ℝ))
        have heq : (fun s : ℝ => -(n : ℝ) * (L₀ - s)⁻¹) = θ := by
          funext s; simp [θ, flatConeExpansion, div_eq_mul_inv]
        rwa [heq] at hmul
      refine hd_θ.congr_deriv ?_
      dsimp [θ, flatConeExpansion]
      field_simp [hne, hn_ne]
      ring
    refine ⟨hray, ?_⟩
    intro l hl
    have hdp : 0 < L₀ - l := hdiff_pos l hl
    have hfac_eq : 1 + θ 0 * l / (n : ℝ) = 1 - l / L₀ := by
      rw [hθ0_eq]
      field_simp [hn_ne, hL₀.ne']
      ring
    have hfac_pos : 0 < 1 - l / L₀ := by
      rw [sub_pos, div_lt_one hL₀]
      linarith [hl.2]
    have hA_d : HasDerivAt A (θ l * A l) l := by
      have hlin : HasDerivAt (fun s : ℝ => 1 - s / L₀) (-(1 / L₀)) l := by
        have h1 := ((hasDerivAt_id' l).div_const L₀).const_sub 1
        simpa using h1
      have hpow := (hlin.pow n).const_mul A₀
      refine hpow.congr_deriv ?_
      dsimp [θ, A, flatConeExpansion, flatConeArea]
      have hpow_split : (1 - l / L₀) ^ n = (1 - l / L₀) ^ (n - 1) * (1 - l / L₀) := by
        conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ n), pow_succ]
      rw [hpow_split]
      have hne : L₀ - l ≠ 0 := hdp.ne'
      field_simp [hL₀.ne', hne]
    have hAl_pos : 0 < A l := mul_pos hA₀ (pow_pos hfac_pos n)
    have hθ_eq : θ l = θ 0 / (1 + θ 0 * l / (n : ℝ)) := by
      rw [hfac_eq, hθ0_eq]
      dsimp [θ, flatConeExpansion]
      field_simp [hdp.ne', hL₀.ne']
    have hA_eq : A l = A 0 * (1 + θ 0 * l / (n : ℝ)) ^ n := by
      rw [hA0_eq, hfac_eq]; rfl
    exact ⟨hA_d, hAl_pos, by rwa [hfac_eq], hθ_eq, hA_eq⟩
  have hlim_A : Tendsto A (𝓝[<] L₀) (𝓝 0) := by
    have hcont : Continuous A := by
      change Continuous (fun l => A₀ * (1 - l / L₀) ^ n)
      fun_prop
    have hval : A L₀ = 0 := by
      dsimp [A, flatConeArea]
      rw [div_self hL₀.ne', sub_self, zero_pow hn_pos_nat.ne', mul_zero]
    rw [← hval]
    exact (hcont.tendsto L₀).mono_left nhdsWithin_le_nhds
  have hlim_θ : Tendsto θ (𝓝[<] L₀) atBot := by
    have hsub : Tendsto (fun l : ℝ => L₀ - l) (𝓝[<] L₀) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have : Tendsto (fun l : ℝ => L₀ - l) (𝓝 L₀) (𝓝 (L₀ - L₀)) :=
          continuous_const.sub continuous_id |>.tendsto L₀
        rw [sub_self] at this
        exact this.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with l hl
        exact sub_pos.2 (Set.mem_Iio.1 hl)
    have hinv : Tendsto (fun l : ℝ => (L₀ - l)⁻¹) (𝓝[<] L₀) atTop :=
      tendsto_inv_nhdsGT_zero.comp hsub
    have hmul : Tendsto (fun l : ℝ => (n : ℝ) * (L₀ - l)⁻¹) (𝓝[<] L₀) atTop :=
      hinv.const_mul_atTop hn_pos
    have hneg : Tendsto (fun l : ℝ => -((n : ℝ) * (L₀ - l)⁻¹)) (𝓝[<] L₀) atBot :=
      tendsto_neg_atTop_atBot.comp hmul
    refine hneg.congr fun l => ?_
    dsimp [θ, flatConeExpansion]
    rw [div_eq_mul_inv, neg_mul]
  exact ⟨hn_pos, hθ0_neg, hneg_pos, hcaustic, hcone, hlim_A, hlim_θ⟩

theorem nec_violation_bounce_counterexample {d : ℕ} (hd : 3 ≤ d) {A₀ : ℝ} (hA₀ : 0 < A₀) :
    let n : ℕ := d - 2
    let θ : ℝ → ℝ := fun l => 2 * (n : ℝ) * (l - 1) / (1 + (l - 1) ^ 2)
    let ricKK : ℝ → ℝ := fun l => -(2 * (n : ℝ)) / (1 + (l - 1) ^ 2)
    let A : ℝ → ℝ := fun l => A₀ * ((1 + (l - 1) ^ 2) / 2) ^ n
    NullRaychaudhuriOn n (Ici 0) θ (fun _ => 0) ricKK ∧
    (∀ l ∈ Ici 0, HasDerivAt A (θ l * A l) l) ∧
    A 0 = A₀ ∧
    θ 0 = -(n : ℝ) ∧
    θ 0 < 0 ∧
    0 < -θ 0 ∧
    (n : ℝ) / (-θ 0) = 1 ∧
    (∀ l ∈ Ici 0, ricKK l < 0) ∧
    (∀ l ∈ Ici 0, A₀ / 2 ^ n ≤ A l ∧ 0 < A l) ∧
    A 1 < A 0 ∧
    0 < θ 2 := by
  intro n θ ricKK A
  have hn_pos_nat : 0 < n := by omega
  have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.2 hn_pos_nat
  have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
  have hD_pos : ∀ l : ℝ, 0 < 1 + (l - 1) ^ 2 := fun l => by positivity
  have hray : NullRaychaudhuriOn n (Ici 0) θ (fun _ => 0) ricKK := by
    refine ⟨hn_pos, ?_, fun _ _ => le_rfl⟩
    intro l _
    have hD_ne : 1 + (l - 1) ^ 2 ≠ 0 := (hD_pos l).ne'
    have hnum : HasDerivAt (fun s : ℝ => 2 * (n : ℝ) * (s - 1)) (2 * (n : ℝ)) l := by
      have := ((hasDerivAt_id' l).sub_const 1).const_mul (2 * (n : ℝ))
      simpa using this
    have hden : HasDerivAt (fun s : ℝ => 1 + (s - 1) ^ 2) (2 * (l - 1)) l := by
      have := (((hasDerivAt_id' l).sub_const 1).pow 2).const_add 1
      refine this.congr_deriv ?_
      push_cast; ring
    have hd_θ := hnum.div hden hD_ne
    refine hd_θ.congr_deriv ?_
    dsimp [θ, ricKK]
    field_simp [hD_ne, hn_ne]
    ring
  have hA_d : ∀ l ∈ Ici 0, HasDerivAt A (θ l * A l) l := by
    intro l _
    have hD_ne : 1 + (l - 1) ^ 2 ≠ 0 := (hD_pos l).ne'
    have hbase : HasDerivAt (fun s : ℝ => (1 + (s - 1) ^ 2) / 2) (l - 1) l := by
      have := ((((hasDerivAt_id' l).sub_const 1).pow 2).const_add 1).div_const 2
      refine this.congr_deriv ?_
      push_cast; ring
    have hpow := (hbase.pow n).const_mul A₀
    refine hpow.congr_deriv ?_
    dsimp [θ, A]
    have hsplit : ((1 + (l - 1) ^ 2) / 2) ^ n =
        ((1 + (l - 1) ^ 2) / 2) ^ (n - 1) * ((1 + (l - 1) ^ 2) / 2) := by
      conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ n), pow_succ]
    rw [hsplit]
    field_simp [hD_ne]
  have hA0 : A 0 = A₀ := by
    dsimp [A]; norm_num
  have hθ0 : θ 0 = -(n : ℝ) := by
    dsimp [θ]; ring
  have hθ0_neg : θ 0 < 0 := by rw [hθ0]; linarith
  have hneg_pos : 0 < -θ 0 := neg_pos.2 hθ0_neg
  have hcaustic : (n : ℝ) / (-θ 0) = 1 := by
    rw [hθ0, neg_neg, div_self hn_ne]
  have hric_neg : ∀ l ∈ Ici 0, ricKK l < 0 := fun l _ =>
    div_neg_of_neg_of_pos (by linarith) (hD_pos l)
  have hA_lb : ∀ l ∈ Ici 0, A₀ / 2 ^ n ≤ A l ∧ 0 < A l := by
    intro l _
    have hbase_ge : (1 / 2 : ℝ) ≤ (1 + (l - 1) ^ 2) / 2 := by
      nlinarith [sq_nonneg (l - 1)]
    have hpow_ge : (1 / 2 : ℝ) ^ n ≤ ((1 + (l - 1) ^ 2) / 2) ^ n :=
      pow_le_pow_left₀ (by norm_num) hbase_ge n
    have hmul : A₀ / 2 ^ n ≤ A l := by
      dsimp [A]
      rw [one_div, inv_pow] at hpow_ge
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left hpow_ge hA₀.le
    have hpos : 0 < A l := lt_of_lt_of_le (div_pos hA₀ (by positivity)) hmul
    exact ⟨hmul, hpos⟩
  have hA1_lt : A 1 < A 0 := by
    rw [hA0]
    dsimp [A]
    have hpow_lt : ((1 + (1 - 1 : ℝ) ^ 2) / 2) ^ n < 1 := by
      have h1 : (1 + (1 - 1 : ℝ) ^ 2) / 2 = 1 / 2 := by norm_num
      rw [h1]
      exact pow_lt_one₀ (by norm_num) (by norm_num) hn_pos_nat.ne'
    nlinarith
  have hθ2_pos : 0 < θ 2 := by
    dsimp [θ]
    have : 2 * (n : ℝ) * (2 - 1) / (1 + (2 - 1) ^ 2) = (n : ℝ) := by ring
    linarith
  exact ⟨hray, hA_d, hA0, hθ0, hθ0_neg, hneg_pos, hcaustic, hric_neg, hA_lb, hA1_lt, hθ2_pos⟩

theorem jacobson_4d_concrete_witness :
    let θ : ℝ → ℝ := fun l => -(2 * Real.tan l)
    let A : ℝ → ℝ := fun l => Real.cos l ^ 2
    let ricKK : ℝ → ℝ := fun _ => 2
    let T : ℝ → ℝ := fun _ => 1 / (4 * Real.pi)
    NullRaychaudhuriOn 2 (Ioo (-1) 1) θ (fun _ => 0) ricKK ∧
    (∀ l ∈ Ioo (-1) 1, HasDerivAt A (θ l * A l) l) ∧
    θ 0 = 0 ∧
    A 0 = 1 ∧
    HasDerivAt A 0 0 ∧
    deriv (deriv A) 0 = -2 ∧
    (fun ε => A ε - 1 + ε ^ 2) =o[𝓝 0] (fun ε => ε ^ 2) ∧
    ∃ H : ClausiusHorizon.Generator ricKK T 1,
      H.area = A ∧
      H.expansion = θ ∧
      H.ClausiusLeadingOrder 1 1 (1 / 4) := by
  intro θ A ricKK T
  have hcos_pos : ∀ l ∈ Ioo (-1 : ℝ) 1, 0 < Real.cos l := by
    intro l hl
    have hpi : (1 : ℝ) < Real.pi / 2 := by linarith [Real.pi_gt_three]
    exact Real.cos_pos_of_mem_Ioo ⟨by linarith [hl.1], by linarith [hl.2]⟩
  have hray : NullRaychaudhuriOn 2 (Ioo (-1) 1) θ (fun _ => 0) ricKK := by
    refine ⟨by norm_num, ?_, fun _ _ => le_rfl⟩
    intro l hl
    have hcn : Real.cos l ≠ 0 := (hcos_pos l hl).ne'
    have hd := ((Real.hasDerivAt_tan hcn).const_mul 2).neg
    refine hd.congr_deriv ?_
    dsimp [θ, ricKK]
    rw [Real.tan_eq_sin_div_cos]
    have htrig := Real.sin_sq_add_cos_sq l
    field_simp [hcn]
    linear_combination 2 * htrig
  have hA_d : ∀ l ∈ Ioo (-1) 1, HasDerivAt A (θ l * A l) l := by
    intro l hl
    have hcn : Real.cos l ≠ 0 := (hcos_pos l hl).ne'
    have hd := (Real.hasDerivAt_cos l).pow 2
    refine hd.congr_deriv ?_
    dsimp [θ, A]
    rw [Real.tan_eq_sin_div_cos]
    field_simp [hcn]
  have hθ0 : θ 0 = 0 := by simp [θ]
  have hA0 : A 0 = 1 := by simp [A]
  obtain ⟨hAd0, -, hdd2, htay⟩ := jacobson_area_deficit_taylor_exact
    (by norm_num : (0 : ℝ) < 1) hray hA_d hθ0 rfl
  have hdd2_eq : deriv (deriv A) 0 = -2 := by
    simpa [ricKK, hA0] using hdd2
  have htay_eq : (fun ε => A ε - 1 + ε ^ 2) =o[𝓝 0] fun ε => ε ^ 2 := by
    refine htay.congr_left fun ε => ?_
    simp only [hA0, ricKK]
    ring
  obtain ⟨H, hHA, hHθ, hclaus⟩ := jacobson_clausius_bridge_4d (T := T)
    (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) < 1)
    (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) < 1 / 4)
    hray hA_d hθ0 rfl hA0 continuousOn_const
  have hcl : H.ClausiusLeadingOrder 1 1 (1 / 4) := by
    rw [hclaus]
    dsimp [ricKK, T]
    field_simp [Real.pi_ne_zero]
  exact ⟨hray, hA_d, hθ0, hA0, hAd0, hdd2_eq, htay_eq, H, hHA, hHθ, hcl⟩

end WitnessesAndNegativeControls

end PhysProof.Physics.Gravity.RaychaudhuriFocusing

namespace PhysProof.Physics.Gravity.RaychaudhuriFocusing
assert_no_sorry area_eq_mul_exp_integral
assert_no_sorry area_pos_of_deriv_eq_mul
assert_no_sorry expansion_antitoneOn
assert_no_sorry expansion_neg_on_interval
assert_no_sorry hasDerivAt_inv_expansion
assert_no_sorry penrose_riccati_comparison
assert_no_sorry penrose_caustic_strict_bound
assert_no_sorry penrose_no_smooth_solution_to_caustic
assert_no_sorry hawking_future_complete_expansion_nonneg
assert_no_sorry hawking_area_nondecrease
assert_no_sorry hasDerivAt_areaRoot
assert_no_sorry hasDerivAt_deriv_areaRoot
assert_no_sorry areaRoot_pow_eq
assert_no_sorry areaRoot_concaveOn
assert_no_sorry bousso_lightsheet_area_bound
assert_no_sorry fmw_lightsheet_caustic_and_area_bound
assert_no_sorry jacobson_area_first_deriv_zero
assert_no_sorry jacobson_area_second_deriv_exact
assert_no_sorry jacobson_area_deficit_taylor_exact
assert_no_sorry jacobson_clausius_bridge_4d
assert_no_sorry flat_converging_null_cone_sharp_witness
assert_no_sorry nec_violation_bounce_counterexample
assert_no_sorry jacobson_4d_concrete_witness
assert_pure_kernel area_eq_mul_exp_integral
assert_pure_kernel area_pos_of_deriv_eq_mul
assert_pure_kernel expansion_antitoneOn
assert_pure_kernel expansion_neg_on_interval
assert_pure_kernel hasDerivAt_inv_expansion
assert_pure_kernel penrose_riccati_comparison
assert_pure_kernel penrose_caustic_strict_bound
assert_pure_kernel penrose_no_smooth_solution_to_caustic
assert_pure_kernel hawking_future_complete_expansion_nonneg
assert_pure_kernel hawking_area_nondecrease
assert_pure_kernel hasDerivAt_areaRoot
assert_pure_kernel hasDerivAt_deriv_areaRoot
assert_pure_kernel areaRoot_pow_eq
assert_pure_kernel areaRoot_concaveOn
assert_pure_kernel bousso_lightsheet_area_bound
assert_pure_kernel fmw_lightsheet_caustic_and_area_bound
assert_pure_kernel jacobson_area_first_deriv_zero
assert_pure_kernel jacobson_area_second_deriv_exact
assert_pure_kernel jacobson_area_deficit_taylor_exact
assert_pure_kernel jacobson_clausius_bridge_4d
assert_pure_kernel flat_converging_null_cone_sharp_witness
assert_pure_kernel nec_violation_bounce_counterexample
assert_pure_kernel jacobson_4d_concrete_witness
end PhysProof.Physics.Gravity.RaychaudhuriFocusing
