import Mathlib.Analysis.Calculus.FDeriv.Partial
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Volterra equation `h = (g - W · ∫∫ h) / 4` on the plane in null coordinates, for smooth `g` and `W` of any size: a smooth solution by Picard iteration, with retarded support. -/

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ContDiff Interval

namespace PhysProof.LCQFT.FreeScalar.Minkowski2

def volterra (a : ℝ) (h : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  ∫ x in a..p.1, ∫ y in a..p.2, h (x, y)

theorem continuous_volterra_inner {h : ℝ × ℝ → ℝ} (hh : Continuous h) (a : ℝ) :
    Continuous (fun p : ℝ × ℝ => ∫ y in a..p.2, h (p.1, y)) := by
  have hc : Continuous (Function.uncurry fun (p : ℝ × ℝ) (y : ℝ) => h (p.1, y)) :=
    hh.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd)
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous hc continuous_snd

theorem volterra_swap {h : ℝ × ℝ → ℝ} (hh : Continuous h) (a : ℝ) (p : ℝ × ℝ) :
    volterra a h p = ∫ y in a..p.2, ∫ x in a..p.1, h (x, y) := by
  unfold volterra
  refine MeasureTheory.intervalIntegral_intervalIntegral_swap (F := fun x y => h (x, y)) ?_
  have hc : ContinuousOn (Function.uncurry fun x y => h (x, y)) ([[a, p.1]] ×ˢ [[a, p.2]]) :=
    Continuous.continuousOn hh
  exact (hc.integrableOn_compact (isCompact_uIcc.prod isCompact_uIcc)).mono_set
    (prod_mono uIoc_subset_uIcc uIoc_subset_uIcc)

theorem contDiff_volterra_inner {h : ℝ × ℝ → ℝ} {n : ℕ∞} (hh : ContDiff ℝ n h) (a : ℝ) :
    ContDiff ℝ n (fun p : ℝ × ℝ => ∫ y in a..p.2, h (p.1, y)) := by
  have hrew : (fun p : ℝ × ℝ => ∫ y in a..p.2, h (p.1, y)) =
      fun p => (p.2 - a) * ∫ t in (0 : ℝ)..1, h (p.1, a + (p.2 - a) * t) := by
    funext p
    have hs := intervalIntegral.smul_integral_comp_add_mul (a := (0 : ℝ)) (b := 1)
      (fun y => h (p.1, y)) (p.2 - a) a
    rw [smul_eq_mul] at hs
    rw [hs]
    congr 1 <;> ring
  rw [hrew]
  have hmap : ContDiff ℝ n
      (fun q : (ℝ × ℝ) × ℝ => (q.1.1, a + (q.1.2 - a) * q.2)) := by fun_prop
  exact (contDiff_snd.sub contDiff_const).mul
    (ContDiff.parametric_intervalIntegral (μ := volume) (a := 0) (b := 1) (hh.comp hmap))

theorem contDiff_volterra_inner_fst {h : ℝ × ℝ → ℝ} {n : ℕ∞} (hh : ContDiff ℝ n h) (a : ℝ) :
    ContDiff ℝ n (fun p : ℝ × ℝ => ∫ x in a..p.1, h (x, p.2)) := by
  have h1 : ContDiff ℝ n (fun q : ℝ × ℝ => h (q.2, q.1)) :=
    hh.comp (contDiff_snd.prodMk contDiff_fst)
  have hsw : ContDiff ℝ n (fun p : ℝ × ℝ => (p.2, p.1)) := contDiff_snd.prodMk contDiff_fst
  have h2 := (contDiff_volterra_inner h1 a).comp hsw
  exact h2

theorem hasDerivAt_volterra_fst {h : ℝ × ℝ → ℝ} (hh : Continuous h) (a u v : ℝ) :
    HasDerivAt (fun x => volterra a h (x, v)) (∫ y in a..v, h (u, y)) u := by
  have hx : Continuous (fun x : ℝ => (x, v)) := by fun_prop
  have hcx := (continuous_volterra_inner hh a).comp hx
  have hc : Continuous (fun x : ℝ => ∫ y in a..v, h (x, y)) := hcx
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable a u)
    (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt

theorem hasDerivAt_volterra_snd {h : ℝ × ℝ → ℝ} (hh : Continuous h) (a u v : ℝ) :
    HasDerivAt (fun y => volterra a h (u, y)) (∫ x in a..u, h (x, v)) v := by
  have hsw : Continuous (fun q : ℝ × ℝ => h (q.2, q.1)) :=
    hh.comp (continuous_snd.prodMk continuous_fst)
  have hrew : (fun y => volterra a h (u, y)) =
      fun y => volterra a (fun q : ℝ × ℝ => h (q.2, q.1)) (y, u) := by
    funext y
    rw [volterra_swap hh]
    rfl
  rw [hrew]
  exact hasDerivAt_volterra_fst hsw a v u

theorem hasFDerivAt_volterra {h : ℝ × ℝ → ℝ} (hh : Continuous h) (a : ℝ) (p : ℝ × ℝ) :
    HasFDerivAt (volterra a h)
      ((∫ y in a..p.2, h (p.1, y)) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (∫ x in a..p.1, h (x, p.2)) • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
  have hsw : Continuous (fun q : ℝ × ℝ => h (q.2, q.1)) :=
    hh.comp (continuous_snd.prodMk continuous_fst)
  have hc₁ : Continuous (fun q : ℝ × ℝ => ∫ y in a..q.2, h (q.1, y)) :=
    continuous_volterra_inner hh a
  have hflip : Continuous (fun q : ℝ × ℝ => (q.2, q.1)) := by fun_prop
  have hcq := (continuous_volterra_inner hsw a).comp hflip
  have hc₂ : Continuous (fun q : ℝ × ℝ => ∫ x in a..q.1, h (x, q.2)) := hcq
  let T : ℝ →L[ℝ] (ℝ →L[ℝ] ℝ) := ContinuousLinearMap.toSpanSingletonCLE.toContinuousLinearMap
  have hstrict := hasStrictFDerivAt_uncurry_coprod (𝕜 := ℝ) (u := p)
    (f := fun u v => volterra a h (u, v))
    (f₁ := fun u v => ContinuousLinearMap.toSpanSingleton ℝ (∫ y in a..v, h (u, y)))
    (f₂ := fun u v => ContinuousLinearMap.toSpanSingleton ℝ (∫ x in a..u, h (x, v)))
    (Eventually.of_forall fun q => (hasDerivAt_volterra_fst hh a q.1 q.2).hasFDerivAt)
    (Eventually.of_forall fun q => (hasDerivAt_volterra_snd hh a q.1 q.2).hasFDerivAt)
    ((T.continuous.comp hc₁).continuousAt) ((T.continuous.comp hc₂).continuousAt)
  have hfd : HasFDerivAt (volterra a h) _ p := hstrict.hasFDerivAt
  refine hfd.congr_fderiv ?_
  ext <;> simp [Function.HasUncurry.uncurry]

theorem continuous_volterra {h : ℝ × ℝ → ℝ} (hh : Continuous h) (a : ℝ) :
    Continuous (volterra a h) :=
  continuous_iff_continuousAt.2 fun p => (hasFDerivAt_volterra hh a p).continuousAt

theorem contDiff_volterra_succ {h : ℝ × ℝ → ℝ} {k : ℕ} (hh : ContDiff ℝ k h) (a : ℝ) :
    ContDiff ℝ (k + 1) (volterra a h) := by
  rw [contDiff_succ_iff_hasFDerivAt]
  refine ⟨_, ?_, hasFDerivAt_volterra hh.continuous a⟩
  have h1 : ContDiff ℝ k (fun p : ℝ × ℝ => ∫ y in a..p.2, h (p.1, y)) :=
    contDiff_volterra_inner (n := (k : ℕ∞)) hh a
  have h2 : ContDiff ℝ k (fun p : ℝ × ℝ => ∫ x in a..p.1, h (x, p.2)) :=
    contDiff_volterra_inner_fst (n := (k : ℕ∞)) hh a
  exact (h1.smul contDiff_const).add (h2.smul contDiff_const)

theorem abs_volterra_le {h : ℝ × ℝ → ℝ} (hh : Continuous h) {a B C : ℝ} (hC : 0 ≤ C) (n : ℕ)
    (hbound : ∀ x y : ℝ, |x - a| ≤ B → |y - a| ≤ B → |h (x, y)| ≤ C * |x - a| ^ n)
    {p : ℝ × ℝ} (hp₁ : |p.1 - a| ≤ B) (hp₂ : |p.2 - a| ≤ B) :
    |volterra a h p| ≤ C * B * |p.1 - a| ^ (n + 1) / (n + 1) := by
  have hinner : ∀ x : ℝ, |x - a| ≤ B → |∫ y in a..p.2, h (x, y)| ≤ C * |x - a| ^ n * B := by
    intro x hx
    have h1 : ‖∫ y in a..p.2, h (x, y)‖ ≤ C * |x - a| ^ n * |p.2 - a| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun y hy => ?_
      exact hbound x y hx ((abs_sub_left_of_mem_uIcc (uIoc_subset_uIcc hy)).trans hp₂)
    exact h1.trans (mul_le_mul_of_nonneg_left hp₂ (by positivity))
  have hs := intervalIntegral.smul_integral_comp_add_mul (a := (0 : ℝ)) (b := 1)
    (fun x => ∫ y in a..p.2, h (x, y)) (p.1 - a) a
  have hscale : volterra a h p =
      (p.1 - a) * ∫ s in (0 : ℝ)..1, ∫ y in a..p.2, h (a + (p.1 - a) * s, y) := by
    rw [smul_eq_mul] at hs
    rw [hs]
    unfold volterra
    congr 1 <;> ring
  have hB : 0 ≤ B := (abs_nonneg _).trans hp₁
  have hint : ‖∫ s in (0 : ℝ)..1, ∫ y in a..p.2, h (a + (p.1 - a) * s, y)‖ ≤
      ∫ s in (0 : ℝ)..1, C * |p.1 - a| ^ n * B * s ^ n := by
    refine intervalIntegral.norm_integral_le_of_norm_le zero_le_one ?_
      ((by fun_prop : Continuous fun s : ℝ => C * |p.1 - a| ^ n * B * s ^ n).intervalIntegrable _ _)
    refine Eventually.of_forall fun s hsm => ?_
    have hs0 : 0 ≤ s := hsm.1.le
    have heq : |a + (p.1 - a) * s - a| = |p.1 - a| * s := by
      rw [add_sub_cancel_left, abs_mul, abs_of_nonneg hs0]
    have hle : |a + (p.1 - a) * s - a| ≤ B := by
      rw [heq]
      exact (mul_le_of_le_one_right (abs_nonneg _) hsm.2).trans hp₁
    refine (hinner _ hle).trans (le_of_eq ?_)
    rw [heq, mul_pow]
    ring
  rw [intervalIntegral.integral_const_mul, integral_pow] at hint
  rw [hscale, abs_mul]
  calc |p.1 - a| * |∫ s in (0 : ℝ)..1, ∫ y in a..p.2, h (a + (p.1 - a) * s, y)|
      ≤ |p.1 - a| * (C * |p.1 - a| ^ n * B * ((1 ^ (n + 1) - 0 ^ (n + 1)) / ((n : ℝ) + 1))) :=
        mul_le_mul_of_nonneg_left hint (abs_nonneg _)
    _ = C * B * |p.1 - a| ^ (n + 1) / (n + 1) := by
        rw [one_pow, zero_pow (Nat.succ_ne_zero n)]
        ring

theorem hasSum_volterra {F : ℕ → ℝ × ℝ → ℝ} {f : ℝ × ℝ → ℝ} {u : ℕ → ℝ} {a B : ℝ}
    (hF : ∀ n, Continuous (F n)) (hu : Summable u)
    (hbound : ∀ n (x y : ℝ), |x - a| ≤ B → |y - a| ≤ B → |F n (x, y)| ≤ u n)
    (hsum : ∀ x y : ℝ, |x - a| ≤ B → |y - a| ≤ B → HasSum (fun n => F n (x, y)) (f (x, y)))
    {p : ℝ × ℝ} (hp₁ : |p.1 - a| ≤ B) (hp₂ : |p.2 - a| ≤ B) :
    HasSum (fun n => volterra a (F n) p) (volterra a f p) := by
  have hy : ∀ y ∈ Ι a p.2, |y - a| ≤ B := fun y hy =>
    (abs_sub_left_of_mem_uIcc (uIoc_subset_uIcc hy)).trans hp₂
  have hx : ∀ x ∈ Ι a p.1, |x - a| ≤ B := fun x hx =>
    (abs_sub_left_of_mem_uIcc (uIoc_subset_uIcc hx)).trans hp₁
  have hinner : ∀ x : ℝ, |x - a| ≤ B →
      HasSum (fun n => ∫ y in a..p.2, F n (x, y)) (∫ y in a..p.2, f (x, y)) := by
    intro x hxB
    refine intervalIntegral.hasSum_integral_of_dominated_convergence (fun n _ => u n)
      (fun n => ((hF n).comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
      (fun n => Eventually.of_forall fun y hym => hbound n x y hxB (hy y hym))
      (Eventually.of_forall fun _ _ => hu) intervalIntegrable_const
      (Eventually.of_forall fun y hym => hsum x y hxB (hy y hym))
  have hpx : Continuous (fun x : ℝ => (x, p.2)) := by fun_prop
  have hcont : ∀ n, Continuous (fun x : ℝ => ∫ y in a..p.2, F n (x, y)) := fun n => by
    have hcn := (continuous_volterra_inner (hF n) a).comp hpx
    exact hcn
  unfold volterra
  refine intervalIntegral.hasSum_integral_of_dominated_convergence
    (fun n _ => u n * |p.2 - a|)
    (fun n => (hcont n).aestronglyMeasurable)
    (fun n => Eventually.of_forall fun x hxm =>
      intervalIntegral.norm_integral_le_of_norm_le_const fun y hym =>
        hbound n x y (hx x hxm) (hy y hym))
    (Eventually.of_forall fun _ _ => hu.mul_right _) intervalIntegrable_const
    (Eventually.of_forall fun x hxm => hinner x (hx x hxm))

def picardSource (a : ℝ) (g W : ℝ × ℝ → ℝ) : ℕ → ℝ × ℝ → ℝ
  | 0 => fun q => g q / 4
  | n + 1 => fun q => -(W q / 4) * volterra a (picardSource a g W n) q

theorem continuous_picardSource {g W : ℝ × ℝ → ℝ} (hg : Continuous g) (hW : Continuous W)
    (a : ℝ) : ∀ n, Continuous (picardSource a g W n)
  | 0 => hg.div_const 4
  | n + 1 => (hW.div_const 4).neg.mul (continuous_volterra (continuous_picardSource hg hW a n) a)

theorem exists_bound_on_box {g : ℝ × ℝ → ℝ} (hg : Continuous g) (a B : ℝ) :
    ∃ G : ℝ, 0 ≤ G ∧ ∀ x y : ℝ, |x - a| ≤ B → |y - a| ≤ B → |g (x, y)| ≤ G := by
  obtain ⟨G, hG⟩ := (isCompact_Icc.prod isCompact_Icc :
    IsCompact (Icc (a - B) (a + B) ×ˢ Icc (a - B) (a + B))).exists_bound_of_continuousOn
      hg.continuousOn
  refine ⟨max G 0, le_max_right _ _, fun x y hx hy => ?_⟩
  have hx' := abs_le.1 hx
  have hy' := abs_le.1 hy
  exact (hG (x, y) ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩).trans (le_max_left _ _)

theorem abs_picardSource_le {g W : ℝ × ℝ → ℝ} (hg : Continuous g) (hW : Continuous W)
    {a B G M : ℝ} (hB : 0 ≤ B) (hG0 : 0 ≤ G) (hM0 : 0 ≤ M)
    (hG : ∀ x y : ℝ, |x - a| ≤ B → |y - a| ≤ B → |g (x, y)| ≤ G)
    (hM : ∀ x y : ℝ, |x - a| ≤ B → |y - a| ≤ B → |W (x, y)| ≤ M) (n : ℕ) :
    ∀ x y : ℝ, |x - a| ≤ B → |y - a| ≤ B →
      |picardSource a g W n (x, y)| ≤ G * (M * B) ^ n / n.factorial * |x - a| ^ n := by
  induction n with
  | zero =>
    intro x y hx hy
    simp only [picardSource, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, mul_one]
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    have := hG x y hx hy
    linarith [abs_nonneg (g (x, y))]
  | succ n ih =>
    intro x y hx hy
    have hv := abs_volterra_le (continuous_picardSource hg hW a n)
      (by positivity : 0 ≤ G * (M * B) ^ n / n.factorial) n ih (p := (x, y)) hx hy
    have hW4 : |-(W (x, y) / 4)| ≤ M := by
      rw [abs_neg, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
      have := hM x y hx hy
      linarith [abs_nonneg (W (x, y))]
    simp only [picardSource]
    rw [abs_mul]
    refine (mul_le_mul hW4 hv (abs_nonneg _) hM0).trans (le_of_eq ?_)
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
    have h1 : (n.factorial : ℝ) ≠ 0 := by positivity
    have h2 : (n : ℝ) + 1 ≠ 0 := by positivity
    field_simp
    ring

theorem exists_picardSource_majorant {g W : ℝ × ℝ → ℝ} (hg : Continuous g) (hW : Continuous W)
    (a : ℝ) {B : ℝ} (hB : 0 ≤ B) :
    ∃ u : ℕ → ℝ, Summable u ∧ ∀ n (x y : ℝ), |x - a| ≤ B → |y - a| ≤ B →
      |picardSource a g W n (x, y)| ≤ u n := by
  obtain ⟨G, hG0, hG⟩ := exists_bound_on_box hg a B
  obtain ⟨M, hM0, hM⟩ := exists_bound_on_box hW a B
  refine ⟨fun n => G * ((M * B * B) ^ n / n.factorial),
    (Real.summable_pow_div_factorial (M * B * B)).mul_left G, fun n x y hx hy => ?_⟩
  refine (abs_picardSource_le hg hW hB hG0 hM0 hG hM n x y hx hy).trans ?_
  calc G * (M * B) ^ n / n.factorial * |x - a| ^ n
      ≤ G * (M * B) ^ n / n.factorial * B ^ n :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hx n) (by positivity)
    _ = G * ((M * B * B) ^ n / n.factorial) := by rw [mul_pow (M * B) B n]; ring

def picardSum (a : ℝ) (g W : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ := ∑' n, picardSource a g W n q

theorem hasSum_picardSource {g W : ℝ × ℝ → ℝ} (hg : Continuous g) (hW : Continuous W)
    (a : ℝ) (q : ℝ × ℝ) : HasSum (fun n => picardSource a g W n q) (picardSum a g W q) := by
  obtain ⟨u, hu, hub⟩ := exists_picardSource_majorant hg hW a
    (B := max |q.1 - a| |q.2 - a|) (le_max_of_le_left (abs_nonneg _))
  exact (Summable.of_norm_bounded hu fun n =>
    hub n q.1 q.2 (le_max_left _ _) (le_max_right _ _)).hasSum

theorem continuous_picardSum {g W : ℝ × ℝ → ℝ} (hg : Continuous g) (hW : Continuous W)
    (a : ℝ) : Continuous (picardSum a g W) := by
  rw [continuous_iff_continuousAt]
  intro p
  let B : ℝ := max |p.1 - a| |p.2 - a| + 1
  have hB : 0 ≤ B := by positivity
  obtain ⟨u, hu, hub⟩ := exists_picardSource_majorant hg hW a hB
  let U : Set (ℝ × ℝ) := {q | |q.1 - a| < B ∧ |q.2 - a| < B}
  have hU : IsOpen U :=
    (isOpen_lt ((continuous_fst.sub continuous_const).abs) continuous_const).inter
      (isOpen_lt ((continuous_snd.sub continuous_const).abs) continuous_const)
  have hp : p ∈ U := ⟨lt_of_le_of_lt (le_max_left _ _) (lt_add_one _),
    lt_of_le_of_lt (le_max_right _ _) (lt_add_one _)⟩
  have hon : ContinuousOn (picardSum a g W) U :=
    continuousOn_tsum (fun n => (continuous_picardSource hg hW a n).continuousOn) hu
      fun n q hq => hub n q.1 q.2 hq.1.le hq.2.le
  exact hon.continuousAt (hU.mem_nhds hp)

theorem picardSum_eq {g W : ℝ × ℝ → ℝ} (hg : Continuous g) (hW : Continuous W)
    (a : ℝ) (q : ℝ × ℝ) :
    picardSum a g W q = (g q - W q * volterra a (picardSum a g W) q) / 4 := by
  have hB : 0 ≤ max |q.1 - a| |q.2 - a| := le_max_of_le_left (abs_nonneg _)
  obtain ⟨u, hu, hub⟩ := exists_picardSource_majorant hg hW a hB
  have hvol := hasSum_volterra (continuous_picardSource hg hW a) hu hub
    (fun x y _ _ => hasSum_picardSource hg hW a (x, y)) (p := q) (le_max_left _ _)
    (le_max_right _ _)
  have hshift := hvol.mul_left (-(W q / 4))
  have hfull : HasSum (fun n => picardSource a g W n q)
      (-(W q / 4) * volterra a (picardSum a g W) q +
        ∑ i ∈ Finset.range 1, picardSource a g W i q) :=
    (hasSum_nat_add_iff 1).1 hshift
  have huniq := (hasSum_picardSource hg hW a q).unique hfull
  rw [Finset.sum_range_one] at huniq
  rw [huniq]
  change -(W q / 4) * volterra a (picardSum a g W) q + g q / 4 = _
  ring

theorem contDiff_picardSum {g W : ℝ × ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (hW : ContDiff ℝ ∞ W)
    (a : ℝ) : ContDiff ℝ ∞ (picardSum a g W) := by
  rw [contDiff_infty]
  intro n
  induction n with
  | zero => exact contDiff_zero.2 (continuous_picardSum hg.continuous hW.continuous a)
  | succ k ih =>
    have hv : ContDiff ℝ ((k + 1 : ℕ) : WithTop ℕ∞) (volterra a (picardSum a g W)) := by
      have := contDiff_volterra_succ ih a
      exact_mod_cast this
    have hg' : ContDiff ℝ ((k + 1 : ℕ) : WithTop ℕ∞) g := contDiff_infty.1 hg (k + 1)
    have hW' : ContDiff ℝ ((k + 1 : ℕ) : WithTop ℕ∞) W := contDiff_infty.1 hW (k + 1)
    have heq : picardSum a g W =
        fun q => (g q - W q * volterra a (picardSum a g W) q) / 4 :=
      funext (picardSum_eq hg.continuous hW.continuous a)
    rw [heq]
    exact (hg'.sub (hW'.mul hv)).div_const 4

theorem contDiff_volterra {h : ℝ × ℝ → ℝ} (hh : ContDiff ℝ ∞ h) (a : ℝ) :
    ContDiff ℝ ∞ (volterra a h) := by
  rw [contDiff_infty]
  intro n
  exact (contDiff_volterra_succ (contDiff_infty.1 hh n) a).of_le (by exact_mod_cast Nat.le_succ n)

theorem volterra_eq_zero_of_past {g f : ℝ × ℝ → ℝ} {a : ℝ}
    (hga : ∀ q : ℝ × ℝ, q.1 ≤ a ∨ q.2 ≤ a → g q = 0)
    (hf : ∀ p : ℝ × ℝ, (∀ q : ℝ × ℝ, q.1 ≤ p.1 → q.2 ≤ p.2 → g q = 0) → f p = 0)
    {p : ℝ × ℝ} (hp : ∀ q : ℝ × ℝ, q.1 ≤ p.1 → q.2 ≤ p.2 → g q = 0) :
    volterra a f p = 0 := by
  have hzero : ∀ x ∈ [[a, p.1]], ∀ y ∈ [[a, p.2]], f (x, y) = 0 := by
    intro x hx y hy
    refine hf (x, y) fun q hq₁ hq₂ => ?_
    rcases le_total p.1 a with h1 | h1
    · rw [uIcc_of_ge h1] at hx
      exact hga q (Or.inl (hq₁.trans hx.2))
    rcases le_total p.2 a with h2 | h2
    · rw [uIcc_of_ge h2] at hy
      exact hga q (Or.inr (hq₂.trans hy.2))
    rw [uIcc_of_le h1] at hx
    rw [uIcc_of_le h2] at hy
    exact hp q (hq₁.trans hx.2) (hq₂.trans hy.2)
  unfold volterra
  have h1 : ∀ x ∈ [[a, p.1]], ∫ y in a..p.2, f (x, y) = 0 := fun x hx => by
    rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) (fun y hy => hzero x hx y hy)]
    exact intervalIntegral.integral_zero
  rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) (fun x hx => h1 x hx)]
  exact intervalIntegral.integral_zero

theorem picardSource_eq_zero_of_past {g W : ℝ × ℝ → ℝ} {a : ℝ}
    (hga : ∀ q : ℝ × ℝ, q.1 ≤ a ∨ q.2 ≤ a → g q = 0) (n : ℕ) :
    ∀ p : ℝ × ℝ, (∀ q : ℝ × ℝ, q.1 ≤ p.1 → q.2 ≤ p.2 → g q = 0) →
      picardSource a g W n p = 0 := by
  induction n with
  | zero =>
    intro p hp
    simp only [picardSource, hp p le_rfl le_rfl, zero_div]
  | succ n ih =>
    intro p hp
    simp only [picardSource, volterra_eq_zero_of_past hga ih hp, mul_zero]

theorem picardSum_eq_zero_of_past {g W : ℝ × ℝ → ℝ} {a : ℝ}
    (hga : ∀ q : ℝ × ℝ, q.1 ≤ a ∨ q.2 ≤ a → g q = 0) (p : ℝ × ℝ)
    (hp : ∀ q : ℝ × ℝ, q.1 ≤ p.1 → q.2 ≤ p.2 → g q = 0) : picardSum a g W p = 0 := by
  simp only [picardSum, picardSource_eq_zero_of_past hga _ p hp, tsum_zero]

theorem volterra_picardSum_eq_zero_of_past {g W : ℝ × ℝ → ℝ} {a : ℝ}
    (hga : ∀ q : ℝ × ℝ, q.1 ≤ a ∨ q.2 ≤ a → g q = 0) {p : ℝ × ℝ}
    (hp : ∀ q : ℝ × ℝ, q.1 ≤ p.1 → q.2 ≤ p.2 → g q = 0) :
    volterra a (picardSum a g W) p = 0 :=
  volterra_eq_zero_of_past hga (picardSum_eq_zero_of_past hga) hp

end PhysProof.LCQFT.FreeScalar.Minkowski2
