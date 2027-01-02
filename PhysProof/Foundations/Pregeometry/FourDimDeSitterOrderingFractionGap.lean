import PhysProof.Foundations.Pregeometry.DeSitterFourDimDiamondActionLimit

/-! 4D de Sitter Ordering Fraction Gap — Exact ordering fraction on 4D flat-slice de Sitter diamonds, strict bound p2(r) > 1/10 + 4r/75, full-N U-statistic exponential tails, and finite-N flat-vs-dS4 decision bounds. -/

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped BigOperators ENNReal NNReal
open PhysProof.Pregeometry.BenincasaDowkerFourDimensional
open PhysProof.Pregeometry.DeSitterFourDimensional
open PhysProof.Pregeometry.DeSitterFourDimDiamondActionLimit
open PhysProof.MyrheimMeyer4DSprinkling

namespace PhysProof.Pregeometry.FourDimDeSitterOrderingFractionGap

def comparablePairProb4 (μ : Measure Event4) : ℝ :=
  (μ.prod μ).real {p : Event4 × Event4 | Precedes4 p.1 p.2 ∨ Precedes4 p.2 p.1}

def deSitter4DiamondParam (p q : Event4) : ℝ :=
  deSitter4DiamondInvariant p q / (1 + deSitter4DiamondInvariant p q)

def deSitter4DiamondLaw (H : ℝ) (p q : Event4) : Measure Event4 :=
  (deSitter4Measure H (openInterval p q))⁻¹ • (deSitter4Measure H).restrict (openInterval p q)

def deSitter4UprightLaw (H T : ℝ) : Measure Event4 :=
  deSitter4DiamondLaw H (deSitter4UprightPast H (T / 2)) (deSitter4UprightFuture H (T / 2))

def realDilog (r : ℝ) : ℝ :=
  ∑' n : ℕ, r ^ (n + 1) / ((n : ℝ) + 1) ^ 2

def deSitter4OrderingFraction (r : ℝ) : ℝ :=
  ((-Real.log (1 - r)) ^ 2 + (7 / 3 - 8 / r) * (-Real.log (1 - r)) +
    2 * realDilog r + 8 - r / 3) / (-Real.log (1 - r) - r) ^ 2

def deSitter4FlatMidpoint (r : ℝ) : ℝ :=
  (1 / 10 + deSitter4OrderingFraction r) / 2

def equalVolumeFlatLength (H T : ℝ) : ℝ :=
  ((24 / Real.pi) *
    deSitter4DiamondVolume H
      (deSitter4UprightPast H (T / 2)) (deSitter4UprightFuture H (T / 2))) ^ ((1 : ℝ) / 4)

private theorem ds4_ord_tendsto_integral_Ioo_left {f : ℝ → ℝ} {a : ℝ} (ha : 0 < a)
    (hint : IntegrableOn f (Ioo (0 : ℝ) a)) :
    Tendsto (fun ε : ℝ => ∫ r in ε..a, f r) (𝓝[>] 0) (𝓝 (∫ r in Ioo (0 : ℝ) a, f r)) := by
  have h1 : Tendsto (fun ε : ℝ => ∫ r in Ioo (0 : ℝ) a, (Ioc ε a).indicator f r) (𝓝[>] 0)
      (𝓝 (∫ r in Ioo (0 : ℝ) a, f r)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun r => ‖f r‖) ?_ ?_ hint.norm ?_
    · exact Eventually.of_forall fun ε => hint.aestronglyMeasurable.indicator measurableSet_Ioc
    · exact Eventually.of_forall fun ε => Eventually.of_forall fun r =>
        norm_indicator_le_norm_self f r
    · refine (ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall fun r hr => ?_)
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT hr.1] with ε hε
      rw [indicator_of_mem (show r ∈ Ioc ε a from ⟨hε.2, hr.2.le⟩)]
  refine h1.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT ha] with ε hε
  rw [intervalIntegral.integral_of_le hε.2.le, setIntegral_indicator measurableSet_Ioc]
  have heq : Ioo (0 : ℝ) a ∩ Ioc ε a = Ioo ε a := by
    ext r
    simp only [mem_inter_iff, mem_Ioo, mem_Ioc]
    constructor
    · rintro ⟨⟨_, h2⟩, h3, _⟩; exact ⟨h3, h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨⟨hε.1.trans h1, h2⟩, h1, h2.le⟩
  rw [heq, integral_Ioc_eq_integral_Ioo]

private theorem ds4_ord_realDilog_hasDerivAt {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) :
    HasDerivAt realDilog (-Real.log (1 - u) / u) u := by
  let c : ℝ := (u + 1) / 2
  have hc0 : 0 < c := by dsimp only [c]; linarith
  have hc1 : c < 1 := by dsimp only [c]; linarith
  have huc : u < c := by dsimp only [c]; linarith
  have hu_summ : Summable (fun n : ℕ => c ^ n) := summable_geometric_of_lt_one hc0.le hc1
  have hder : HasDerivAt (fun x : ℝ => ∑' n : ℕ, x ^ (n + 1) / ((n : ℝ) + 1) ^ 2)
      (∑' n : ℕ, u ^ n / ((n : ℝ) + 1)) u := by
    refine hasDerivAt_tsum_of_isPreconnected
      (g := fun (n : ℕ) (x : ℝ) => x ^ (n + 1) / ((n : ℝ) + 1) ^ 2)
      (g' := fun (n : ℕ) (y : ℝ) => y ^ n / ((n : ℝ) + 1))
      (t := Ioo (-c) c) (y₀ := (0 : ℝ))
      hu_summ isOpen_Ioo isPreconnected_Ioo
      (fun n y _ => ?_) (fun n y hy => ?_) (show (0 : ℝ) ∈ Ioo (-c) c from ⟨by linarith, hc0⟩)
      ?_ (show u ∈ Ioo (-c) c from ⟨by linarith, huc⟩)
    · have h1 := (hasDerivAt_pow (n + 1) y).div_const (((n : ℝ) + 1) ^ 2)
      refine h1.congr_deriv ?_
      have hn : ((n : ℝ) + 1) ≠ 0 := by positivity
      simp only [Nat.cast_add, Nat.cast_one, add_tsub_cancel_right]
      field_simp [hn]
    · rw [Real.norm_eq_abs, abs_div, abs_pow, abs_of_pos (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
      have hyc : |y| ≤ c := (abs_lt.mpr hy).le
      have h1 : |y| ^ n ≤ c ^ n := pow_le_pow_left₀ (abs_nonneg y) hyc n
      have h2 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      exact (div_le_self (pow_nonneg (abs_nonneg y) n) h2).trans h1
    · have h0 : (fun n : ℕ => (0 : ℝ) ^ (n + 1) / ((n : ℝ) + 1) ^ 2) = fun _ => 0 := by
        funext n; rw [zero_pow (Nat.succ_ne_zero n), zero_div]
      rw [h0]
      exact summable_zero
  have hlog := Real.hasSum_pow_div_log_of_abs_lt_one
    (abs_lt.mpr ⟨by linarith, hu1⟩ : |u| < 1)
  have hdiv := hlog.div_const u
  have hterm : (fun n : ℕ => u ^ (n + 1) / ((n : ℝ) + 1) / u) =
      fun n : ℕ => u ^ n / ((n : ℝ) + 1) := by
    funext n
    rw [pow_succ]
    field_simp [hu0.ne']
  rw [hterm] at hdiv
  exact hder.congr_deriv hdiv.tsum_eq

private theorem ds4_ord_realDilog_tendsto_zero :
    Tendsto realDilog (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hlo : ∀ᶠ u in 𝓝[>] (0 : ℝ), (0 : ℝ) ≤ realDilog u := by
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num)] with u hu
    unfold realDilog
    exact tsum_nonneg fun n => div_nonneg (pow_nonneg hu.1.le _) (sq_nonneg _)
  have hhi : ∀ᶠ u in 𝓝[>] (0 : ℝ), realDilog u ≤ u / (1 - u) := by
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num)] with u hu
    have hu1 : u < 1 := by linarith [hu.2]
    have hgeom : Summable (fun n : ℕ => u ^ (n + 1)) := by
      simpa only [pow_succ'] using (summable_geometric_of_lt_one hu.1.le hu1).mul_left u
    have hd_sum : Summable (fun n : ℕ => u ^ (n + 1) / ((n : ℝ) + 1) ^ 2) := by
      refine Summable.of_nonneg_of_le (fun n => div_nonneg (pow_nonneg hu.1.le _) (sq_nonneg _))
        (fun n => ?_) hgeom
      have hge1 : (1 : ℝ) ≤ ((n : ℝ) + 1) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) n]
      exact div_le_self (pow_nonneg hu.1.le _) hge1
    calc realDilog u
        ≤ ∑' n : ℕ, u ^ (n + 1) :=
          hd_sum.tsum_le_tsum (fun n => div_le_self (pow_nonneg hu.1.le _)
            (by nlinarith [Nat.cast_nonneg (α := ℝ) n])) hgeom
      _ = u * ∑' n : ℕ, u ^ n := by
          simp_rw [pow_succ']
          exact tsum_mul_left
      _ = u / (1 - u) := by
          rw [tsum_geometric_of_lt_one hu.1.le hu1, div_eq_mul_inv]
  have hlim : Tendsto (fun u : ℝ => u / (1 - u)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hc : ContinuousAt (fun u : ℝ => u / (1 - u)) 0 :=
      continuousAt_id.div (continuousAt_const.sub continuousAt_id)
        (show (1 : ℝ) - 0 ≠ 0 by norm_num)
    simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim hlo hhi

private theorem ds4_ord_g_core_nonneg {p q : ℝ} (hp0 : 0 < p) (hpq : p ≤ q) :
    0 ≤ q - p ^ 2 / q + 2 * p * Real.log (p / q) := by
  have hq0 : 0 < q := hp0.trans_le hpq
  let x : ℝ := q / p
  have hx1 : 1 ≤ x := (one_le_div hp0).mpr hpq
  have hmono : ∀ t ∈ Icc (1 : ℝ) x, HasDerivAt (fun u : ℝ => u - u⁻¹ - 2 * Real.log u)
      ((1 - t⁻¹) ^ 2) t := by
    intro t ht
    have ht0 : 0 < t := zero_lt_one.trans_le ht.1
    have hd := ((hasDerivAt_id t).sub (hasDerivAt_inv ht0.ne')).sub
      ((Real.hasDerivAt_log ht0.ne').const_mul 2)
    refine hd.congr_deriv ?_
    field_simp [ht0.ne']
    ring
  have hnonneg_x : 0 ≤ x - x⁻¹ - 2 * Real.log x := by
    have hm := monotoneOn_of_deriv_nonneg (f := fun u : ℝ => u - u⁻¹ - 2 * Real.log u)
      (convex_Icc 1 x)
      ((continuousOn_id.sub (continuousOn_inv₀.mono fun t (ht : t ∈ Icc (1 : ℝ) x) =>
        (zero_lt_one.trans_le ht.1).ne')).sub
        (continuousOn_const.mul (Real.continuousOn_log.mono fun t (ht : t ∈ Icc (1 : ℝ) x) =>
          (zero_lt_one.trans_le ht.1).ne')))
      (fun t ht => (hmono t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      (fun t ht => by
        rw [(hmono t (interior_subset ht)).deriv]
        exact sq_nonneg _)
    have h0 := hm ⟨le_rfl, hx1⟩ ⟨hx1, le_rfl⟩ hx1
    simpa only [inv_one, sub_self, Real.log_one, mul_zero, sub_zero] using h0
  have hfac : q - p ^ 2 / q + 2 * p * Real.log (p / q) = p * (x - x⁻¹ - 2 * Real.log x) := by
    have hinv : p / q = x⁻¹ := by simp only [x, inv_div]
    rw [hinv, Real.log_inv]
    simp only [x]
    field_simp [hp0.ne', hq0.ne']
    ring
  rw [hfac]
  exact mul_nonneg hp0.le hnonneg_x

private def ds4OrdKernel (q u : ℝ) : ℝ :=
  4 * Real.pi / (1 - u) ^ 4 * (q - u ^ 2 / q + 2 * u * Real.log (u / q))

private def ds4Ord1DIntegrand (r u : ℝ) : ℝ :=
  (1 / (1 - u) ^ 4 * (r - u ^ 2 / r + 2 * u * Real.log (u / r))) * (-Real.log (1 - u) - u)

private theorem ds4_ord_g_tilde_bounds {p q : ℝ} (hp0 : 0 < p) (hpq : p < q) (hq1 : q < 1) :
    0 ≤ ds4OrdKernel q p ∧ ds4OrdKernel q p ≤ 4 * Real.pi * q / (1 - q) ^ 4 := by
  unfold ds4OrdKernel
  have hq0 : 0 < q := hp0.trans hpq
  have h1q : 0 < 1 - q := by linarith
  have hcore_nn := ds4_ord_g_core_nonneg hp0 hpq.le
  have hlog_neg : Real.log (p / q) ≤ 0 :=
    Real.log_nonpos (div_pos hp0 hq0).le ((div_le_one hq0).mpr hpq.le)
  have hcore_le : q - p ^ 2 / q + 2 * p * Real.log (p / q) ≤ q := by
    have h1 : 0 ≤ p ^ 2 / q := by positivity
    nlinarith
  have hpow_le : (1 - q) ^ 4 ≤ (1 - p) ^ 4 := pow_le_pow_left₀ h1q.le (by linarith) 4
  have hfac_le : 4 * Real.pi / (1 - p) ^ 4 ≤ 4 * Real.pi / (1 - q) ^ 4 :=
    div_le_div_of_nonneg_left (by positivity) (pow_pos h1q 4) hpow_le
  refine ⟨mul_nonneg (by positivity) hcore_nn, ?_⟩
  calc 4 * Real.pi / (1 - p) ^ 4 * (q - p ^ 2 / q + 2 * p * Real.log (p / q))
      ≤ 4 * Real.pi / (1 - q) ^ 4 * q :=
        mul_le_mul hfac_le hcore_le hcore_nn (by positivity)
    _ = 4 * Real.pi * q / (1 - q) ^ 4 := by ring

private theorem ds4_ord_1d_integral {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    6 * ∫ u in Ioo (0 : ℝ) r, ds4Ord1DIntegrand r u =
      (-Real.log (1 - r)) ^ 2 + (7 / 3 - 8 / r) * (-Real.log (1 - r)) +
        2 * realDilog r + 8 - r / 3 := by
  unfold ds4Ord1DIntegrand
  let g : ℝ → ℝ := fun u => 1 / (1 - u) ^ 4 * (r - u ^ 2 / r + 2 * u * Real.log (u / r))
  let v : ℝ → ℝ := fun u => -Real.log (1 - u) - u
  let G : ℝ → ℝ := fun u =>
    1 / 3 * (u ^ 2 * (3 - u) / (1 - u) ^ 3 * Real.log (u / r) +
      (r - r⁻¹) / (1 - u) ^ 3 + (3 * r⁻¹ - 1) / (1 - u) ^ 2 +
      (1 - 3 * r⁻¹) / (1 - u) - Real.log (1 - u) - (r - r⁻¹))
  let P1 : ℝ → ℝ := fun u =>
    -Real.log (1 - u) + 2 / (3 * (1 - u) ^ 3) - 5 / (2 * (1 - u) ^ 2) +
      3 / (1 - u) - u - 7 / 6
  let Q1 : ℝ → ℝ := fun u =>
    1 / (3 * (1 - u) ^ 2) - 11 / (6 * (1 - u)) - 7 / 6 * Real.log (1 - u) - u
  let R1 : ℝ → ℝ := fun u =>
    (r - r⁻¹) / (3 * (1 - u) ^ 3) + (-r + 4 * r⁻¹ - 1) / (2 * (1 - u) ^ 2) +
      (2 - 6 * r⁻¹) / (1 - u) - (-r + 4 * r⁻¹ - 1) * Real.log (1 - u) +
      (r - r⁻¹) * u + 1 / 2 * (Real.log (1 - u)) ^ 2 - (1 - u) * Real.log (1 - u) - u
  let F : ℝ → ℝ := fun u =>
    6 * G u * v u - 2 * (P1 u * Real.log (u / r) - realDilog u - Q1 u + R1 u)
  have h1r : 0 < 1 - r := sub_pos.mpr hr1
  have hv_bd : ∀ u ∈ Ioo (0 : ℝ) r, 0 ≤ v u ∧ v u ≤ v r := by
    intro u hu
    have h1u : 0 < 1 - u := by linarith [hu.2]
    have hlog_u : Real.log (1 - u) ≤ -u := by linarith [Real.log_le_sub_one_of_pos h1u]
    have hmono : MonotoneOn v (Icc (0 : ℝ) r) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 r) ?_ ?_ ?_
      · exact (Real.continuousOn_log.comp (continuousOn_const.sub continuousOn_id)
          fun t ht => (show 0 < 1 - t by linarith [ht.2]).ne').neg.sub continuousOn_id
      · intro t ht
        have h1t : 0 < 1 - t := by linarith [(interior_subset ht).2]
        have hd : HasDerivAt v (t / (1 - t)) t := by
          have hsub : HasDerivAt (fun x : ℝ => 1 - x) (-1) t := by
            simpa using (hasDerivAt_id t).const_sub (1 : ℝ)
          exact ((hsub.log h1t.ne').neg.sub (hasDerivAt_id t)).congr_deriv
            (by field_simp [h1t.ne']; ring)
        exact hd.differentiableAt.differentiableWithinAt
      · intro t ht
        have ht0 : 0 ≤ t := (interior_subset ht).1
        have h1t : 0 < 1 - t := by linarith [(interior_subset ht).2]
        have hd : HasDerivAt v (t / (1 - t)) t := by
          have hsub : HasDerivAt (fun x : ℝ => 1 - x) (-1) t := by
            simpa using (hasDerivAt_id t).const_sub (1 : ℝ)
          exact ((hsub.log h1t.ne').neg.sub (hasDerivAt_id t)).congr_deriv
            (by field_simp [h1t.ne']; ring)
        rw [hd.deriv]
        exact div_nonneg ht0 h1t.le
    exact ⟨by dsimp only [v]; linarith, hmono ⟨hu.1.le, hu.2.le⟩ ⟨hr0.le, le_rfl⟩ hu.2.le⟩
  have hint : IntegrableOn (fun u => 6 * (g u * v u)) (Ioo (0 : ℝ) r) := by
    have hm : Measurable fun u : ℝ => 6 * (g u * v u) := by
      dsimp only [g, v]; fun_prop
    have hvr_nn : 0 ≤ v r := by
      have hlog_r : Real.log (1 - r) ≤ -r := by linarith [Real.log_le_sub_one_of_pos h1r]
      dsimp only [v]; linarith
    refine (integrableOn_const (hs := measure_Ioo_lt_top.ne)
      (C := 6 * (r / (1 - r) ^ 4 * v r))).mono' hm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    have hgb := ds4_ord_g_tilde_bounds hu.1 hu.2 hr1
    unfold ds4OrdKernel at hgb
    have hpi : 0 < 4 * Real.pi := by positivity
    have hgu_nn : 0 ≤ g u := by
      have h1 : 0 ≤ 4 * Real.pi * g u := by
        have hL : 4 * Real.pi / (1 - u) ^ 4 * (r - u ^ 2 / r + 2 * u * Real.log (u / r)) =
            4 * Real.pi * g u := by dsimp only [g]; ring
        linarith [hgb.1]
      nlinarith
    have hgu_le : g u ≤ r / (1 - r) ^ 4 := by
      have h1 : 4 * Real.pi * g u ≤ 4 * Real.pi * (r / (1 - r) ^ 4) := by
        have h2 := hgb.2
        have hL : 4 * Real.pi / (1 - u) ^ 4 * (r - u ^ 2 / r + 2 * u * Real.log (u / r)) =
            4 * Real.pi * g u := by dsimp only [g]; ring
        have hR : 4 * Real.pi * r / (1 - r) ^ 4 = 4 * Real.pi * (r / (1 - r) ^ 4) := by ring
        linarith
      nlinarith
    have hvu := hv_bd u hu
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by norm_num) (mul_nonneg hgu_nn hvu.1))]
    exact mul_le_mul_of_nonneg_left (mul_le_mul hgu_le hvu.2 hvu.1 (by positivity)) (by norm_num)
  have hlim1 := ds4_ord_tendsto_integral_Ioo_left hr0 hint
  rw [integral_const_mul] at hlim1
  have h10 : (1 : ℝ) - 0 ≠ 0 := by norm_num
  have hF0_lim : Tendsto F (𝓝[>] (0 : ℝ)) (𝓝 (r / 3 + 26 / (3 * r) - 6)) := by
    have hmul_log : Tendsto (fun u : ℝ => u * Real.log u) (𝓝[>] 0) (𝓝 0) := by
      simpa using (Real.continuous_mul_log.tendsto 0).mono_left nhdsWithin_le_nhds
    have hG0 : Tendsto G (𝓝[>] 0) (𝓝 0) := by
      have hlog0 : Tendsto (fun u : ℝ => u ^ 2 * (3 - u) / (1 - u) ^ 3 * Real.log (u / r))
          (𝓝[>] 0) (𝓝 0) := by
        have hrat : Tendsto (fun u : ℝ => u * (3 - u) / (1 - u) ^ 3) (𝓝[>] 0) (𝓝 0) := by
          have hc : ContinuousAt (fun u : ℝ => u * (3 - u) / (1 - u) ^ 3) 0 :=
            (continuousAt_id.mul (continuousAt_const.sub continuousAt_id)).div
              ((continuousAt_const.sub continuousAt_id).pow 3) (pow_ne_zero 3 h10)
          simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
        have hrat2 : Tendsto (fun u : ℝ => u ^ 2 * (3 - u) / (1 - u) ^ 3 * (-Real.log r))
            (𝓝[>] 0) (𝓝 0) := by
          have hc : ContinuousAt (fun u : ℝ => u ^ 2 * (3 - u) / (1 - u) ^ 3 * (-Real.log r)) 0 :=
            (((continuousAt_id.pow 2).mul (continuousAt_const.sub continuousAt_id)).div
              ((continuousAt_const.sub continuousAt_id).pow 3) (pow_ne_zero 3 h10)).mul
              continuousAt_const
          simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
        have hsum : Tendsto (fun u : ℝ =>
            u * (3 - u) / (1 - u) ^ 3 * (u * Real.log u) +
              u ^ 2 * (3 - u) / (1 - u) ^ 3 * (-Real.log r)) (𝓝[>] 0) (𝓝 0) := by
          simpa using (hrat.mul hmul_log).add hrat2
        refine hsum.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with u hu
        have hu0 : 0 < u := hu
        rw [Real.log_div hu0.ne' hr0.ne']
        ring
      have hrest : Tendsto (fun u : ℝ =>
          (r - r⁻¹) / (1 - u) ^ 3 + (3 * r⁻¹ - 1) / (1 - u) ^ 2 +
            (1 - 3 * r⁻¹) / (1 - u) - Real.log (1 - u) - (r - r⁻¹)) (𝓝[>] 0) (𝓝 0) := by
        have hc : ContinuousAt (fun u : ℝ =>
            (r - r⁻¹) / (1 - u) ^ 3 + (3 * r⁻¹ - 1) / (1 - u) ^ 2 +
              (1 - 3 * r⁻¹) / (1 - u) - Real.log (1 - u) - (r - r⁻¹)) 0 := by
          have h1 : ContinuousAt (fun u : ℝ => (r - r⁻¹) / (1 - u) ^ 3) 0 :=
            continuousAt_const.div ((continuousAt_const.sub continuousAt_id).pow 3)
              (pow_ne_zero 3 h10)
          have h2 : ContinuousAt (fun u : ℝ => (3 * r⁻¹ - 1) / (1 - u) ^ 2) 0 :=
            continuousAt_const.div ((continuousAt_const.sub continuousAt_id).pow 2)
              (pow_ne_zero 2 h10)
          have h3 : ContinuousAt (fun u : ℝ => (1 - 3 * r⁻¹) / (1 - u)) 0 :=
            continuousAt_const.div (continuousAt_const.sub continuousAt_id) h10
          have h4 : ContinuousAt (fun u : ℝ => Real.log (1 - u)) 0 :=
            (Real.continuousAt_log h10).comp (continuousAt_const.sub continuousAt_id)
          exact (((h1.add h2).add h3).sub h4).sub continuousAt_const
        have hval : (r - r⁻¹) / (1 - (0 : ℝ)) ^ 3 + (3 * r⁻¹ - 1) / (1 - 0) ^ 2 +
            (1 - 3 * r⁻¹) / (1 - 0) - Real.log (1 - 0) - (r - r⁻¹) = 0 := by
          norm_num; ring
        have ht := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
        rwa [hval] at ht
      have hall := (hlog0.add hrest).const_mul (1 / 3 : ℝ)
      simp only [add_zero, mul_zero] at hall
      refine hall.congr fun u => ?_
      dsimp only [G]; ring
    have hv0 : Tendsto v (𝓝[>] 0) (𝓝 0) := by
      have hc : ContinuousAt v 0 :=
        ((Real.continuousAt_log h10).comp (continuousAt_const.sub continuousAt_id)).neg.sub
          continuousAt_id
      simpa [v] using hc.tendsto.mono_left nhdsWithin_le_nhds
    have hP1_log : Tendsto (fun u : ℝ => P1 u * Real.log (u / r)) (𝓝[>] 0) (𝓝 0) := by
      have hP1_0 : P1 0 = 0 := by dsimp only [P1]; norm_num
      have hP1_der0 : HasDerivAt P1 0 0 := by
        have hsub : HasDerivAt (fun t : ℝ => 1 - t) (-1) 0 := by
          simpa using (hasDerivAt_id (0 : ℝ)).const_sub (1 : ℝ)
        have hd1 : HasDerivAt (fun t : ℝ => -Real.log (1 - t)) 1 0 := by
          have := (hsub.log h10).neg
          exact this.congr_deriv (by norm_num)
        have hd2 : HasDerivAt (fun t : ℝ => 2 / (3 * (1 - t) ^ 3)) 2 0 := by
          have := (hasDerivAt_const (0 : ℝ) (2 : ℝ)).div ((hsub.pow 3).const_mul 3) (by norm_num)
          exact this.congr_deriv (by norm_num)
        have hd3 : HasDerivAt (fun t : ℝ => 5 / (2 * (1 - t) ^ 2)) 5 0 := by
          have := (hasDerivAt_const (0 : ℝ) (5 : ℝ)).div ((hsub.pow 2).const_mul 2) (by norm_num)
          exact this.congr_deriv (by norm_num)
        have hd4 : HasDerivAt (fun t : ℝ => 3 / (1 - t)) 3 0 := by
          have := (hasDerivAt_const (0 : ℝ) (3 : ℝ)).div hsub h10
          exact this.congr_deriv (by norm_num)
        have hd := ((((hd1.add hd2).sub hd3).add hd4).sub (hasDerivAt_id 0)).sub
          (hasDerivAt_const 0 (7 / 6 : ℝ))
        exact hd.congr_deriv (by norm_num)
      have hslope : Tendsto (fun u : ℝ => P1 u / u) (𝓝[>] 0) (𝓝 0) := by
        have hs := hP1_der0.tendsto_slope_zero_right
        simpa only [zero_add, hP1_0, sub_zero, smul_eq_mul, inv_mul_eq_div] using hs
      have hP1_lim : Tendsto P1 (𝓝[>] 0) (𝓝 0) := by
        have := hP1_der0.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
        rwa [hP1_0] at this
      have hsum : Tendsto (fun u : ℝ => (P1 u / u) * (u * Real.log u) - P1 u * Real.log r)
          (𝓝[>] 0) (𝓝 0) := by
        simpa using (hslope.mul hmul_log).sub (hP1_lim.mul tendsto_const_nhds)
      refine hsum.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with u hu
      have hu0 : 0 < u := hu
      rw [Real.log_div hu0.ne' hr0.ne']
      field_simp [hu0.ne']
    have hQ1_0 : Tendsto Q1 (𝓝[>] 0) (𝓝 (-3 / 2 : ℝ)) := by
      have hc : ContinuousAt Q1 0 := by
        have h1 : ContinuousAt (fun u : ℝ => 1 / (3 * (1 - u) ^ 2)) 0 :=
          continuousAt_const.div (continuousAt_const.mul
            ((continuousAt_const.sub continuousAt_id).pow 2))
            (show (3 : ℝ) * (1 - 0) ^ 2 ≠ 0 by norm_num)
        have h2 : ContinuousAt (fun u : ℝ => 11 / (6 * (1 - u))) 0 :=
          continuousAt_const.div (continuousAt_const.mul (continuousAt_const.sub continuousAt_id))
            (show (6 : ℝ) * (1 - 0) ≠ 0 by norm_num)
        have h3 : ContinuousAt (fun u : ℝ => 7 / 6 * Real.log (1 - u)) 0 :=
          continuousAt_const.mul ((Real.continuousAt_log h10).comp
            (continuousAt_const.sub continuousAt_id))
        exact ((h1.sub h2).sub h3).sub continuousAt_id
      have hval : Q1 0 = -3 / 2 := by dsimp only [Q1]; norm_num
      have ht := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
      rwa [hval] at ht
    have hR1_0 : Tendsto R1 (𝓝[>] 0) (𝓝 ((-1 / 6) * r - 13 / (3 * r) + 3 / 2)) := by
      have hc : ContinuousAt R1 0 := by
        have h1 : ContinuousAt (fun u : ℝ => (r - r⁻¹) / (3 * (1 - u) ^ 3)) 0 :=
          continuousAt_const.div (continuousAt_const.mul
            ((continuousAt_const.sub continuousAt_id).pow 3))
            (show (3 : ℝ) * (1 - 0) ^ 3 ≠ 0 by norm_num)
        have h2 : ContinuousAt (fun u : ℝ => (-r + 4 * r⁻¹ - 1) / (2 * (1 - u) ^ 2)) 0 :=
          continuousAt_const.div (continuousAt_const.mul
            ((continuousAt_const.sub continuousAt_id).pow 2))
            (show (2 : ℝ) * (1 - 0) ^ 2 ≠ 0 by norm_num)
        have h3 : ContinuousAt (fun u : ℝ => (2 - 6 * r⁻¹) / (1 - u)) 0 :=
          continuousAt_const.div (continuousAt_const.sub continuousAt_id) h10
        have hlogc : ContinuousAt (fun u : ℝ => Real.log (1 - u)) 0 :=
          (Real.continuousAt_log h10).comp (continuousAt_const.sub continuousAt_id)
        have h4 : ContinuousAt (fun u : ℝ => (-r + 4 * r⁻¹ - 1) * Real.log (1 - u)) 0 :=
          continuousAt_const.mul hlogc
        have h5 : ContinuousAt (fun u : ℝ => (r - r⁻¹) * u) 0 :=
          continuousAt_const.mul continuousAt_id
        have h6 : ContinuousAt (fun u : ℝ => 1 / 2 * (Real.log (1 - u)) ^ 2) 0 :=
          continuousAt_const.mul (hlogc.pow 2)
        have h7 : ContinuousAt (fun u : ℝ => (1 - u) * Real.log (1 - u)) 0 :=
          (continuousAt_const.sub continuousAt_id).mul hlogc
        exact ((((((h1.add h2).add h3).sub h4).add h5).add h6).sub h7).sub continuousAt_id
      have hval : R1 0 = (-1 / 6) * r - 13 / (3 * r) + 3 / 2 := by
        dsimp only [R1]; norm_num; field_simp [hr0.ne']; ring
      have ht := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
      rwa [hval] at ht
    have hF_lim := (((hG0.const_mul 6).mul hv0).sub
      ((((hP1_log.sub ds4_ord_realDilog_tendsto_zero).sub hQ1_0).add hR1_0).const_mul 2))
    have hF_val : 6 * 0 * 0 - 2 * (0 - 0 - (-3 / 2) + ((-1 / 6) * r - 13 / (3 * r) + 3 / 2)) =
        r / 3 + 26 / (3 * r) - 6 := by
      field_simp [hr0.ne']; ring
    rwa [hF_val] at hF_lim
  have hFr_sub : F r - (r / 3 + 26 / (3 * r) - 6) =
      (-Real.log (1 - r)) ^ 2 + (7 / 3 - 8 / r) * (-Real.log (1 - r)) +
        2 * realDilog r + 8 - r / 3 := by
    dsimp only [F, G, v, P1, Q1, R1]
    rw [div_self hr0.ne', Real.log_one, mul_zero, zero_add, mul_zero, zero_sub]
    field_simp [hr0.ne', h1r.ne']
    ring
  have hlim2 : Tendsto (fun ε : ℝ => F r - F ε) (𝓝[>] 0)
      (𝓝 ((-Real.log (1 - r)) ^ 2 + (7 / 3 - 8 / r) * (-Real.log (1 - r)) +
        2 * realDilog r + 8 - r / 3)) := by
    rw [← hFr_sub]
    exact tendsto_const_nhds.sub hF0_lim
  have heq : (fun ε : ℝ => ∫ u in ε..r, 6 * (g u * v u)) =ᶠ[𝓝[>] 0] fun ε => F r - F ε := by
    filter_upwards [Ioo_mem_nhdsGT hr0] with ε hε
    have hder : ∀ u ∈ uIcc ε r, HasDerivAt F (6 * (g u * v u)) u := by
      intro u hu
      rw [uIcc_of_le hε.2.le] at hu
      have hu0 : 0 < u := hε.1.trans_le hu.1
      have h1u : 0 < 1 - u := by linarith [hu.2]
      have hsub : HasDerivAt (fun t : ℝ => 1 - t) (-1) u := by
        simpa using (hasDerivAt_id u).const_sub (1 : ℝ)
      have hden3 : HasDerivAt (fun t : ℝ => (1 - t) ^ 3) (-3 * (1 - u) ^ 2) u :=
        (hsub.pow 3).congr_deriv (by ring)
      have hden2 : HasDerivAt (fun t : ℝ => (1 - t) ^ 2) (-2 * (1 - u)) u :=
        (hsub.pow 2).congr_deriv (by ring)
      have hlog1u : HasDerivAt (fun t : ℝ => Real.log (1 - t)) (-1 / (1 - u)) u :=
        (hsub.log h1u.ne').congr_deriv (by ring)
      have hlogur : HasDerivAt (fun t : ℝ => Real.log (t / r)) (u⁻¹) u := by
        have hd := ((hasDerivAt_id u).div_const r).log (div_pos hu0 hr0).ne'
        exact hd.congr_deriv (by simp only [id_eq]; field_simp [hu0.ne', hr0.ne'])
      have hGv : HasDerivAt G (g u) u := by
        have hnum : HasDerivAt (fun t : ℝ => t ^ 2 * (3 - t)) (6 * u - 3 * u ^ 2) u := by
          have hd := (hasDerivAt_pow 2 u).mul ((hasDerivAt_const u (3 : ℝ)).sub (hasDerivAt_id u))
          exact hd.congr_deriv (by norm_num; ring)
        have hfrac : HasDerivAt (fun t : ℝ => t ^ 2 * (3 - t) / (1 - t) ^ 3)
            (6 * u / (1 - u) ^ 4) u :=
          (hnum.div hden3 (pow_ne_zero 3 h1u.ne')).congr_deriv (by field_simp [h1u.ne']; ring)
        have ht1 := hfrac.mul hlogur
        have ht2 : HasDerivAt (fun t : ℝ => (r - r⁻¹) / (1 - t) ^ 3)
            (3 * (r - r⁻¹) / (1 - u) ^ 4) u :=
          ((hasDerivAt_const u (r - r⁻¹)).div hden3 (pow_ne_zero 3 h1u.ne')).congr_deriv
            (by field_simp [h1u.ne']; ring)
        have ht3 : HasDerivAt (fun t : ℝ => (3 * r⁻¹ - 1) / (1 - t) ^ 2)
            (2 * (3 * r⁻¹ - 1) / (1 - u) ^ 3) u :=
          ((hasDerivAt_const u (3 * r⁻¹ - 1)).div hden2 (pow_ne_zero 2 h1u.ne')).congr_deriv
            (by field_simp [h1u.ne']; ring)
        have ht4 : HasDerivAt (fun t : ℝ => (1 - 3 * r⁻¹) / (1 - t))
            ((1 - 3 * r⁻¹) / (1 - u) ^ 2) u :=
          ((hasDerivAt_const u (1 - 3 * r⁻¹)).div hsub h1u.ne').congr_deriv
            (by field_simp [h1u.ne']; ring)
        have hall := (((((ht1.add ht2).add ht3).add ht4).sub hlog1u).sub
          (hasDerivAt_const u (r - r⁻¹))).const_mul (1 / 3 : ℝ)
        exact hall.congr_deriv (by dsimp only [g]; field_simp [hu0.ne', hr0.ne', h1u.ne']; ring)
      have hvv : HasDerivAt v (u / (1 - u)) u :=
        (hlog1u.neg.sub (hasDerivAt_id u)).congr_deriv (by field_simp [h1u.ne']; ring)
      have hP1v : HasDerivAt P1 (u ^ 3 * (3 - u) / (1 - u) ^ 4) u := by
        have ht2 : HasDerivAt (fun t : ℝ => 2 / (3 * (1 - t) ^ 3))
            (2 / (1 - u) ^ 4) u :=
          ((hasDerivAt_const u (2 : ℝ)).div (hden3.const_mul 3) (by positivity)).congr_deriv
            (by field_simp [h1u.ne']; ring)
        have ht3 : HasDerivAt (fun t : ℝ => 5 / (2 * (1 - t) ^ 2))
            (5 / (1 - u) ^ 3) u :=
          ((hasDerivAt_const u (5 : ℝ)).div (hden2.const_mul 2) (by positivity)).congr_deriv
            (by field_simp [h1u.ne']; ring)
        have ht4 : HasDerivAt (fun t : ℝ => 3 / (1 - t)) (3 / (1 - u) ^ 2) u :=
          ((hasDerivAt_const u (3 : ℝ)).div hsub h1u.ne').congr_deriv
            (by field_simp [h1u.ne']; ring)
        have hall := ((((hlog1u.neg.add ht2).sub ht3).add ht4).sub (hasDerivAt_id u)).sub
          (hasDerivAt_const u (7 / 6 : ℝ))
        exact hall.congr_deriv (by field_simp [h1u.ne']; ring)
      have hQ1v : HasDerivAt Q1
          (2 / (3 * (1 - u) ^ 3) - 11 / (6 * (1 - u) ^ 2) + 7 / (6 * (1 - u)) - 1) u := by
        have ht1 : HasDerivAt (fun t : ℝ => 1 / (3 * (1 - t) ^ 2))
            (2 / (3 * (1 - u) ^ 3)) u :=
          ((hasDerivAt_const u (1 : ℝ)).div (hden2.const_mul 3) (by positivity)).congr_deriv
            (by field_simp [h1u.ne']; ring)
        have ht2 : HasDerivAt (fun t : ℝ => 11 / (6 * (1 - t)))
            (11 / (6 * (1 - u) ^ 2)) u :=
          ((hasDerivAt_const u (11 : ℝ)).div (hsub.const_mul 6) (by positivity)).congr_deriv
            (by field_simp [h1u.ne']; ring)
        have hall := ((ht1.sub ht2).sub (hlog1u.const_mul (7 / 6 : ℝ))).sub (hasDerivAt_id u)
        exact hall.congr_deriv (by field_simp [h1u.ne']; ring)
      have hLi2v : HasDerivAt realDilog (-Real.log (1 - u) / u) u :=
        ds4_ord_realDilog_hasDerivAt hu0 (hu.2.trans_lt hr1)
      have hA1v : HasDerivAt (fun t : ℝ => P1 t * Real.log (t / r) - realDilog t - Q1 t)
          (u ^ 3 * (3 - u) / (1 - u) ^ 4 * Real.log (u / r)) u := by
        have hd := ((hP1v.mul hlogur).sub hLi2v).sub hQ1v
        refine hd.congr_deriv ?_
        dsimp only [P1]
        field_simp [hu0.ne', h1u.ne']
        ring
      have hR1v : HasDerivAt R1
          (((r - r⁻¹) / (1 - u) ^ 3 + (3 * r⁻¹ - 1) / (1 - u) ^ 2 +
            (1 - 3 * r⁻¹) / (1 - u) - Real.log (1 - u) - (r - r⁻¹)) * (u / (1 - u))) u := by
        have ht1 : HasDerivAt (fun t : ℝ => (r - r⁻¹) / (3 * (1 - t) ^ 3))
            ((r - r⁻¹) / (1 - u) ^ 4) u :=
          ((hasDerivAt_const u (r - r⁻¹)).div (hden3.const_mul 3) (by positivity)).congr_deriv
            (by field_simp [h1u.ne']; ring)
        have ht2 : HasDerivAt (fun t : ℝ => (-r + 4 * r⁻¹ - 1) / (2 * (1 - t) ^ 2))
            ((-r + 4 * r⁻¹ - 1) / (1 - u) ^ 3) u :=
          ((hasDerivAt_const u (-r +
            4 * r⁻¹ - 1)).div (hden2.const_mul 2) (by positivity)).congr_deriv
            (by field_simp [h1u.ne']; ring)
        have ht3 : HasDerivAt (fun t : ℝ => (2 - 6 * r⁻¹) / (1 - t))
            ((2 - 6 * r⁻¹) / (1 - u) ^ 2) u :=
          ((hasDerivAt_const u (2 - 6 * r⁻¹)).div hsub h1u.ne').congr_deriv
            (by field_simp [h1u.ne']; ring)
        have ht4 := hlog1u.const_mul (-r + 4 * r⁻¹ - 1)
        have ht5 : HasDerivAt (fun t : ℝ => (r - r⁻¹) * t) (r - r⁻¹) u := by
          simpa using (hasDerivAt_id u).const_mul (r - r⁻¹)
        have ht6 : HasDerivAt (fun t : ℝ => 1 / 2 * (Real.log (1 - t)) ^ 2)
            (-Real.log (1 - u) / (1 - u)) u :=
          ((hlog1u.pow 2).const_mul (1 / 2 : ℝ)).congr_deriv (by field_simp [h1u.ne']; ring)
        have ht7 : HasDerivAt (fun t : ℝ => (1 - t) * Real.log (1 - t))
            (-Real.log (1 - u) - 1) u :=
          (hsub.mul hlog1u).congr_deriv (by field_simp [h1u.ne']; ring)
        have hall := ((((((ht1.add ht2).add ht3).sub ht4).add ht5).add ht6).sub ht7).sub
          (hasDerivAt_id u)
        exact hall.congr_deriv (by field_simp [hr0.ne', h1u.ne']; ring)
      have hFv := (((hGv.const_mul 6).mul hvv).sub ((hA1v.add hR1v).const_mul 2))
      refine hFv.congr_deriv ?_
      dsimp only [G]
      field_simp [hu0.ne', hr0.ne', h1u.ne']
      ring
    have hcont : ContinuousOn (fun u : ℝ => 6 * (g u * v u)) (uIcc ε r) := by
      rw [uIcc_of_le hε.2.le]
      have hg_c : ContinuousOn g (Icc ε r) := by
        refine (continuousOn_const.div ((continuousOn_const.sub continuousOn_id).pow 4)
          fun u (hu : u ∈ Icc ε r) =>
            pow_ne_zero 4 (show (1 : ℝ) - u ≠ 0 by linarith [hu.2])).mul ?_
        exact (continuousOn_const.sub ((continuousOn_id.pow 2).div_const r)).add
          ((continuousOn_const.mul continuousOn_id).mul
            (Real.continuousOn_log.comp (continuousOn_id.div_const r) fun u (hu : u ∈ Icc ε r) =>
              (div_pos (hε.1.trans_le hu.1) hr0).ne'))
      have hv_c : ContinuousOn v (Icc ε r) :=
        (Real.continuousOn_log.comp (continuousOn_const.sub continuousOn_id)
          fun u (hu : u ∈ Icc ε r) => (show (1 : ℝ) - u ≠ 0 by linarith [hu.2])).neg.sub
          continuousOn_id
      exact continuousOn_const.mul (hg_c.mul hv_c)
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt hder hcont.intervalIntegrable
  exact tendsto_nhds_unique (hlim1.congr' heq) hlim2

private theorem ds4_ord_invariant_pos {p q : Event4} (hq : q.1 < 0)
  (hpq : p ∈ chronologicalPast q) :
    p.1 < 0 ∧ 0 < deSitter4DiamondInvariant p q ∧
      deSitter4DiamondParam p q ∈ Ioo (0 : ℝ) 1 := by
  have hlt : ‖q.2 - p.2‖ < q.1 - p.1 := hpq
  have hp1 : p.1 < 0 := by linarith [norm_nonneg (q.2 - p.2)]
  have hnum : 0 < (q.1 - p.1) ^ 2 - ‖q.2 - p.2‖ ^ 2 := by nlinarith [norm_nonneg (q.2 - p.2)]
  have hden : 0 < 4 * p.1 * q.1 := by nlinarith
  have hσ : 0 < deSitter4DiamondInvariant p q := div_pos hnum hden
  exact ⟨hp1, hσ, div_pos hσ (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩

private theorem ds4_ord_invariant_symm (u v : Event4) :
    deSitter4DiamondInvariant u v = deSitter4DiamondInvariant v u := by
  unfold deSitter4DiamondInvariant
  rw [norm_sub_rev]
  ring

private theorem ds4_ord_diamondVolume_one_eq_ds4VolP {p q : Event4} (hq : q.1 < 0)
    (hpq : p ∈ chronologicalPast q) :
    deSitter4DiamondVolume 1 p q = ds4VolP (deSitter4DiamondParam p q) := by
  have hσ := (ds4_ord_invariant_pos hq hpq).2.1
  have h1σ : 0 < 1 + deSitter4DiamondInvariant p q := by linarith
  have hsub : 1 - deSitter4DiamondParam p q = (1 + deSitter4DiamondInvariant p q)⁻¹ := by
    unfold deSitter4DiamondParam
    field_simp [h1σ.ne']
    ring
  unfold deSitter4DiamondVolume ds4VolP deSitter4DiamondParam deSitter4DiamondInvariant
  rw [one_pow, mul_one]
  change 4 * Real.pi / 3 * (Real.log (1 + deSitter4DiamondInvariant p q) -
      deSitter4DiamondParam p q) =
    4 * Real.pi / 3 * (-Real.log (1 - deSitter4DiamondParam p q) - deSitter4DiamondParam p q)
  rw [hsub, Real.log_inv, neg_neg]

private theorem ds4_ord_ds4VolP_strictMono : StrictMonoOn ds4VolP (Ico (0 : ℝ) 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Ico 0 1) ?_ ?_
  · refine continuousOn_const.mul ((Real.continuousOn_log.comp
      (continuousOn_const.sub continuousOn_id) fun x (hx : x ∈ Ico (0 : ℝ) 1) =>
        (sub_pos.mpr hx.2).ne').neg.sub continuousOn_id)
  · intro x hx
    rw [interior_Ico] at hx
    have h1x : 0 < 1 - x := sub_pos.mpr hx.2
    have hsub : HasDerivAt (fun t : ℝ => 1 - t) (-1) x := by
      simpa using (hasDerivAt_id x).const_sub (1 : ℝ)
    have hd : HasDerivAt ds4VolP (4 * Real.pi / 3 * (x / (1 - x))) x := by
      refine (((hsub.log h1x.ne').neg.sub (hasDerivAt_id x)).const_mul
        (4 * Real.pi / 3)).congr_deriv ?_
      field_simp [h1x.ne']; ring
    rw [hd.deriv]
    have hx0 : 0 < x := hx.1
    positivity

private theorem ds4_ord_scaleTranslate_image_openInterval {lam : ℝ} (hlam : 0 < lam) (a : Space3)
    (y x : Event4) :
    (fun z : Event4 => (lam * z.1, a + lam • z.2)) '' openInterval y x =
      openInterval (lam * y.1, a + lam • y.2) (lam * x.1, a + lam • x.2) := by
  ext w
  constructor
  · rintro ⟨z, ⟨h1, h2⟩, rfl⟩
    refine ⟨?_, ?_⟩
    · change ‖a + lam • z.2 - (a + lam • y.2)‖ < lam * z.1 - lam * y.1
      rw [add_sub_add_left_eq_sub, ← smul_sub, norm_smul, Real.norm_of_nonneg hlam.le, ← mul_sub]
      exact mul_lt_mul_of_pos_left h1 hlam
    · change ‖a + lam • x.2 - (a + lam • z.2)‖ < lam * x.1 - lam * z.1
      rw [add_sub_add_left_eq_sub, ← smul_sub, norm_smul, Real.norm_of_nonneg hlam.le, ← mul_sub]
      exact mul_lt_mul_of_pos_left h2 hlam
  · rintro ⟨h1, h2⟩
    refine ⟨(lam⁻¹ * w.1, lam⁻¹ • (w.2 - a)), ⟨?_, ?_⟩, ?_⟩
    · change ‖lam⁻¹ • (w.2 - a) - y.2‖ < lam⁻¹ * w.1 - y.1
      have hs : lam⁻¹ • (w.2 - a) - y.2 = lam⁻¹ • (w.2 - (a + lam • y.2)) := by
        ext i; simp only [PiLp.sub_apply, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]
        field_simp [hlam.ne']; ring
      rw [hs, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hlam.le)]
      have h1' : ‖w.2 - (a + lam • y.2)‖ < lam * (lam⁻¹ * w.1 - y.1) := by
        have hraw : ‖w.2 - (a + lam • y.2)‖ < w.1 - lam * y.1 := h1
        have heq : w.1 - lam * y.1 = lam * (lam⁻¹ * w.1 - y.1) := by field_simp [hlam.ne']
        rwa [← heq]
      have hmul := mul_lt_mul_of_pos_left h1' (inv_pos.mpr hlam)
      rwa [inv_mul_cancel_left₀ hlam.ne'] at hmul
    · change ‖x.2 - lam⁻¹ • (w.2 - a)‖ < x.1 - lam⁻¹ * w.1
      have hs : x.2 - lam⁻¹ • (w.2 - a) = lam⁻¹ • ((a + lam • x.2) - w.2) := by
        ext i; simp only [PiLp.sub_apply, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]
        field_simp [hlam.ne']; ring
      rw [hs, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hlam.le)]
      have h2' : ‖a + lam • x.2 - w.2‖ < lam * (x.1 - lam⁻¹ * w.1) := by
        have hraw : ‖a + lam • x.2 - w.2‖ < lam * x.1 - w.1 := h2
        have heq : lam * x.1 - w.1 = lam * (x.1 - lam⁻¹ * w.1) := by field_simp [hlam.ne']
        rwa [← heq]
      have hmul := mul_lt_mul_of_pos_left h2' (inv_pos.mpr hlam)
      rwa [inv_mul_cancel_left₀ hlam.ne'] at hmul
    · refine Prod.ext (mul_inv_cancel_left₀ hlam.ne' w.1) ?_
      change a + lam • (lam⁻¹ • (w.2 - a)) = w.2
      rw [smul_smul, mul_inv_cancel₀ hlam.ne', one_smul, add_sub_cancel]

private theorem ds4_ord_invariant_scaleTranslate {lam : ℝ} (hlam : 0 < lam) (a : Space3)
    (u v : Event4) :
    deSitter4DiamondInvariant (lam * u.1, a + lam • u.2) (lam * v.1, a + lam • v.2) =
      deSitter4DiamondInvariant u v := by
  unfold deSitter4DiamondInvariant
  dsimp only
  rw [add_sub_add_left_eq_sub, ← smul_sub, norm_smul, Real.norm_of_nonneg hlam.le]
  field_simp [hlam.ne']

private theorem ds4_ord_integral_scaleTranslate {lam : ℝ} (hlam : 0 < lam) (a : Space3)
    {S : Set Event4} (hS : MeasurableSet S) {F : Event4 → ℝ} (hF : Measurable F) :
    ∫ w in (fun z : Event4 => (lam * z.1, a + lam • z.2)) '' S, F w ∂deSitter4Measure 1 =
      ∫ z in S, F (lam * z.1, a + lam • z.2) ∂deSitter4Measure 1 := by
  let Φ : Event4 → Event4 := fun z => (lam * z.1, a + lam • z.2)
  let he : Homeomorph Event4 Event4 :=
    (Homeomorph.smulOfNeZero lam hlam.ne').trans (Homeomorph.addLeft ((0 : ℝ), a))
  have hΦ_eq : (he : Event4 → Event4) = Φ := by
    funext z; ext <;> simp [he, Φ]
  have hmeas_img : ∀ {U : Set Event4}, MeasurableSet U →
      deSitter4Measure 1 (Φ '' U) = deSitter4Measure 1 U := by
    intro U hU
    have himg_m : MeasurableSet (Φ '' U) := by
      rw [← hΦ_eq]; exact he.measurableEmbedding.measurableSet_image.mpr hU
    have hderiv : ∀ z : Event4, HasFDerivAt Φ (lam • ContinuousLinearMap.id ℝ Event4) z := by
      intro z
      have hlin : Φ = fun w : Event4 => ((0 : ℝ), a) + lam • w := by
        funext w; ext <;> simp [Φ]
      rw [hlin]
      exact ((hasFDerivAt_id z).const_smul lam).const_add ((0 : ℝ), a)
    have hdet : LinearMap.det (lam • ContinuousLinearMap.id ℝ Event4).toLinearMap = lam ^ 4 := by
      change LinearMap.det (lam • (LinearMap.id : Event4 →ₗ[ℝ] Event4)) = lam ^ 4
      rw [LinearMap.det_smul, LinearMap.det_id, mul_one]
      have hdim : Module.finrank ℝ Event4 = 4 := by
        rw [Module.finrank_prod, Module.finrank_self, finrank_euclideanSpace_fin]
      rw [hdim]
    have hinj : Function.Injective Φ := by rw [← hΦ_eq]; exact he.injective
    have := volume_event_isAddHaar
    rw [deSitter4Measure, withDensity_apply _ himg_m, withDensity_apply _ hU,
      lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hU
        (fun z _ => (hderiv z).hasFDerivWithinAt) hinj.injOn]
    refine setLIntegral_congr_fun hU fun z _ => ?_
    rw [ContinuousLinearMap.det, hdet, abs_of_pos (pow_pos hlam 4),
      ← ENNReal.ofReal_mul (pow_nonneg hlam.le 4)]
    congr 1
    simp only [Φ, one_mul, mul_pow]
    by_cases hz : z.1 = 0
    · simp [hz]
    · field_simp [hlam.ne', hz]
  have hΦ_meas : Measurable Φ := by rw [← hΦ_eq]; exact he.measurable
  have hmap : ((deSitter4Measure 1).restrict S).map Φ =
      (deSitter4Measure 1).restrict (Φ '' S) := by
    refine Measure.ext fun T hT => ?_
    rw [Measure.map_apply hΦ_meas hT, Measure.restrict_apply (hΦ_meas hT),
      Measure.restrict_apply hT]
    have hpre : Φ '' (Φ ⁻¹' T ∩ S) = T ∩ Φ '' S := by
      ext w
      constructor
      · rintro ⟨z, ⟨hzT, hzS⟩, rfl⟩; exact ⟨hzT, z, hzS, rfl⟩
      · rintro ⟨hwT, z, hzS, rfl⟩; exact ⟨z, ⟨hwT, hzS⟩, rfl⟩
    rw [← hmeas_img ((hΦ_meas hT).inter hS), hpre]
  rw [← hmap, integral_map hΦ_meas.aemeasurable hF.aestronglyMeasurable]

private theorem ds4_ord_inv_basic {z : Event4} (hz : z ∈ pastCone) :
    0 < z.1 ^ 2 - ‖z.2‖ ^ 2 ∧
    (z.1 ^ 2 - ‖z.2‖ ^ 2)⁻¹ • z ∈ pastCone ∧
    (((z.1 ^ 2 - ‖z.2‖ ^ 2)⁻¹ • z).1 ^ 2 - ‖((z.1 ^ 2 - ‖z.2‖ ^ 2)⁻¹ • z).2‖ ^ 2) =
      (z.1 ^ 2 - ‖z.2‖ ^ 2)⁻¹ ∧
    ((((z.1 ^ 2 - ‖z.2‖ ^ 2)⁻¹ • z).1 ^ 2 - ‖((z.1 ^ 2 - ‖z.2‖ ^ 2)⁻¹ • z).2‖ ^ 2)⁻¹ •
      ((z.1 ^ 2 - ‖z.2‖ ^ 2)⁻¹ • z)) = z := by
  have h1 : ‖z.2‖ < -z.1 := hz
  have hq : 0 < z.1 ^ 2 - ‖z.2‖ ^ 2 := by nlinarith [norm_nonneg z.2]
  have hmem : (z.1 ^ 2 - ‖z.2‖ ^ 2)⁻¹ • z ∈ pastCone := by
    change ‖(z.1 ^ 2 - ‖z.2‖ ^ 2)⁻¹ • z.2‖ < -((z.1 ^ 2 - ‖z.2‖ ^ 2)⁻¹ * z.1)
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hq.le), ← mul_neg]
    exact mul_lt_mul_of_pos_left h1 (inv_pos.mpr hq)
  have hq_inv : ((z.1 ^ 2 - ‖z.2‖ ^ 2)⁻¹ • z).1 ^ 2 - ‖((z.1 ^ 2 - ‖z.2‖ ^ 2)⁻¹ • z).2‖ ^ 2 =
      (z.1 ^ 2 - ‖z.2‖ ^ 2)⁻¹ := by
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr hq.le), mul_pow, ← mul_sub]
    field_simp [hq.ne']
  refine ⟨hq, hmem, hq_inv, ?_⟩
  rw [hq_inv, inv_inv, smul_smul, mul_inv_cancel₀ hq.ne', one_smul]

private theorem ds4_ord_inv_invariant {u v : Event4} (hu : u ∈ pastCone) (hv : v ∈ pastCone) :
    deSitter4DiamondInvariant ((u.1 ^ 2 - ‖u.2‖ ^ 2)⁻¹ • u) ((v.1 ^ 2 - ‖v.2‖ ^ 2)⁻¹ • v) =
      deSitter4DiamondInvariant u v ∧
    0 < u.1 ^ 2 - ‖u.2‖ ^ 2 ∧ 0 < v.1 ^ 2 - ‖v.2‖ ^ 2 := by
  have hqu := (ds4_ord_inv_basic hu).1
  have hqv := (ds4_ord_inv_basic hv).1
  refine ⟨?_, hqu, hqv⟩
  have hu1 : u.1 ≠ 0 := by have : ‖u.2‖ < -u.1 := hu; linarith [norm_nonneg u.2]
  have hv1 : v.1 ≠ 0 := by have : ‖v.2‖ < -v.1 := hv; linarith [norm_nonneg v.2]
  let qu := u.1 ^ 2 - ‖u.2‖ ^ 2
  let qv := v.1 ^ 2 - ‖v.2‖ ^ 2
  have hnum : (((v.1 ^ 2 - ‖v.2‖ ^ 2)⁻¹ • v).1 - ((u.1 ^ 2 - ‖u.2‖ ^ 2)⁻¹ • u).1) ^ 2 -
      ‖((v.1 ^ 2 - ‖v.2‖ ^ 2)⁻¹ • v).2 - ((u.1 ^ 2 - ‖u.2‖ ^ 2)⁻¹ • u).2‖ ^ 2 =
      ((v.1 - u.1) ^ 2 - ‖v.2 - u.2‖ ^ 2) / (qu * qv) := by
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, norm_sub_sq_real, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr hqu.le), Real.norm_of_nonneg (inv_nonneg.mpr hqv.le),
      inner_smul_left, inner_smul_right, conj_trivial]
    dsimp only [qu, qv]
    field_simp [hqu.ne', hqv.ne']
    ring
  unfold deSitter4DiamondInvariant
  rw [hnum]
  simp only [Prod.smul_fst, smul_eq_mul]
  dsimp only [qu, qv]
  field_simp [hqu.ne', hqv.ne', hu1, hv1]

private theorem ds4_ord_inv_chronologicalPast {u v : Event4} (hu : u ∈ pastCone)
    (hv : v ∈ pastCone) (huv : u ∈ chronologicalPast v) :
    (v.1 ^ 2 - ‖v.2‖ ^ 2)⁻¹ • v ∈ chronologicalPast ((u.1 ^ 2 - ‖u.2‖ ^ 2)⁻¹ • u) ∧
    0 < u.1 ^ 2 - ‖u.2‖ ^ 2 ∧ 0 < v.1 ^ 2 - ‖v.2‖ ^ 2 := by
  let qu := u.1 ^ 2 - ‖u.2‖ ^ 2
  let qv := v.1 ^ 2 - ‖v.2‖ ^ 2
  have hqu : 0 < qu := (ds4_ord_inv_basic hu).1
  have hqv : 0 < qv := (ds4_ord_inv_basic hv).1
  refine ⟨?_, hqu, hqv⟩
  have hlt : ‖v.2 - u.2‖ < v.1 - u.1 := huv
  have hqvu : 0 < (v.1 - u.1) ^ 2 - ‖v.2 - u.2‖ ^ 2 := by nlinarith [norm_nonneg (v.2 - u.2)]
  have hqinv : 0 < ((qu⁻¹ • u).1 - (qv⁻¹ • v).1) ^ 2 - ‖(qu⁻¹ • u).2 - (qv⁻¹ • v).2‖ ^ 2 := by
    have hnum : ((qu⁻¹ • u).1 - (qv⁻¹ • v).1) ^ 2 - ‖(qu⁻¹ • u).2 - (qv⁻¹ • v).2‖ ^ 2 =
        ((v.1 - u.1) ^ 2 - ‖v.2 - u.2‖ ^ 2) / (qu * qv) := by
      simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, norm_sub_sq_real, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr hqu.le), Real.norm_of_nonneg (inv_nonneg.mpr hqv.le),
        inner_smul_left, inner_smul_right, conj_trivial, real_inner_comm v.2 u.2]
      dsimp only [qu, qv] at hqu hqv ⊢
      field_simp [hqu.ne', hqv.ne']
      ring
    rw [hnum]
    exact div_pos hqvu (mul_pos hqu hqv)
  have htime : (qv⁻¹ • v).1 < (qu⁻¹ • u).1 := by
    change qv⁻¹ * v.1 < qu⁻¹ * u.1
    rw [inv_mul_eq_div, inv_mul_eq_div, div_lt_div_iff₀ hqv hqu]
    let w : Event4 := v - u
    have hw1 : 0 < w.1 := by change 0 < v.1 - u.1; linarith [norm_nonneg (v.2 - u.2)]
    have hw2 : ‖w.2‖ < w.1 := hlt
    have hv2 : ‖v.2‖ < -v.1 := hv
    have hv1 : v.1 < 0 := by linarith [norm_nonneg v.2]
    have hqu_eq : qu = qv + (w.1 ^ 2 - ‖w.2‖ ^ 2) - 2 * (v.1 * w.1 - inner ℝ v.2 w.2) := by
      have hu1 : u.1 = v.1 - w.1 := by simp [w]
      have hu2 : u.2 = v.2 - w.2 := by simp [w]
      dsimp only [qu, qv]
      rw [hu1, hu2, norm_sub_sq_real]
      ring
    have hcs : |inner ℝ v.2 w.2| ≤ ‖v.2‖ * ‖w.2‖ := abs_real_inner_le_norm v.2 w.2
    have hinner_lb : -(2 * (-v.1) * (‖v.2‖ * ‖w.2‖)) ≤ -2 * v.1 * inner ℝ v.2 w.2 := by
      have hle : -(‖v.2‖ * ‖w.2‖) ≤ inner ℝ v.2 w.2 := neg_le_of_abs_le hcs
      nlinarith
    have hamgm : 2 * (-v.1) * ‖v.2‖ ≤ v.1 ^ 2 + ‖v.2‖ ^ 2 := by
      nlinarith [sq_nonneg (-v.1 - ‖v.2‖)]
    have hstep : 2 * (-v.1) * (‖v.2‖ * ‖w.2‖) ≤ w.1 * (v.1 ^ 2 + ‖v.2‖ ^ 2) := by
      have h0 : 0 ≤ 2 * (-v.1) * ‖v.2‖ := by nlinarith [norm_nonneg v.2]
      have h1 : 2 * (-v.1) * (‖v.2‖ * ‖w.2‖) = (2 * (-v.1) * ‖v.2‖) * ‖w.2‖ := by ring
      rw [h1, mul_comm w.1]
      exact (mul_le_mul_of_nonneg_left hw2.le h0).trans (mul_le_mul_of_nonneg_right hamgm hw1.le)
    have hdiff : u.1 * qv - v.1 * qu =
        (-v.1) * (w.1 ^ 2 - ‖w.2‖ ^ 2) +
          (w.1 * (v.1 ^ 2 + ‖v.2‖ ^ 2) - 2 * v.1 * inner ℝ v.2 w.2) := by
      have hu1 : u.1 = v.1 - w.1 := by simp [w]
      rw [hqu_eq, hu1]; dsimp only [qv]; ring
    nlinarith [show 0 < w.1 ^ 2 - ‖w.2‖ ^ 2 by nlinarith [norm_nonneg w.2]]
  change ‖(qu⁻¹ • u).2 - (qv⁻¹ • v).2‖ < (qu⁻¹ • u).1 - (qv⁻¹ • v).1
  nlinarith [norm_nonneg ((qu⁻¹ • u).2 - (qv⁻¹ • v).2)]

private def ds4InvMap (z : Event4) : Event4 :=
  if 0 < z.1 ^ 2 - ‖z.2‖ ^ 2 then (z.1 ^ 2 - ‖z.2‖ ^ 2)⁻¹ • z else 0

private theorem ds4_ord_inv_image_openInterval {y x : Event4} (hx : x ∈ pastCone)
    (hyx : y ∈ chronologicalPast x) :
    ds4InvMap '' openInterval y x = openInterval (ds4InvMap x) (ds4InvMap y) := by
  let inv : Event4 → Event4 := fun z => (z.1 ^ 2 - ‖z.2‖ ^ 2)⁻¹ • z
  have hmem_cone : ∀ {a b : Event4}, b ∈ pastCone → a ∈ chronologicalPast b → a ∈ pastCone := by
    intro a b hb hab
    have htri : ‖a.2‖ ≤ ‖b.2‖ + ‖b.2 - a.2‖ := by
      have := norm_sub_le b.2 (b.2 - a.2); simpa using this
    have hb' : ‖b.2‖ < -b.1 := hb
    have hab' : ‖b.2 - a.2‖ < b.1 - a.1 := hab
    change ‖a.2‖ < -a.1; linarith
  have hy : y ∈ pastCone := hmem_cone hx hyx
  have hx_inv : ds4InvMap x = inv x := ite_eq_left (ds4_ord_inv_basic hx).1
  have hy_inv : ds4InvMap y = inv y := ite_eq_left (ds4_ord_inv_basic hy).1
  rw [hx_inv, hy_inv]
  have himg_ite : ds4InvMap '' openInterval y x = inv '' openInterval y x :=
    Set.image_congr fun z hz => ite_eq_left (ds4_ord_inv_basic (hmem_cone hx hz.2)).1
  rw [himg_ite]
  ext w
  constructor
  · rintro ⟨z, hz, rfl⟩
    have hzp := hmem_cone hx hz.2
    exact ⟨(ds4_ord_inv_chronologicalPast hzp hx hz.2).1,
      (ds4_ord_inv_chronologicalPast hy hzp hz.1).1⟩
  · intro hw
    have hwp := hmem_cone (ds4_ord_inv_basic hy).2.1 hw.2
    refine ⟨inv w, ⟨?_, ?_⟩, (ds4_ord_inv_basic hwp).2.2.2⟩
    · have h := (ds4_ord_inv_chronologicalPast hwp (ds4_ord_inv_basic hy).2.1 hw.2).1
      rwa [(ds4_ord_inv_basic hy).2.2.2] at h
    · have h := (ds4_ord_inv_chronologicalPast (ds4_ord_inv_basic hx).2.1 hwp hw.1).1
      rwa [(ds4_ord_inv_basic hx).2.2.2] at h

private theorem ds4_ord_inv_setIntegral {S : Set Event4} (hS : MeasurableSet S) (hSp : S ⊆ pastCone)
    {F : Event4 → ℝ} (hF : Measurable F) :
    ∫ w in (fun z : Event4 =>
        if 0 < z.1 ^ 2 - ‖z.2‖ ^ 2 then (z.1 ^ 2 - ‖z.2‖ ^ 2)⁻¹ • z else 0) '' S,
        F w ∂deSitter4Measure 1 =
      ∫ z in S, F (if 0 < z.1 ^ 2 - ‖z.2‖ ^ 2 then (z.1 ^ 2 - ‖z.2‖ ^ 2)⁻¹ • z else 0)
        ∂deSitter4Measure 1 := by
  let inv : Event4 → Event4 := fun z => (z.1 ^ 2 - ‖z.2‖ ^ 2)⁻¹ • z
  have himg_ite : (fun z : Event4 =>
      if 0 < z.1 ^ 2 - ‖z.2‖ ^ 2 then (z.1 ^ 2 - ‖z.2‖ ^ 2)⁻¹ • z else 0) '' S = inv '' S :=
    Set.image_congr fun z hz => ite_eq_left (ds4_ord_inv_basic (hSp hz)).1
  rw [himg_ite, setIntegral_congr_fun hS fun z hz =>
    by rw [ite_eq_left (ds4_ord_inv_basic (hSp hz)).1]]
  have hinv_meas : Measurable inv := by dsimp only [inv]; fun_prop
  have hmeas_img : ∀ {U : Set Event4}, MeasurableSet U → U ⊆ pastCone →
      deSitter4Measure 1 (inv '' U) = deSitter4Measure 1 U := by
    intro U hU hUp
    have himg_eq : inv '' U = pastCone ∩ inv ⁻¹' U := by
      ext w
      constructor
      · rintro ⟨z, hz, rfl⟩
        refine ⟨(ds4_ord_inv_basic (hUp hz)).2.1, ?_⟩
        change inv (inv z) ∈ U
        dsimp only [inv]
        rw [(ds4_ord_inv_basic (hUp hz)).2.2.2]
        exact hz
      · rintro ⟨hwp, hwU⟩
        exact ⟨inv w, hwU, (ds4_ord_inv_basic hwp).2.2.2⟩
    have himg_m : MeasurableSet (inv '' U) := by
      rw [himg_eq]; exact isOpen_pastCone.measurableSet.inter (hinv_meas hU)
    have hinj : Set.InjOn inv U := fun u hu v hv huv => by
      have h := congrArg inv huv
      dsimp only [inv] at h
      rwa [(ds4_ord_inv_basic (hUp hu)).2.2.2, (ds4_ord_inv_basic (hUp hv)).2.2.2] at h
    let refl : Event4 → (Event4 →L[ℝ] Event4) := fun z =>
      ContinuousLinearMap.id ℝ Event4 -
        (((2 / (z.1 ^ 2 - ‖z.2‖ ^ 2) : ℝ) •
          ((ContinuousLinearMap.fst ℝ ℝ Space3).smulRight z.1 -
            (innerSL ℝ z.2).comp (ContinuousLinearMap.snd ℝ ℝ Space3))).smulRight z)
    have hderiv : ∀ z ∈ U, HasFDerivWithinAt inv
        ((z.1 ^ 2 - ‖z.2‖ ^ 2)⁻¹ • refl z) U z := by
      intro z hz
      have hq := (ds4_ord_inv_basic (hUp hz)).1
      have h1 : HasFDerivAt (fun w : Event4 => w.1 ^ 2)
          ((2 * z.1) • ContinuousLinearMap.fst ℝ ℝ Space3) z := by
        have hp := (hasDerivAt_pow 2 z.1).hasFDerivAt.comp z
          (ContinuousLinearMap.fst ℝ ℝ Space3).hasFDerivAt
        refine hp.congr_fderiv (ContinuousLinearMap.ext fun h => ?_)
        change h.1 • ((2 : ℕ) * z.1 ^ (2 - 1)) = (2 * z.1) * h.1
        simp only [smul_eq_mul, Nat.cast_ofNat]; ring
      have h2 : HasFDerivAt (fun w : Event4 => ‖w.2‖ ^ 2)
          ((2 : ℝ) • (innerSL ℝ z.2).comp (ContinuousLinearMap.snd ℝ ℝ Space3)) z := by
        have hi := ((ContinuousLinearMap.snd ℝ ℝ Space3).hasFDerivAt (x := z)).inner ℝ
          ((ContinuousLinearMap.snd ℝ ℝ Space3).hasFDerivAt (x := z))
        have hfun : (fun w : Event4 => inner ℝ (ContinuousLinearMap.snd ℝ ℝ Space3 w)
            (ContinuousLinearMap.snd ℝ ℝ Space3 w)) = fun w : Event4 => ‖w.2‖ ^ 2 :=
          funext fun w => real_inner_self_eq_norm_sq w.2
        rw [hfun] at hi
        refine hi.congr_fderiv (ContinuousLinearMap.ext fun h => ?_)
        change inner ℝ z.2 h.2 + inner ℝ h.2 z.2 = 2 * inner ℝ z.2 h.2
        rw [real_inner_comm h.2 z.2]; ring
      have hq_d : HasFDerivAt (fun w : Event4 => w.1 ^ 2 - ‖w.2‖ ^ 2)
          ((2 : ℝ) • ((ContinuousLinearMap.fst ℝ ℝ Space3).smulRight z.1 -
            (innerSL ℝ z.2).comp (ContinuousLinearMap.snd ℝ ℝ Space3))) z := by
        refine (h1.sub h2).congr_fderiv (ContinuousLinearMap.ext fun h => ?_)
        change (2 * z.1) * h.1 - 2 * inner ℝ z.2 h.2 = 2 * (h.1 * z.1 - inner ℝ z.2 h.2); ring
      have hsm := ((hasDerivAt_inv hq.ne').hasFDerivAt.comp z hq_d).smul (hasFDerivAt_id z)
      refine (hsm.congr_fderiv (ContinuousLinearMap.ext fun h => ?_)).hasFDerivWithinAt
      change (z.1 ^ 2 - ‖z.2‖ ^ 2)⁻¹ • h +
          ((2 * (h.1 * z.1 - inner ℝ z.2 h.2)) • (-((z.1 ^ 2 - ‖z.2‖ ^ 2) ^ 2)⁻¹)) • z =
          (z.1 ^ 2 - ‖z.2‖ ^ 2)⁻¹ • refl z h
      have hrefl : refl z h = h - (2 * (z.1 * h.1 - inner ℝ z.2 h.2) / (z.1 ^ 2 -
        ‖z.2‖ ^ 2)) • z := by
        simp only [refl]
        change h - ((2 / (z.1 ^ 2 - ‖z.2‖ ^ 2)) * (h.1 * z.1 - inner ℝ z.2 h.2)) • z = _
        congr 2; ring
      rw [hrefl, smul_sub, smul_smul, sub_eq_add_neg ((z.1 ^ 2 - ‖z.2‖ ^ 2)⁻¹ • h), ← neg_smul]
      congr 2; simp only [smul_eq_mul]; field_simp [hq.ne']
    have hdet : ∀ z ∈ U, |LinearMap.det ((z.1 ^ 2 - ‖z.2‖ ^ 2)⁻¹ • refl z).toLinearMap| =
        (z.1 ^ 2 - ‖z.2‖ ^ 2)⁻¹ ^ 4 := by
      intro z hz
      have hq := (ds4_ord_inv_basic (hUp hz)).1
      have hcomp : (refl z).toLinearMap.comp (refl z).toLinearMap = LinearMap.id := by
        have hrefl : ∀ h : Event4, refl z h =
            h - (2 * (z.1 * h.1 - inner ℝ z.2 h.2) / (z.1 ^ 2 - ‖z.2‖ ^ 2)) • z := fun h => by
          simp only [refl]
          change h - ((2 / (z.1 ^ 2 - ‖z.2‖ ^ 2)) * (h.1 * z.1 - inner ℝ z.2 h.2)) • z = _
          congr 2; ring
        refine LinearMap.ext fun h => Prod.ext ?_ ?_
        · simp only [LinearMap.comp_apply, ContinuousLinearMap.coe_coe, hrefl, LinearMap.id_apply,
            Prod.fst_sub, Prod.smul_fst, smul_eq_mul, Prod.snd_sub, Prod.smul_snd,
            inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq]
          field_simp [hq.ne']; ring
        · simp only [LinearMap.comp_apply, ContinuousLinearMap.coe_coe, hrefl, LinearMap.id_apply,
            Prod.fst_sub, Prod.smul_fst, smul_eq_mul, Prod.snd_sub, Prod.smul_snd,
            inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq]
          have hc : 2 * (z.1 * (h.1 - 2 * (z.1 * h.1 - inner ℝ z.2 h.2) / (z.1 ^ 2 -
            ‖z.2‖ ^ 2) * z.1) -
              (inner ℝ z.2 h.2 - 2 * (z.1 * h.1 - inner ℝ z.2 h.2) / (z.1 ^ 2 -
                ‖z.2‖ ^ 2) * ‖z.2‖ ^ 2)) /
              (z.1 ^ 2 - ‖z.2‖ ^ 2) =
              -(2 * (z.1 * h.1 - inner ℝ z.2 h.2) / (z.1 ^ 2 - ‖z.2‖ ^ 2)) := by
            field_simp [hq.ne']; ring
          rw [hc, neg_smul, sub_neg_eq_add, sub_add_cancel]
      have hsq : (LinearMap.det (refl z).toLinearMap) ^ 2 = 1 := by
        have h := congrArg LinearMap.det hcomp
        rw [LinearMap.det_comp, LinearMap.det_id] at h; nlinarith
      have habs : |LinearMap.det (refl z).toLinearMap| = 1 := by
        have h1 : |LinearMap.det (refl z).toLinearMap| ^ 2 = 1 := by rw [sq_abs, hsq]
        nlinarith [abs_nonneg (LinearMap.det (refl z).toLinearMap)]
      change |LinearMap.det ((z.1 ^ 2 - ‖z.2‖ ^ 2)⁻¹ • (refl z).toLinearMap)| = _
      rw [LinearMap.det_smul, abs_mul, habs, mul_one]
      have hdim : Module.finrank ℝ Event4 = 4 := by
        rw [Module.finrank_prod, Module.finrank_self, finrank_euclideanSpace_fin]
      rw [hdim, abs_of_pos (pow_pos (inv_pos.mpr hq) 4)]
    have := volume_event_isAddHaar
    rw [deSitter4Measure, withDensity_apply _ himg_m, withDensity_apply _ hU,
      lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hU hderiv hinj]
    refine setLIntegral_congr_fun hU fun z hz => ?_
    have hq := (ds4_ord_inv_basic (hUp hz)).1
    have hz1 : z.1 ≠ 0 := by have : ‖z.2‖ < -z.1 := hUp hz; linarith [norm_nonneg z.2]
    rw [ContinuousLinearMap.det, hdet z hz,
      ← ENNReal.ofReal_mul (pow_nonneg (inv_nonneg.mpr hq.le) 4)]
    congr 1
    simp only [inv, Prod.smul_fst, smul_eq_mul, one_mul, mul_pow]
    field_simp [hq.ne', hz1]
  have hmap : ((deSitter4Measure 1).restrict S).map inv =
      (deSitter4Measure 1).restrict (inv '' S) := by
    refine Measure.ext fun T hT => ?_
    rw [Measure.map_apply hinv_meas hT, Measure.restrict_apply (hinv_meas hT),
      Measure.restrict_apply hT]
    have hpre : inv '' (inv ⁻¹' T ∩ S) = T ∩ inv '' S := by
      ext w
      constructor
      · rintro ⟨z, ⟨hzT, hzS⟩, rfl⟩; exact ⟨hzT, z, hzS, rfl⟩
      · rintro ⟨hwT, z, hzS, rfl⟩; exact ⟨z, ⟨hwT, hzS⟩, rfl⟩
    rw [← hmeas_img ((hinv_meas hT).inter hS) (inter_subset_right.trans hSp), hpre]
  rw [← hmap, integral_map hinv_meas.aemeasurable hF.aestronglyMeasurable]

private theorem ds4_ord_integral_Ioi_eq_Ioo_frac (g : ℝ → ℝ) :
    ∫ u in Ioi (0 : ℝ), g u =
      ∫ s in Ioo (0 : ℝ) 1,
        if s < 1 then (Real.sqrt 2 / (1 - s) ^ 2) * g (Real.sqrt 2 * (s / (1 - s))) else 0 := by
  rw [setIntegral_congr_fun measurableSet_Ioo fun s hs => ite_eq_left hs.2]
  let h : ℝ → ℝ := fun s => Real.sqrt 2 * (s / (1 - s))
  let h' : ℝ → ℝ := fun s => Real.sqrt 2 / (1 - s) ^ 2
  have himg : h '' Ioo (0 : ℝ) 1 = Ioi (0 : ℝ) := by
    ext u
    simp only [mem_image, mem_Ioo, mem_Ioi, h]
    constructor
    · rintro ⟨s, ⟨hs0, hs1⟩, rfl⟩
      exact mul_pos (Real.sqrt_pos.mpr two_pos) (div_pos hs0 (sub_pos.mpr hs1))
    · intro hu
      let a : ℝ := u / Real.sqrt 2
      have ha : 0 < a := div_pos hu (Real.sqrt_pos.mpr two_pos)
      refine ⟨a / (1 + a), ⟨div_pos ha (by linarith),
        (div_lt_one (by linarith)).mpr (by linarith)⟩, ?_⟩
      have h1a : 1 + a ≠ 0 := by linarith
      have hsub : 1 - a / (1 + a) = (1 + a)⁻¹ := by field_simp [h1a]; ring
      rw [hsub, div_inv_eq_mul, div_mul_cancel₀ _ h1a]
      exact mul_div_cancel₀ u (Real.sqrt_pos.mpr two_pos).ne'
  have hinj : InjOn h (Ioo (0 : ℝ) 1) := fun s hs t ht hst => by
    have h1 : s / (1 - s) = t / (1 - t) := mul_left_cancel₀ (Real.sqrt_pos.mpr two_pos).ne' hst
    rw [div_eq_div_iff (sub_pos.mpr hs.2).ne' (sub_pos.mpr ht.2).ne'] at h1
    linarith
  have hderiv : ∀ s ∈ Ioo (0 : ℝ) 1, HasDerivWithinAt h (h' s) (Ioo (0 : ℝ) 1) s := fun s hs => by
    have hs1 : 1 - s ≠ 0 := (sub_pos.mpr hs.2).ne'
    have hd : HasDerivAt (fun x : ℝ => x / (1 - x)) (1 / (1 - s) ^ 2) s := by
      have h1 := (hasDerivAt_id s).div ((hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id s)) hs1
      exact h1.congr_deriv (by simp only [id_eq, Pi.sub_apply]; field_simp [hs1]; ring)
    exact ((hd.const_mul (Real.sqrt 2)).congr_deriv (by dsimp only [h']; ring)).hasDerivWithinAt
  rw [← himg, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hderiv hinj]
  refine setIntegral_congr_fun measurableSet_Ioo fun s hs => ?_
  rw [abs_of_pos (div_pos (Real.sqrt_pos.mpr two_pos) (sq_pos_of_pos (sub_pos.mpr hs.2))),
    smul_eq_mul]

private def ds4OrdSTKernel (s t : ℝ) : ℝ :=
  (t - s) ^ 2 / (1 - s * t) ^ 4

private theorem ds4_ord_upright_unit_st_integral {T : ℝ} (hT : 0 < T)
    {f : ℝ → ℝ} (hf : Measurable f) {M : ℝ} (hM : ∀ s ∈ Ioo (0 : ℝ) 1, |f s| ≤ M) :
    ∫ y in openInterval ((-1 - T : ℝ), (0 : Space3)) ((-1 : ℝ), (0 : Space3)),
        f (deSitter4DiamondParam y ((-1 : ℝ), (0 : Space3))) ∂deSitter4Measure 1 =
      4 * Real.pi * ∫ s in Ioo (0 : ℝ) (T / (2 + T)), ∫ t in Ioo (0 : ℝ) (T / (2 + T)),
        ds4OrdSTKernel s t * f (s * t) := by
  unfold ds4OrdSTKernel
  let p0 : Event4 := ((-1 - T : ℝ), (0 : Space3))
  let x0 : Event4 := ((-1 : ℝ), (0 : Space3))
  let D : Set Event4 := openInterval p0 x0
  let α : ℝ := T / (2 + T)
  have hα0 : 0 < α := div_pos hT (by linarith)
  have hα1 : α < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have hDm : MeasurableSet D := (isOpen_openInterval p0 x0).measurableSet
  let G : Event4 → ℝ := fun y => f (deSitter4DiamondParam y x0)
  have hGm : Measurable G := by
    dsimp only [G, deSitter4DiamondParam, deSitter4DiamondInvariant]
    exact hf.comp (by fun_prop)
  let H : Event4 → ℝ := fun z => D.indicator (fun y => (y.1 ^ 4)⁻¹ * G y) (x0 + z)
  have hHm : Measurable H := by
    dsimp only [H]
    exact (((measurable_fst.pow_const 4).inv.mul hGm).indicator hDm).comp
      (measurable_const.add measurable_id)
  let M0 : ℝ := max M 0
  have hHb : ∀ z, |H z| ≤ M0 := fun z => by
    dsimp only [H]
    by_cases hz : x0 + z ∈ D
    · rw [indicator_of_mem hz, abs_mul]
      have hy1 : (x0 + z).1 < -1 := by linarith [hz.2, norm_nonneg (x0.2 - (x0 + z).2)]
      have hpow : 1 ≤ ((x0 + z).1) ^ 4 := by
        have h4 : (1 : ℝ) ^ 4 ≤ (-((x0 + z).1)) ^ 4 := pow_le_pow_left₀ zero_le_one (by linarith) 4
        linarith [show (-((x0 + z).1)) ^ 4 = ((x0 + z).1) ^ 4 by ring]
      have hinv_le : |((x0 + z).1 ^ 4)⁻¹| ≤ 1 := by
        rw [abs_of_nonneg (inv_nonneg.mpr (by positivity))]
        exact inv_le_one_of_one_le₀ hpow
      have hcp : x0 + z ∈ chronologicalPast x0 := hz.2
      have hparam := (ds4_ord_invariant_pos (by norm_num : x0.1 < 0) hcp).2.2
      exact (mul_le_mul hinv_le ((hM _ hparam).trans (le_max_left _ _)) (abs_nonneg _)
        zero_le_one).trans (by rw [one_mul])
    · rw [indicator_of_notMem hz, abs_zero]; exact le_max_right _ _
  have hHz : ∀ z : Event4, (T < |z.1| ∨ T < ‖z.2‖) → H z = 0 := fun z hz => by
    dsimp only [H]
    refine indicator_of_notMem (fun hmem => ?_) _
    have h1 : ‖(x0 + z).2 - p0.2‖ < (x0 + z).1 - p0.1 := hmem.1
    have h2 : ‖x0.2 - (x0 + z).2‖ < x0.1 - (x0 + z).1 := hmem.2
    have hz1 : -T < z.1 ∧ z.1 < 0 := by
      simp only [x0, p0, Prod.fst_add] at h1 h2
      exact ⟨by linarith [norm_nonneg ((x0 + z).2 - p0.2)],
        by linarith [norm_nonneg (x0.2 - (x0 + z).2)]⟩
    have hz2 : ‖z.2‖ < T := by
      simp only [x0, Prod.fst_add, Prod.snd_add, sub_add_cancel_left, norm_neg] at h2
      linarith
    rcases hz with hz | hz
    · rw [abs_of_neg hz1.2] at hz; linarith
    · linarith
  have hLHS : ∫ y in D, G y ∂deSitter4Measure 1 = ∫ z in pastCone, H z := by
    rw [← integral_indicator hDm, deSitter4Measure,
      integral_withDensity_eq_integral_toReal_smul
        (Measurable.ennreal_ofReal (by fun_prop))
        (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    have hcongr : (fun y : Event4 =>
        (ENNReal.ofReal ((1 * y.1) ^ 4)⁻¹).toReal • D.indicator G y) =
        D.indicator (fun y => (y.1 ^ 4)⁻¹ * G y) := by
      funext y
      by_cases hy : y ∈ D
      · rw [indicator_of_mem hy, indicator_of_mem hy, one_mul,
          ENNReal.toReal_ofReal (inv_nonneg.mpr (by positivity)), smul_eq_mul]
      · rw [indicator_of_notMem hy, indicator_of_notMem hy, smul_zero]
    rw [hcongr]
    have hh := volume_event_isAddHaar
    rw [← integral_add_left_eq_self _ x0, ← integral_indicator isOpen_pastCone.measurableSet]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    by_cases hp : z ∈ pastCone
    · rw [indicator_of_mem hp]
    · rw [indicator_of_notMem hp]
      refine indicator_of_notMem (fun hmem => hp ?_) _
      have h2 : ‖x0.2 - (x0 + z).2‖ < x0.1 - (x0 + z).1 := hmem.2
      change ‖z.2‖ < -z.1
      simpa only [x0, Prod.fst_add, Prod.snd_add, sub_add_cancel_left, norm_neg] using h2
  let e0 : Sphere2 := ⟨EuclideanSpace.single (0 : Fin 3) (1 : ℝ), by
    rw [Metric.mem_sphere, dist_zero_right, PiLp.norm_single, norm_one]⟩
  have hH_rad : ∀ (t r : ℝ) (ω : Sphere2), H (t, r • (ω : Space3)) = H (t, r • (e0 : Space3)) := by
    intro t r ω
    have hnorm : ‖r • (ω : Space3)‖ = ‖r • (e0 : Space3)‖ := by
      rw [norm_smul_sphere, norm_smul_sphere]
    have hmem_iff : x0 + (t, r • (ω : Space3)) ∈ D ↔ x0 + (t, r • (e0 : Space3)) ∈ D := by
      simp only [D, openInterval, p0, x0, mem_ofPred_eq, Prod.fst_add,
        Prod.snd_add, zero_add, sub_zero, zero_sub, norm_neg, hnorm]
    dsimp only [H]
    by_cases hm : x0 + (t, r • (e0 : Space3)) ∈ D
    · rw [indicator_of_mem (hmem_iff.mpr hm), indicator_of_mem hm]
      simp only [G, deSitter4DiamondParam, deSitter4DiamondInvariant, x0, Prod.fst_add,
        Prod.snd_add,
        zero_add, zero_sub, norm_neg, hnorm]
    · rw [indicator_of_notMem (fun h => hm (hmem_iff.mp h)), indicator_of_notMem hm]
  have hbox_int : ∀ {β : Type} [TopologicalSpace β] [T2Space β] [MeasurableSpace β]
      [OpensMeasurableSpace β] {μ : Measure β} [IsFiniteMeasureOnCompacts μ]
      {e : β → Event4} (he : Continuous e) {w : β → ℝ} (hw : Continuous w)
      {K : Set β} (hK : IsCompact K) (hKm : MeasurableSet K) (hz : ∀ a, a ∉ K → H (e a) = 0),
      Integrable (fun a => w a * coneIntegrand H (e a)) μ := by
    intro β _ _ _ _ μ _ e he w hw K hK hKm hz
    obtain ⟨W, hW⟩ := hK.exists_bound_of_continuousOn hw.continuousOn
    have hmeas : Measurable fun a => w a * coneIntegrand H (e a) :=
      hw.measurable.mul ((hHm.indicator isOpen_pastCone.measurableSet).comp he.measurable)
    have hind : (fun a => w a * coneIntegrand H (e a)) =
        K.indicator fun a => w a * coneIntegrand H (e a) := by
      funext a
      by_cases ha : a ∈ K
      · rw [indicator_of_mem ha]
      · rw [indicator_of_notMem ha, coneIntegrand]
        by_cases hp : e a ∈ pastCone
        · rw [indicator_of_mem hp, hz a ha, mul_zero]
        · rw [indicator_of_notMem hp, mul_zero]
    rw [hind]
    have : IsFiniteMeasure (μ.restrict K) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact hK.measure_lt_top⟩
    refine (integrable_indicator_iff hKm).mpr (Integrable.of_bound hmeas.aestronglyMeasurable
      (max W 0 * M0) ?_)
    filter_upwards [ae_restrict_mem hKm] with a ha
    rw [Real.norm_eq_abs, abs_mul]
    have hca : |coneIntegrand H (e a)| ≤ M0 := by
      unfold coneIntegrand
      by_cases hp : e a ∈ pastCone
      · rw [indicator_of_mem hp]; exact hHb (e a)
      · rw [indicator_of_notMem hp, abs_zero]; exact le_max_right _ _
    exact mul_le_mul ((hW a ha).trans (le_max_left _ _)) hca (abs_nonneg _) (le_max_right _ _)
  have i1 : Integrable (coneIntegrand H) := by
    simpa only [one_mul, id] using hbox_int (μ := (volume : Measure Event4)) continuous_id
      (w := fun _ => 1) continuous_const
      ((isCompact_Icc (a := -T) (b := T)).prod (isCompact_closedBall (0 : Space3) T))
      (measurableSet_Icc.prod measurableSet_closedBall) fun z hzK => hHz _ (by
        by_contra hc; rw [not_or, not_lt, not_lt] at hc
        exact hzK ⟨abs_le.mp hc.1, mem_closedBall_zero_iff.mpr hc.2⟩)
  have i2 : ∀ t : ℝ, Integrable (fun y : Space3 => coneIntegrand H (t, y)) := fun t => by
    simpa only [one_mul] using hbox_int (μ := (volume : Measure Space3))
      (e := fun y : Space3 => (t, y)) (by fun_prop) (w := fun _ => 1) continuous_const
      (isCompact_closedBall (0 : Space3) T) measurableSet_closedBall fun y hy => hHz _ (Or.inr (by
        by_contra hc; exact hy (mem_closedBall_zero_iff.mpr (not_lt.mp hc))))
  have i3 : ∀ (t : ℝ) (ω : Sphere2),
      Integrable (fun r : ℝ => r ^ 2 * coneIntegrand H (t, r • (ω : Space3))) := fun t ω =>
    hbox_int (e := fun r : ℝ => (t, r • (ω : Space3))) (by fun_prop) (w := fun r => r ^ 2)
      (by fun_prop) (isCompact_Icc (a := -T) (b := T)) measurableSet_Icc fun r hr =>
      hHz _ (Or.inr (by by_contra hc; rw [not_lt, norm_smul_sphere] at hc; exact hr (abs_le.mp hc)))
  have i5 : Integrable (fun p : ℝ × ℝ => p.2 ^ 2 * coneIntegrand H (p.1, p.2 • (e0 : Space3)))
      ((volume : Measure ℝ).prod volume) :=
    hbox_int (e := fun p : ℝ × ℝ => (p.1, p.2 • (e0 : Space3))) (by fun_prop)
      (w := fun p => p.2 ^ 2) (by fun_prop)
      ((isCompact_Icc (a := -T) (b := T)).prod (isCompact_Icc (a := -T) (b := T)))
      (measurableSet_Icc.prod measurableSet_Icc) fun p hp => hHz _ (by
        by_contra hc; rw [not_or, not_lt, not_lt, norm_smul_sphere] at hc
        exact hp ⟨abs_le.mp hc.1, abs_le.mp hc.2⟩)
  have h2eq : 2 * ∫ y in D, G y ∂deSitter4Measure 1 =
      4 * Real.pi * ∫ u in Ioi (0 : ℝ), ∫ v in Ioi (0 : ℝ),
        (v - u) ^ 2 / 2 * H ((nullMap (u, v)).1, (nullMap (u, v)).2 • (e0 : Space3)) := by
    rw [hLHS, ← integral_indicator isOpen_pastCone.measurableSet]
    change 2 * ∫ z, coneIntegrand H z = _
    rw [Measure.volume_eq_prod, integral_prod _ (by rw [← Measure.volume_eq_prod]; exact i1),
      ← integral_const_mul]
    have hstep1 : (fun t : ℝ => 2 * ∫ y : Space3, coneIntegrand H (t, y)) =
        fun t => 4 * Real.pi * ∫ r : ℝ, r ^ 2 * coneIntegrand H (t, r • (e0 : Space3)) := by
      funext t
      rw [← integral_polar_signed (i2 t) (i3 t)]
      have hc : (fun ω : Sphere2 => ∫ r : ℝ, r ^ 2 * coneIntegrand H (t, r • (ω : Space3))) =
          fun _ => ∫ r : ℝ, r ^ 2 * coneIntegrand H (t, r • (e0 : Space3)) := by
        funext ω
        refine integral_congr_ae (Eventually.of_forall fun r => ?_)
        have hpc : (t, r • (ω : Space3)) ∈ pastCone ↔ (t, r • (e0 : Space3)) ∈ pastCone := by
          simp only [pastCone, mem_ofPred_eq, norm_smul_sphere]
        dsimp only [coneIntegrand]
        by_cases hp : (t, r • (e0 : Space3)) ∈ pastCone
        · rw [indicator_of_mem (hpc.mpr hp), indicator_of_mem hp, hH_rad]
        · rw [indicator_of_notMem (fun h => hp (hpc.mp h)), indicator_of_notMem hp]
      rw [hc, integral_const, smul_eq_mul, sphereMeasure_real_univ]
    rw [hstep1, integral_const_mul, ← integral_prod _ i5]
    congr 1
    have h5' : Integrable (fun p : ℝ × ℝ =>
        (nullMap p).2 ^ 2 * coneIntegrand H ((nullMap p).1, (nullMap p).2 • (e0 : Space3)))
        volume := by
      have h := i5; rw [← Measure.volume_eq_prod, ← map_nullMap_volume] at h
      exact h.comp_measurable continuous_nullMap.measurable
    have hchange : ∫ p : ℝ × ℝ, p.2 ^ 2 * coneIntegrand H (p.1, p.2 • (e0 : Space3)) =
        ∫ p : ℝ × ℝ, (nullMap p).2 ^ 2 *
          coneIntegrand H ((nullMap p).1, (nullMap p).2 • (e0 : Space3)) := by
      conv_lhs => rw [← map_nullMap_volume]
      refine integral_map continuous_nullMap.measurable.aemeasurable ?_
      rw [map_nullMap_volume, Measure.volume_eq_prod]; exact i5.aestronglyMeasurable
    have hind : (fun p : ℝ × ℝ => (nullMap p).2 ^ 2 *
        coneIntegrand H ((nullMap p).1, (nullMap p).2 • (e0 : Space3))) =
        (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)).indicator fun p => (p.2 - p.1) ^ 2 / 2 *
          H ((nullMap p).1, (nullMap p).2 • (e0 : Space3)) := by
      funext p
      by_cases hp : p ∈ Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)
      · rw [indicator_of_mem hp, coneIntegrand,
        indicator_of_mem ((nullMap_mem_pastCone e0 p).mpr hp)]
        congr 1; simp only [nullMap]; rw [mul_pow, invSqrtTwo_sq]; ring
      · rw [indicator_of_notMem hp, coneIntegrand,
          indicator_of_notMem (fun h => hp ((nullMap_mem_pastCone e0 p).mp h)), mul_zero]
    rw [← Measure.volume_eq_prod, hchange, hind,
      integral_indicator (measurableSet_Ioi.prod measurableSet_Ioi),
      Measure.volume_eq_prod]
    rw [hind] at h5'
    refine setIntegral_prod _ ?_
    rw [← Measure.volume_eq_prod]
    exact (integrable_indicator_iff (measurableSet_Ioi.prod measurableSet_Ioi)).mp h5'
  have h2eq' : 2 * ∫ y in D, G y ∂deSitter4Measure 1 =
      2 * (4 * Real.pi * ∫ s in Ioo (0 : ℝ) α, ∫ t in Ioo (0 : ℝ) α,
        (t - s) ^ 2 / (1 - s * t) ^ 4 * f (s * t)) := by
    rw [h2eq]
    have hst : ∫ u in Ioi (0 : ℝ), ∫ v in Ioi (0 : ℝ),
        (v - u) ^ 2 / 2 * H ((nullMap (u, v)).1, (nullMap (u, v)).2 • (e0 : Space3)) =
        2 * ∫ s in Ioo (0 : ℝ) α, ∫ t in Ioo (0 : ℝ) α,
          (t - s) ^ 2 / (1 - s * t) ^ 4 * f (s * t) := by
      rw [ds4_ord_integral_Ioi_eq_Ioo_frac,
        setIntegral_congr_fun measurableSet_Ioo fun s hs => ite_eq_left hs.2]
      have hinner : ∀ s ∈ Ioo (0 : ℝ) 1,
          Real.sqrt 2 / (1 - s) ^ 2 *
            ∫ v in Ioi (0 : ℝ), (v - Real.sqrt 2 * (s / (1 - s))) ^ 2 / 2 *
              H ((nullMap (Real.sqrt 2 * (s / (1 - s)), v)).1,
                 (nullMap (Real.sqrt 2 * (s / (1 - s)), v)).2 • (e0 : Space3)) =
          (Ioo (0 : ℝ) α).indicator (fun s =>
            2 * ∫ t in Ioo (0 : ℝ) α, (t - s) ^ 2 / (1 - s * t) ^ 4 * f (s * t)) s := by
        intro s hs
        rw [ds4_ord_integral_Ioi_eq_Ioo_frac,
          setIntegral_congr_fun measurableSet_Ioo fun t ht => ite_eq_left ht.2,
          ← integral_const_mul]
        have hs1 : 0 < 1 - s := sub_pos.mpr hs.2
        have hcon : ∀ t ∈ Ioo (0 : ℝ) 1,
            Real.sqrt 2 / (1 - s) ^ 2 *
              (Real.sqrt 2 / (1 - t) ^ 2 *
                ((Real.sqrt 2 * (t / (1 - t)) - Real.sqrt 2 * (s / (1 - s))) ^ 2 / 2 *
                  H ((nullMap (Real.sqrt 2 * (s / (1 - s)), Real.sqrt 2 * (t / (1 - t)))).1,
                     (nullMap (Real.sqrt 2 * (s / (1 - s)), Real.sqrt 2 * (t / (1 - t)))).2 •
                       (e0 : Space3)))) =
            (Ioo (0 : ℝ) α).indicator (fun _ =>
              (Ioo (0 : ℝ) α).indicator (fun t =>
                2 * ((t - s) ^ 2 / (1 - s * t) ^ 4 * f (s * t))) t) s := by
          intro t ht
          have ht1 : 0 < 1 - t := sub_pos.mpr ht.2
          have hp1 : 0 < 1 - s * t := by nlinarith [hs.1, hs.2, ht.1, ht.2]
          have hi : invSqrtTwo * Real.sqrt 2 = 1 :=
            inv_mul_cancel₀ (Real.sqrt_pos.mpr two_pos).ne'
          have hpt : x0 + ((nullMap (Real.sqrt 2 * (s / (1 - s)), Real.sqrt 2 * (t / (1 - t)))).1,
              (nullMap (Real.sqrt 2 * (s / (1 - s)), Real.sqrt 2 * (t / (1 - t)))).2 •
                (e0 : Space3)) = ds4PointST (e0 : Space3) s t := by
            refine Prod.ext ?_ ?_
            · simp only [x0, nullMap, ds4PointST, Prod.fst_add]
              rw [← mul_add, ← mul_assoc, hi, one_mul]; ring
            · simp only [x0, nullMap, ds4PointST, Prod.snd_add, zero_add]
              congr 1; rw [← mul_sub, ← mul_assoc, hi, one_mul]
          have hmem_iff : ds4PointST (e0 : Space3) s t ∈ D ↔ s < α ∧ t < α := by
            simp only [D, openInterval, p0, x0, mem_ofPred_eq, ds4PointST,
              sub_zero, zero_sub, norm_neg, norm_smul_sphere]
            have hu_pos : 0 < s / (1 - s) := div_pos hs.1 hs1
            have hv_pos : 0 < t / (1 - t) := div_pos ht.1 ht1
            have h2_always : |t / (1 - t) - s / (1 - s)| <
                -1 - -(1 + s / (1 - s) + t / (1 - t)) := by
              rw [abs_lt]; constructor <;> linarith
            rw [and_iff_left h2_always, abs_lt]
            constructor
            · rintro ⟨h1, h2⟩
              have hlt_s : 2 * (s / (1 - s)) < T := by linarith
              have hlt_t : 2 * (t / (1 - t)) < T := by linarith
              have hs_lt : s < α := by
                dsimp only [α]; rw [lt_div_iff₀ (by linarith)]
                have := (div_lt_iff₀ hs1).mp (show s / (1 - s) < T / 2 by linarith); linarith
              have ht_lt : t < α := by
                dsimp only [α]; rw [lt_div_iff₀ (by linarith)]
                have := (div_lt_iff₀ ht1).mp (show t / (1 - t) < T / 2 by linarith); linarith
              exact ⟨hs_lt, ht_lt⟩
            · rintro ⟨hs_lt, ht_lt⟩
              have hs2 : 2 * (s / (1 - s)) < T := by
                dsimp only [α] at hs_lt; rw [lt_div_iff₀ (by linarith)] at hs_lt
                have : s / (1 - s) < T / 2 := (div_lt_iff₀ hs1).mpr (by linarith); linarith
              have ht2 : 2 * (t / (1 - t)) < T := by
                dsimp only [α] at ht_lt; rw [lt_div_iff₀ (by linarith)] at ht_lt
                have : t / (1 - t) < T / 2 := (div_lt_iff₀ ht1).mpr (by linarith); linarith
              constructor <;> linarith
          dsimp only [H]
          rw [hpt]
          by_cases hst_mem : s < α ∧ t < α
          · rw [indicator_of_mem (hmem_iff.mpr hst_mem),
              indicator_of_mem (show s ∈ Ioo 0 α from ⟨hs.1, hst_mem.1⟩),
              indicator_of_mem (show t ∈ Ioo 0 α from ⟨ht.1, hst_mem.2⟩)]
            have hfst : (ds4PointST (e0 : Space3) s t).1 = -((1 - s * t) / ((1 - s) * (1 - t))) :=
              by
              simp only [ds4PointST]; field_simp [hs1.ne', ht1.ne']; ring
            have hparam : deSitter4DiamondParam (ds4PointST (e0 : Space3) s t) x0 = s * t := by
              have hinv_eq : deSitter4DiamondInvariant (ds4PointST (e0 : Space3) s t) x0 =
                  s * t / (1 - s * t) := by
                unfold deSitter4DiamondInvariant
                rw [hfst]
                simp only [x0, ds4PointST, zero_sub, norm_neg, norm_smul_sphere, sq_abs]
                field_simp [hs1.ne', ht1.ne', hp1.ne']
                ring
              unfold deSitter4DiamondParam
              rw [hinv_eq]
              field_simp [hp1.ne']
              ring
            dsimp only [G]
            rw [hparam, hfst]
            have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt two_pos.le
            have hsub : Real.sqrt 2 * (t / (1 - t)) - Real.sqrt 2 * (s / (1 - s)) =
                Real.sqrt 2 * ((t - s) / ((1 - s) * (1 - t))) := by
              field_simp [hs1.ne', ht1.ne']; ring
            rw [hsub, mul_pow, hsq2]
            have hprod : Real.sqrt 2 / (1 - s) ^ 2 * (Real.sqrt 2 / (1 - t) ^ 2) =
                2 / ((1 - s) ^ 2 * (1 - t) ^ 2) := by
              rw [div_mul_div_comm, ← sq, hsq2]
            calc Real.sqrt 2 / (1 - s) ^ 2 * (Real.sqrt 2 / (1 - t) ^ 2 *
                  (2 * ((t - s) / ((1 - s) * (1 - t))) ^ 2 / 2 *
                    (((-((1 - s * t) / ((1 - s) * (1 - t)))) ^ 4)⁻¹ * f (s * t))))
                = (Real.sqrt 2 / (1 - s) ^ 2 * (Real.sqrt 2 / (1 - t) ^ 2)) *
                    ((t - s) / ((1 - s) * (1 - t))) ^ 2 *
                    ((-((1 - s * t) / ((1 - s) * (1 - t)))) ^ 4)⁻¹ * f (s * t) := by ring
              _ = 2 / ((1 - s) ^ 2 * (1 - t) ^ 2) * ((t - s) / ((1 - s) * (1 - t))) ^ 2 *
                    ((-((1 - s * t) / ((1 - s) * (1 - t)))) ^ 4)⁻¹ * f (s * t) := by rw [hprod]
              _ = 2 * ((t - s) ^ 2 / (1 - s * t) ^ 4 * f (s * t)) := by
                  field_simp [hs1.ne', ht1.ne', hp1.ne']
          · rw [indicator_of_notMem (fun h =>
            hst_mem (hmem_iff.mp h)), mul_zero, mul_zero, mul_zero]
            by_cases hsα : s < α
            · have htα : t ∉ Ioo (0 : ℝ) α := fun h => hst_mem ⟨hsα, h.2⟩
              rw [indicator_of_mem (show s ∈ Ioo 0 α from ⟨hs.1, hsα⟩), indicator_of_notMem htα]
            · have hsα' : s ∉ Ioo (0 : ℝ) α := fun h => hsα h.2
              rw [indicator_of_notMem hsα']
        rw [setIntegral_congr_fun measurableSet_Ioo hcon]
        by_cases hsα : s ∈ Ioo (0 : ℝ) α
        · rw [indicator_of_mem hsα]
          simp only [indicator_of_mem hsα]
          rw [setIntegral_indicator measurableSet_Ioo,
            inter_eq_right.mpr (Ioo_subset_Ioo_right hα1.le), integral_const_mul]
        · rw [indicator_of_notMem hsα]
          simp only [indicator_of_notMem hsα, integral_zero]
      rw [setIntegral_congr_fun measurableSet_Ioo hinner,
        setIntegral_indicator measurableSet_Ioo,
        inter_eq_right.mpr (Ioo_subset_Ioo_right hα1.le), integral_const_mul]
    rw [hst]; ring
  linarith

private theorem ds4_ord_st_square_to_1d_p {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {f : ℝ → ℝ} (hf : Measurable f) {M : ℝ} (hM : ∀ s ∈ Ioo (0 : ℝ) 1, |f s| ≤ M) :
    4 * Real.pi * ∫ s in Ioo (0 : ℝ) α, ∫ t in Ioo (0 : ℝ) α,
        ds4OrdSTKernel s t * f (s * t) =
      ∫ p in Ioo (0 : ℝ) (α ^ 2), ds4OrdKernel (α ^ 2) p * f p := by
  unfold ds4OrdSTKernel ds4OrdKernel
  have h1α2 : 0 < 1 - α ^ 2 := by nlinarith
  let M0 : ℝ := max M 0
  have hsq_int : IntegrableOn (fun w : ℝ × ℝ =>
    (w.2 - w.1) ^ 2 / (1 - w.1 * w.2) ^ 4 * f (w.1 * w.2))
      (Ioo (0 : ℝ) α ×ˢ Ioo (0 : ℝ) α) := by
    have hmeas : Measurable fun w : ℝ × ℝ =>
        (w.2 - w.1) ^ 2 / (1 - w.1 * w.2) ^ 4 * f (w.1 * w.2) :=
      (by fun_prop : Measurable fun w : ℝ × ℝ => (w.2 - w.1) ^ 2 / (1 - w.1 * w.2) ^ 4).mul
        (hf.comp (measurable_fst.mul measurable_snd))
    have hvol_sq : (volume : Measure (ℝ × ℝ)) (Ioo (0 : ℝ) α ×ˢ Ioo (0 : ℝ) α) ≠ ⊤ := by
      rw [Measure.volume_eq_prod, Measure.prod_prod]
      exact (ENNReal.mul_lt_top measure_Ioo_lt_top measure_Ioo_lt_top).ne
    refine (integrableOn_const (hs := hvol_sq)
      (C := α ^ 2 / (1 - α ^ 2) ^ 4 * M0)).mono' hmeas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)] with w hw
    rw [Real.norm_eq_abs, abs_mul, abs_div, abs_of_nonneg (sq_nonneg _),
      abs_of_pos (pow_pos (by nlinarith [hw.1.1, hw.1.2, hw.2.1, hw.2.2,
        hα1] : 0 < 1 - w.1 * w.2) 4)]
    have hdiff : (w.2 - w.1) ^ 2 ≤ α ^ 2 := by
      have h1 : |w.2 - w.1| ≤ α :=
        abs_le.mpr ⟨by linarith [hw.1.2, hw.2.1], by linarith [hw.1.1, hw.2.2]⟩
      have h2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
      simpa only [sq_abs] using h2
    have hden : (1 - α ^ 2) ^ 4 ≤ (1 - w.1 * w.2) ^ 4 :=
      pow_le_pow_left₀ h1α2.le (by nlinarith [hw.1.1, hw.1.2, hw.2.1, hw.2.2]) 4
    have hrat : (w.2 - w.1) ^ 2 / (1 - w.1 * w.2) ^ 4 ≤ α ^ 2 / (1 - α ^ 2) ^ 4 :=
      div_le_div₀ (sq_nonneg α) hdiff (pow_pos h1α2 4) hden
    have hmem : w.1 * w.2 ∈ Ioo (0 : ℝ) 1 :=
      ⟨mul_pos hw.1.1 hw.2.1, by nlinarith [hw.1.1, hw.1.2, hw.2.1, hw.2.2, hα1]⟩
    exact mul_le_mul hrat ((hM _ hmem).trans (le_max_left _ _)) (abs_nonneg _) (by positivity)
  have hswap1 : ∫ s in Ioo (0 : ℝ) α, ∫ t in Ioo (0 : ℝ) α,
      (t - s) ^ 2 / (1 - s * t) ^ 4 * f (s * t) =
      ∫ t in Ioo (0 : ℝ) α, ∫ s in Ioo (0 : ℝ) α,
        (t - s) ^ 2 / (1 - s * t) ^ 4 * f (s * t) :=
    integral_integral_swap (by rw [Measure.prod_restrict, ← Measure.volume_eq_prod]; exact hsq_int)
  rw [hswap1]
  let K : ℝ × ℝ → ℝ := fun tp =>
    (Ioo (0 : ℝ) (α * tp.1)).indicator (fun p =>
      (tp.1 - p / tp.1) ^ 2 / (tp.1 * (1 - p) ^ 4) * f p) tp.2
  have hsub_inner : ∀ t ∈ Ioo (0 : ℝ) α,
      (∫ s in Ioo (0 : ℝ) α, (t - s) ^ 2 / (1 - s * t) ^ 4 * f (s * t)) =
      ∫ p in Ioo (0 : ℝ) (α ^ 2), K (t, p) := by
    intro t ht
    have hcomp := intervalIntegral.integral_comp_mul_left
      (fun p : ℝ => (t - p / t) ^ 2 / (1 - p) ^ 4 * f p) (a := (0 : ℝ)) (b := α) ht.1.ne'
    simp only [mul_zero, smul_eq_mul] at hcomp
    have hcon : ∀ s ∈ Ioo (0 : ℝ) α,
        (t - s) ^ 2 / (1 - s * t) ^ 4 * f (s * t) =
        (t - t * s / t) ^ 2 / (1 - t * s) ^ 4 * f (t * s) := fun s _ => by
      rw [mul_div_cancel_left₀ s ht.1.ne', mul_comm s t]
    rw [setIntegral_congr_fun measurableSet_Ioo hcon,
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hα0.le,
      hcomp, intervalIntegral.integral_of_le (mul_pos ht.1 hα0).le,
      integral_Ioc_eq_integral_Ioo, ← integral_const_mul, mul_comm t α]
    have heq_sub : Ioo (0 : ℝ) (α ^ 2) ∩ Ioo (0 : ℝ) (α * t) = Ioo (0 : ℝ) (α * t) :=
      inter_eq_right.mpr (Ioo_subset_Ioo_right (by nlinarith [ht.2]))
    rw [← heq_sub, ← setIntegral_indicator measurableSet_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun p _ => ?_
    dsimp only [K]
    by_cases hp : p ∈ Ioo (0 : ℝ) (α * t)
    · rw [indicator_of_mem hp, indicator_of_mem hp]; simp only [div_eq_mul_inv, mul_inv]; ring
    · rw [indicator_of_notMem hp, indicator_of_notMem hp]
  rw [setIntegral_congr_fun measurableSet_Ioo hsub_inner]
  have hK_int : Integrable K (((volume : Measure ℝ).restrict (Ioo (0 : ℝ) α)).prod
      ((volume : Measure ℝ).restrict (Ioo (0 : ℝ) (α ^ 2)))) := by
    have hS : MeasurableSet {tp : ℝ × ℝ | 0 < tp.2 ∧ tp.2 < α * tp.1} :=
      (measurableSet_lt (measurable_const : Measurable fun _ : ℝ × ℝ =>
        (0 : ℝ)) measurable_snd).inter
        (measurableSet_lt measurable_snd
          ((measurable_const : Measurable fun _ : ℝ × ℝ => α).mul measurable_fst))
    have hK_eq : K = {tp : ℝ × ℝ | 0 < tp.2 ∧ tp.2 < α * tp.1}.indicator
        (fun tp => (tp.1 - tp.2 / tp.1) ^ 2 / (tp.1 * (1 - tp.2) ^ 4) * f tp.2) := by
      funext tp
      by_cases h : tp.2 ∈ Ioo (0 : ℝ) (α * tp.1)
      · dsimp only [K]
        rw [indicator_of_mem h,
          indicator_of_mem (show tp ∈ {tp : ℝ × ℝ | 0 < tp.2 ∧ tp.2 < α * tp.1} from h)]
      · dsimp only [K]
        rw [indicator_of_notMem h,
          indicator_of_notMem (show tp ∉ {tp : ℝ × ℝ | 0 < tp.2 ∧ tp.2 < α * tp.1} from h)]
    have hKm : Measurable K := by
      rw [hK_eq]
      exact ((by fun_prop : Measurable fun tp : ℝ × ℝ =>
        (tp.1 - tp.2 / tp.1) ^ 2 / (tp.1 * (1 - tp.2) ^ 4)).mul
        (hf.comp measurable_snd)).indicator hS
    refine ⟨hKm.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral, lintegral_prod _ hKm.eNorm.aemeasurable]
    have hM0_nn : 0 ≤ M0 := le_max_right M 0
    have hinner_bd : ∀ t ∈ Ioo (0 : ℝ) α,
        ∫⁻ p in Ioo (0 : ℝ) (α ^ 2), ‖K (t, p)‖ₑ ≤
          ENNReal.ofReal (α ^ 3 / (1 - α ^ 2) ^ 4 * M0) := by
      intro t ht
      have ht0 : 0 < t := ht.1
      have hsub : Ioo (0 : ℝ) (α * t) ⊆ Ioo (0 : ℝ) (α ^ 2) :=
        Ioo_subset_Ioo_right (by nlinarith [ht.2])
      calc ∫⁻ p in Ioo (0 : ℝ) (α ^ 2), ‖K (t, p)‖ₑ
          ≤ ∫⁻ p in Ioo (0 : ℝ) (α ^ 2),
              (Ioo (0 : ℝ) (α * t)).indicator
                (fun _ => ENNReal.ofReal (α ^ 2 / (t * (1 - α ^ 2) ^ 4) * M0)) p := by
            refine setLIntegral_mono' measurableSet_Ioo fun p hp => ?_
            dsimp only [K]
            by_cases hpt : p ∈ Ioo (0 : ℝ) (α * t)
            · rw [indicator_of_mem hpt, indicator_of_mem hpt, Real.eNorm_eq_ofReal_abs]
              refine ENNReal.ofReal_le_ofReal ?_
              have hpt_lt : p / t < α := (div_lt_iff₀ ht.1).mpr (by linarith [hpt.2])
              have hdiff : (t - p / t) ^ 2 ≤ α ^ 2 := by
                have h1 : |t - p / t| ≤ α := abs_le.mpr
                  ⟨by linarith [ht.1, hpt_lt], by linarith [ht.2, div_pos hpt.1 ht.1]⟩
                have h2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
                simpa only [sq_abs] using h2
              have hp1 : 0 < 1 - p := by nlinarith [hp.2, h1α2]
              have hden : t * (1 - α ^ 2) ^ 4 ≤ t * (1 - p) ^ 4 :=
                mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h1α2.le (by linarith [hp.2]) 4) ht.1.le
              rw [abs_mul, abs_div, abs_of_nonneg (sq_nonneg _),
                abs_of_pos (mul_pos ht.1 (pow_pos hp1 4))]
              exact mul_le_mul (div_le_div₀ (sq_nonneg α) hdiff (mul_pos ht.1
                (pow_pos h1α2 4)) hden)
                ((hM p ⟨hp.1, hp.2.trans (by nlinarith)⟩).trans (le_max_left _ _))
                (abs_nonneg _) (by positivity)
            · rw [indicator_of_notMem hpt, indicator_of_notMem hpt, eNorm_zero]
        _ = ENNReal.ofReal (α ^ 2 / (t * (1 - α ^ 2) ^ 4) * M0) *
              volume (Ioo (0 : ℝ) (α * t)) := by
            rw [setLIntegral_indicator measurableSet_Ioo, inter_eq_left.mpr hsub,
              setLIntegral_const]
        _ = ENNReal.ofReal (α ^ 3 / (1 - α ^ 2) ^ 4 * M0) := by
            rw [Real.volume_Ioo, sub_zero, ← ENNReal.ofReal_mul (by positivity)]
            congr 1; field_simp [ht.1.ne']
    calc ∫⁻ t in Ioo (0 : ℝ) α, ∫⁻ p in Ioo (0 : ℝ) (α ^ 2), ‖K (t, p)‖ₑ
        ≤ ∫⁻ _t in Ioo (0 : ℝ) α, ENNReal.ofReal (α ^ 3 / (1 - α ^ 2) ^ 4 * M0) :=
          setLIntegral_mono' measurableSet_Ioo hinner_bd
      _ < ⊤ := by
          rw [setLIntegral_const]
          exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_Ioo_lt_top
  rw [integral_integral_swap hK_int, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioo fun p hp => ?_
  have h1p : 0 < 1 - p := by nlinarith [hp.2, h1α2]
  have hpα_lt : p / α < α := (div_lt_iff₀ hα0).mpr (by linarith [hp.2])
  have hpα_pos : 0 < p / α := div_pos hp.1 hα0
  have hinner_t : (∫ t in Ioo (0 : ℝ) α, K (t, p)) =
      (1 / (1 - p) ^ 4 * f p) * ∫ t in Ioo (p / α) α, (t - p / t) ^ 2 / t := by
    have hcon : EqOn (fun t => K (t, p))
        ((Ioo (p / α) α).indicator fun t =>
          (1 / (1 - p) ^ 4 * f p) * ((t - p / t) ^ 2 / t)) (Ioo (0 : ℝ) α) := by
      intro t ht
      dsimp only [K]
      have hiff : p ∈ Ioo (0 : ℝ) (α * t) ↔ t ∈ Ioo (p / α) α := by
        simp only [mem_Ioo, hp.1, true_and, ht.2, and_true, div_lt_iff₀ hα0, mul_comm t α]
      by_cases h : t ∈ Ioo (p / α) α
      · rw [indicator_of_mem (hiff.mpr h), indicator_of_mem h]
        field_simp [ht.1.ne', h1p.ne']
      · rw [indicator_of_notMem (fun hm => h (hiff.mp hm)), indicator_of_notMem h]
    have hsub_t : Ioo (p / α) α ⊆ Ioo (0 : ℝ) α := fun t ht => ⟨hpα_pos.trans ht.1, ht.2⟩
    rw [setIntegral_congr_fun measurableSet_Ioo hcon, setIntegral_indicator measurableSet_Ioo,
      inter_eq_right.mpr hsub_t, integral_const_mul]
  have hftc : ∫ t in Ioo (p / α) α, (t - p / t) ^ 2 / t =
      α ^ 2 - p ^ 2 / α ^ 2 + 2 * p * Real.log (p / α ^ 2) := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hpα_lt.le]
    let G : ℝ → ℝ := fun t => t ^ 2 / 2 - 2 * p * Real.log t - p ^ 2 / (2 * t ^ 2)
    have hder : ∀ t ∈ uIcc (p / α) α, HasDerivAt G ((t - p / t) ^ 2 / t) t := by
      intro t ht
      rw [uIcc_of_le hpα_lt.le] at ht
      have ht0 : 0 < t := hpα_pos.trans_le ht.1
      have h1 : HasDerivAt (fun x : ℝ => x ^ 2 / 2) t t := by
        have := (hasDerivAt_pow 2 t).div_const 2
        refine this.congr_deriv ?_
        simp
      have h2 : HasDerivAt (fun x : ℝ => 2 * p * Real.log x) (2 * p / t) t := by
        have := (Real.hasDerivAt_log ht0.ne').const_mul (2 * p)
        exact this.congr_deriv (by ring)
      have h3 : HasDerivAt (fun x : ℝ => p ^ 2 / (2 * x ^ 2)) (-(p ^ 2) / t ^ 3) t := by
        have hd : HasDerivAt (fun x : ℝ => 2 * x ^ 2) (4 * t) t := by
          have := (hasDerivAt_pow 2 t).const_mul 2
          refine this.congr_deriv ?_
          simp; ring
        exact ((hasDerivAt_const t (p ^ 2)).div hd (by positivity)).congr_deriv
          (by field_simp [ht0.ne']; ring)
      exact ((h1.sub h2).sub h3).congr_deriv (by field_simp [ht0.ne']; ring)
    have hcont : ContinuousOn (fun t : ℝ => (t - p / t) ^ 2 / t) (uIcc (p / α) α) := by
      rw [uIcc_of_le hpα_lt.le]
      have hne : ∀ t ∈ Icc (p / α) α, t ≠ 0 := fun t ht => (hpα_pos.trans_le ht.1).ne'
      exact ((continuousOn_id.sub (continuousOn_const.div continuousOn_id hne)).pow 2).div
        continuousOn_id hne
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder hcont.intervalIntegrable]
    dsimp only [G]
    rw [Real.log_div hp.1.ne' hα0.ne', Real.log_div hp.1.ne' (pow_ne_zero 2 hα0.ne'),
      Real.log_pow]
    push_cast
    field_simp [hα0.ne', hp.1.ne']
    ring
  rw [hinner_t, hftc]
  ring

private theorem ds4_ord_upright_unit_pushforward {T : ℝ} (hT : 0 < T)
    {f : ℝ → ℝ} (hf : Measurable f) {M : ℝ} (hM : ∀ s ∈ Ioo (0 : ℝ) 1, |f s| ≤ M) :
    let qT := (T / (2 + T)) ^ 2
    (∫ y in openInterval ((-1 - T : ℝ), (0 : Space3)) ((-1 : ℝ), (0 : Space3)),
        f (deSitter4DiamondParam y ((-1 : ℝ), (0 : Space3))) ∂deSitter4Measure 1 =
      ∫ p in Ioo (0 : ℝ) qT, ds4OrdKernel qT p * f p) ∧
    (∫ x in openInterval ((-1 - T : ℝ), (0 : Space3)) ((-1 : ℝ), (0 : Space3)),
        f (deSitter4DiamondParam ((-1 - T : ℝ), (0 : Space3)) x) ∂deSitter4Measure 1 =
      ∫ p in Ioo (0 : ℝ) qT, ds4OrdKernel qT p * f p) := by
  intro qT
  have hα0 : 0 < T / (2 + T) := div_pos hT (by linarith)
  have hα1 : T / (2 + T) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have hright : ∫ y in openInterval ((-1 - T : ℝ), (0 : Space3)) ((-1 : ℝ), (0 : Space3)),
      f (deSitter4DiamondParam y ((-1 : ℝ), (0 : Space3))) ∂deSitter4Measure 1 =
      ∫ p in Ioo (0 : ℝ) qT, ds4OrdKernel qT p * f p := by
    rw [ds4_ord_upright_unit_st_integral hT hf hM, ds4_ord_st_square_to_1d_p hα0 hα1 hf hM]
  refine ⟨hright, ?_⟩
  let p0 : Event4 := ((-1 - T : ℝ), (0 : Space3))
  let x0 : Event4 := ((-1 : ℝ), (0 : Space3))
  let inv : Event4 → Event4 := fun z => (z.1 ^ 2 - ‖z.2‖ ^ 2)⁻¹ • z
  have hx0_cone : x0 ∈ pastCone := by change ‖(0 : Space3)‖ < -(-1 : ℝ); simp
  have hp0x0 : p0 ∈ chronologicalPast x0 := by
    change ‖(0 : Space3) - 0‖ < -1 - (-1 - T); simp [hT]
  have hsub : openInterval p0 x0 ⊆ pastCone := fun z hz => by
    have h2 : ‖(0 : Space3) - z.2‖ < -1 - z.1 := hz.2
    simp only [zero_sub, norm_neg] at h2
    change ‖z.2‖ < -z.1; linarith
  have hinv_x0 : inv x0 = x0 := by
    refine Prod.ext ?_ ?_ <;> simp [inv, x0]
  have hinv_p0 : inv p0 = ((-(1 + T)⁻¹ : ℝ), (0 : Space3)) := by
    refine Prod.ext ?_ ?_
    · simp only [inv, p0, norm_zero, Prod.smul_fst, smul_eq_mul]
      have h1T : 1 + T ≠ 0 := by linarith
      have hsq : (-1 - T) ^ 2 - (0 : ℝ) ^ 2 = (1 + T) ^ 2 := by ring
      rw [hsq]; field_simp [h1T]; ring
    · simp [inv, p0]
  have h1T : 0 < 1 + T := by linarith
  have hsc_x0 : ((1 + T) * (inv x0).1, (0 : Space3) + (1 + T) • (inv x0).2) = p0 := by
    rw [hinv_x0]; refine Prod.ext ?_ ?_ <;> simp [x0, p0]; ring
  have hsc_p0 : ((1 + T) * (inv p0).1, (0 : Space3) + (1 + T) • (inv p0).2) = x0 := by
    rw [hinv_p0]; refine Prod.ext ?_ ?_
    · simp only [x0]; field_simp [h1T.ne']
    · simp [x0]
  have hF_meas : Measurable fun x : Event4 => f (deSitter4DiamondParam p0 x) :=
    hf.comp (by unfold deSitter4DiamondParam deSitter4DiamondInvariant; fun_prop)
  have himg1 : (fun z : Event4 => ((1 + T) * z.1, (0 : Space3) + (1 + T) • z.2)) ''
      openInterval (inv x0) (inv p0) = openInterval p0 x0 := by
    rw [ds4_ord_scaleTranslate_image_openInterval h1T 0, hsc_x0, hsc_p0]
  have himg2 : (fun z : Event4 =>
      if 0 < z.1 ^ 2 - ‖z.2‖ ^ 2 then (z.1 ^ 2 - ‖z.2‖ ^ 2)⁻¹ • z else 0) ''
      openInterval p0 x0 = openInterval (inv x0) (inv p0) := by
    have hp0_cone : p0 ∈ pastCone := by change ‖(0 : Space3)‖ < -(-1 - T); simp; linarith
    have h := ds4_ord_inv_image_openInterval hx0_cone hp0x0
    unfold ds4InvMap at h
    rw [ite_eq_left (ds4_ord_inv_basic hx0_cone).1,
      ite_eq_left (ds4_ord_inv_basic hp0_cone).1] at h
    exact h
  have hstep : ∫ x in openInterval p0 x0, f (deSitter4DiamondParam p0 x) ∂deSitter4Measure 1 =
      ∫ y in openInterval p0 x0, f (deSitter4DiamondParam y x0) ∂deSitter4Measure 1 := by
    have hF2 : Measurable fun z : Event4 =>
        f (deSitter4DiamondParam p0 ((1 + T) * z.1, (0 : Space3) + (1 + T) • z.2)) :=
      hF_meas.comp (by fun_prop)
    have h1 := ds4_ord_integral_scaleTranslate h1T 0
      (isOpen_openInterval (inv x0) (inv p0)).measurableSet hF_meas
    rw [himg1] at h1
    have h2 := ds4_ord_inv_setIntegral (isOpen_openInterval p0 x0).measurableSet hsub hF2
    rw [himg2] at h2
    rw [h1, h2]
    refine setIntegral_congr_fun (isOpen_openInterval p0 x0).measurableSet fun y hy => ?_
    rw [ite_eq_left (ds4_ord_inv_basic (hsub hy)).1]
    have hinv_eq : deSitter4DiamondInvariant p0
        ((1 + T) * (inv y).1, (0 : Space3) + (1 + T) • (inv y).2) =
        deSitter4DiamondInvariant y x0 := by
      rw [← hsc_x0, ds4_ord_invariant_scaleTranslate h1T 0,
        (ds4_ord_inv_invariant hx0_cone (hsub hy)).1, ds4_ord_invariant_symm]
    unfold deSitter4DiamondParam
    rw [hinv_eq]
  rw [hstep, hright]

private theorem ds4_ord_diamond_pushforward {p q : Event4} (hq : q.1 < 0)
    (hpq : p ∈ chronologicalPast q) {f : ℝ → ℝ} (hf : Measurable f)
    {M : ℝ} (hM : ∀ s ∈ Ioo (0 : ℝ) 1, |f s| ≤ M) :
    let qD := deSitter4DiamondParam p q
    ∫ y in openInterval p q, f (deSitter4DiamondParam y q) ∂deSitter4Measure 1 =
      ∫ s in Ioo (0 : ℝ) qD, ds4OrdKernel qD s * f s := by
  intro qD
  let lam : ℝ := -q.1
  have hlam : 0 < lam := neg_pos.mpr hq
  let T : ℝ := (q.1 - p.1) / lam
  let dvec : Space3 := lam⁻¹ • (p.2 - q.2)
  have hpq_lt : ‖q.2 - p.2‖ < q.1 - p.1 := hpq
  have hT_pos : 0 < T := div_pos (by linarith [norm_nonneg (q.2 - p.2)]) hlam
  have hd_lt : ‖dvec‖ < T := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hlam.le), norm_sub_rev, inv_mul_eq_div]
    exact div_lt_div_of_pos_right hpq_lt hlam
  let p1 : Event4 := (-1 - T, dvec)
  let q1 : Event4 := (-1, 0)
  have hmap_p : (lam * p1.1, q.2 + lam • p1.2) = p := by
    refine Prod.ext ?_ ?_
    · change lam * (-1 - (q.1 - p.1) / lam) = p.1; field_simp [hlam.ne']; simp only [lam]; ring
    · change q.2 + lam • (lam⁻¹ • (p.2 - q.2)) = p.2
      rw [smul_smul, mul_inv_cancel₀ hlam.ne', one_smul, add_sub_cancel]
  have hmap_q : (lam * q1.1, q.2 + lam • q1.2) = q := by
    refine Prod.ext ?_ ?_
    · change lam * (-1) = q.1; simp only [lam]; ring
    · change q.2 + lam • (0 : Space3) = q.2; simp
  have himg1 : (fun z : Event4 => (lam * z.1, q.2 + lam • z.2)) '' openInterval p1 q1 =
      openInterval p q := by
    rw [ds4_ord_scaleTranslate_image_openInterval hlam q.2, hmap_p, hmap_q]
  have hinv_1 : deSitter4DiamondInvariant p1 q1 = deSitter4DiamondInvariant p q := by
    have hi := ds4_ord_invariant_scaleTranslate hlam q.2 p1 q1
    rw [hmap_p, hmap_q] at hi
    exact hi.symm
  have hFR_meas : ∀ b : Event4, Measurable fun y : Event4 => f (deSitter4DiamondParam y b) :=
    fun b => hf.comp (by unfold deSitter4DiamondParam deSitter4DiamondInvariant; fun_prop)
  have hFL_meas : ∀ a : Event4, Measurable fun x : Event4 => f (deSitter4DiamondParam a x) :=
    fun a => hf.comp (by unfold deSitter4DiamondParam deSitter4DiamondInvariant; fun_prop)
  have hred1_R : ∫ y in openInterval p q, f (deSitter4DiamondParam y q) ∂deSitter4Measure 1 =
      ∫ y in openInterval p1 q1, f (deSitter4DiamondParam y q1) ∂deSitter4Measure 1 := by
    rw [← himg1, ds4_ord_integral_scaleTranslate hlam q.2
      (isOpen_openInterval p1 q1).measurableSet (hFR_meas q)]
    refine setIntegral_congr_fun (isOpen_openInterval p1 q1).measurableSet fun y _ => ?_
    have hi := ds4_ord_invariant_scaleTranslate hlam q.2 y q1
    rw [hmap_q] at hi
    unfold deSitter4DiamondParam
    rw [hi]
  rw [hred1_R]
  by_cases hd0 : dvec = 0
  · have hqD_eq : qD = (T / (2 + T)) ^ 2 := by
      have hsig : deSitter4DiamondInvariant p q = T ^ 2 / (4 * (1 + T)) := by
        rw [← hinv_1]
        unfold deSitter4DiamondInvariant
        simp only [p1, q1, hd0, sub_self, norm_zero]
        have h1T : 1 + T ≠ 0 := by linarith
        have h1Tn : -1 - T ≠ 0 := by linarith
        field_simp [h1T, h1Tn]; ring
      dsimp only [qD]
      unfold deSitter4DiamondParam
      rw [hsig]
      have h1T : 1 + T ≠ 0 := by linarith
      have h2T : 2 + T ≠ 0 := by linarith
      have hden : 1 + T ^ 2 / (4 * (1 + T)) = (2 + T) ^ 2 / (4 * (1 + T)) := by
        field_simp [h1T]; ring
      rw [hden]
      field_simp [h1T, h2T]
    rw [hqD_eq]
    simp only [p1, q1, hd0]
    exact (ds4_ord_upright_unit_pushforward hT_pos hf hM).1
  · let d : ℝ := ‖dvec‖
    have hd_pos : 0 < d := norm_pos_iff.mpr hd0
    have hdisc_pos : 0 < ((T - d) * (T + d + 2)) * ((T + d) * (T - d + 2)) := by
      have h1 : 0 < T - d := sub_pos.mpr hd_lt
      have h2 : 0 < T + d + 2 := by linarith
      have h3 : 0 < T + d := by linarith
      have h4 : 0 < T - d + 2 := by linarith
      positivity
    let B : ℝ := T ^ 2 + 2 * T - d ^ 2
    let r : ℝ := Real.sqrt (((T - d) * (T + d + 2)) * ((T + d) * (T - d + 2)))
    have hr_sq : r ^ 2 = B ^ 2 - 4 * d ^ 2 := by
      have hsq := Real.sq_sqrt hdisc_pos.le
      change r ^ 2 = _ at hsq; rw [hsq]; dsimp only [B]; ring
    have hB_gt : 2 * d < B := by dsimp only [B]; nlinarith [sub_pos.mpr hd_lt]
    have hr_lt_B : r < B := by nlinarith [Real.sqrt_pos.mpr hdisc_pos]
    let α : ℝ := (B - r) / (2 * d)
    have hα_pos : 0 < α := div_pos (by linarith) (by linarith)
    have hα_lt1 : α < 1 := by
      rw [div_lt_one (by linarith)]
      have h1 : (B - 2 * d) ^ 2 < r ^ 2 := by rw [hr_sq]; nlinarith
      nlinarith [Real.sqrt_pos.mpr hdisc_pos]
    have hquad : d * α ^ 2 - B * α + d = 0 := by
      dsimp only [α]; field_simp [hd_pos.ne']; linarith [hr_sq]
    let avec : Space3 := (α / d) • dvec
    have havec_norm : ‖avec‖ = α := by
      rw [norm_smul, Real.norm_of_nonneg (div_nonneg hα_pos.le hd_pos.le),
        div_mul_cancel₀ _ hd_pos.ne']
    let p2 : Event4 := ((1 : ℝ) * p1.1, avec + (1 : ℝ) • p1.2)
    let q2 : Event4 := ((1 : ℝ) * q1.1, avec + (1 : ℝ) • q1.2)
    have hq2_cone : q2 ∈ pastCone := by
      change ‖avec + (1 : ℝ) • (0 : Space3)‖ < -(1 * (-1 : ℝ))
      simp only [smul_zero, add_zero, havec_norm]; linarith
    have hp2q2 : p2 ∈ chronologicalPast q2 := by
      change ‖(avec + (1 : ℝ) • (0 : Space3)) - (avec + (1 : ℝ) • dvec)‖ <
        1 * (-1 : ℝ) - 1 * (-1 - T)
      simp only [one_smul, add_sub_add_left_eq_sub, zero_sub, norm_neg]; linarith
    have hsub2 : openInterval p2 q2 ⊆ pastCone := fun z hz => by
      have htri : ‖z.2‖ ≤ ‖q2.2‖ + ‖q2.2 - z.2‖ := by
        have := norm_sub_le q2.2 (q2.2 - z.2); simpa using this
      have hq2c : ‖q2.2‖ < -q2.1 := hq2_cone
      have hlt : ‖q2.2 - z.2‖ < q2.1 - z.1 := hz.2
      change ‖z.2‖ < -z.1; linarith
    have hp2_cone : p2 ∈ pastCone := by
      have htri : ‖p2.2‖ ≤ ‖q2.2‖ + ‖q2.2 - p2.2‖ := by
        have := norm_sub_le q2.2 (q2.2 - p2.2); simpa using this
      have hq2c : ‖q2.2‖ < -q2.1 := hq2_cone
      have hlt : ‖q2.2 - p2.2‖ < q2.1 - p2.1 := hp2q2
      change ‖p2.2‖ < -p2.1; linarith
    let inv : Event4 → Event4 := fun z => (z.1 ^ 2 - ‖z.2‖ ^ 2)⁻¹ • z
    let p3 : Event4 := inv q2
    let q3 : Event4 := inv p2
    have hsame_space : p3.2 = q3.2 := by
      have hqq2 : q2.1 ^ 2 - ‖q2.2‖ ^ 2 = 1 - α ^ 2 := by
        simp only [q2, q1, one_mul, smul_zero, add_zero, havec_norm]; ring
      have hv : avec + dvec = ((d + α) / d) • dvec := by
        dsimp only [avec]
        rw [show (α / d) • dvec + dvec = (α / d) • dvec + (1 : ℝ) • dvec by rw [one_smul],
          ← add_smul]
        congr 1; field_simp [hd_pos.ne']; ring
      have hqp2 : p2.1 ^ 2 - ‖p2.2‖ ^ 2 = (1 + T) ^ 2 - (d + α) ^ 2 := by
        have hnorm_hv : ‖((d + α) / d) • dvec‖ = d + α := by
          rw [norm_smul, Real.norm_of_nonneg (div_nonneg (show 0 ≤ d + α by linarith) hd_pos.le)]
          exact div_mul_cancel₀ (d + α) hd_pos.ne'
        simp only [p2, p1, one_mul, one_smul, hv, hnorm_hv]
        ring
      have h1 : 0 < 1 - α ^ 2 := by nlinarith
      have h2 : 0 < (1 + T) ^ 2 - (d + α) ^ 2 := by
        rw [← hqp2]; exact (ds4_ord_inv_basic hp2_cone).1
      change (q2.1 ^ 2 - ‖q2.2‖ ^ 2)⁻¹ • (avec + (1 : ℝ) • (0 : Space3)) =
        (p2.1 ^ 2 - ‖p2.2‖ ^ 2)⁻¹ • (avec + (1 : ℝ) • dvec)
      rw [hqq2, hqp2, smul_zero, add_zero, one_smul, hv]
      have hrel : α * ((1 + T) ^ 2 - (d + α) ^ 2) = (d + α) * (1 - α ^ 2) := by
        have hq' : d * α ^ 2 - (T ^ 2 + 2 * T - d ^ 2) * α + d = 0 := hquad
        linear_combination -hq'
      have hcoeff : (1 - α ^ 2)⁻¹ * (α / d) = ((1 + T) ^ 2 - (d + α) ^ 2)⁻¹ * ((d + α) / d) := by
        rw [div_eq_mul_inv, div_eq_mul_inv, ← mul_assoc, ← mul_assoc]
        congr 1
        rw [mul_comm (1 - α ^ 2)⁻¹, mul_comm ((1 + T) ^ 2 - (d + α) ^ 2)⁻¹,
          ← div_eq_mul_inv, ← div_eq_mul_inv, div_eq_div_iff h1.ne' h2.ne']
        exact hrel
      change (1 - α ^ 2)⁻¹ • ((α / d) • dvec) =
        ((1 + T) ^ 2 - (d + α) ^ 2)⁻¹ • (((d + α) / d) • dvec)
      rw [smul_smul (1 - α ^ 2)⁻¹ (α / d) dvec,
        smul_smul ((1 + T) ^ 2 - (d + α) ^ 2)⁻¹ ((d + α) / d) dvec, hcoeff]
    have hq3_cone : q3 ∈ pastCone := (ds4_ord_inv_basic hp2_cone).2.1
    have hp3q3 : p3 ∈ chronologicalPast q3 :=
      (ds4_ord_inv_chronologicalPast hp2_cone hq2_cone hp2q2).1
    have hq3_neg : q3.1 < 0 := by have : ‖q3.2‖ < -q3.1 := hq3_cone; linarith [norm_nonneg q3.2]
    let lam3 : ℝ := -q3.1
    have hlam3 : 0 < lam3 := neg_pos.mpr hq3_neg
    let T3 : ℝ := (q3.1 - p3.1) / lam3
    have hp3q3_lt : ‖q3.2 - p3.2‖ < q3.1 - p3.1 := hp3q3
    have hT3_pos : 0 < T3 := div_pos (by linarith [norm_nonneg (q3.2 - p3.2)]) hlam3
    have hmap3_p : (lam3 * (-1 - T3 : ℝ), q3.2 + lam3 • (0 : Space3)) = p3 := by
      refine Prod.ext ?_ ?_
      · change lam3 * (-1 - (q3.1 -
        p3.1) / lam3) = p3.1; field_simp [hlam3.ne']; simp only [lam3]; ring
      · simp [hsame_space]
    have hmap3_q : (lam3 * (-1 : ℝ), q3.2 + lam3 • (0 : Space3)) = q3 := by
      refine Prod.ext ?_ ?_
      · change lam3 * (-1) = q3.1; simp only [lam3]; ring
      · simp
    have hqD_eq : qD = (T3 / (2 + T3)) ^ 2 := by
      have hinv_eq : deSitter4DiamondInvariant p q =
          deSitter4DiamondInvariant ((-1 - T3 : ℝ), (0 : Space3)) ((-1 : ℝ), (0 : Space3)) := by
        rw [← hinv_1, ← ds4_ord_invariant_scaleTranslate one_pos avec p1 q1]
        change deSitter4DiamondInvariant p2 q2 = _
        rw [← (ds4_ord_inv_invariant hp2_cone hq2_cone).1, ds4_ord_invariant_symm]
        change deSitter4DiamondInvariant p3 q3 = _
        have hi := ds4_ord_invariant_scaleTranslate hlam3 q3.2
          ((-1 - T3 : ℝ), (0 : Space3)) ((-1 : ℝ), (0 : Space3))
        rw [hmap3_p, hmap3_q] at hi
        exact hi
      have hsig3 : deSitter4DiamondInvariant p q = T3 ^ 2 / (4 * (1 + T3)) := by
        rw [hinv_eq]
        unfold deSitter4DiamondInvariant
        simp only [sub_self, norm_zero]
        have h1T3 : 1 + T3 ≠ 0 := by linarith
        have h1T3n : -1 - T3 ≠ 0 := by linarith
        field_simp [h1T3, h1T3n]; ring
      dsimp only [qD]
      unfold deSitter4DiamondParam
      rw [hsig3]
      have h1T3 : 1 + T3 ≠ 0 := by linarith
      have h2T3 : 2 + T3 ≠ 0 := by linarith
      have hden3 : 1 + T3 ^ 2 / (4 * (1 + T3)) = (2 + T3) ^ 2 / (4 * (1 + T3)) := by
        field_simp [h1T3]; ring
      rw [hden3]
      field_simp [h1T3, h2T3]
    have himg2 : (fun z : Event4 => ((1 : ℝ) * z.1, avec + (1 : ℝ) • z.2)) '' openInterval p1 q1 =
        openInterval p2 q2 := ds4_ord_scaleTranslate_image_openInterval one_pos avec p1 q1
    have himg3 : (fun z : Event4 =>
        if 0 < z.1 ^ 2 - ‖z.2‖ ^ 2 then (z.1 ^ 2 - ‖z.2‖ ^ 2)⁻¹ • z else 0) ''
        openInterval p2 q2 = openInterval p3 q3 := by
      have h := ds4_ord_inv_image_openInterval hq2_cone hp2q2
      unfold ds4InvMap at h
      rw [ite_eq_left (ds4_ord_inv_basic hq2_cone).1,
        ite_eq_left (ds4_ord_inv_basic hp2_cone).1] at h
      exact h
    have himg4 : (fun z : Event4 => (lam3 * z.1, q3.2 + lam3 • z.2)) ''
        openInterval ((-1 - T3 : ℝ), (0 : Space3)) ((-1 : ℝ), (0 : Space3)) = openInterval p3 q3 :=
          by
      rw [ds4_ord_scaleTranslate_image_openInterval hlam3 q3.2, hmap3_p, hmap3_q]
    have htr : ∫ y in openInterval p1 q1, f (deSitter4DiamondParam y q1) ∂deSitter4Measure 1 =
        ∫ y in openInterval p2 q2, f (deSitter4DiamondParam y q2) ∂deSitter4Measure 1 := by
      rw [← himg2, ds4_ord_integral_scaleTranslate one_pos avec
        (isOpen_openInterval p1 q1).measurableSet (hFR_meas q2)]
      refine setIntegral_congr_fun (isOpen_openInterval p1 q1).measurableSet fun y _ => ?_
      unfold deSitter4DiamondParam
      rw [ds4_ord_invariant_scaleTranslate one_pos avec]
    have hinv_s : ∫ y in openInterval p2 q2, f (deSitter4DiamondParam y q2) ∂deSitter4Measure 1 =
        ∫ x in openInterval p3 q3, f (deSitter4DiamondParam p3 x) ∂deSitter4Measure 1 := by
      rw [← himg3,
        ds4_ord_inv_setIntegral (isOpen_openInterval p2 q2).measurableSet hsub2 (hFL_meas p3)]
      refine setIntegral_congr_fun (isOpen_openInterval p2 q2).measurableSet fun y hy => ?_
      rw [ite_eq_left (ds4_ord_inv_basic (hsub2 hy)).1]
      unfold deSitter4DiamondParam
      rw [(ds4_ord_inv_invariant hq2_cone (hsub2 hy)).1, ds4_ord_invariant_symm]
    have hsc3 : ∫ x in openInterval p3 q3, f (deSitter4DiamondParam p3 x) ∂deSitter4Measure 1 =
        ∫ x in openInterval ((-1 - T3 : ℝ), (0 : Space3)) ((-1 : ℝ), (0 : Space3)),
          f (deSitter4DiamondParam ((-1 - T3 : ℝ), (0 : Space3)) x) ∂deSitter4Measure 1 := by
      rw [← himg4, ds4_ord_integral_scaleTranslate hlam3 q3.2
        (isOpen_openInterval _ _).measurableSet (hFL_meas p3)]
      refine setIntegral_congr_fun (isOpen_openInterval _ _).measurableSet fun x _ => ?_
      have hi := ds4_ord_invariant_scaleTranslate hlam3 q3.2 ((-1 - T3 : ℝ), (0 : Space3)) x
      rw [hmap3_p] at hi
      unfold deSitter4DiamondParam
      rw [hi]
    rw [hqD_eq, htr, hinv_s, hsc3, (ds4_ord_upright_unit_pushforward hT3_pos hf hM).2]

private theorem ds4_ord_measure_eq_scale (H : ℝ) (hH : 0 < H) :
    deSitter4Measure H = ENNReal.ofReal ((H ^ 4)⁻¹) • deSitter4Measure 1 := by
  refine Measure.ext fun S hS => ?_
  rw [smul_apply, smul_eq_mul, deSitter4Measure, deSitter4Measure,
    withDensity_apply _ hS, withDensity_apply _ hS,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_congr_fun hS fun z _ => ?_
  rw [← ENNReal.ofReal_mul (inv_nonneg.mpr (pow_nonneg hH.le 4))]
  congr 1
  rw [one_mul, mul_pow, mul_inv]

private theorem ds4_ord_measure_eq_of_subset_diff_null {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {s t : Set α} (hst : s ⊆ t) (hdiff : μ (t \ s) = 0) :
    μ t = μ s := by
  refine le_antisymm ?_ (measure_mono hst)
  have hcov : t ⊆ s ∪ (t \ s) := fun x hx => by
    by_cases hs : x ∈ s
    · exact Or.inl hs
    · exact Or.inr ⟨hx, hs⟩
  calc μ t ≤ μ (s ∪ (t \ s)) := measure_mono hcov
    _ ≤ μ s + μ (t \ s) := measure_union_le s (t \ s)
    _ = μ s := by rw [hdiff, add_zero]

theorem deSitter4DiamondLaw_exact_orderingFraction
    {H : ℝ} (hH : 0 < H) {p q : Event4} (hq : q.1 < 0) (hpq : p ∈ chronologicalPast q) :
    IsProbabilityMeasure (deSitter4DiamondLaw H p q) ∧
    (∀ x : Event4, deSitter4DiamondLaw H p q {x} = 0) ∧
    0 < deSitter4DiamondParam p q ∧
    deSitter4DiamondParam p q < 1 ∧
    ((deSitter4DiamondLaw H p q).prod (deSitter4DiamondLaw H p q)).real
      {z : Event4 × Event4 | Chronological4 z.1 z.2 ∨ Chronological4 z.2 z.1} =
      deSitter4OrderingFraction (deSitter4DiamondParam p q) ∧
    comparablePairProb4 (deSitter4DiamondLaw H p q) =
      deSitter4OrderingFraction (deSitter4DiamondParam p q) := by
  let : IsFiniteMeasure ((deSitter4Measure H).restrict (openInterval p q)) :=
    isFiniteMeasure_deSitter4Measure_openInterval hH hq
  let : NeZero ((deSitter4Measure H).restrict (openInterval p q)) :=
    neZero_deSitter4Measure_openInterval hH hq hpq
  have hfin : deSitter4Measure H (openInterval p q) ≠ ⊤ := by
    simpa only [Measure.restrict_apply_univ] using
      measure_ne_top ((deSitter4Measure H).restrict (openInterval p q)) univ
  have hne0 : deSitter4Measure H (openInterval p q) ≠ 0 := by
    simpa only [Measure.restrict_apply_univ] using
      NeZero.ne (((deSitter4Measure H).restrict (openInterval p q)) univ)
  have hprob : IsProbabilityMeasure (deSitter4DiamondLaw H p q) := by
    refine ⟨?_⟩
    rw [deSitter4DiamondLaw, smul_apply, Measure.restrict_apply_univ, smul_eq_mul,
      ENNReal.inv_mul_cancel hne0 hfin]
  have hnullCone : ∀ x : Event4, deSitter4DiamondLaw H p q (nullCone4 x) = 0 := fun x => by
    have hd : deSitter4Measure H (nullCone4 x) = 0 := by
      rw [deSitter4Measure, withDensity_apply _ (measurableSet_nullCone4 x),
        Measure.restrict_eq_zero.mpr (volume_nullCone4 x), lintegral_zero_measure]
    have hm : ((deSitter4Measure H).restrict (openInterval p q)) (nullCone4 x) = 0 :=
      le_antisymm ((Measure.restrict_apply_le _ _).trans hd.le) bot_le
    rw [deSitter4DiamondLaw, smul_apply, smul_eq_mul, hm, mul_zero]
  have hatomless : ∀ x : Event4, deSitter4DiamondLaw H p q {x} = 0 := fun x => by
    have hsub : ({x} : Set Event4) ⊆ nullCone4 x := fun z hz => by
      rw [mem_singleton_iff.mp hz]; simp [nullCone4]
    exact measure_mono_null hsub (hnullCone x)
  have hparam := (ds4_ord_invariant_pos hq hpq).2.2
  have hlaw_eq1 : deSitter4DiamondLaw H p q = deSitter4DiamondLaw 1 p q := by
    unfold deSitter4DiamondLaw
    rw [ds4_ord_measure_eq_scale H hH, smul_apply, Measure.restrict_smul, smul_eq_mul,
      ENNReal.mul_inv (Or.inl (ENNReal.ofReal_pos.mpr (by positivity)).ne')
        (Or.inl ENNReal.ofReal_ne_top), smul_smul, mul_assoc,
      mul_comm (deSitter4Measure 1 (openInterval p q))⁻¹, ← mul_assoc,
      ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr (by positivity)).ne' ENNReal.ofReal_ne_top,
      one_mul]
  let P : Measure Event4 := deSitter4DiamondLaw H p q
  have hP_prob : IsProbabilityMeasure P := hprob
  let C : Set (Event4 × Event4) := {z | Chronological4 z.1 z.2}
  have hC : MeasurableSet C := measurableSet_lt (by fun_prop) (by fun_prop)
  have hdisj : Disjoint C (Prod.swap ⁻¹' C) := by
    rw [Set.disjoint_left]
    intro z h1 h2
    exact chronological4_asymm h1 h2
  have hswap : (P.prod P) (Prod.swap ⁻¹' C) = (P.prod P) C :=
    (Measure.measurePreserving_swap (μ := P) (ν := P)).measure_preimage hC.nullMeasurableSet
  have hB_zero : (P.prod P) {z : Event4 × Event4 | ‖z.2.2 - z.1.2‖ = z.2.1 - z.1.1} = 0 := by
    have hm : MeasurableSet {z : Event4 × Event4 | ‖z.2.2 - z.1.2‖ = z.2.1 - z.1.1} :=
      measurableSet_eq_fun (by fun_prop) (by fun_prop)
    refine Measure.measure_prod_null_of_ae_null hm (Eventually.of_forall fun x => ?_)
    exact hnullCone x
  have hcomp_eq_chron :
      (P.prod P) {z : Event4 × Event4 | Precedes4 z.1 z.2 ∨ Precedes4 z.2 z.1} =
      (P.prod P) {z : Event4 × Event4 | Chronological4 z.1 z.2 ∨ Chronological4 z.2 z.1} := by
    let B : Set (Event4 × Event4) := {z | ‖z.2.2 - z.1.2‖ = z.2.1 - z.1.1}
    have hB : MeasurableSet B := measurableSet_eq_fun (by fun_prop) (by fun_prop)
    have hBswap : (P.prod P) (Prod.swap ⁻¹' B) = 0 := by
      rw [(Measure.measurePreserving_swap (μ := P) (ν := P)).measure_preimage hB.nullMeasurableSet]
      exact hB_zero
    have hsub : {z : Event4 × Event4 | Chronological4 z.1 z.2 ∨ Chronological4 z.2 z.1} ⊆
        {z : Event4 × Event4 | Precedes4 z.1 z.2 ∨ Precedes4 z.2 z.1} :=
      fun z hz => hz.imp le_of_lt le_of_lt
    have hdiff : {z : Event4 × Event4 | Precedes4 z.1 z.2 ∨ Precedes4 z.2 z.1} \
        {z : Event4 × Event4 | Chronological4 z.1 z.2 ∨ Chronological4 z.2 z.1} ⊆
        B ∪ Prod.swap ⁻¹' B := by
      intro z ⟨h1, h2⟩
      simp only [mem_ofPred_eq, not_or, Chronological4, not_lt] at h2
      rcases h1 with h1 | h1
      · exact Or.inl (le_antisymm h1 h2.1)
      · exact Or.inr (le_antisymm h1 h2.2)
    exact ds4_ord_measure_eq_of_subset_diff_null hsub
      (measure_mono_null hdiff (measure_union_null hB_zero hBswap))
  have hchron_val :
      ((deSitter4DiamondLaw H p q).prod (deSitter4DiamondLaw H p q)).real
        {z : Event4 × Event4 | Chronological4 z.1 z.2 ∨ Chronological4 z.2 z.1} =
      deSitter4OrderingFraction (deSitter4DiamondParam p q) := by
    change (P.prod P).real (C ∪ Prod.swap ⁻¹' C) = _
    rw [measureReal_def, measure_union hdisj (measurable_swap hC), hswap,
      ENNReal.toReal_add (measure_ne_top (P.prod P) C) (measure_ne_top (P.prod P) C),
      ← two_mul]
    let r : ℝ := deSitter4DiamondParam p q
    have hr0 : 0 < r := hparam.1
    have hr1 : r < 1 := hparam.2
    let : IsFiniteMeasure ((deSitter4Measure 1).restrict (openInterval p q)) :=
      isFiniteMeasure_deSitter4Measure_openInterval one_pos hq
    let : NeZero ((deSitter4Measure 1).restrict (openInterval p q)) :=
      neZero_deSitter4Measure_openInterval one_pos hq hpq
    have hvolD : (deSitter4Measure 1 (openInterval p q)).toReal = ds4VolP r := by
      rw [deSitter4Measure_openInterval_eq one_pos hq hpq,
        ds4_ord_diamondVolume_one_eq_ds4VolP hq hpq]
    have hvolD_pos : 0 < ds4VolP r := by
      have h0 : ds4VolP 0 = 0 := by unfold ds4VolP; simp
      rw [← h0]
      exact ds4_ord_ds4VolP_strictMono ⟨le_refl 0, zero_lt_one⟩ ⟨hr0.le, hr1⟩ hr0
    have hD_fin : deSitter4Measure 1 (openInterval p q) ≠ ⊤ := by
      simpa only [Measure.restrict_apply_univ] using
        measure_ne_top ((deSitter4Measure 1).restrict (openInterval p q)) univ
    have hprod_C : (P.prod P) C =
        ((deSitter4Measure 1 (openInterval p q))⁻¹ * (deSitter4Measure 1 (openInterval p q))⁻¹) *
          ∫⁻ x in openInterval p q, deSitter4Measure 1 (openInterval x q) ∂deSitter4Measure 1 := by
      change ((deSitter4DiamondLaw H p q).prod (deSitter4DiamondLaw H p q)) C = _
      rw [hlaw_eq1, deSitter4DiamondLaw, Measure.prod_smul_left, Measure.prod_smul_right,
        smul_smul, smul_apply, smul_eq_mul]
      congr 1
      rw [Measure.prod_apply hC]
      refine setLIntegral_congr_fun (isOpen_openInterval p q).measurableSet fun x hx => ?_
      rw [Measure.restrict_apply (measurable_prodMk_left hC)]
      have hsec : Prod.mk x ⁻¹' C ∩ openInterval p q = openInterval x q := by
        ext y
        simp only [C, openInterval, Chronological4, mem_inter_iff, mem_preimage, mem_ofPred_eq]
        constructor
        · rintro ⟨hxy, _, hyq⟩; exact ⟨hxy, hyq⟩
        · rintro ⟨hxy, hyq⟩
          exact ⟨hxy, chronological4_trans hx.1 hxy, hyq⟩
      rw [hsec]
    let f : ℝ → ℝ := fun u => if u ≤ r then ds4VolP u else 0
    have hf_meas : Measurable f :=
      Measurable.ite (measurableSet_Iic) (by unfold ds4VolP; fun_prop) measurable_const
    have hf_bd : ∀ u ∈ Ioo (0 : ℝ) 1, |f u| ≤ ds4VolP r := fun u hu => by
      dsimp only [f]
      split_ifs with hur
      · have h0 : ds4VolP 0 = 0 := by unfold ds4VolP; simp
        have hnn : 0 ≤ ds4VolP u := by
          rw [← h0]; exact (ds4_ord_ds4VolP_strictMono ⟨le_refl 0, zero_lt_one⟩ ⟨hu.1.le,
            hu.2⟩ hu.1).le
        rw [abs_of_nonneg hnn]
        exact ds4_ord_ds4VolP_strictMono.monotoneOn ⟨hu.1.le, hu.2⟩ ⟨hr0.le, hr1⟩ hur
      · rw [abs_zero]; exact hvolD_pos.le
    have hlint_eq : ∫⁻ x in openInterval p q,
        deSitter4Measure 1 (openInterval x q) ∂deSitter4Measure 1 =
        ENNReal.ofReal (∫ x in openInterval p q,
          f (deSitter4DiamondParam x q) ∂deSitter4Measure 1) := by
      have hpt : ∀ x ∈ openInterval p q,
          deSitter4Measure 1 (openInterval x q) = ENNReal.ofReal (f (deSitter4DiamondParam x q)) :=
            by
        intro x hx
        have hsub : openInterval x q ⊆ openInterval p q :=
          fun y hy => ⟨chronological4_trans hx.1 hy.1, hy.2⟩
        have hfin_x : deSitter4Measure 1 (openInterval x q) ≠ ⊤ :=
          ne_top_of_le_ne_top hD_fin (measure_mono hsub)
        have hle_vol : ds4VolP (deSitter4DiamondParam x q) ≤ ds4VolP r := by
          rw [← ds4_ord_diamondVolume_one_eq_ds4VolP hq hx.2,
            ← deSitter4Measure_openInterval_eq one_pos hq hx.2, ← hvolD]
          exact ENNReal.toReal_mono hD_fin (measure_mono hsub)
        have hx_param := (ds4_ord_invariant_pos hq hx.2).2.2
        have hle_r : deSitter4DiamondParam x q ≤ r := by
          by_contra hgt
          push Not at hgt
          exact not_lt_of_ge hle_vol
            (ds4_ord_ds4VolP_strictMono ⟨hr0.le, hr1⟩ ⟨hx_param.1.le, hx_param.2⟩ hgt)
        have heq_f : f (deSitter4DiamondParam x q) = deSitter4DiamondVolume 1 x q := by
          dsimp only [f]
          rw [ite_eq_left hle_r, ds4_ord_diamondVolume_one_eq_ds4VolP hq hx.2]
        rw [heq_f, ← deSitter4Measure_openInterval_eq one_pos hq hx.2, ENNReal.ofReal_toReal hfin_x]
      rw [setLIntegral_congr_fun (isOpen_openInterval p q).measurableSet hpt]
      have hf_int : IntegrableOn (fun x => f (deSitter4DiamondParam x q)) (openInterval p q)
          (deSitter4Measure 1) := by
        have hfm : Measurable fun x => f (deSitter4DiamondParam x q) :=
          hf_meas.comp (by unfold deSitter4DiamondParam deSitter4DiamondInvariant; fun_prop)
        refine (integrableOn_const (hs := hD_fin) (C := ds4VolP r)).mono'
          hfm.aestronglyMeasurable ?_
        filter_upwards [ae_restrict_mem (isOpen_openInterval p q).measurableSet] with x hx
        rw [Real.norm_eq_abs]
        exact hf_bd _ (ds4_ord_invariant_pos hq hx.2).2.2
      have hf_nn : 0 ≤ᵐ[(deSitter4Measure 1).restrict (openInterval p q)]
          fun x => f (deSitter4DiamondParam x q) := by
        filter_upwards [ae_restrict_mem (isOpen_openInterval p q).measurableSet] with x hx
        change (0 : ℝ) ≤ f (deSitter4DiamondParam x q)
        dsimp only [f]
        split_ifs
        · have hx_p := (ds4_ord_invariant_pos hq hx.2).2.2
          have h0 : ds4VolP 0 = 0 := by unfold ds4VolP; simp
          rw [← h0]
          exact (ds4_ord_ds4VolP_strictMono ⟨le_refl 0, zero_lt_one⟩ ⟨hx_p.1.le, hx_p.2⟩ hx_p.1).le
        · exact le_rfl
      exact (ofReal_integral_eq_lintegral_ofReal hf_int hf_nn).symm
    have hint_val : ∫ x in openInterval p q, f (deSitter4DiamondParam x q) ∂deSitter4Measure 1 =
        (4 * Real.pi) * (4 * Real.pi / 3) *
          ∫ u in Ioo (0 : ℝ) r,
            (1 / (1 - u) ^ 4 * (r - u ^ 2 / r + 2 * u * Real.log (u / r))) *
              (-Real.log (1 - u) - u) := by
      rw [ds4_ord_diamond_pushforward hq hpq hf_meas hf_bd, ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioo fun u hu => ?_
      dsimp only [f]
      rw [ite_eq_left hu.2.le]
      unfold ds4OrdKernel ds4VolP
      ring
    have hint_nn : 0 ≤ ∫ x in openInterval p q,
      f (deSitter4DiamondParam x q) ∂deSitter4Measure 1 := by
      refine setIntegral_nonneg (isOpen_openInterval p q).measurableSet fun x hx => ?_
      dsimp only [f]
      split_ifs
      · have hx_p := (ds4_ord_invariant_pos hq hx.2).2.2
        have h0 : ds4VolP 0 = 0 := by unfold ds4VolP; simp
        rw [← h0]
        exact (ds4_ord_ds4VolP_strictMono ⟨le_refl 0, zero_lt_one⟩ ⟨hx_p.1.le, hx_p.2⟩ hx_p.1).le
      · exact le_rfl
    rw [hprod_C, hlint_eq, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_inv,
      ENNReal.toReal_ofReal hint_nn, hvolD, hint_val]
    have h1d := ds4_ord_1d_integral hr0 hr1
    unfold ds4Ord1DIntegrand at h1d
    have hvol_ne : -Real.log (1 - r) - r ≠ 0 := by
      have h0 : ds4VolP r = 4 * Real.pi / 3 * (-Real.log (1 - r) - r) := rfl
      have hpi : 0 < 4 * Real.pi / 3 := by positivity
      intro hzero
      rw [hzero, mul_zero] at h0
      linarith
    change 2 * ((ds4VolP r)⁻¹ * (ds4VolP r)⁻¹ *
      (4 * Real.pi * (4 * Real.pi / 3) *
        ∫ u in Ioo (0 : ℝ) r,
          (1 / (1 - u) ^ 4 * (r - u ^ 2 / r + 2 * u * Real.log (u / r))) *
            (-Real.log (1 - u) - u))) = deSitter4OrderingFraction r
    unfold deSitter4OrderingFraction ds4VolP
    rw [← h1d]
    have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
    field_simp [hpi, hvol_ne]
    ring
  refine ⟨hprob, hatomless, hparam.1, hparam.2, hchron_val, ?_⟩
  unfold comparablePairProb4
  rw [measureReal_def, hcomp_eq_chron, ← measureReal_def]
  exact hchron_val

private def ds4Harm (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range n, ((k : ℝ) + 1)⁻¹

private theorem ds4Harm_succ (n : ℕ) : ds4Harm (n + 1) = ds4Harm n + ((n : ℝ) + 1)⁻¹ := by
  unfold ds4Harm
  rw [Finset.sum_range_succ]

private theorem ds4Harm_mono : Monotone ds4Harm := by
  refine monotone_nat_of_le_succ fun n => ?_
  rw [ds4Harm_succ]
  linarith [show (0 : ℝ) ≤ ((n : ℝ) + 1)⁻¹ by positivity]

private theorem ds4Harm_sub_one_le_half (n : ℕ) : ds4Harm (n + 1) - 1 ≤ (n : ℝ) / 2 := by
  induction n with
  | zero =>
    unfold ds4Harm
    simp
  | succ k ih =>
    rw [ds4Harm_succ]
    have hinv : (((k + 1 : ℕ) : ℝ) + 1)⁻¹ ≤ (1 : ℝ) / 2 := by
      rw [one_div, inv_le_inv₀ (by positivity) (by norm_num)]
      push_cast
      linarith [Nat.cast_nonneg (α := ℝ) k]
    push_cast at ih hinv ⊢
    linarith

private theorem ds4Harm_fourteen_gt : (13 / 4 : ℝ) < ds4Harm 14 := by
  unfold ds4Harm
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num

private def ds4CoeffD (m : ℕ) : ℝ :=
  if m < 4 then 0 else (2 / (m : ℝ)) * (ds4Harm (m - 2) - 1)

private def ds4CoeffA (m : ℕ) : ℝ :=
  if m < 4 then 0
  else (2 / (m : ℝ)) * ds4Harm (m - 1) + 7 / (3 * (m : ℝ)) - 8 / ((m : ℝ) + 1) + 2 / ((m : ℝ) ^ 2)

private theorem ds4CoeffD_nonneg (m : ℕ) : 0 ≤ ds4CoeffD m := by
  unfold ds4CoeffD
  split_ifs with h
  · exact le_rfl
  · have hm : 4 ≤ m := not_lt.mp h
    have h1 : ds4Harm 1 ≤ ds4Harm (m - 2) := ds4Harm_mono (by omega)
    have hh1 : ds4Harm 1 = 1 := by unfold ds4Harm; simp
    rw [hh1] at h1
    have hsub : 0 ≤ ds4Harm (m - 2) - 1 := by linarith
    positivity

private theorem ds4CoeffD_le_one (m : ℕ) : ds4CoeffD m ≤ 1 := by
  unfold ds4CoeffD
  split_ifs with h
  · norm_num
  · have hm : 4 ≤ m := not_lt.mp h
    have hsub : m - 2 = (m - 3) + 1 := by omega
    have hle := ds4Harm_sub_one_le_half (m - 3)
    rw [← hsub] at hle
    have hcast : ((m - 3 : ℕ) : ℝ) = (m : ℝ) - 3 := Nat.cast_sub (by omega)
    rw [hcast] at hle
    have hm_pos : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
    have h1 : (2 / (m : ℝ)) * (ds4Harm (m - 2) - 1) ≤ (2 / (m : ℝ)) * (((m : ℝ) - 3) / 2) :=
      mul_le_mul_of_nonneg_left hle (by positivity)
    have h2 : (2 / (m : ℝ)) * (((m : ℝ) - 3) / 2) = 1 - 3 / (m : ℝ) := by
      field_simp [hm_pos.ne']
    have h3 : 0 ≤ 3 / (m : ℝ) := by positivity
    linarith

private theorem ds4CoeffD_sub_A_eq {m : ℕ} (hm : 4 ≤ m) :
    (3 * (m : ℝ) ^ 2 * ((m : ℝ) - 1) * ((m : ℝ) + 1)) * (ds4CoeffD m - ds4CoeffA m) =
      11 * (m : ℝ) ^ 3 - 36 * (m : ℝ) ^ 2 + 7 * (m : ℝ) + 6 := by
  unfold ds4CoeffD ds4CoeffA
  rw [ite_eq_right (not_lt.mpr hm), ite_eq_right (not_lt.mpr hm)]
  have hhm : m - 1 = (m - 2) + 1 := by omega
  rw [hhm, ds4Harm_succ]
  have hc : ((m - 2 : ℕ) : ℝ) + 1 = (m : ℝ) - 1 := by
    have h1 : ((m - 2 : ℕ) : ℝ) = (m : ℝ) - 2 := Nat.cast_sub (by omega)
    linarith
  rw [hc]
  have hmR : (4 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (m : ℝ) ≠ 0 := by linarith
  have hm1 : (m : ℝ) - 1 ≠ 0 := by linarith
  have hmp1 : (m : ℝ) + 1 ≠ 0 := by linarith
  field_simp [hm0, hm1, hmp1]
  ring

private theorem ds4CoeffD_sub_A_pos {m : ℕ} (hm : 4 ≤ m) : 0 < ds4CoeffD m - ds4CoeffA m := by
  have heq := ds4CoeffD_sub_A_eq hm
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hnum : 0 < 11 * ((k + 4 : ℕ) : ℝ) ^ 3 - 36 * ((k + 4 : ℕ) : ℝ) ^ 2 +
      7 * ((k + 4 : ℕ) : ℝ) + 6 := by
    push_cast
    have hpoly : 11 * ((k : ℝ) + 4) ^ 3 - 36 * ((k : ℝ) + 4) ^ 2 + 7 * ((k : ℝ) + 4) + 6 =
        11 * (k : ℝ) ^ 3 + 96 * (k : ℝ) ^ 2 + 247 * (k : ℝ) + 162 := by ring
    rw [hpoly]
    positivity
  have hden : 0 < 3 * ((k + 4 : ℕ) : ℝ) ^ 2 * (((k + 4 : ℕ) : ℝ) - 1) *
      (((k + 4 : ℕ) : ℝ) + 1) := by
    push_cast
    have h1 : (0 : ℝ) < (k : ℝ) + 4 := by linarith
    have h2 : (0 : ℝ) < (k : ℝ) + 4 - 1 := by linarith
    have h3 : (0 : ℝ) < (k : ℝ) + 4 + 1 := by linarith
    positivity
  exact (mul_pos_iff_of_pos_left hden).mp (by rwa [heq])

private def ds4CoeffGap (m : ℕ) : ℝ :=
  750 * ds4CoeffA m - 75 * ds4CoeffD m - 40 * ds4CoeffD (m - 1)

private theorem ds4Coeff_gap_eq_zero {m : ℕ} (hm : m ≤ 5) : ds4CoeffGap m = 0 := by
  unfold ds4CoeffGap
  interval_cases m <;>
    simp [ds4CoeffA, ds4CoeffD, ds4Harm, Finset.sum_range_succ] <;>
    norm_num

private theorem ds4Coeff_gap_pos {m : ℕ} (hm : 6 ≤ m) :
    0 < 750 * ds4CoeffA m - 75 * ds4CoeffD m - 40 * ds4CoeffD (m - 1) := by
  by_cases hlt : m ≤ 16
  · interval_cases m <;>
      simp [ds4CoeffA, ds4CoeffD, ds4Harm, Finset.sum_range_succ] <;>
      norm_num
  · have hm17 : 17 ≤ m := by omega
    unfold ds4CoeffA ds4CoeffD
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    have hs1 : m - 1 = (m - 3) + 1 + 1 := by omega
    have hs2 : m - 2 = (m - 3) + 1 := by omega
    have hs3 : m - 1 - 2 = m - 3 := by omega
    rw [hs3, hs1, ds4Harm_succ, ds4Harm_succ, hs2, ds4Harm_succ]
    have hm3c : ((m - 3 : ℕ) : ℝ) = (m : ℝ) - 3 := Nat.cast_sub (by omega)
    have hc1 : ((m - 3 : ℕ) : ℝ) + 1 = (m : ℝ) - 2 := by linarith
    have hc2 : (((m - 3 + 1 : ℕ) : ℝ) + 1) = (m : ℝ) - 1 := by push_cast; linarith
    have hc3 : ((m - 3 + 1 + 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by push_cast; linarith
    rw [hc1, hc2, hc3]
    have hmR : (17 : ℝ) ≤ m := by exact_mod_cast hm17
    have hm0 : (m : ℝ) ≠ 0 := by linarith
    have hm1 : (m : ℝ) - 1 ≠ 0 := by linarith
    have hm2 : (m : ℝ) - 2 ≠ 0 := by linarith
    have hmp1 : (m : ℝ) + 1 ≠ 0 := by linarith
    have hHge : (9 / 4 : ℝ) ≤ ds4Harm (m - 3) - 1 := by
      have hmono : ds4Harm 14 ≤ ds4Harm (m - 3) := ds4Harm_mono (by omega)
      linarith [ds4Harm_fourteen_gt]
    have hdecomp :
        750 * (2 / (m : ℝ) * (ds4Harm (m - 3) + ((m : ℝ) - 2)⁻¹ + ((m : ℝ) - 1)⁻¹) +
          7 / (3 * (m : ℝ)) - 8 / ((m : ℝ) + 1) + 2 / (m : ℝ) ^ 2) -
        75 * (2 / (m : ℝ) * (ds4Harm (m - 3) + ((m : ℝ) - 2)⁻¹ - 1)) -
        40 * (2 / ((m : ℝ) - 1) * (ds4Harm (m - 3) - 1)) =
        (1270 * (m : ℝ) - 1350) / ((m : ℝ) * ((m : ℝ) - 1)) * (ds4Harm (m - 3) - 1) +
        (3250 / (m : ℝ) + 1350 / ((m : ℝ) * ((m : ℝ) - 2)) +
          1500 / ((m : ℝ) * ((m : ℝ) - 1)) - 6000 / ((m : ℝ) + 1) + 1500 / (m : ℝ) ^ 2) := by
      field_simp [hm0, hm1, hm2, hmp1]
      ring
    rw [hdecomp]
    have hcoeff_pos : 0 < (1270 * (m : ℝ) - 1350) / ((m : ℝ) * ((m : ℝ) - 1)) := by
      refine div_pos (by linarith) (mul_pos (by linarith) (by linarith))
    have hstep1 := mul_le_mul_of_nonneg_left hHge hcoeff_pos.le
    have hrat_pos :
        0 < (1270 * (m : ℝ) - 1350) / ((m : ℝ) * ((m : ℝ) - 1)) * (9 / 4) +
          (3250 / (m : ℝ) + 1350 / ((m : ℝ) * ((m : ℝ) - 2)) +
            1500 / ((m : ℝ) * ((m : ℝ) - 1)) - 6000 / ((m : ℝ) + 1) + 1500 / (m : ℝ) ^ 2) := by
      have hden_pos : 0 < 4 * (m : ℝ) ^ 2 * ((m : ℝ) - 2) * ((m : ℝ) - 1) * ((m : ℝ) + 1) := by
        have h1 : 0 < (m : ℝ) := by linarith
        have h2 : 0 < (m : ℝ) - 2 := by linarith
        have h3 : 0 < (m : ℝ) - 1 := by linarith
        have h4 : 0 < (m : ℝ) + 1 := by linarith
        positivity
      have hfrac :
          (1270 * (m : ℝ) - 1350) / ((m : ℝ) * ((m : ℝ) - 1)) * (9 / 4) +
            (3250 / (m : ℝ) + 1350 / ((m : ℝ) * ((m : ℝ) - 2)) +
              1500 / ((m : ℝ) * ((m : ℝ) - 1)) - 6000 / ((m : ℝ) + 1) + 1500 / (m : ℝ) ^ 2) =
          (430 * ((m : ℝ) - 6) ^ 4 + 50140 * ((m : ℝ) - 6) ^ 3 + 719930 * ((m : ℝ) - 6) ^ 2 +
            3622460 * ((m : ℝ) - 6) + 6102240) /
            (4 * (m : ℝ) ^ 2 * ((m : ℝ) - 2) * ((m : ℝ) - 1) * ((m : ℝ) + 1)) := by
        field_simp [hm0, hm1, hm2, hmp1]
        ring
      rw [hfrac]
      have hu : 0 ≤ (m : ℝ) - 6 := by linarith
      exact div_pos (by positivity) hden_pos
    linarith

private theorem ds4CoeffA_nonneg (m : ℕ) : 0 ≤ ds4CoeffA m := by
  by_cases h4 : m < 4
  · simp [ds4CoeffA, h4]
  · by_cases h5 : m ≤ 5
    · have h0 : 750 * ds4CoeffA m - 75 * ds4CoeffD m - 40 * ds4CoeffD (m - 1) = 0 :=
        ds4Coeff_gap_eq_zero h5
      have hd0 := ds4CoeffD_nonneg m
      have hd1 := ds4CoeffD_nonneg (m - 1)
      linarith
    · have hpos := ds4Coeff_gap_pos (show 6 ≤ m by omega)
      have hd0 := ds4CoeffD_nonneg m
      have hd1 := ds4CoeffD_nonneg (m - 1)
      linarith

private theorem ds4CoeffA_le_one (m : ℕ) : ds4CoeffA m ≤ 1 := by
  by_cases h4 : m < 4
  · simp [ds4CoeffA, h4]
  · linarith [ds4CoeffD_sub_A_pos (not_lt.mp h4), ds4CoeffD_le_one m]

private theorem ds4_log_sq_hasSum {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    HasSum (fun m : ℕ => (if m < 2 then 0 else (2 / (m : ℝ)) * ds4Harm (m - 1)) * r ^ m)
      ((-Real.log (1 - r)) ^ 2) := by
  let c : ℕ → ℝ := fun n => if n = 0 then 0 else (n : ℝ)⁻¹
  have hc_hasSum : HasSum (fun n : ℕ => c n * r ^ n) (-Real.log (1 - r)) := by
    rw [← hasSum_nat_add_iff' 1]
    simp only [Finset.sum_range_one, c, ite_true, zero_mul, sub_zero]
    have hlog := Real.hasSum_pow_div_log_of_abs_lt_one (abs_lt.mpr ⟨by linarith, hr1⟩ : |r| < 1)
    refine hlog.congr_fun fun n => ?_
    simp only [Nat.succ_ne_zero, ite_false, Nat.cast_add, Nat.cast_one, div_eq_inv_mul]
  have hc_norm : Summable fun n : ℕ => ‖c n * r ^ n‖ := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_)
      (summable_geometric_of_lt_one hr0.le hr1)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hr0.le n)]
    dsimp only [c]
    split_ifs with h0
    · simp only [abs_zero, zero_mul]
      exact pow_nonneg hr0.le n
    · have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr h0)
      have hinv : |(n : ℝ)⁻¹| ≤ 1 := by
        rw [abs_of_nonneg (inv_nonneg.mpr (by linarith))]
        exact inv_le_one_of_one_le₀ hn1
      calc |(n : ℝ)⁻¹| * r ^ n ≤ 1 * r ^ n := mul_le_mul_of_nonneg_right hinv (pow_nonneg hr0.le n)
        _ = r ^ n := one_mul _
  have hrange : ∀ m : ℕ,
      (∑ k ∈ Finset.range (m + 1), (c k * r ^ k) * (c (m - k) * r ^ (m - k))) =
        (if m < 2 then 0 else (2 / (m : ℝ)) * ds4Harm (m - 1)) * r ^ m := by
    intro m
    have hpow : ∀ k ∈ Finset.range (m + 1),
        (c k * r ^ k) * (c (m - k) * r ^ (m - k)) = (c k * c (m - k)) * r ^ m := by
      intro k hk
      have hk_le : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hadd : k + (m - k) = m := Nat.add_sub_cancel' hk_le
      calc (c k * r ^ k) * (c (m - k) * r ^ (m - k))
          = (c k * c (m - k)) * (r ^ k * r ^ (m - k)) := by ring
        _ = (c k * c (m - k)) * r ^ (k + (m - k)) := by rw [pow_add]
        _ = (c k * c (m - k)) * r ^ m := by rw [hadd]
    rw [Finset.sum_congr rfl hpow, ← Finset.sum_mul]
    congr 1
    by_cases hm2 : m < 2
    · rw [ite_eq_left hm2]
      interval_cases m <;> simp [c, Finset.sum_range_succ]
    · rw [ite_eq_right hm2]
      have hm : 2 ≤ m := not_lt.mp hm2
      rw [Finset.sum_range_succ, Nat.sub_self, show c 0 = 0 from rfl, mul_zero, add_zero]
      have hm_eq : m = (m - 1) + 1 := by omega
      conv_lhs => rw [hm_eq, Finset.sum_range_succ']
      rw [show c 0 = 0 from rfl, zero_mul, add_zero]
      simp_rw [← hm_eq]
      have hterm : ∀ k ∈ Finset.range (m - 1),
          c (k + 1) * c (m - (k + 1)) =
            (m : ℝ)⁻¹ * (((k : ℝ) + 1)⁻¹ + (((m - 1 - 1 - k : ℕ) : ℝ) + 1)⁻¹) := by
        intro k hk
        have hklt : k < m - 1 := Finset.mem_range.mp hk
        have hmk_ne : m - (k + 1) ≠ 0 := by omega
        dsimp only [c]
        rw [ite_eq_right (Nat.succ_ne_zero k), ite_eq_right hmk_ne]
        have hsub1 : ((m - (k + 1) : ℕ) : ℝ) = (m : ℝ) - ((k : ℝ) + 1) := by
          rw [Nat.cast_sub (by omega)]; push_cast; ring
        have hsub2 : (((m - 1 - 1 - k : ℕ) : ℝ) + 1) = (m : ℝ) - ((k : ℝ) + 1) := by
          rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
          push_cast; ring
        rw [hsub1, hsub2]
        have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
        have hk0 : (k : ℝ) + 1 ≠ 0 := by positivity
        have hmk0 : (m : ℝ) - ((k : ℝ) + 1) ≠ 0 := by
          have : ((k + 1 : ℕ) : ℝ) < (m : ℝ) := by exact_mod_cast (show k + 1 < m by omega)
          push_cast at this; linarith
        push_cast
        field_simp [hm0, hk0, hmk0]
        ring
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, Finset.sum_add_distrib]
      have href : (∑ k ∈ Finset.range (m - 1), (((m - 1 - 1 - k : ℕ) : ℝ) + 1)⁻¹) =
          ds4Harm (m - 1) := by
        unfold ds4Harm
        exact Finset.sum_range_reflect (fun j => ((j : ℝ) + 1)⁻¹) (m - 1)
      rw [href]
      change (m : ℝ)⁻¹ * (ds4Harm (m - 1) + ds4Harm (m - 1)) = _
      ring
  have hprod := tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm hc_norm hc_norm
  rw [hc_hasSum.tsum_eq, ← sq] at hprod
  have hsum_anti : Summable fun m : ℕ =>
      (if m < 2 then 0 else (2 / (m : ℝ)) * ds4Harm (m - 1)) * r ^ m := by
    refine Summable.of_nonneg_of_le (fun m => ?_) (fun m => ?_)
      ((summable_geometric_of_lt_one hr0.le hr1).mul_left 2)
    · split_ifs
      · simp
      · have : 0 ≤ ds4Harm (m - 1) := by
          have h0 : ds4Harm 0 = 0 := by unfold ds4Harm; simp
          rw [← h0]; exact ds4Harm_mono (Nat.zero_le _)
        positivity
    · split_ifs with hm2
      · rw [zero_mul]; positivity
      · have hm : 2 ≤ m := not_lt.mp hm2
        have h1 : ds4Harm (m - 1) ≤ (m : ℝ) := by
          have hsub : m - 1 = (m - 2) + 1 := by omega
          have hle := ds4Harm_sub_one_le_half (m - 2)
          rw [← hsub] at hle
          have hc : ((m - 2 : ℕ) : ℝ) = (m : ℝ) - 2 := Nat.cast_sub (by omega)
          rw [hc] at hle
          have hmR : (2 : ℝ) ≤ m := by exact_mod_cast hm
          linarith
        have hm_pos : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
        have h2 : (2 / (m : ℝ)) * ds4Harm (m - 1) ≤ 2 := by
          calc (2 / (m : ℝ)) * ds4Harm (m - 1) ≤ (2 / (m : ℝ)) * (m : ℝ) :=
                mul_le_mul_of_nonneg_left h1 (by positivity)
            _ = 2 := by field_simp [hm_pos.ne']
        exact mul_le_mul_of_nonneg_right h2 (pow_nonneg hr0.le m)
  rw [hprod]
  convert hsum_anti.hasSum using 1
  simp_rw [hrange]

private theorem ds4_denom_hasSum {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    HasSum (fun m : ℕ => ds4CoeffD m * r ^ m) ((-Real.log (1 - r) - r) ^ 2) := by
  have h1 := ds4_log_sq_hasSum hr0 hr1
  have hlog : HasSum (fun n : ℕ => (if n = 0 then 0 else (n : ℝ)⁻¹) * r ^ n) (-Real.log (1 - r)) :=
    by
    rw [← hasSum_nat_add_iff' 1]
    simp only [Finset.sum_range_one, ite_true, zero_mul, sub_zero]
    refine (Real.hasSum_pow_div_log_of_abs_lt_one (abs_lt.mpr ⟨by linarith,
      hr1⟩)).congr_fun fun n => ?_
    simp only [Nat.succ_ne_zero, ite_false, Nat.cast_add, Nat.cast_one, div_eq_inv_mul]
  have h2 : HasSum (fun m : ℕ =>
      (if m < 2 then 0 else -2 / ((m : ℝ) - 1)) * r ^ m) (-2 * r * (-Real.log (1 - r))) := by
    have hshift : HasSum (fun m : ℕ =>
        (if m = 0 then 0 else (if m - 1 = 0 then 0 else ((m - 1 : ℕ) : ℝ)⁻¹)) * r ^ m)
        (r * (-Real.log (1 - r))) := by
      rw [← hasSum_nat_add_iff' 1]
      simp only [Finset.sum_range_one, ite_true, zero_mul, sub_zero]
      refine (hlog.mul_left r).congr_fun fun n => ?_
      simp only [Nat.succ_ne_zero, ite_false, add_tsub_cancel_right, pow_succ']
      ring
    have h2_raw := hshift.mul_left (-2 : ℝ)
    rw [← mul_assoc] at h2_raw
    refine h2_raw.congr_fun fun m => ?_
    by_cases hm2 : m < 2
    · rw [ite_eq_left hm2]
      interval_cases m <;> simp
    · rw [ite_eq_right hm2, ite_eq_right (by omega : m ≠ 0), ite_eq_right (by omega : m - 1 ≠ 0)]
      have hc : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := Nat.cast_sub (by omega)
      rw [hc]
      ring
  have h3 : HasSum (fun m : ℕ => (if m = 2 then (1 : ℝ) else 0) * r ^ m) (r ^ 2) := by
    have := hasSum_ite_eq (2 : ℕ) (r ^ 2)
    refine this.congr_fun fun m => ?_
    by_cases hm : m = 2 <;> simp [hm]
  have hall := (h1.add h2).add h3
  have hval : (-Real.log (1 - r)) ^ 2 + -2 * r * (-Real.log (1 - r)) + r ^ 2 =
      (-Real.log (1 - r) - r) ^ 2 := by ring
  rw [hval] at hall
  refine hall.congr_fun fun m => ?_
  by_cases hm4 : m < 4
  · interval_cases m <;> simp [ds4CoeffD, ds4Harm, Finset.sum_range_succ] <;> ring
  · have hm : 4 ≤ m := not_lt.mp hm4
    unfold ds4CoeffD
    simp only [show ¬ m < 2 by omega, show m ≠ 2 by omega, hm4, ite_false]
    have hhm : m - 1 = (m - 2) + 1 := by omega
    rw [hhm, ds4Harm_succ]
    have hc : ((m - 2 : ℕ) : ℝ) + 1 = (m : ℝ) - 1 := by
      have h1 : ((m - 2 : ℕ) : ℝ) = (m : ℝ) - 2 := Nat.cast_sub (by omega)
      linarith
    rw [hc]
    have hmR : (4 : ℝ) ≤ m := by exact_mod_cast hm
    have hm0 : (m : ℝ) ≠ 0 := by linarith
    have hm1 : (m : ℝ) - 1 ≠ 0 := by linarith
    field_simp [hm0, hm1]
    ring

private theorem ds4_numer_hasSum {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    HasSum (fun m : ℕ => ds4CoeffA m * r ^ m)
      ((-Real.log (1 - r)) ^ 2 + (7 / 3 - 8 / r) * (-Real.log (1 - r)) +
        2 * realDilog r + 8 - r / 3) := by
  have h1 := ds4_log_sq_hasSum hr0 hr1
  have hlog : HasSum (fun n : ℕ => (if n = 0 then 0 else (n : ℝ)⁻¹) * r ^ n) (-Real.log (1 - r)) :=
    by
    rw [← hasSum_nat_add_iff' 1]
    simp only [Finset.sum_range_one, ite_true, zero_mul, sub_zero]
    refine (Real.hasSum_pow_div_log_of_abs_lt_one (abs_lt.mpr ⟨by linarith,
      hr1⟩)).congr_fun fun n => ?_
    simp only [Nat.succ_ne_zero, ite_false, Nat.cast_add, Nat.cast_one, div_eq_inv_mul]
  have h2 : HasSum (fun m : ℕ => (if m = 0 then 0 else 7 / (3 * (m : ℝ))) * r ^ m)
      ((7 / 3) * (-Real.log (1 - r))) := by
    refine (hlog.mul_left (7 / 3 : ℝ)).congr_fun fun m => ?_
    by_cases hm : m = 0
    · simp [hm]
    · simp only [hm, ite_false]; ring
  have h3 : HasSum (fun m : ℕ => (if m = 0 then 0 else -8 / ((m : ℝ) + 1)) * r ^ m)
      (-(8 / r) * (-Real.log (1 - r)) + 8) := by
    have hlog_raw := Real.hasSum_pow_div_log_of_abs_lt_one (abs_lt.mpr ⟨by linarith, hr1⟩)
    rw [← hasSum_nat_add_iff' 1] at hlog_raw
    simp only [Finset.sum_range_one, pow_one, Nat.cast_zero, zero_add, div_one] at hlog_raw
    have hdiv := hlog_raw.mul_left (-(8 / r))
    have hval : -(8 / r) * (-Real.log (1 - r) - r) = -(8 / r) * (-Real.log (1 - r)) + 8 := by
      field_simp [hr0.ne']; ring
    rw [hval] at hdiv
    rw [← hasSum_nat_add_iff' 1]
    simp only [Finset.sum_range_one, ite_true, zero_mul, sub_zero]
    refine hdiv.congr_fun fun n => ?_
    simp only [Nat.succ_ne_zero, ite_false, Nat.cast_add, Nat.cast_one]
    rw [pow_succ']
    field_simp [hr0.ne']
    ring
  have h4 : HasSum (fun m : ℕ => (if m = 0 then 0 else 2 / (m : ℝ) ^ 2) * r ^ m)
      (2 * realDilog r) := by
    have hsum_dilog : Summable fun n : ℕ => r ^ (n + 1) / ((n : ℝ) + 1) ^ 2 := by
      refine Summable.of_nonneg_of_le (fun n => div_nonneg (pow_nonneg hr0.le _) (sq_nonneg _))
        (fun n => div_le_self (pow_nonneg hr0.le _) (by nlinarith [Nat.cast_nonneg (α := ℝ) n]))
        (by simpa only [pow_succ'] using (summable_geometric_of_lt_one hr0.le hr1).mul_left r)
    have hd := hsum_dilog.hasSum.mul_left 2
    rw [← hasSum_nat_add_iff' 1]
    simp only [Finset.sum_range_one, ite_true, zero_mul, sub_zero]
    refine hd.congr_fun fun n => ?_
    simp only [Nat.succ_ne_zero, ite_false, Nat.cast_add, Nat.cast_one]
    ring
  have h5 : HasSum (fun m : ℕ => (if m = 1 then -(1 / 3 : ℝ) else 0) * r ^ m) (-(r / 3)) := by
    have := hasSum_ite_eq (1 : ℕ) (-(r / 3))
    refine this.congr_fun fun m => ?_
    by_cases hm : m = 1
    · simp only [hm, ite_true, pow_one]; ring
    · simp only [hm, ite_false, zero_mul]
  have hall := (((h1.add h2).add h3).add h4).add h5
  have hval : (-Real.log (1 - r)) ^ 2 + 7 / 3 * (-Real.log (1 - r)) +
      (-(8 / r) * (-Real.log (1 - r)) + 8) + 2 * realDilog r + -(r / 3) =
      (-Real.log (1 - r)) ^ 2 + (7 / 3 - 8 / r) * (-Real.log (1 - r)) +
        2 * realDilog r + 8 - r / 3 := by ring
  rw [hval] at hall
  refine hall.congr_fun fun m => ?_
  by_cases hm4 : m < 4
  · interval_cases m <;>
      simp [ds4CoeffA, ds4Harm, Finset.sum_range_succ] <;> ring
  · unfold ds4CoeffA
    simp only [show ¬ m < 2 by omega, show m ≠ 0 by omega, show m ≠ 1 by omega, hm4, ite_false]
    ring

private theorem ds4_ord_denom_pos {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    0 < (-Real.log (1 - r) - r) ^ 2 := by
  have h1r : 0 < 1 - r := sub_pos.mpr hr1
  have hlt : Real.log (1 - r) < -r := by
    have := Real.log_lt_sub_one_of_pos h1r (by linarith : 1 - r ≠ 1)
    linarith
  exact sq_pos_of_pos (by linarith)

private theorem ds4_tail_bound {c : ℕ → ℝ} (hc0 : ∀ m, 0 ≤ c m) (hc1 : ∀ m, c m ≤ 1)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (K : ℕ) :
    0 ≤ ∑' k : ℕ, c (k + K) * r ^ k ∧
    (∑' k : ℕ, c (k + K) * r ^ k) ≤ (1 - r)⁻¹ := by
  have hgeom := summable_geometric_of_lt_one hr0.le hr1
  have hs : Summable fun k : ℕ => c (k + K) * r ^ k :=
    Summable.of_nonneg_of_le (fun k => mul_nonneg (hc0 _) (pow_nonneg hr0.le k))
      (fun k => by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right (hc1 _) (pow_nonneg hr0.le k))
      hgeom
  refine ⟨tsum_nonneg fun k => mul_nonneg (hc0 _) (pow_nonneg hr0.le k), ?_⟩
  calc ∑' k : ℕ, c (k + K) * r ^ k
      ≤ ∑' k : ℕ, r ^ k :=
        hs.tsum_le_tsum (fun k => by
          simpa only [one_mul] using mul_le_mul_of_nonneg_right (hc1 _) (pow_nonneg hr0.le k)) hgeom
    _ = (1 - r)⁻¹ := tsum_geometric_of_lt_one hr0.le hr1

private theorem ds4_series_split {c : ℕ → ℝ} {S r : ℝ}
    (hsum : HasSum (fun m => c m * r ^ m) S) (K : ℕ) :
    S = (∑ m ∈ Finset.range K, c m * r ^ m) + r ^ K * ∑' k : ℕ, c (k + K) * r ^ k := by
  have hs_shift : HasSum (fun k : ℕ => c (k + K) * r ^ (k + K))
      (S - ∑ m ∈ Finset.range K, c m * r ^ m) := (hasSum_nat_add_iff' K).mpr hsum
  have heq : (∑' k : ℕ, c (k + K) * r ^ (k + K)) = r ^ K * ∑' k : ℕ, c (k + K) * r ^ k := by
    rw [← tsum_mul_left]
    congr 1; funext k; rw [pow_add]; ring
  linarith [hs_shift.tsum_eq, heq]

theorem deSitter4OrderingFraction_bounds_and_limits :
    (∀ r : ℝ, 0 < r → r < 1 →
      1 / 10 + (4 / 75) * r < deSitter4OrderingFraction r ∧
      deSitter4OrderingFraction r < 1) ∧
    Tendsto deSitter4OrderingFraction (𝓝[>] (0 : ℝ)) (𝓝 (1 / 10)) ∧
    Tendsto (fun r : ℝ => if 0 < r then (deSitter4OrderingFraction r - 1 / 10) / r else 0)
      (𝓝[>] (0 : ℝ)) (𝓝 (4 / 75)) ∧
    Tendsto deSitter4OrderingFraction (𝓝[<] (1 : ℝ)) (𝓝 1) := by
  have hbounds : ∀ r : ℝ, 0 < r → r < 1 →
      1 / 10 + (4 / 75) * r < deSitter4OrderingFraction r ∧
      deSitter4OrderingFraction r < 1 := by
    intro r hr0 hr1
    have hD_pos := ds4_ord_denom_pos hr0 hr1
    have hD := ds4_denom_hasSum hr0 hr1
    have hA := ds4_numer_hasSum hr0 hr1
    unfold deSitter4OrderingFraction
    refine ⟨?_, ?_⟩
    · rw [lt_div_iff₀ hD_pos]
      have hDr : HasSum (fun m : ℕ => ds4CoeffD (m - 1) * r ^ m)
          (r * (-Real.log (1 - r) - r) ^ 2) := by
        have hD0 : ds4CoeffD 0 = 0 := by simp [ds4CoeffD]
        rw [← hasSum_nat_add_iff' 1]
        simp only [Finset.sum_range_one, Nat.zero_sub, hD0, zero_mul, sub_zero]
        refine (hD.mul_left r).congr_fun fun n => ?_
        simp only [add_tsub_cancel_right, pow_succ']; ring
      have hgap := ((hA.mul_left 750).sub (hD.mul_left 75)).sub (hDr.mul_left 40)
      have hgap_nn : ∀ m : ℕ, 0 ≤ (750 * ds4CoeffA m - 75 * ds4CoeffD m -
          40 * ds4CoeffD (m - 1)) * r ^ m := fun m => by
        refine mul_nonneg ?_ (pow_nonneg hr0.le m)
        by_cases h5 : m ≤ 5
        · have h0 : 750 * ds4CoeffA m - 75 * ds4CoeffD m - 40 * ds4CoeffD (m - 1) = 0 :=
            ds4Coeff_gap_eq_zero h5
          rw [h0]
        · exact (ds4Coeff_gap_pos (by omega)).le
      have hgap_sum : HasSum (fun m : ℕ =>
          (750 * ds4CoeffA m - 75 * ds4CoeffD m - 40 * ds4CoeffD (m - 1)) * r ^ m)
          (750 * ((-Real.log (1 - r)) ^ 2 + (7 / 3 - 8 / r) * (-Real.log (1 - r)) +
            2 * realDilog r + 8 - r / 3) -
          (75 + 40 * r) * (-Real.log (1 - r) - r) ^ 2) := by
        have hval : 750 * ((-Real.log (1 - r)) ^ 2 + (7 / 3 - 8 / r) * (-Real.log (1 - r)) +
            2 * realDilog r + 8 - r / 3) - 75 * (-Real.log (1 - r) - r) ^ 2 -
            40 * (r * (-Real.log (1 - r) - r) ^ 2) =
            750 * ((-Real.log (1 - r)) ^ 2 + (7 / 3 - 8 / r) * (-Real.log (1 - r)) +
              2 * realDilog r + 8 - r / 3) - (75 + 40 * r) * (-Real.log (1 - r) - r) ^ 2 := by ring
        rw [← hval]
        exact hgap.congr_fun fun m => by ring
      have h6_pos : 0 < (750 * ds4CoeffA 6 - 75 * ds4CoeffD 6 - 40 * ds4CoeffD (6 - 1)) * r ^ 6 :=
        mul_pos (ds4Coeff_gap_pos le_rfl) (pow_pos hr0 6)
      have hsum_ge := hgap_sum.summable.sum_le_tsum ({6} : Finset ℕ) (fun m _ => hgap_nn m)
      rw [Finset.sum_singleton, hgap_sum.tsum_eq] at hsum_ge
      linarith
    · rw [div_lt_one hD_pos]
      have hdiff := hD.sub hA
      have hdiff_nn : ∀ m : ℕ, 0 ≤ (ds4CoeffD m - ds4CoeffA m) * r ^ m := fun m => by
        refine mul_nonneg ?_ (pow_nonneg hr0.le m)
        by_cases hm4 : m < 4
        · simp [ds4CoeffD, ds4CoeffA, hm4]
        · exact (ds4CoeffD_sub_A_pos (not_lt.mp hm4)).le
      have hdiff_sum : HasSum (fun m : ℕ => (ds4CoeffD m - ds4CoeffA m) * r ^ m)
          ((-Real.log (1 - r) - r) ^ 2 -
            ((-Real.log (1 - r)) ^ 2 + (7 / 3 - 8 / r) * (-Real.log (1 - r)) +
              2 * realDilog r + 8 - r / 3)) :=
        hdiff.congr_fun fun m => by ring
      have h4_pos : 0 < (ds4CoeffD 4 - ds4CoeffA 4) * r ^ 4 :=
        mul_pos (ds4CoeffD_sub_A_pos le_rfl) (pow_pos hr0 4)
      have hsum_ge := hdiff_sum.summable.sum_le_tsum ({4} : Finset ℕ) (fun m _ => hdiff_nn m)
      rw [Finset.sum_singleton, hdiff_sum.tsum_eq] at hsum_ge
      linarith
  let Dtail : ℝ → ℝ := fun r => ∑' k : ℕ, ds4CoeffD (k + 6) * r ^ k
  let Atail : ℝ → ℝ := fun r => ∑' k : ℕ, ds4CoeffA (k + 6) * r ^ k
  have hD_exp : ∀ r ∈ Ioo (0 : ℝ) 1,
      (-Real.log (1 - r) - r) ^ 2 = r ^ 4 * (1 / 4 + 1 / 3 * r + r ^ 2 * Dtail r) := by
    intro r hr
    have hs := ds4_series_split (ds4_denom_hasSum hr.1 hr.2) 6
    have hfin : (∑ m ∈ Finset.range 6, ds4CoeffD m * r ^ m) = r ^ 4 * (1 / 4 + 1 / 3 * r) := by
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, ds4CoeffD, ds4Harm]
      norm_num; ring
    rw [hs, hfin]
    dsimp only [Dtail]
    ring
  have hA_exp : ∀ r ∈ Ioo (0 : ℝ) 1,
      (-Real.log (1 - r)) ^ 2 + (7 / 3 - 8 / r) * (-Real.log (1 - r)) +
        2 * realDilog r + 8 - r / 3 =
      r ^ 4 * (1 / 40 + 7 / 150 * r + r ^ 2 * Atail r) := by
    intro r hr
    have hs := ds4_series_split (ds4_numer_hasSum hr.1 hr.2) 6
    have hfin : (∑ m ∈ Finset.range 6, ds4CoeffA m * r ^ m) =
        r ^ 4 * (1 / 40 + 7 / 150 * r) := by
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, ds4CoeffA, ds4Harm]
      norm_num; ring
    rw [hs, hfin]
    dsimp only [Atail]
    ring
  have hinv_tend : Tendsto (fun r : ℝ => r / (1 - r)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hc : ContinuousAt (fun r : ℝ => r / (1 - r)) 0 :=
      continuousAt_id.div (continuousAt_const.sub continuousAt_id)
        (show (1 : ℝ) - 0 ≠ 0 by norm_num)
    simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
  have hrDtail : Tendsto (fun r : ℝ => r * Dtail r) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hinv_tend ?_ ?_
    · filter_upwards [Ioo_mem_nhdsGT one_pos] with r hr
      exact mul_nonneg hr.1.le (ds4_tail_bound ds4CoeffD_nonneg ds4CoeffD_le_one hr.1 hr.2 6).1
    · filter_upwards [Ioo_mem_nhdsGT one_pos] with r hr
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left
        (ds4_tail_bound ds4CoeffD_nonneg ds4CoeffD_le_one hr.1 hr.2 6).2 hr.1.le
  have hrAtail : Tendsto (fun r : ℝ => r * Atail r) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hinv_tend ?_ ?_
    · filter_upwards [Ioo_mem_nhdsGT one_pos] with r hr
      exact mul_nonneg hr.1.le (ds4_tail_bound ds4CoeffA_nonneg ds4CoeffA_le_one hr.1 hr.2 6).1
    · filter_upwards [Ioo_mem_nhdsGT one_pos] with r hr
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left
        (ds4_tail_bound ds4CoeffA_nonneg ds4CoeffA_le_one hr.1 hr.2 6).2 hr.1.le
  have hid0 : Tendsto (fun r : ℝ => r) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    continuous_id.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hD_lim0 : Tendsto (fun r : ℝ => 1 / 4 + 1 / 3 * r + r ^ 2 * Dtail r)
      (𝓝[>] (0 : ℝ)) (𝓝 (1 / 4 : ℝ)) := by
    have h1 := (((tendsto_const_nhds (x := (1 / 4 : ℝ))).add
      (hid0.const_mul (1 / 3 : ℝ))).add (hid0.mul hrDtail))
    simp only [mul_zero, add_zero] at h1
    exact h1.congr fun r => by ring
  have hA_lim0 : Tendsto (fun r : ℝ => 1 / 40 + 7 / 150 * r + r ^ 2 * Atail r)
      (𝓝[>] (0 : ℝ)) (𝓝 (1 / 40 : ℝ)) := by
    have h1 := (((tendsto_const_nhds (x := (1 / 40 : ℝ))).add
      (hid0.const_mul (7 / 150 : ℝ))).add (hid0.mul hrAtail))
    simp only [mul_zero, add_zero] at h1
    exact h1.congr fun r => by ring
  have hlim_zero : Tendsto deSitter4OrderingFraction (𝓝[>] (0 : ℝ)) (𝓝 (1 / 10)) := by
    have hq := hA_lim0.div hD_lim0 (by norm_num : (1 / 4 : ℝ) ≠ 0)
    have hval : (1 / 40 : ℝ) / (1 / 4) = 1 / 10 := by norm_num
    rw [hval] at hq
    refine hq.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT one_pos] with r hr
    dsimp only [Pi.div_apply]
    unfold deSitter4OrderingFraction
    rw [hA_exp r hr, hD_exp r hr]
    have hr4 : r ^ 4 ≠ 0 := pow_ne_zero 4 hr.1.ne'
    rw [mul_div_mul_left _ _ hr4]
  have hlim_slope :
      Tendsto (fun r : ℝ => if 0 < r then (deSitter4OrderingFraction r - 1 / 10) / r else 0)
        (𝓝[>] (0 : ℝ)) (𝓝 (4 / 75)) := by
    have hnum_lim : Tendsto (fun r : ℝ => 2 / 15 + r * (10 * Atail r - Dtail r))
        (𝓝[>] (0 : ℝ)) (𝓝 (2 / 15 : ℝ)) := by
      have h1 := (tendsto_const_nhds (x := (2 / 15 : ℝ))).add ((hrAtail.const_mul 10).sub hrDtail)
      simp only [mul_zero, sub_zero, add_zero] at h1
      exact h1.congr fun r => by ring
    have hden_lim : Tendsto (fun r : ℝ => 10 * (1 / 4 + 1 / 3 * r + r ^ 2 * Dtail r))
        (𝓝[>] (0 : ℝ)) (𝓝 (5 / 2 : ℝ)) := by
      have h1 := hD_lim0.const_mul 10
      have hv : (10 : ℝ) * (1 / 4) = 5 / 2 := by norm_num
      rwa [hv] at h1
    have hq := hnum_lim.div hden_lim (by norm_num : (5 / 2 : ℝ) ≠ 0)
    have hval : (2 / 15 : ℝ) / (5 / 2) = 4 / 75 := by norm_num
    rw [hval] at hq
    refine hq.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT one_pos] with r hr
    dsimp only [Pi.div_apply]
    rw [ite_eq_left hr.1]
    unfold deSitter4OrderingFraction
    have hDpos := ds4_ord_denom_pos hr.1 hr.2
    rw [hD_exp r hr] at hDpos
    rw [hA_exp r hr, hD_exp r hr]
    have hr0' : r ≠ 0 := hr.1.ne'
    have hbr_pos : 0 < 1 / 4 + 1 / 3 * r + r ^ 2 * Dtail r := by
      have hr4p : 0 < r ^ 4 := pow_pos hr.1 4
      nlinarith
    rw [mul_div_mul_left _ _ (pow_ne_zero 4 hr0')]
    rw [eq_div_iff hr0', div_mul_eq_mul_div, div_sub' hbr_pos.ne',
      div_eq_div_iff (by linarith) hbr_pos.ne']
    ring
  have hlim_one : Tendsto deSitter4OrderingFraction (𝓝[<] (1 : ℝ)) (𝓝 1) := by
    have h1mr : Tendsto (fun r : ℝ => 1 - r) (𝓝[<] (1 : ℝ)) (𝓝[>] 0) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, eventually_nhdsWithin_of_forall fun r hr =>
        Set.mem_Ioi.mpr (sub_pos.mpr (Set.mem_Iio.mp hr))⟩
      have hc : ContinuousAt (fun r : ℝ => 1 - r) 1 := continuousAt_const.sub continuousAt_id
      simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
    have hL_top : Tendsto (fun r : ℝ => -Real.log (1 - r)) (𝓝[<] (1 : ℝ)) atTop :=
      tendsto_neg_atBot_atTop.comp (Real.tendsto_log_nhdsGT_zero.comp h1mr)
    have hinvL : Tendsto (fun r : ℝ => (-Real.log (1 - r))⁻¹) (𝓝[<] (1 : ℝ)) (𝓝 0) :=
      tendsto_inv_atTop_zero.comp hL_top
    have hid1 : Tendsto (fun r : ℝ => r) (𝓝[<] (1 : ℝ)) (𝓝 1) :=
      continuous_id.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hinv_r : Tendsto (fun r : ℝ => 7 / 3 - 8 / r) (𝓝[<] (1 : ℝ)) (𝓝 (7 / 3 - 8 : ℝ)) := by
      have h8 : Tendsto (fun r : ℝ => (8 : ℝ) / r) (𝓝[<] (1 : ℝ)) (𝓝 ((8 : ℝ) / 1)) :=
        (tendsto_const_nhds (x := (8 : ℝ))).div hid1 one_ne_zero
      simpa only [div_one] using (tendsto_const_nhds (x := (7 / 3 : ℝ))).sub h8
    have hsum_sq : Summable fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1) ^ 2 := by
      have h1 : Summable fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 2 :=
        Real.summable_one_div_nat_pow.mpr one_lt_two
      rw [← summable_nat_add_iff 1] at h1
      simpa only [Nat.cast_add, Nat.cast_one] using h1
    let C : ℝ := ∑' n : ℕ, (1 : ℝ) / ((n : ℝ) + 1) ^ 2
    have hdilog_bd : ∀ r ∈ Ioo (0 : ℝ) 1, 0 ≤ realDilog r ∧ realDilog r ≤ C := by
      intro r hr
      have hd_sum : Summable fun n : ℕ => r ^ (n + 1) / ((n : ℝ) + 1) ^ 2 :=
        Summable.of_nonneg_of_le (fun n => div_nonneg (pow_nonneg hr.1.le _) (sq_nonneg _))
          (fun n => div_le_div_of_nonneg_right (pow_le_one₀ hr.1.le hr.2.le) (sq_nonneg _))
          hsum_sq
      refine ⟨tsum_nonneg fun n => div_nonneg (pow_nonneg hr.1.le _) (sq_nonneg _), ?_⟩
      exact hd_sum.tsum_le_tsum
        (fun n => div_le_div_of_nonneg_right (pow_le_one₀ hr.1.le hr.2.le) (sq_nonneg _)) hsum_sq
    have hrem_zero : Tendsto (fun r : ℝ =>
        (2 * realDilog r + 8 - r / 3) * ((-Real.log (1 - r))⁻¹) ^ 2) (𝓝[<] (1 : ℝ)) (𝓝 0) := by
      have hhi : Tendsto (fun r : ℝ => (2 * C + 8) * ((-Real.log (1 - r))⁻¹) ^ 2)
          (𝓝[<] (1 : ℝ)) (𝓝 0) := by
        simpa using (hinvL.pow 2).const_mul (2 * C + 8)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hhi ?_ ?_
      · filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
        have h1 := (hdilog_bd r hr).1
        exact mul_nonneg (by linarith [hr.2]) (sq_nonneg _)
      · filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
        have h2 := (hdilog_bd r hr).2
        exact mul_le_mul_of_nonneg_right (by linarith [hr.1]) (sq_nonneg _)
    have hnum1 : Tendsto (fun r : ℝ =>
        1 + (7 / 3 - 8 / r) * (-Real.log (1 - r))⁻¹ +
          (2 * realDilog r + 8 - r / 3) * ((-Real.log (1 - r))⁻¹) ^ 2)
        (𝓝[<] (1 : ℝ)) (𝓝 1) := by
      simpa using ((tendsto_const_nhds (x := (1 : ℝ))).add (hinv_r.mul hinvL)).add hrem_zero
    have hden1 : Tendsto (fun r : ℝ => (1 - r * (-Real.log (1 - r))⁻¹) ^ 2)
        (𝓝[<] (1 : ℝ)) (𝓝 1) := by
      simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub (hid1.mul hinvL)).pow 2
    have hq := hnum1.div hden1 one_ne_zero
    rw [div_one] at hq
    refine hq.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
    dsimp only [Pi.div_apply]
    unfold deSitter4OrderingFraction
    have h1r : 0 < 1 - r := sub_pos.mpr hr.2
    have hLpos : 0 < -Real.log (1 - r) := by
      have := Real.log_lt_sub_one_of_pos h1r (by linarith [hr.1] : 1 - r ≠ 1)
      linarith [hr.1]
    have hLne : -Real.log (1 - r) ≠ 0 := hLpos.ne'
    have hlog_ne : Real.log (1 - r) ≠ 0 := neg_ne_zero.mp hLne
    have hL2 : (-Real.log (1 - r)) ^ 2 ≠ 0 := pow_ne_zero 2 hLne
    have hnum_eq :
        (-Real.log (1 - r)) ^ 2 + (7 / 3 - 8 / r) * (-Real.log (1 - r)) +
          2 * realDilog r + 8 - r / 3 =
        (-Real.log (1 - r)) ^ 2 *
          (1 + (7 / 3 - 8 / r) * (-Real.log (1 - r))⁻¹ +
            (2 * realDilog r + 8 - r / 3) * ((-Real.log (1 - r))⁻¹) ^ 2) := by
      field_simp [hlog_ne]; ring
    have hden_eq :
        (-Real.log (1 - r) - r) ^ 2 =
        (-Real.log (1 - r)) ^ 2 * (1 - r * (-Real.log (1 - r))⁻¹) ^ 2 := by
      field_simp [hlog_ne]; ring
    rw [hnum_eq, hden_eq, mul_div_mul_left _ _ hL2]
  exact ⟨hbounds, hlim_zero, hlim_slope, hlim_one⟩

private theorem ds4_bernoulli_hoeffding_nonneg {p l : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hl : 0 ≤ l) :
    (1 - p) * Real.exp (-p * l) + p * Real.exp ((1 - p) * l) ≤ Real.exp (l ^ 2 / 8) := by
  by_cases hpz : p = 0
  · subst hpz; simp [Real.one_le_exp (show 0 ≤ l ^ 2 / 8 by positivity)]
  by_cases hpo : p = 1
  · subst hpo; simp [Real.one_le_exp (show 0 ≤ l ^ 2 / 8 by positivity)]
  have hp_pos : 0 < p := lt_of_le_of_ne hp0 (Ne.symm hpz)
  have h1p_pos : 0 < 1 - p := sub_pos.mpr (lt_of_le_of_ne hp1 hpo)
  let g : ℝ → ℝ := fun t => 1 - p + p * Real.exp t
  have hg_pos : ∀ t : ℝ, 0 < g t := fun t => by dsimp only [g]; positivity
  let ψ : ℝ → ℝ := fun t => t ^ 2 / 8 + p * t - Real.log (g t)
  let ψ' : ℝ → ℝ := fun t => t / 4 + p - p * Real.exp t / g t
  have hψ_der : ∀ t : ℝ, HasDerivAt ψ (ψ' t) t := fun t => by
    have hg_d : HasDerivAt g (p * Real.exp t) t := by
      have := ((Real.hasDerivAt_exp t).const_mul p).const_add (1 - p)
      exact this
    have h1 : HasDerivAt (fun s : ℝ => s ^ 2 / 8) (t / 4) t := by
      have := (hasDerivAt_pow 2 t).div_const 8
      refine this.congr_deriv ?_
      norm_num; ring
    have h2 : HasDerivAt (fun s : ℝ => p * s) p t := by
      simpa using (hasDerivAt_id t).const_mul p
    have h3 : HasDerivAt (fun s : ℝ => Real.log (g s)) (p * Real.exp t / g t) t :=
      hg_d.log (hg_pos t).ne'
    exact (h1.add h2).sub h3
  have hψ'_der : ∀ t : ℝ, HasDerivAt ψ'
      (1 / 4 - (1 - p) * p * Real.exp t / (g t) ^ 2) t := fun t => by
    have hg_d : HasDerivAt g (p * Real.exp t) t :=
      ((Real.hasDerivAt_exp t).const_mul p).const_add (1 - p)
    have h1 : HasDerivAt (fun s : ℝ => s / 4 + p) (1 / 4) t := by
      simpa using ((hasDerivAt_id t).div_const 4).add_const p
    have h2 : HasDerivAt (fun s : ℝ => p * Real.exp s / g s)
        ((1 - p) * p * Real.exp t / (g t) ^ 2) t := by
      have hd := ((Real.hasDerivAt_exp t).const_mul p).div hg_d (hg_pos t).ne'
      refine hd.congr_deriv ?_
      dsimp only [g]
      field_simp [(hg_pos t).ne']
      ring
    exact h1.sub h2
  have hψ'_nn : ∀ t ∈ Ici (0 : ℝ), 0 ≤ ψ' t := by
    have hm : MonotoneOn ψ' (Ici (0 : ℝ)) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (fun t _ => (hψ'_der t).continuousAt.continuousWithinAt)
        (fun t _ => (hψ'_der t).differentiableAt.differentiableWithinAt)
        (fun t _ => ?_)
      rw [(hψ'_der t).deriv]
      have hamgm : 4 * ((1 - p) * (p * Real.exp t)) ≤ (g t) ^ 2 := by
        dsimp only [g]
        nlinarith [sq_nonneg ((1 - p) - p * Real.exp t)]
      rw [sub_nonneg, div_le_iff₀ (sq_pos_of_pos (hg_pos t))]
      linarith
    intro t ht
    have h0 : ψ' 0 = 0 := by dsimp only [ψ', g]; simp [sub_add_cancel]
    rw [← h0]
    exact hm (Set.mem_Ici.mpr (le_refl 0)) ht (Set.mem_Ici.mp ht)
  have hψ_nn : 0 ≤ ψ l := by
    have hm : MonotoneOn ψ (Ici (0 : ℝ)) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (fun t _ => (hψ_der t).continuousAt.continuousWithinAt)
        (fun t _ => (hψ_der t).differentiableAt.differentiableWithinAt)
        (fun t ht => by rw [(hψ_der t).deriv]; exact hψ'_nn t (interior_subset ht))
    have h0 : ψ 0 = 0 := by dsimp only [ψ, g]; simp [sub_add_cancel]
    rw [← h0]
    exact hm (Set.mem_Ici.mpr (le_refl 0)) (Set.mem_Ici.mpr hl) hl
  have hlog_le : Real.log (g l) ≤ l ^ 2 / 8 + p * l := by dsimp only [ψ] at hψ_nn; linarith
  have hexp_le : g l ≤ Real.exp (l ^ 2 / 8 + p * l) := by
    rw [← Real.log_le_iff_le_exp (hg_pos l)]; exact hlog_le
  have hfac : (1 - p) * Real.exp (-p * l) + p * Real.exp ((1 - p) * l) =
      Real.exp (-p * l) * g l := by
    have hexp : Real.exp (-p * l) * Real.exp l = Real.exp ((1 - p) * l) := by
      rw [← Real.exp_add]; congr 1; ring
    dsimp only [g]
    calc (1 - p) * Real.exp (-p * l) + p * Real.exp ((1 - p) * l)
        = (1 - p) * Real.exp (-p * l) + p * (Real.exp (-p * l) * Real.exp l) := by rw [hexp]
      _ = Real.exp (-p * l) * (1 - p + p * Real.exp l) := by ring
  rw [hfac]
  calc Real.exp (-p * l) * g l
      ≤ Real.exp (-p * l) * Real.exp (l ^ 2 / 8 + p * l) :=
        mul_le_mul_of_nonneg_left hexp_le (Real.exp_pos _).le
    _ = Real.exp (l ^ 2 / 8) := by rw [← Real.exp_add]; congr 1; ring

private theorem ds4_bernoulli_hoeffding_mgf {p l : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (1 - p) * Real.exp (-p * l) + p * Real.exp ((1 - p) * l) ≤ Real.exp (l ^ 2 / 8) := by
  by_cases hl : 0 ≤ l
  · exact ds4_bernoulli_hoeffding_nonneg hp0 hp1 hl
  · have h := ds4_bernoulli_hoeffding_nonneg (p := 1 - p) (l := -l)
      (by linarith) (by linarith) (by linarith)
    have hL : (1 - p) * Real.exp (-p * l) + p * Real.exp ((1 - p) * l) =
        (1 - (1 - p)) * Real.exp (-(1 - p) * (-l)) +
        (1 - p) * Real.exp ((1 - (1 - p)) * (-l)) := by
      have e1 : -p * l = (1 - (1 - p)) * (-l) := by ring
      have e2 : (1 - p) * l = -(1 - p) * (-l) := by ring
      rw [e1, e2]; ring
    have hR : Real.exp ((-l) ^ 2 / 8) = Real.exp (l ^ 2 / 8) := by congr 1; ring
    linarith [h, hL, hR]

private theorem ds4_bernoulli_bernstein_upper_mgf {p l : ℝ} (hp0 : 0 ≤ p)
    (hl0 : 0 ≤ l) (hl3 : l < 3) :
    (1 - p) * Real.exp (-p * l) + p * Real.exp ((1 - p) * l) ≤
      Real.exp (3 * p * l ^ 2 / (2 * (3 - l))) := by
  have hfac : (1 - p) * Real.exp (-p * l) + p * Real.exp ((1 - p) * l) =
      Real.exp (-p * l) * (1 + p * (Real.exp l - 1)) := by
    have hexp : Real.exp (-p * l) * Real.exp l = Real.exp ((1 - p) * l) := by
      rw [← Real.exp_add]; congr 1; ring
    calc (1 - p) * Real.exp (-p * l) + p * Real.exp ((1 - p) * l)
        = (1 - p) * Real.exp (-p * l) + p * (Real.exp (-p * l) * Real.exp l) := by rw [hexp]
      _ = Real.exp (-p * l) * (1 + p * (Real.exp l - 1)) := by ring
  have h1 : (1 - p) * Real.exp (-p * l) + p * Real.exp ((1 - p) * l) ≤
      Real.exp (p * (Real.exp l - 1 - l)) := by
    rw [hfac]
    calc Real.exp (-p * l) * (1 + p * (Real.exp l - 1))
        ≤ Real.exp (-p * l) * Real.exp (p * (Real.exp l - 1)) :=
          mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (p * (Real.exp l - 1))])
            (Real.exp_pos _).le
      _ = Real.exp (p * (Real.exp l - 1 - l)) := by rw [← Real.exp_add]; congr 1; ring
  let f : ℝ → ℝ := fun t => 3 / 2 * (-t - 3 + 9 / (3 - t)) - (Real.exp t - 1 - t)
  let f' : ℝ → ℝ := fun t => 3 / 2 * (-1 + 9 / (3 - t) ^ 2) - (Real.exp t - 1)
  have hf_der : ∀ t ∈ Ico (0 : ℝ) 3, HasDerivAt f (f' t) t := by
    intro t ht
    have h3t : 3 - t ≠ 0 := (sub_pos.mpr ht.2).ne'
    have hsub : HasDerivAt (fun s : ℝ => 3 - s) (-1) t := by
      simpa using (hasDerivAt_id t).const_sub (3 : ℝ)
    have hinv : HasDerivAt (fun s : ℝ => 9 / (3 - s)) (9 / (3 - t) ^ 2) t :=
      ((hasDerivAt_const t (9 : ℝ)).div hsub h3t).congr_deriv (by field_simp [h3t]; ring)
    have ha : HasDerivAt (fun s : ℝ => 3 / 2 * (-s - 3 + 9 / (3 - s)))
        (3 / 2 * (-1 + 9 / (3 - t) ^ 2)) t := by
      have := ((((hasDerivAt_id t).neg.sub_const 3).add hinv).const_mul (3 / 2 : ℝ))
      exact this.congr_deriv (by ring)
    have hb : HasDerivAt (fun s : ℝ => Real.exp s - 1 - s) (Real.exp t - 1) t := by
      have := ((Real.hasDerivAt_exp t).sub_const 1).sub (hasDerivAt_id t)
      exact this.congr_deriv (by ring)
    exact ha.sub hb
  have hf'_der : ∀ t ∈ Ico (0 : ℝ) 3, HasDerivAt f' (27 / (3 - t) ^ 3 - Real.exp t) t := by
    intro t ht
    have h3t : 3 - t ≠ 0 := (sub_pos.mpr ht.2).ne'
    have hsub : HasDerivAt (fun s : ℝ => 3 - s) (-1) t := by
      simpa using (hasDerivAt_id t).const_sub (3 : ℝ)
    have hden2 : HasDerivAt (fun s : ℝ => (3 - s) ^ 2) (-2 * (3 - t)) t :=
      (hsub.pow 2).congr_deriv (by ring)
    have hinv2 : HasDerivAt (fun s : ℝ => 9 / (3 - s) ^ 2) (18 / (3 - t) ^ 3) t :=
      ((hasDerivAt_const t (9 : ℝ)).div hden2 (pow_ne_zero 2 h3t)).congr_deriv
        (by field_simp [h3t]; ring)
    have ha : HasDerivAt (fun s : ℝ => 3 / 2 * (-1 + 9 / (3 - s) ^ 2)) (27 / (3 - t) ^ 3) t := by
      have := (hinv2.const_add (-1 : ℝ)).const_mul (3 / 2 : ℝ)
      exact this.congr_deriv (by ring)
    have hb : HasDerivAt (fun s : ℝ => Real.exp s - 1) (Real.exp t) t :=
      (Real.hasDerivAt_exp t).sub_const 1
    exact ha.sub hb
  have hf'_nn : ∀ t ∈ Ico (0 : ℝ) 3, 0 ≤ f' t := by
    have hm : MonotoneOn f' (Ico (0 : ℝ) 3) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ico 0 3)
        (fun t ht => (hf'_der t ht).continuousAt.continuousWithinAt)
        (fun t ht => (hf'_der t (interior_subset ht)).differentiableAt.differentiableWithinAt)
        (fun t ht => ?_)
      have hmem : t ∈ Ico (0 : ℝ) 3 := interior_subset ht
      rw [(hf'_der t hmem).deriv, sub_nonneg, le_div_iff₀ (pow_pos (sub_pos.mpr hmem.2) 3)]
      have h1x : 1 - t / 3 ≤ Real.exp (-(t / 3)) := by
        linarith [Real.add_one_le_exp (-(t / 3))]
      have hprod : (1 - t / 3) * Real.exp (t / 3) ≤ 1 := by
        calc (1 - t / 3) * Real.exp (t / 3)
            ≤ Real.exp (-(t / 3)) * Real.exp (t / 3) :=
              mul_le_mul_of_nonneg_right h1x (Real.exp_pos _).le
          _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      have hcube := pow_le_pow_left₀ (mul_nonneg (by linarith [hmem.2]) (Real.exp_pos _).le) hprod 3
      rw [mul_pow, ← Real.exp_natCast_mul] at hcube
      have h3t : ((3 : ℕ) : ℝ) * (t / 3) = t := by push_cast; ring
      rw [h3t, one_pow] at hcube
      have hpow : (1 - t / 3) ^ 3 = (3 - t) ^ 3 / 27 := by ring
      rw [hpow] at hcube
      linarith
    intro t ht
    have h0 : f' 0 = 0 := by dsimp only [f']; norm_num
    rw [← h0]
    exact hm ⟨le_refl 0, by norm_num⟩ ht ht.1
  have hf_nn : 0 ≤ f l := by
    have hm : MonotoneOn f (Ico (0 : ℝ) 3) :=
      monotoneOn_of_deriv_nonneg (convex_Ico 0 3)
        (fun t ht => (hf_der t ht).continuousAt.continuousWithinAt)
        (fun t ht => (hf_der t (interior_subset ht)).differentiableAt.differentiableWithinAt)
        (fun t ht => by
          rw [(hf_der t (interior_subset ht)).deriv]
          exact hf'_nn t (interior_subset ht))
    have h0 : f 0 = 0 := by dsimp only [f]; norm_num
    rw [← h0]
    exact hm ⟨le_refl 0, by norm_num⟩ ⟨hl0, hl3⟩ hl0
  have hbound : Real.exp l - 1 - l ≤ l ^ 2 / (2 * (1 - l / 3)) := by
    have h3l : 3 - l ≠ 0 := by linarith
    have heq : 3 / 2 * (-l - 3 + 9 / (3 - l)) = l ^ 2 / (2 * (1 - l / 3)) := by
      field_simp [h3l]; ring
    dsimp only [f] at hf_nn
    linarith
  refine h1.trans (Real.exp_le_exp.mpr ?_)
  have h3l : 3 - l ≠ 0 := by linarith
  calc p * (Real.exp l - 1 - l)
      ≤ p * (l ^ 2 / (2 * (1 - l / 3))) := mul_le_mul_of_nonneg_left hbound hp0
    _ = 3 * p * l ^ 2 / (2 * (3 - l)) := by field_simp [h3l]

private theorem ds4_bernoulli_bernstein_lower_mgf {p l : ℝ} (hp0 : 0 ≤ p) (hl0 : 0 ≤ l) :
    (1 - p) * Real.exp (-p * (-l)) + p * Real.exp ((1 - p) * (-l)) ≤ Real.exp (p * l ^ 2 / 2) := by
  have hfac : (1 - p) * Real.exp (-p * (-l)) + p * Real.exp ((1 - p) * (-l)) =
      Real.exp (p * l) * (1 + p * (Real.exp (-l) - 1)) := by
    have hexp : Real.exp (p * l) * Real.exp (-l) = Real.exp ((1 - p) * (-l)) := by
      rw [← Real.exp_add]; congr 1; ring
    have h2 : -p * (-l) = p * l := by ring
    calc (1 - p) * Real.exp (-p * (-l)) + p * Real.exp ((1 - p) * (-l))
        = (1 - p) * Real.exp (p * l) + p * (Real.exp (p * l) * Real.exp (-l)) := by
          rw [h2, ← hexp]
      _ = Real.exp (p * l) * (1 + p * (Real.exp (-l) - 1)) := by ring
  have h1 : (1 - p) * Real.exp (-p * (-l)) + p * Real.exp ((1 - p) * (-l)) ≤
      Real.exp (p * (Real.exp (-l) - 1 + l)) := by
    rw [hfac]
    calc Real.exp (p * l) * (1 + p * (Real.exp (-l) - 1))
        ≤ Real.exp (p * l) * Real.exp (p * (Real.exp (-l) - 1)) :=
          mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (p * (Real.exp (-l) - 1))])
            (Real.exp_pos _).le
      _ = Real.exp (p * (Real.exp (-l) - 1 + l)) := by rw [← Real.exp_add]; congr 1; ring
  have h2 : Real.exp (-l) - 1 + l ≤ l ^ 2 / 2 := by
    let g : ℝ → ℝ := fun t => t ^ 2 / 2 - (Real.exp (-t) - 1 + t)
    have hg_der : ∀ t : ℝ, HasDerivAt g (t + Real.exp (-t) - 1) t := fun t => by
      have h1 : HasDerivAt (fun s : ℝ => s ^ 2 / 2) t t := by
        have := (hasDerivAt_pow 2 t).div_const 2
        refine this.congr_deriv ?_
        simp
      have h2 : HasDerivAt (fun s : ℝ => Real.exp (-s)) (-Real.exp (-t)) t := by
        have := (Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_id t).neg
        exact this.congr_deriv (by ring)
      exact (h1.sub ((h2.sub_const 1).add (hasDerivAt_id t))).congr_deriv (by ring)
    have hm : MonotoneOn g (Ici (0 : ℝ)) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (fun t _ => (hg_der t).continuousAt.continuousWithinAt)
        (fun t _ => (hg_der t).differentiableAt.differentiableWithinAt)
        (fun t _ => by rw [(hg_der t).deriv]; linarith [Real.add_one_le_exp (-t)])
    have h0 : g 0 = 0 := by dsimp only [g]; norm_num
    have hgl := hm (Set.mem_Ici.mpr (le_refl 0)) (Set.mem_Ici.mpr hl0) hl0
    rw [h0] at hgl
    dsimp only [g] at hgl
    linarith
  refine h1.trans (Real.exp_le_exp.mpr ?_)
  calc p * (Real.exp (-l) - 1 + l)
      ≤ p * (l ^ 2 / 2) := mul_le_mul_of_nonneg_left h2 hp0
    _ = p * l ^ 2 / 2 := by ring

private def symCompScore4 (x y : Event4) : ℝ :=
  {z : Event4 × Event4 | Precedes4 z.1 z.2 ∨ Precedes4 z.2 z.1}.indicator (fun _ => 1) (x, y)

private theorem measurableSet_precedes4 :
    MeasurableSet {z : Event4 × Event4 | Precedes4 z.1 z.2} := by
  change MeasurableSet {z : Event4 × Event4 | ‖z.2.2 - z.1.2‖ ≤ z.2.1 - z.1.1}
  exact measurableSet_le (by fun_prop) (by fun_prop)

private theorem measurableSet_symComp4 :
    MeasurableSet {z : Event4 × Event4 | Precedes4 z.1 z.2 ∨ Precedes4 z.2 z.1} := by
  change MeasurableSet ({z : Event4 × Event4 | ‖z.2.2 - z.1.2‖ ≤ z.2.1 - z.1.1} ∪
    {z : Event4 × Event4 | ‖z.1.2 - z.2.2‖ ≤ z.1.1 - z.2.1})
  exact (measurableSet_le (by fun_prop) (by fun_prop)).union
    (measurableSet_le (by fun_prop) (by fun_prop))

private theorem measurable_symCompScore4 :
    Measurable fun z : Event4 × Event4 => symCompScore4 z.1 z.2 :=
  measurable_const.indicator measurableSet_symComp4

private theorem symCompScore4_bounds (x y : Event4) :
    0 ≤ symCompScore4 x y ∧ symCompScore4 x y ≤ 1 := by
  classical
  simp only [symCompScore4, Set.indicator_apply]
  split_ifs <;> norm_num

private theorem ds4_perm_pair_fiber_sum {N : ℕ} (a b : Fin N) (hab : a ≠ b)
    (f : Event4 × Event4 → ℝ) (ω : Fin N → Event4) :
    ((N : ℝ) * ((N : ℝ) - 1)) * (∑ σ : Equiv.Perm (Fin N), f (ω (σ a), ω (σ b))) =
      (Fintype.card (Equiv.Perm (Fin N)) : ℝ) *
        ∑ ij ∈ (Finset.univ : Finset (Fin N)).offDiag, f (ω ij.1, ω ij.2) := by
  have hN2 : 2 ≤ N := by
    have hcard : 2 ≤ Fintype.card (Fin N) := by
      have hsub : ({a, b} : Finset (Fin N)) ⊆ Finset.univ := Finset.subset_univ _
      have := Finset.card_le_card hsub
      rw [Finset.card_pair hab, Finset.card_univ] at this
      exact this
    simpa only [Fintype.card_fin] using hcard
  have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  have hN1 : (N : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN2
    linarith
  let off : Finset (Fin N × Fin N) := (Finset.univ : Finset (Fin N)).offDiag
  have hmaps : ∀ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin N))), (σ a, σ b) ∈ off := fun σ _ =>
    Finset.mem_offDiag.mpr ⟨Finset.mem_univ _, Finset.mem_univ _, fun h => hab (σ.injective h)⟩
  let fib : Fin N × Fin N → Finset (Equiv.Perm (Fin N)) :=
    fun ij => Finset.univ.filter fun σ : Equiv.Perm (Fin N) => (σ a, σ b) = ij
  have hfib_eq : ∀ ij ∈ off, (fib ij).card = (fib (a, b)).card := by
    intro ij hij
    have hij_ne : ij.1 ≠ ij.2 := (Finset.mem_offDiag.mp hij).2.2
    let τ₁ : Equiv.Perm (Fin N) := Equiv.swap a ij.1
    have hτ₁a : τ₁ a = ij.1 := Equiv.swap_apply_left a ij.1
    have hτ₁b_ne : τ₁ b ≠ ij.1 := by
      intro h; exact hab (τ₁.injective (h.trans hτ₁a.symm)).symm
    let τ₂ : Equiv.Perm (Fin N) := Equiv.swap (τ₁ b) ij.2
    let τ : Equiv.Perm (Fin N) := τ₂ * τ₁
    have hτa : τ a = ij.1 := by
      change τ₂ (τ₁ a) = ij.1
      rw [hτ₁a]
      exact Equiv.swap_apply_of_ne_of_ne hτ₁b_ne.symm hij_ne
    have hτb : τ b = ij.2 := by
      change τ₂ (τ₁ b) = ij.2
      exact Equiv.swap_apply_left (τ₁ b) ij.2
    refine Finset.card_bij (fun σ _ => τ⁻¹ * σ) ?_ ?_ ?_
    · intro σ hσ
      simp only [fib, Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
      have hσ1 : σ a = ij.1 := congrArg Prod.fst hσ
      have hσ2 : σ b = ij.2 := congrArg Prod.snd hσ
      exact Prod.ext
        (by change τ⁻¹ (σ a) = a; rw [hσ1, ← hτa]; exact τ.symm_apply_apply a)
        (by change τ⁻¹ (σ b) = b; rw [hσ2, ← hτb]; exact τ.symm_apply_apply b)
    · intro σ₁ _ σ₂ _ h
      exact mul_left_cancel h
    · intro σ hσ
      refine ⟨τ * σ, ?_, by simp⟩
      simp only [fib, Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
      have hσ1 : σ a = a := congrArg Prod.fst hσ
      have hσ2 : σ b = b := congrArg Prod.snd hσ
      exact Prod.ext
        (by change τ (σ a) = ij.1; rw [hσ1, hτa])
        (by change τ (σ b) = ij.2; rw [hσ2, hτb])
  have hcard_total : (Fintype.card (Equiv.Perm (Fin N)) : ℝ) =
      ((N : ℝ) * ((N : ℝ) - 1)) * ((fib (a, b)).card : ℝ) := by
    have h1 := Finset.card_eq_sum_card_fiberwise hmaps
    rw [Finset.card_univ] at h1
    have h2 : ∑ ij ∈ off, (fib ij).card = off.card * (fib (a, b)).card := by
      rw [Finset.sum_congr rfl hfib_eq, Finset.sum_const, smul_eq_mul]
    rw [h2] at h1
    have hoff_card : (off.card : ℝ) = (N : ℝ) * ((N : ℝ) - 1) := by
      simp only [off, Finset.offDiag_card, Finset.card_univ, Fintype.card_fin]
      have hn : N ≤ N * N := by nlinarith
      rw [Nat.cast_sub hn, Nat.cast_mul]; ring
    have h1R : (Fintype.card (Equiv.Perm (Fin N)) : ℝ) = (off.card : ℝ) * ((fib (a,
      b)).card : ℝ) := by
      exact_mod_cast h1
    rw [h1R, hoff_card]
  rw [← Finset.sum_fiberwise_of_maps_to hmaps (fun σ => f (ω (σ a), ω (σ b)))]
  have hinner : ∀ ij ∈ off,
      (∑ σ ∈ fib ij, f (ω (σ a), ω (σ b))) = ((fib (a, b)).card : ℝ) * f (ω ij.1, ω ij.2) := by
    intro ij hij
    have hcon : ∀ σ ∈ fib ij, f (ω (σ a), ω (σ b)) = f (ω ij.1, ω ij.2) := by
      intro σ hσ
      have hpair : (σ a, σ b) = ij := (Finset.mem_filter.mp hσ).2
      rw [← hpair]
    rw [Finset.sum_congr rfl hcon, Finset.sum_const, nsmul_eq_mul, hfib_eq ij hij]
  rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum, hcard_total]
  dsimp only [off]
  ring

private theorem ds4_pi_restrict_measurePreserving (μ : Measure Event4) [IsProbabilityMeasure μ]
    {m N : ℕ} (h2m : 2 * m ≤ N) :
    MeasurePreserving
      (fun (ω : Fin N → Event4) (i : Fin (2 * m)) => ω ⟨i.val, lt_of_lt_of_le i.isLt h2m⟩)
      (Measure.pi fun _ : Fin N => μ) (Measure.pi fun _ : Fin (2 * m) => μ) := by
  let ψ : (Fin N → Event4) → (Fin (2 * m) → Event4) :=
    fun ω i => ω ⟨i.val, lt_of_lt_of_le i.isLt h2m⟩
  have hψm : Measurable ψ := measurable_pi_iff.mpr fun i => measurable_pi_apply _
  refine ⟨hψm, (Measure.pi_eq fun s hs => ?_).symm⟩
  rw [Measure.map_apply hψm (MeasurableSet.univ_pi hs)]
  let t : Fin N → Set Event4 := fun j =>
    if h : j.val < 2 * m then s ⟨j.val, h⟩ else univ
  have hpre : ψ ⁻¹' Set.univ.pi s = Set.univ.pi t := by
    ext ω
    simp only [mem_preimage, mem_univ_pi, ψ, t]
    constructor
    · intro h j
      split_ifs with hj
      · exact h ⟨j.val, hj⟩
      · trivial
    · intro h i
      have hi := h ⟨i.val, lt_of_lt_of_le i.isLt h2m⟩
      simp only [i.isLt, dite_true] at hi
      exact hi
  rw [hpre, Measure.pi_pi]
  have hprod : (∏ j : Fin N, μ (t j)) = ∏ i : Fin (2 * m), μ (s i) := by
    let e : Fin (2 * m) ↪ Fin N := ⟨fun i => ⟨i.val, lt_of_lt_of_le i.isLt h2m⟩,
      fun i j h => Fin.ext (by simpa using congrArg Fin.val h)⟩
    have hsplit : (Finset.univ : Finset (Fin N)) =
        Finset.univ.map e ∪ (Finset.univ \ Finset.univ.map e) := by
      ext j; simp
    rw [hsplit, Finset.prod_union Finset.disjoint_sdiff, Finset.prod_map]
    have h1 : ∀ i : Fin (2 * m), μ (t (e i)) = μ (s i) := fun i => by
      have hev : (e i).val = i.val := rfl
      change μ (if h : (e i).val < 2 * m then s ⟨(e i).val, h⟩ else univ) = μ (s i)
      simp only [hev, i.isLt, dite_true]
    have h2 : ∀ j ∈ (Finset.univ \ Finset.univ.map e), μ (t j) = 1 := by
      intro j hj
      have hnot : ¬ j.val < 2 * m := by
        intro hlt
        exact (Finset.mem_sdiff.mp hj).2
          (Finset.mem_map.mpr ⟨⟨j.val, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      simp [t, hnot, measure_univ]
    rw [Finset.prod_congr rfl (fun i _ => h1 i), Finset.prod_eq_one h2, mul_one]
  exact hprod

private theorem ds4_pi_prod_pairs (μ : Measure Event4) [IsProbabilityMeasure μ]
    {G : Event4 × Event4 → ℝ} (hG : Measurable G) {B : ℝ} (hB : ∀ z, |G z| ≤ B) :
    ∀ m : ℕ,
      (∫ ω : Fin (2 * m) → Event4,
        (∏ k : Fin m, G (ω ⟨2 * k.val, by omega⟩, ω ⟨2 * k.val + 1, by omega⟩))
        ∂(Measure.pi fun _ : Fin (2 * m) => μ)) =
      (∫ z : Event4 × Event4, G z ∂(μ.prod μ)) ^ m := by
  intro m
  induction m with
  | zero =>
    simp
  | succ m ih =>
    let mp2 := MeasureTheory.measurePreserving_piFinSuccAbove (fun _ : Fin (2 * m + 1) => μ)
      (Fin.last (2 * m))
    let φ : (Fin (2 * (m + 1)) → Event4) → Event4 × (Event4 × (Fin (2 * m) → Event4)) :=
      fun ω => (ω ⟨2 * m + 1, by omega⟩, (ω ⟨2 * m, by omega⟩, fun i => ω ⟨i.val, by omega⟩))
    have hmp : MeasurePreserving φ (Measure.pi fun _ : Fin (2 * (m + 1)) => μ)
        (μ.prod (μ.prod (Measure.pi fun _ : Fin (2 * m) => μ))) := by
      have h1 : MeasurePreserving
          (MeasurableEquiv.piFinSuccAbove (fun _ : Fin ((2 * m + 1) + 1) =>
            Event4) (Fin.last (2 * m + 1)))
          (Measure.pi fun _ : Fin (2 * (m + 1)) => μ)
          (μ.prod (Measure.pi fun _ : Fin (2 * m + 1) => μ)) :=
        MeasureTheory.measurePreserving_piFinSuccAbove (fun _ : Fin ((2 * m + 1) + 1) => μ)
          (Fin.last (2 * m + 1))
      have h2 : MeasurePreserving
          (Prod.map id
            (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (2 * m + 1) => Event4) (Fin.last (2 * m))))
          (μ.prod (Measure.pi fun _ : Fin (2 * m + 1) => μ))
          (μ.prod (μ.prod (Measure.pi fun _ : Fin (2 * m) => μ))) :=
        (MeasurePreserving.id μ).prod mp2
      have hcomp := h2.comp h1
      have heq : (Prod.map id
          (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (2 * m + 1) => Event4) (Fin.last (2 * m)))) ∘
          (MeasurableEquiv.piFinSuccAbove (fun _ : Fin ((2 * m + 1) + 1) =>
            Event4) (Fin.last (2 * m + 1))) =
          φ := by
        funext ω
        refine Prod.ext rfl (Prod.ext ?_ ?_)
        · change ω ((Fin.last (2 * m + 1)).succAbove (Fin.last (2 * m))) = ω ⟨2 * m, by omega⟩
          congr 1; apply Fin.ext; simp [Fin.succAbove_last]
        · funext i
          change ω ((Fin.last (2 * m + 1)).succAbove ((Fin.last (2 * m)).succAbove i)) =
            ω ⟨i.val, by omega⟩
          congr 1; apply Fin.ext; simp [Fin.succAbove_last]
      rwa [heq] at hcomp
    let F : Event4 × (Event4 × (Fin (2 * m) → Event4)) → ℝ :=
      fun u => G (u.2.1, u.1) *
        ∏ k : Fin m, G (u.2.2 ⟨2 * k.val, by omega⟩, u.2.2 ⟨2 * k.val + 1, by omega⟩)
    have hFm : Measurable F := by
      change Measurable fun u : Event4 × (Event4 × (Fin (2 * m) → Event4)) =>
        G (u.2.1, u.1) *
          ∏ k ∈ (Finset.univ : Finset (Fin m)),
            G (u.2.2 ⟨2 * k.val, by omega⟩, u.2.2 ⟨2 * k.val + 1, by omega⟩)
      refine (hG.comp ((measurable_fst.comp measurable_snd).prodMk measurable_fst)).mul
        (Finset.measurable_prod Finset.univ fun k _ => ?_)
      exact hG.comp (((measurable_pi_apply (⟨2 * k.val, by omega⟩ : Fin (2 * m))).comp
          (measurable_snd.comp measurable_snd)).prodMk
        ((measurable_pi_apply (⟨2 * k.val + 1, by omega⟩ : Fin (2 * m))).comp
          (measurable_snd.comp measurable_snd)))
    have hF_comp : (fun ω : Fin (2 * (m + 1)) → Event4 =>
        ∏ k : Fin (m + 1), G (ω ⟨2 * k.val, by omega⟩, ω ⟨2 * k.val + 1, by omega⟩)) =
        fun ω => F (φ ω) := by
      funext ω
      rw [Fin.prod_univ_castSucc]
      dsimp only [F, φ]
      rw [mul_comm]
      rfl
    rw [hF_comp, ← integral_map hmp.measurable.aemeasurable hFm.aestronglyMeasurable, hmp.map_eq]
    have hB0 : 0 ≤ max B 0 := le_max_right B 0
    have hF_int : Integrable F (μ.prod (μ.prod (Measure.pi fun _ : Fin (2 * m) => μ))) := by
      refine Integrable.of_bound hFm.aestronglyMeasurable ((max B 0) ^ (m + 1))
        (Eventually.of_forall fun u => ?_)
      rw [Real.norm_eq_abs]
      dsimp only [F]
      rw [abs_mul, Finset.abs_prod, pow_succ']
      refine mul_le_mul ((hB _).trans (le_max_left B 0)) ?_ (Finset.prod_nonneg fun _ _ =>
        abs_nonneg _) hB0
      calc ∏ k : Fin m, |G (u.2.2 ⟨2 * k.val, by omega⟩, u.2.2 ⟨2 * k.val + 1, by omega⟩)|
          ≤ ∏ _k : Fin m, max B 0 :=
            Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun _ _ =>
              (hB _).trans (le_max_left B 0))
        _ = (max B 0) ^ m := by simp
    rw [integral_prod _ hF_int]
    have hinner : ∀ y : Event4,
        (∫ v : Event4 × (Fin (2 * m) → Event4), F (y, v)
          ∂(μ.prod (Measure.pi fun _ : Fin (2 * m) => μ))) =
        (∫ x : Event4, G (x, y) ∂μ) *
          (∫ ω' : Fin (2 * m) → Event4,
            (∏ k : Fin m, G (ω' ⟨2 * k.val, by omega⟩, ω' ⟨2 * k.val + 1, by omega⟩))
            ∂(Measure.pi fun _ : Fin (2 * m) => μ)) := by
      intro y
      have hFy_int : Integrable (fun v : Event4 × (Fin (2 * m) → Event4) => F (y, v))
          (μ.prod (Measure.pi fun _ : Fin (2 * m) => μ)) := by
        refine Integrable.of_bound (hFm.comp
          (measurable_const.prodMk measurable_id)).aestronglyMeasurable
          ((max B 0) ^ (m + 1)) (Eventually.of_forall fun v => ?_)
        rw [Real.norm_eq_abs]; dsimp only [F]; rw [abs_mul, Finset.abs_prod, pow_succ']
        refine mul_le_mul ((hB _).trans (le_max_left B 0)) ?_ (Finset.prod_nonneg fun _ _ =>
          abs_nonneg _) hB0
        calc ∏ k : Fin m, |G (v.2 ⟨2 * k.val, by omega⟩, v.2 ⟨2 * k.val + 1, by omega⟩)|
            ≤ ∏ _k : Fin m, max B 0 :=
              Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun _ _ =>
                (hB _).trans (le_max_left B 0))
          _ = (max B 0) ^ m := by simp
      rw [integral_prod _ hFy_int]
      simp_rw [F, integral_const_mul, integral_mul_const]
    simp_rw [hinner, ih, integral_mul_const]
    have hG_int : Integrable G (μ.prod μ) :=
      Integrable.of_bound hG.aestronglyMeasurable (max B 0)
        (Eventually.of_forall fun z =>
          by rw [Real.norm_eq_abs]; exact (hB z).trans (le_max_left B 0))
    rw [← integral_prod_symm G hG_int, pow_succ']

private theorem ds4_pi_perm_measurePreserving (μ : Measure Event4) [IsProbabilityMeasure μ]
    {N : ℕ} (σ : Equiv.Perm (Fin N)) :
    MeasurePreserving (fun (ω : Fin N → Event4) i => ω (σ i))
      (Measure.pi fun _ : Fin N => μ) (Measure.pi fun _ : Fin N => μ) := by
  let ψ : (Fin N → Event4) → (Fin N → Event4) := fun ω i => ω (σ i)
  have hψm : Measurable ψ := measurable_pi_iff.mpr fun i => measurable_pi_apply (σ i)
  refine ⟨hψm, (Measure.pi_eq fun s hs => ?_).symm⟩
  rw [Measure.map_apply hψm (MeasurableSet.univ_pi hs)]
  have hpre : ψ ⁻¹' Set.univ.pi s = Set.univ.pi (fun j => s (σ.symm j)) := by
    ext ω
    simp only [mem_preimage, mem_univ_pi, ψ]
    constructor
    · intro h j; simpa only [Equiv.apply_symm_apply] using h (σ.symm j)
    · intro h i; simpa only [Equiv.symm_apply_apply] using h (σ i)
  rw [hpre, Measure.pi_pi]
  exact Fintype.prod_equiv σ.symm (fun j => μ (s (σ.symm j))) (fun i => μ (s i)) fun _ => rfl

private def ds4EvenIdx {N : ℕ} (k : Fin (N / 2)) : Fin N :=
  ⟨2 * k.val, by omega⟩

private def ds4OddIdx {N : ℕ} (k : Fin (N / 2)) : Fin N :=
  ⟨2 * k.val + 1, by omega⟩

private theorem measurable_symCompScore4_pair {N : ℕ} (a b : Fin N) :
    Measurable fun ω : Fin N → Event4 => symCompScore4 (ω a) (ω b) := by
  have h1 : MeasurableSet {ω : Fin N → Event4 | ‖(ω b).2 - (ω a).2‖ ≤ (ω b).1 - (ω a).1} :=
    measurableSet_le (by fun_prop) (by fun_prop)
  have h2 : MeasurableSet {ω : Fin N → Event4 | ‖(ω a).2 - (ω b).2‖ ≤ (ω a).1 - (ω b).1} :=
    measurableSet_le (by fun_prop) (by fun_prop)
  let S : Set (Fin N → Event4) :=
    {ω : Fin N → Event4 | ‖(ω b).2 - (ω a).2‖ ≤ (ω b).1 - (ω a).1} ∪
    {ω : Fin N → Event4 | ‖(ω a).2 - (ω b).2‖ ≤ (ω a).1 - (ω b).1}
  have hset : (fun ω : Fin N → Event4 => symCompScore4 (ω a) (ω b)) = S.indicator (fun _ => 1) := by
    funext ω
    by_cases h : ω ∈ S
    · have h' : (ω a, ω b) ∈ {z : Event4 × Event4 | Precedes4 z.1 z.2 ∨ Precedes4 z.2 z.1} := h
      unfold symCompScore4
      rw [Set.indicator_of_mem h', Set.indicator_of_mem h]
    · have h' : (ω a, ω b) ∉ {z : Event4 × Event4 | Precedes4 z.1 z.2 ∨ Precedes4 z.2 z.1} := h
      unfold symCompScore4
      rw [Set.indicator_of_notMem h', Set.indicator_of_notMem h]
  rw [hset]
  exact measurable_const.indicator (h1.union h2)

private def ds4SymUstat (N : ℕ) (ω : Fin N → Event4) : ℝ :=
  (1 / ((N : ℝ) * ((N : ℝ) - 1))) *
    ∑ ij ∈ (Finset.univ : Finset (Fin N)).offDiag, symCompScore4 (ω ij.1) (ω ij.2)

private theorem ds4_causalFraction4_ae_eq_symComp (μ : Measure Event4) [IsProbabilityMeasure μ]
    (hno : ∀ x : Event4, μ {x} = 0) (N : ℕ) :
    causalFraction4 =ᵐ[Measure.pi fun _ : Fin N => μ] ds4SymUstat N := by
  let P : Measure (Fin N → Event4) := Measure.pi fun _ : Fin N => μ
  have hpair_ne : ∀ i j : Fin N, i ≠ j → ∀ᵐ ω ∂P, ω i ≠ ω j := by
    intro i j hij
    have hdiag_m : MeasurableSet {z : Event4 × Event4 | z.1 = z.2} :=
      measurableSet_eq_fun measurable_fst measurable_snd
    have hdiag0 : (μ.prod μ) {z : Event4 × Event4 | z.1 = z.2} = 0 := by
      refine Measure.measure_prod_null_of_ae_null hdiag_m (Eventually.of_forall fun x => ?_)
      change μ (Prod.mk x ⁻¹' {z : Event4 × Event4 | z.1 = z.2}) = 0
      have hsec : Prod.mk x ⁻¹' {z : Event4 × Event4 | z.1 = z.2} = {x} := by
        ext y; simp [eq_comm]
      rw [hsec, hno x]
    have hi := ProbabilityTheory.iIndepFun_pi (μ := fun _ : Fin N => μ)
      (X := fun _ => id) (fun _ => measurable_id.aemeasurable)
    have hp := (ProbabilityTheory.indepFun_iff_map_prod_eq_prod_map_map
      (measurable_pi_apply i).aemeasurable (measurable_pi_apply j).aemeasurable).mp
      (hi.indepFun hij)
    have hmap : P.map (fun ω => (ω i, ω j)) = μ.prod μ := by
      simpa only [(measurePreserving_eval (fun _ : Fin N => μ) i).map_eq,
        (measurePreserving_eval (fun _ : Fin N => μ) j).map_eq] using! hp
    rw [ae_iff]
    simp only [not_not]
    change P ((fun ω : Fin N → Event4 => (ω i, ω j)) ⁻¹' {z | z.1 = z.2}) = 0
    rw [← Measure.map_apply (by fun_prop) hdiag_m, hmap, hdiag0]
  have hall_ne : ∀ᵐ ω ∂P, ∀ i j : Fin N, i ≠ j → ω i ≠ ω j := by
    rw [ae_all_iff]; intro i; rw [ae_all_iff]; intro j
    by_cases hij : i = j
    · exact Eventually.of_forall fun _ h => (h hij).elim
    · filter_upwards [hpair_ne i j hij] with ω hω _; exact hω
  filter_upwards [hall_ne] with ω hω
  unfold causalFraction4 causalCount4
  have hswap : (∑ ij ∈ (Finset.univ : Finset (Fin N)).offDiag, pairScore4 ij ω) =
      ∑ ij ∈ (Finset.univ : Finset (Fin N)).offDiag, pairScore4 (ij.2, ij.1) ω := by
    refine Finset.sum_equiv (Equiv.prodComm (Fin N) (Fin N)) (fun ij => ?_) (fun ij _ => rfl)
    simp only [Finset.mem_offDiag, Finset.mem_univ, true_and, Equiv.prodComm_apply, Prod.fst_swap,
      Prod.snd_swap, ne_comm]
  have hsum2 : 2 * (∑ ij ∈ (Finset.univ : Finset (Fin N)).offDiag, pairScore4 ij ω) =
      ∑ ij ∈ (Finset.univ : Finset (Fin N)).offDiag, symCompScore4 (ω ij.1) (ω ij.2) := by
    rw [two_mul]
    conv_lhs => rhs; rw [hswap]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ij hij => ?_
    have hij_ne : ij.1 ≠ ij.2 := (Finset.mem_offDiag.mp hij).2.2
    have hne_ev : ω ij.1 ≠ ω ij.2 := hω ij.1 ij.2 hij_ne
    classical
    simp only [pairScore4, symCompScore4, Set.indicator_apply, Set.mem_ofPred_eq]
    by_cases h1 : Precedes4 (ω ij.1) (ω ij.2)
    · have h2 : ¬ Precedes4 (ω ij.2) (ω ij.1) := fun h2 => hne_ev (precedes4_antisymm h1 h2)
      simp [h1, h2]
    · by_cases h2 : Precedes4 (ω ij.2) (ω ij.1)
      · simp [h1, h2]
      · simp [h1, h2]
  calc (2 / ((N : ℝ) * ((N : ℝ) - 1))) *
          ∑ ij ∈ (Finset.univ : Finset (Fin N)).offDiag, pairScore4 ij ω
      = (1 / ((N : ℝ) * ((N : ℝ) - 1))) *
          (2 * ∑ ij ∈ (Finset.univ : Finset (Fin N)).offDiag, pairScore4 ij ω) := by ring
    _ = (1 / ((N : ℝ) * ((N : ℝ) - 1))) *
          ∑ ij ∈ (Finset.univ : Finset (Fin N)).offDiag, symCompScore4 (ω ij.1) (ω ij.2) := by
        rw [hsum2]

private theorem ds4_ustat_V1_mgf_eq (μ : Measure Event4) [IsProbabilityMeasure μ]
    (N : ℕ) (l : ℝ) :
    (∫ ω : Fin N → Event4,
      Real.exp (l * ((∑ k : Fin (N / 2), symCompScore4 (ω (ds4EvenIdx k)) (ω (ds4OddIdx k))) -
        ((N / 2 : ℕ) : ℝ) * comparablePairProb4 μ))
      ∂(Measure.pi fun _ : Fin N => μ)) =
    ((1 - comparablePairProb4 μ) * Real.exp (-comparablePairProb4 μ * l) +
      comparablePairProb4 μ * Real.exp ((1 - comparablePairProb4 μ) * l)) ^ (N / 2) := by
  let m : ℕ := N / 2
  let p : ℝ := comparablePairProb4 μ
  have h2m : 2 * m ≤ N := by dsimp only [m]; omega
  let G : Event4 × Event4 → ℝ := fun z => Real.exp (l * (symCompScore4 z.1 z.2 - p))
  have hGm : Measurable G :=
    Real.continuous_exp.measurable.comp
      (measurable_const.mul (measurable_symCompScore4.sub measurable_const))
  have hGb : ∀ z, |G z| ≤ Real.exp (|l| * (1 + |p|)) := fun z => by
    rw [abs_of_pos (Real.exp_pos _)]
    refine Real.exp_le_exp.mpr ?_
    have h0 := (symCompScore4_bounds z.1 z.2).1
    have h1 := (symCompScore4_bounds z.1 z.2).2
    have habs : |symCompScore4 z.1 z.2 - p| ≤ 1 + |p| := by
      have := abs_sub (symCompScore4 z.1 z.2) p
      rw [abs_of_nonneg h0] at this; linarith
    calc l * (symCompScore4 z.1 z.2 - p) ≤ |l * (symCompScore4 z.1 z.2 - p)| := le_abs_self _
      _ = |l| * |symCompScore4 z.1 z.2 - p| := abs_mul _ _
      _ ≤ |l| * (1 + |p|) := mul_le_mul_of_nonneg_left habs (abs_nonneg l)
  have hprod_eq : (fun ω : Fin N → Event4 =>
      Real.exp (l * ((∑ k : Fin m, symCompScore4 (ω (ds4EvenIdx k)) (ω (ds4OddIdx k))) -
        (m : ℝ) * p))) =
      fun ω => ∏ k : Fin m, G (ω (ds4EvenIdx k), ω (ds4OddIdx k)) := by
    funext ω
    rw [← Real.exp_sum]
    congr 1
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
  change (∫ ω : Fin N → Event4,
      Real.exp (l * ((∑ k : Fin m, symCompScore4 (ω (ds4EvenIdx k)) (ω (ds4OddIdx k))) -
        (m : ℝ) * p))
      ∂(Measure.pi fun _ : Fin N => μ)) =
    ((1 - p) * Real.exp (-p * l) + p * Real.exp ((1 - p) * l)) ^ m
  rw [hprod_eq]
  have hres := ds4_pi_restrict_measurePreserving μ h2m
  let g : (Fin (2 * m) → Event4) → ℝ := fun ω' =>
    ∏ k : Fin m, G (ω' ⟨2 * k.val, by omega⟩, ω' ⟨2 * k.val + 1, by omega⟩)
  have hg_meas : Measurable g :=
    Finset.measurable_prod Finset.univ fun k _ => by
      have ha : Measurable fun ω' : Fin (2 * m) → Event4 => ω' ⟨2 * k.val, by omega⟩ :=
        measurable_pi_apply _
      have hb : Measurable fun ω' : Fin (2 * m) → Event4 => ω' ⟨2 * k.val + 1, by omega⟩ :=
        measurable_pi_apply _
      exact hGm.comp (ha.prodMk hb)
  have hcomp : (∫ ω : Fin N → Event4,
      (∏ k : Fin m, G (ω (ds4EvenIdx k), ω (ds4OddIdx k))) ∂(Measure.pi fun _ : Fin N => μ)) =
      ∫ ω' : Fin (2 * m) → Event4, g ω' ∂(Measure.pi fun _ : Fin (2 * m) => μ) := by
    have hm := integral_map (μ := Measure.pi fun _ : Fin N => μ)
      hres.measurable.aemeasurable (by rw [hres.map_eq]; exact hg_meas.aestronglyMeasurable)
    rw [hres.map_eq] at hm
    rw [hm]
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    dsimp only [g, ds4EvenIdx, ds4OddIdx]
  have hG_mean : (∫ z : Event4 × Event4, G z ∂(μ.prod μ)) =
      (1 - p) * Real.exp (-p * l) + p * Real.exp ((1 - p) * l) := by
    let S : Set (Event4 × Event4) := {z | Precedes4 z.1 z.2 ∨ Precedes4 z.2 z.1}
    have hSm : MeasurableSet S := measurableSet_symComp4
    have hpt : G = S.indicator (fun _ => Real.exp (l * (1 - p))) +
        Sᶜ.indicator (fun _ => Real.exp (l * (-p))) := by
      funext z
      rcases z with ⟨x, y⟩
      dsimp only [G, symCompScore4]
      by_cases hz : (x, y) ∈ S
      · have hz' : (x, y) ∈ {z : Event4 × Event4 | Precedes4 z.1 z.2 ∨ Precedes4 z.2 z.1} := hz
        simp only [Pi.add_apply, indicator_of_mem hz, indicator_of_mem hz',
          indicator_of_notMem (Set.notMem_compl_iff.mpr hz), add_zero]
      · have hz' : (x, y) ∉ {z : Event4 × Event4 | Precedes4 z.1 z.2 ∨ Precedes4 z.2 z.1} := hz
        simp only [Pi.add_apply, indicator_of_notMem hz, indicator_of_notMem hz',
          indicator_of_mem (Set.mem_compl hz), zero_add, zero_sub]
    rw [hpt]
    simp only [Pi.add_apply]
    rw [integral_add (integrable_indicator_iff hSm |>.mpr (integrable_const _))
      (integrable_indicator_iff hSm.compl |>.mpr (integrable_const _)),
      integral_indicator_const _ hSm, integral_indicator_const _ hSm.compl,
      smul_eq_mul, smul_eq_mul]
    have hSc : (μ.prod μ).real Sᶜ = 1 - p := by
      rw [probReal_compl_eq_one_sub hSm]
      rfl
    have hS_eq : (μ.prod μ).real S = p := rfl
    rw [hS_eq, hSc]
    ring
  rw [hcomp]
  dsimp only [g]
  rw [ds4_pi_prod_pairs μ hGm hGb m, hG_mean]

private theorem ds4_ustat_mgf_bound (μ : Measure Event4) [IsProbabilityMeasure μ]
    (hno : ∀ x : Event4, μ {x} = 0) {N : ℕ} (hN : 2 ≤ N) (l : ℝ) :
    (∫ ω : Fin N → Event4,
        Real.exp ((((N / 2 : ℕ) : ℝ) * l) * (causalFraction4 ω - comparablePairProb4 μ))
        ∂(Measure.pi fun _ : Fin N => μ)) ≤
      ((1 - comparablePairProb4 μ) * Real.exp (-comparablePairProb4 μ * l) +
        comparablePairProb4 μ * Real.exp ((1 - comparablePairProb4 μ) * l)) ^ (N / 2) := by
  let m : ℕ := N / 2
  let t : ℝ := (m : ℝ) * l
  let p : ℝ := comparablePairProb4 μ
  let P : Measure (Fin N → Event4) := Measure.pi fun _ : Fin N => μ
  have hm_pos : 0 < m := by dsimp only [m]; omega
  have hmR_pos : (0 : ℝ) < m := by exact_mod_cast hm_pos
  let U : (Fin N → Event4) → ℝ := ds4SymUstat N
  have hcongr_int : (∫ ω, Real.exp (t * (causalFraction4 ω - p)) ∂P) =
      ∫ ω, Real.exp (t * (U ω - p)) ∂P := by
    refine integral_congr_ae ?_
    filter_upwards [ds4_causalFraction4_ae_eq_symComp μ hno N] with ω hω
    rw [hω]
  let V : Equiv.Perm (Fin N) → (Fin N → Event4) → ℝ := fun σ ω =>
    (1 / (m : ℝ)) * ∑ k : Fin m, symCompScore4 (ω (σ (ds4EvenIdx k))) (ω (σ (ds4OddIdx k)))
  let cN : ℝ := (Fintype.card (Equiv.Perm (Fin N)) : ℝ)
  have hcN_pos : 0 < cN := by
    dsimp only [cN]
    exact_mod_cast Fintype.card_pos (α := Equiv.Perm (Fin N))
  have hU_avg : ∀ ω : Fin N → Event4, U ω = ∑ σ : Equiv.Perm (Fin N), cN⁻¹ * V σ ω := by
    intro ω
    dsimp only [V]
    rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_comm]
    have hinner : ∀ k : Fin m,
        (∑ σ : Equiv.Perm (Fin N),
          symCompScore4 (ω (σ (ds4EvenIdx k))) (ω (σ (ds4OddIdx k)))) =
        (cN / ((N : ℝ) * ((N : ℝ) - 1))) *
          ∑ ij ∈ (Finset.univ : Finset (Fin N)).offDiag, symCompScore4 (ω ij.1) (ω ij.2) := by
      intro k
      have hfib := ds4_perm_pair_fiber_sum (ds4EvenIdx k) (ds4OddIdx k)
        (by intro h; have := congrArg Fin.val h; dsimp only [ds4EvenIdx, ds4OddIdx] at this; omega)
        (fun z => symCompScore4 z.1 z.2) ω
      have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
      have hN1 : (N : ℝ) - 1 ≠ 0 := by
        have : (2 : ℝ) ≤ N := by exact_mod_cast hN
        linarith
      have hNN1 : (N : ℝ) * ((N : ℝ) - 1) ≠ 0 := mul_ne_zero hN0 hN1
      rw [div_mul_eq_mul_div, eq_div_iff hNN1, mul_comm]
      exact hfib
    rw [Finset.sum_congr rfl (fun k _ => hinner k), Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    dsimp only [U, ds4SymUstat]
    field_simp [hcN_pos.ne', hmR_pos.ne']
  have hjensen : ∀ ω : Fin N → Event4,
      Real.exp (t * (U ω - p)) ≤ ∑ σ : Equiv.Perm (Fin N), cN⁻¹ * Real.exp (t * (V σ ω - p)) := by
    intro ω
    have hw_nn : ∀ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin N))), 0 ≤ cN⁻¹ :=
      fun _ _ => by positivity
    have hw_sum : ∑ _σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin N))), cN⁻¹ = 1 := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      exact mul_inv_cancel₀ hcN_pos.ne'
    have hconv := convexOn_exp.map_sum_le hw_nn hw_sum
      (p := fun σ => t * (V σ ω - p)) (fun _ _ => Set.mem_univ _)
    have harg : (∑ σ : Equiv.Perm (Fin N), cN⁻¹ • (t * (V σ ω - p))) = t * (U ω - p) := by
      simp_rw [smul_eq_mul]
      rw [hU_avg ω, mul_sub, Finset.mul_sum]
      have hconst : t * p = ∑ _σ : Equiv.Perm (Fin N), cN⁻¹ * (t * p) := by
        rw [← Finset.sum_mul, hw_sum, one_mul]
      rw [hconst, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun σ _ => by ring
    rw [harg] at hconv
    simpa only [smul_eq_mul] using hconv
  have hV_meas : ∀ σ : Equiv.Perm (Fin N), Measurable (fun ω => Real.exp (t * (V σ ω - p))) := by
    intro σ
    have hsum : Measurable (fun ω : Fin N → Event4 =>
        ∑ k : Fin m, symCompScore4 (ω (σ (ds4EvenIdx k))) (ω (σ (ds4OddIdx k)))) :=
      Finset.measurable_sum Finset.univ fun k _ =>
        measurable_symCompScore4_pair (σ (ds4EvenIdx k)) (σ (ds4OddIdx k))
    have hVm : Measurable (V σ) := hsum.const_mul (1 / (m : ℝ))
    exact Real.continuous_exp.measurable.comp (measurable_const.mul (hVm.sub measurable_const))
  have hV_int : ∀ σ : Equiv.Perm (Fin N),
      Integrable (fun ω => Real.exp (t * (V σ ω - p))) P := by
    intro σ
    refine Integrable.of_bound (hV_meas σ).aestronglyMeasurable
      (Real.exp (|t| * (1 + |p|))) (Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    refine Real.exp_le_exp.mpr ?_
    have hV0 : 0 ≤ V σ ω := mul_nonneg (by positivity)
      (Finset.sum_nonneg fun k _ => (symCompScore4_bounds _ _).1)
    have hV1 : V σ ω ≤ 1 := by
      have hs : (∑ k : Fin m, symCompScore4 (ω (σ (ds4EvenIdx k))) (ω (σ (ds4OddIdx k)))) ≤
          (m : ℝ) := by
        calc _ ≤ ∑ _k : Fin m, (1 : ℝ) :=
              Finset.sum_le_sum fun k _ => (symCompScore4_bounds _ _).2
          _ = (m : ℝ) := by simp
      dsimp only [V]
      rw [one_div, inv_mul_le_iff₀ hmR_pos, mul_one]
      exact hs
    have habs : |V σ ω - p| ≤ 1 + |p| := by
      have := abs_sub (V σ ω) p
      rw [abs_of_nonneg hV0] at this
      linarith
    calc t * (V σ ω - p) ≤ |t * (V σ ω - p)| := le_abs_self _
      _ = |t| * |V σ ω - p| := abs_mul _ _
      _ ≤ |t| * (1 + |p|) := mul_le_mul_of_nonneg_left habs (abs_nonneg t)
  have hU_int : Integrable (fun ω => Real.exp (t * (U ω - p))) P := by
    have hsum : Measurable (fun ω : Fin N → Event4 =>
        ∑ ij ∈ (Finset.univ : Finset (Fin N)).offDiag, symCompScore4 (ω ij.1) (ω ij.2)) :=
      Finset.measurable_sum _ fun ij _ => measurable_symCompScore4_pair ij.1 ij.2
    have hUm : Measurable U := hsum.const_mul (1 / ((N : ℝ) * ((N : ℝ) - 1)))
    refine (integrable_finsetSum (Finset.univ : Finset (Equiv.Perm (Fin N)))
      fun σ _ => (hV_int σ).const_mul cN⁻¹).mono'
      ((Real.continuous_exp.measurable.comp
        (measurable_const.mul (hUm.sub measurable_const))).aestronglyMeasurable)
      (Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact hjensen ω
  have hsymm : ∀ σ : Equiv.Perm (Fin N),
      (∫ ω, Real.exp (t * (V σ ω - p)) ∂P) = ∫ ω, Real.exp (t * (V 1 ω - p)) ∂P := by
    intro σ
    have hmp := ds4_pi_perm_measurePreserving μ σ
    have hcomp : (fun ω : Fin N → Event4 => Real.exp (t * (V σ ω - p))) =
        fun ω => Real.exp (t * (V 1 (fun i => ω (σ i)) - p)) := by
      funext ω; rfl
    rw [hcomp, ← integral_map hmp.measurable.aemeasurable (hV_meas 1).aestronglyMeasurable,
      hmp.map_eq]
  have hle_V1 : (∫ ω, Real.exp (t * (U ω - p)) ∂P) ≤ ∫ ω, Real.exp (t * (V 1 ω - p)) ∂P := by
    calc ∫ ω, Real.exp (t * (U ω - p)) ∂P
        ≤ ∫ ω, ∑ σ : Equiv.Perm (Fin N), cN⁻¹ * Real.exp (t * (V σ ω - p)) ∂P :=
          integral_mono hU_int (integrable_finsetSum (Finset.univ : Finset (Equiv.Perm (Fin N)))
            fun σ _ => (hV_int σ).const_mul cN⁻¹) hjensen
      _ = ∑ σ : Equiv.Perm (Fin N), cN⁻¹ * ∫ ω, Real.exp (t * (V σ ω - p)) ∂P := by
          rw [integral_finsetSum (Finset.univ : Finset (Equiv.Perm (Fin N)))
            fun σ _ => (hV_int σ).const_mul cN⁻¹]
          refine Finset.sum_congr rfl fun σ _ => integral_const_mul _ _
      _ = ∑ _σ : Equiv.Perm (Fin N), cN⁻¹ * ∫ ω, Real.exp (t * (V 1 ω - p)) ∂P :=
          Finset.sum_congr rfl fun σ _ => by rw [hsymm σ]
      _ = ∫ ω, Real.exp (t * (V 1 ω - p)) ∂P := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
            mul_inv_cancel₀ hcN_pos.ne', one_mul]
  have hV1_eq : (∫ ω, Real.exp (t * (V 1 ω - p)) ∂P) =
      ∫ ω, Real.exp (l * ((∑ k : Fin m, symCompScore4 (ω (ds4EvenIdx k)) (ω (ds4OddIdx k))) -
        (m : ℝ) * p)) ∂P := by
    congr 1; funext ω; congr 1
    dsimp only [V, t]
    simp only [Equiv.Perm.coe_one, id_eq]
    field_simp [hmR_pos.ne']
  change (∫ ω, Real.exp (t * (causalFraction4 ω - p)) ∂P) ≤
    ((1 - p) * Real.exp (-p * l) + p * Real.exp ((1 - p) * l)) ^ m
  rw [hcongr_int]
  exact (hle_V1.trans_eq hV1_eq).trans_eq (ds4_ustat_V1_mgf_eq μ N l)

private theorem ds4_prob_real_le_one {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsProbabilityMeasure μ] (s : Set α) : μ.real s ≤ 1 := by
  calc μ.real s ≤ μ.real univ := measureReal_mono (Set.subset_univ s)
    _ = 1 := by rw [measureReal_def, measure_univ, ENNReal.toReal_one]

theorem causalFraction4_ustat_concentration
    (μ : Measure Event4) [IsProbabilityMeasure μ] (hno : ∀ x : Event4, μ {x} = 0)
    (N : ℕ) {ε : ℝ} (hε : 0 < ε) :
    0 < 2 * comparablePairProb4 μ + 2 * ε / 3 ∧
    (Measure.pi fun _ : Fin N => μ).real
      {ω : Fin N → Event4 | comparablePairProb4 μ + ε ≤ causalFraction4 ω} ≤
      Real.exp (-2 * ((N / 2 : ℕ) : ℝ) * ε ^ 2) ∧
    (Measure.pi fun _ : Fin N => μ).real
      {ω : Fin N → Event4 | causalFraction4 ω ≤ comparablePairProb4 μ - ε} ≤
      Real.exp (-2 * ((N / 2 : ℕ) : ℝ) * ε ^ 2) ∧
    (Measure.pi fun _ : Fin N => μ).real
      {ω : Fin N → Event4 | ε ≤ |causalFraction4 ω - comparablePairProb4 μ|} ≤
      2 * Real.exp (-2 * ((N / 2 : ℕ) : ℝ) * ε ^ 2) ∧
    (Measure.pi fun _ : Fin N => μ).real
      {ω : Fin N → Event4 | comparablePairProb4 μ + ε ≤ causalFraction4 ω} ≤
      Real.exp (-(((N / 2 : ℕ) : ℝ) * ε ^ 2) / (2 * comparablePairProb4 μ + 2 * ε / 3)) ∧
    (Measure.pi fun _ : Fin N => μ).real
      {ω : Fin N → Event4 | causalFraction4 ω ≤ comparablePairProb4 μ - ε} ≤
      Real.exp (-(((N / 2 : ℕ) : ℝ) * ε ^ 2) / (2 * comparablePairProb4 μ + 2 * ε / 3)) := by
  let P : Measure (Fin N → Event4) := Measure.pi fun _ : Fin N => μ
  let p : ℝ := comparablePairProb4 μ
  have hp0 : 0 ≤ p := measureReal_nonneg
  have hp1 : p ≤ 1 := by
    dsimp only [p, comparablePairProb4]
    exact ds4_prob_real_le_one _
  have hden_pos : 0 < 2 * p + 2 * ε / 3 := by linarith
  have hmarkov_upper : ∀ {t : ℝ}, 0 < t →
      P.real {ω | p + ε ≤ causalFraction4 ω} ≤
        Real.exp (-t * ε) * ∫ ω, Real.exp (t * (causalFraction4 ω - p)) ∂P := by
    intro t ht
    have hm_int : Integrable (fun ω => Real.exp (t * (causalFraction4 ω - p))) P := by
      have hcf_bd : ∀ ω : Fin N → Event4, 0 ≤ causalFraction4 ω ∧ causalFraction4 ω ≤ 2 := by
        intro ω
        unfold causalFraction4 causalCount4
        by_cases hN2 : N < 2
        · interval_cases N <;> simp
        · have hN2' : (2 : ℝ) ≤ N := by exact_mod_cast (not_lt.mp hN2)
          have hden : 0 < (N : ℝ) * ((N : ℝ) - 1) := by nlinarith
          have hs0 : 0 ≤ ∑ ij ∈ (Finset.univ : Finset (Fin N)).offDiag, pairScore4 ij ω :=
            Finset.sum_nonneg fun ij _ => (pairScore4_bounds ij ω).1
          have hs1 : (∑ ij ∈ (Finset.univ : Finset (Fin N)).offDiag, pairScore4 ij ω) ≤
              (N : ℝ) * ((N : ℝ) - 1) := by
            calc _ ≤ ∑ _ij ∈ (Finset.univ : Finset (Fin N)).offDiag, (1 : ℝ) :=
                  Finset.sum_le_sum fun ij _ => (pairScore4_bounds ij ω).2
              _ = (N : ℝ) * ((N : ℝ) - 1) := by
                  simp only [Finset.sum_const, Finset.offDiag_card, Finset.card_univ,
                    Fintype.card_fin, nsmul_eq_mul, mul_one]
                  have hn : N ≤ N * N := by nlinarith
                  rw [Nat.cast_sub hn, Nat.cast_mul]; ring
          refine ⟨mul_nonneg (by positivity) hs0, ?_⟩
          calc 2 / ((N : ℝ) * ((N : ℝ) - 1)) *
                  ∑ ij ∈ (Finset.univ : Finset (Fin N)).offDiag, pairScore4 ij ω
              ≤ 2 / ((N : ℝ) * ((N : ℝ) - 1)) * ((N : ℝ) * ((N : ℝ) - 1)) :=
                mul_le_mul_of_nonneg_left hs1 (by positivity)
            _ = 2 := div_mul_cancel₀ 2 hden.ne'
      refine Integrable.of_bound ((Real.continuous_exp.measurable.comp
        (measurable_const.mul
          ((measurable_causalFraction4 N).sub measurable_const))).aestronglyMeasurable)
        (Real.exp (|t| * (2 + |p|))) (Eventually.of_forall fun ω => ?_)
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      refine Real.exp_le_exp.mpr ?_
      have hb := hcf_bd ω
      have habs : |causalFraction4 ω - p| ≤ 2 + |p| := by
        have := abs_sub (causalFraction4 ω) p
        rw [abs_of_nonneg hb.1] at this; linarith
      calc t * (causalFraction4 ω - p) ≤ |t * (causalFraction4 ω - p)| := le_abs_self _
        _ = |t| * |causalFraction4 ω - p| := abs_mul _ _
        _ ≤ |t| * (2 + |p|) := mul_le_mul_of_nonneg_left habs (abs_nonneg t)
    have hsub : {ω : Fin N → Event4 | p + ε ≤ causalFraction4 ω} ⊆
        {ω : Fin N → Event4 | Real.exp (t * ε) ≤ Real.exp (t * (causalFraction4 ω - p))} := by
      intro ω hω
      exact Real.exp_le_exp.mpr (by nlinarith [show p + ε ≤ causalFraction4 ω from hω])
    have hmk := mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall fun ω =>
      (Real.exp_pos _).le)
      hm_int (Real.exp (t * ε))
    have hmono : P.real {ω | p + ε ≤ causalFraction4 ω} ≤
        P.real {ω | Real.exp (t * ε) ≤ Real.exp (t * (causalFraction4 ω - p))} :=
      measureReal_mono hsub
    have hstep : Real.exp (t * ε) * P.real {ω | p + ε ≤ causalFraction4 ω} ≤
        ∫ ω, Real.exp (t * (causalFraction4 ω - p)) ∂P :=
      (mul_le_mul_of_nonneg_left hmono (Real.exp_pos _).le).trans hmk
    have hmul := mul_le_mul_of_nonneg_left hstep (Real.exp_pos (-t * ε)).le
    have hcan : Real.exp (-t * ε) * (Real.exp (t * ε) * P.real {ω | p + ε ≤ causalFraction4 ω}) =
        P.real {ω | p + ε ≤ causalFraction4 ω} := by
      rw [← mul_assoc, ← Real.exp_add, show -t * ε + t * ε = 0 by ring, Real.exp_zero, one_mul]
    linarith
  have hmarkov_lower : ∀ {t : ℝ}, 0 < t →
      P.real {ω | causalFraction4 ω ≤ p - ε} ≤
        Real.exp (-t * ε) * ∫ ω, Real.exp ((-t) * (causalFraction4 ω - p)) ∂P := by
    intro t ht
    have hm_int : Integrable (fun ω => Real.exp ((-t) * (causalFraction4 ω - p))) P := by
      have hcf_bd : ∀ ω : Fin N → Event4, 0 ≤ causalFraction4 ω ∧ causalFraction4 ω ≤ 2 := by
        intro ω
        unfold causalFraction4 causalCount4
        by_cases hN2 : N < 2
        · interval_cases N <;> simp
        · have hN2' : (2 : ℝ) ≤ N := by exact_mod_cast (not_lt.mp hN2)
          have hden : 0 < (N : ℝ) * ((N : ℝ) - 1) := by nlinarith
          have hs0 : 0 ≤ ∑ ij ∈ (Finset.univ : Finset (Fin N)).offDiag, pairScore4 ij ω :=
            Finset.sum_nonneg fun ij _ => (pairScore4_bounds ij ω).1
          have hs1 : (∑ ij ∈ (Finset.univ : Finset (Fin N)).offDiag, pairScore4 ij ω) ≤
              (N : ℝ) * ((N : ℝ) - 1) := by
            calc _ ≤ ∑ _ij ∈ (Finset.univ : Finset (Fin N)).offDiag, (1 : ℝ) :=
                  Finset.sum_le_sum fun ij _ => (pairScore4_bounds ij ω).2
              _ = (N : ℝ) * ((N : ℝ) - 1) := by
                  simp only [Finset.sum_const, Finset.offDiag_card, Finset.card_univ,
                    Fintype.card_fin, nsmul_eq_mul, mul_one]
                  have hn : N ≤ N * N := by nlinarith
                  rw [Nat.cast_sub hn, Nat.cast_mul]; ring
          refine ⟨mul_nonneg (by positivity) hs0, ?_⟩
          calc 2 / ((N : ℝ) * ((N : ℝ) - 1)) *
                  ∑ ij ∈ (Finset.univ : Finset (Fin N)).offDiag, pairScore4 ij ω
              ≤ 2 / ((N : ℝ) * ((N : ℝ) - 1)) * ((N : ℝ) * ((N : ℝ) - 1)) :=
                mul_le_mul_of_nonneg_left hs1 (by positivity)
            _ = 2 := div_mul_cancel₀ 2 hden.ne'
      refine Integrable.of_bound ((Real.continuous_exp.measurable.comp
        (measurable_const.mul
          ((measurable_causalFraction4 N).sub measurable_const))).aestronglyMeasurable)
        (Real.exp (|-t| * (2 + |p|))) (Eventually.of_forall fun ω => ?_)
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      refine Real.exp_le_exp.mpr ?_
      have hb := hcf_bd ω
      have habs : |causalFraction4 ω - p| ≤ 2 + |p| := by
        have := abs_sub (causalFraction4 ω) p
        rw [abs_of_nonneg hb.1] at this; linarith
      calc (-t) * (causalFraction4 ω - p) ≤ |(-t) * (causalFraction4 ω - p)| := le_abs_self _
        _ = |-t| * |causalFraction4 ω - p| := abs_mul _ _
        _ ≤ |-t| * (2 + |p|) := mul_le_mul_of_nonneg_left habs (abs_nonneg _)
    have hsub : {ω : Fin N → Event4 | causalFraction4 ω ≤ p - ε} ⊆
        {ω : Fin N → Event4 | Real.exp (t * ε) ≤ Real.exp ((-t) * (causalFraction4 ω - p))} := by
      intro ω hω
      exact Real.exp_le_exp.mpr (by nlinarith [show causalFraction4 ω ≤ p - ε from hω])
    have hmk := mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall fun ω =>
      (Real.exp_pos _).le)
      hm_int (Real.exp (t * ε))
    have hmono : P.real {ω | causalFraction4 ω ≤ p - ε} ≤
        P.real {ω | Real.exp (t * ε) ≤ Real.exp ((-t) * (causalFraction4 ω - p))} :=
      measureReal_mono hsub
    have hstep : Real.exp (t * ε) * P.real {ω | causalFraction4 ω ≤ p - ε} ≤
        ∫ ω, Real.exp ((-t) * (causalFraction4 ω - p)) ∂P :=
      (mul_le_mul_of_nonneg_left hmono (Real.exp_pos _).le).trans hmk
    have hmul := mul_le_mul_of_nonneg_left hstep (Real.exp_pos (-t * ε)).le
    have hcan : Real.exp (-t * ε) * (Real.exp (t * ε) * P.real {ω | causalFraction4 ω ≤ p - ε}) =
        P.real {ω | causalFraction4 ω ≤ p - ε} := by
      rw [← mul_assoc, ← Real.exp_add, show -t * ε + t * ε = 0 by ring, Real.exp_zero, one_mul]
    linarith
  by_cases hN2 : N < 2
  · have hm0 : N / 2 = 0 := by omega
    rw [hm0]
    simp only [Nat.cast_zero, mul_zero, zero_mul, neg_zero, zero_div, Real.exp_zero, mul_one]
    refine ⟨hden_pos, ds4_prob_real_le_one _, ds4_prob_real_le_one _,
      (ds4_prob_real_le_one _).trans (by norm_num),
      ds4_prob_real_le_one _, ds4_prob_real_le_one _⟩
  · have hNge : 2 ≤ N := not_lt.mp hN2
    let m : ℕ := N / 2
    have hm_pos : 0 < m := by dsimp only [m]; omega
    have hmR : (0 : ℝ) < m := by exact_mod_cast hm_pos
    have hhoeff_up : P.real {ω | p + ε ≤ causalFraction4 ω} ≤
        Real.exp (-2 * (m : ℝ) * ε ^ 2) := by
      let l : ℝ := 4 * ε
      let t : ℝ := (m : ℝ) * l
      have ht : 0 < t := by dsimp only [t, l]; positivity
      have h1 := hmarkov_upper ht
      have h2 := ds4_ustat_mgf_bound μ hno hNge l
      have ht_eq : ((N / 2 : ℕ) : ℝ) * l = t := rfl
      rw [ht_eq] at h2
      have h3 := pow_le_pow_left₀ (by positivity)
        (ds4_bernoulli_hoeffding_mgf (l := l) hp0 hp1) m
      rw [← Real.exp_natCast_mul] at h3
      calc P.real {ω | p + ε ≤ causalFraction4 ω}
          ≤ Real.exp (-t * ε) * Real.exp ((m : ℝ) * (l ^ 2 / 8)) :=
            h1.trans (mul_le_mul_of_nonneg_left (h2.trans h3) (Real.exp_pos _).le)
        _ = Real.exp (-2 * (m : ℝ) * ε ^ 2) := by
            rw [← Real.exp_add]; congr 1; dsimp only [t, l]; ring
    have hhoeff_lo : P.real {ω | causalFraction4 ω ≤ p - ε} ≤
        Real.exp (-2 * (m : ℝ) * ε ^ 2) := by
      let l : ℝ := 4 * ε
      let t : ℝ := (m : ℝ) * l
      have ht : 0 < t := by dsimp only [t, l]; positivity
      have h1 := hmarkov_lower ht
      have h2 := ds4_ustat_mgf_bound μ hno hNge (-l)
      have hnt : ((N / 2 : ℕ) : ℝ) * (-l) = -t := by dsimp only [t, m]; ring
      rw [hnt] at h2
      have h3 := pow_le_pow_left₀ (by positivity)
        (ds4_bernoulli_hoeffding_mgf (l := -l) hp0 hp1) m
      rw [← Real.exp_natCast_mul] at h3
      calc P.real {ω | causalFraction4 ω ≤ p - ε}
          ≤ Real.exp (-t * ε) * Real.exp ((m : ℝ) * ((-l) ^ 2 / 8)) :=
            h1.trans (mul_le_mul_of_nonneg_left (h2.trans h3) (Real.exp_pos _).le)
        _ = Real.exp (-2 * (m : ℝ) * ε ^ 2) := by
            rw [← Real.exp_add]; congr 1; dsimp only [t, l]; ring
    have hhoeff_two : P.real {ω | ε ≤ |causalFraction4 ω - p|} ≤
        2 * Real.exp (-2 * (m : ℝ) * ε ^ 2) := by
      have hsub : {ω : Fin N → Event4 | ε ≤ |causalFraction4 ω - p|} ⊆
          {ω | p + ε ≤ causalFraction4 ω} ∪ {ω | causalFraction4 ω ≤ p - ε} := by
        intro ω hω
        change ε ≤ |causalFraction4 ω - p| at hω
        rcases le_abs.mp hω with h | h
        · exact Or.inl (show p + ε ≤ causalFraction4 ω by linarith)
        · exact Or.inr (show causalFraction4 ω ≤ p - ε by linarith)
      calc P.real {ω | ε ≤ |causalFraction4 ω - p|}
          ≤ P.real ({ω | p + ε ≤ causalFraction4 ω} ∪ {ω | causalFraction4 ω ≤ p - ε}) :=
            measureReal_mono hsub
        _ ≤ P.real {ω | p + ε ≤ causalFraction4 ω} + P.real {ω | causalFraction4 ω ≤ p - ε} :=
            measureReal_union_le _ _
        _ ≤ 2 * Real.exp (-2 * (m : ℝ) * ε ^ 2) := by linarith
    have hbern : P.real {ω | p + ε ≤ causalFraction4 ω} ≤
          Real.exp (-((m : ℝ) * ε ^ 2) / (2 * p + 2 * ε / 3)) ∧
        P.real {ω | causalFraction4 ω ≤ p - ε} ≤
          Real.exp (-((m : ℝ) * ε ^ 2) / (2 * p + 2 * ε / 3)) := by
      by_cases hpz : p = 0
      · have hzero_ae : ∀ᵐ ω ∂P, causalFraction4 ω = 0 := by
          have hpair0 : ∀ i j : Fin N, i ≠ j → ∀ᵐ ω ∂P, pairScore4 (i, j) ω = 0 := by
            intro i j hij
            have hS0 : (μ.prod μ) {z : Event4 × Event4 | Precedes4 z.1 z.2 ∨ Precedes4 z.2 z.1} =
              0 := by
              have hpr : (μ.prod μ).real {z | Precedes4 z.1 z.2 ∨ Precedes4 z.2 z.1} = 0 := hpz
              rw [measureReal_def] at hpr
              exact (ENNReal.toReal_eq_zero_iff _).mp hpr |>.resolve_right (measure_ne_top _ _)
            have hsub0 : (μ.prod μ) {z : Event4 × Event4 | Precedes4 z.1 z.2} = 0 :=
              measure_mono_null (fun z hz => Or.inl hz) hS0
            have hi := ProbabilityTheory.iIndepFun_pi (μ := fun _ : Fin N => μ)
              (X := fun _ => id) (fun _ => measurable_id.aemeasurable)
            have hp_ind := (ProbabilityTheory.indepFun_iff_map_prod_eq_prod_map_map
              (measurable_pi_apply i).aemeasurable (measurable_pi_apply j).aemeasurable).mp
              (hi.indepFun hij)
            have hmap : P.map (fun ω => (ω i, ω j)) = μ.prod μ := by
              simpa only [(measurePreserving_eval (fun _ : Fin N => μ) i).map_eq,
                (measurePreserving_eval (fun _ : Fin N => μ) j).map_eq] using! hp_ind
            have hP_m : MeasurableSet {z : Event4 × Event4 | Precedes4 z.1 z.2} :=
              measurableSet_precedes4
            have hnull : P {ω : Fin N → Event4 | Precedes4 (ω i) (ω j)} = 0 := by
              change P ((fun ω => (ω i, ω j)) ⁻¹' {z | Precedes4 z.1 z.2}) = 0
              rw [← Measure.map_apply (by fun_prop) hP_m, hmap, hsub0]
            rw [ae_iff]
            refine measure_mono_null (fun ω hω => ?_) hnull
            by_contra hnot
            exact hω (by unfold pairScore4; rw [indicator_of_notMem hnot])
          have hall0 : ∀ᵐ ω ∂P, ∀ i j : Fin N, i ≠ j → pairScore4 (i, j) ω = 0 := by
            rw [ae_all_iff]; intro i; rw [ae_all_iff]; intro j
            by_cases hij : i = j
            · exact Eventually.of_forall fun _ h => (h hij).elim
            · filter_upwards [hpair0 i j hij] with ω hω _; exact hω
          filter_upwards [hall0] with ω hω
          unfold causalFraction4 causalCount4
          rw [Finset.sum_eq_zero fun ij hij => hω ij.1 ij.2 (Finset.mem_offDiag.mp hij).2.2,
            mul_zero]
        have hup0 : P.real {ω | p + ε ≤ causalFraction4 ω} = 0 := by
          have hsub : {ω : Fin N → Event4 | p + ε ≤ causalFraction4 ω} ⊆
              {ω | ¬ causalFraction4 ω = 0} := fun ω hω h0 => by
            change p + ε ≤ causalFraction4 ω at hω
            rw [hpz, zero_add, h0] at hω; linarith
          have h0 : P {ω | p + ε ≤ causalFraction4 ω} = 0 :=
            measure_mono_null hsub (ae_iff.mp hzero_ae)
          rw [measureReal_def, h0, ENNReal.toReal_zero]
        have hlo0 : P.real {ω | causalFraction4 ω ≤ p - ε} = 0 := by
          have hsub : {ω : Fin N → Event4 | causalFraction4 ω ≤ p - ε} ⊆
              {ω | ¬ causalFraction4 ω = 0} := fun ω hω h0 => by
            change causalFraction4 ω ≤ p - ε at hω
            rw [hpz, zero_sub, h0] at hω; linarith
          have h0 : P {ω | causalFraction4 ω ≤ p - ε} = 0 :=
            measure_mono_null hsub (ae_iff.mp hzero_ae)
          rw [measureReal_def, h0, ENNReal.toReal_zero]
        rw [hup0, hlo0]
        exact ⟨(Real.exp_pos _).le, (Real.exp_pos _).le⟩
      · have hp_pos : 0 < p := lt_of_le_of_ne hp0 (Ne.symm hpz)
        refine ⟨?_, ?_⟩
        · let l : ℝ := ε / (p + ε / 3)
          have hl0 : 0 < l := div_pos hε (by linarith)
          have hl3 : l < 3 := by
            dsimp only [l]; rw [div_lt_iff₀ (by linarith)]; linarith
          let t : ℝ := (m : ℝ) * l
          have ht : 0 < t := mul_pos hmR hl0
          have h1 := hmarkov_upper ht
          have h2 := ds4_ustat_mgf_bound μ hno hNge l
          have ht_eq : ((N / 2 : ℕ) : ℝ) * l = t := rfl
          rw [ht_eq] at h2
          have h3 := pow_le_pow_left₀ (by positivity)
            (ds4_bernoulli_bernstein_upper_mgf hp0 hl0.le hl3) m
          rw [← Real.exp_natCast_mul] at h3
          calc P.real {ω | p + ε ≤ causalFraction4 ω}
              ≤ Real.exp (-t * ε) * Real.exp ((m : ℝ) * (3 * p * l ^ 2 / (2 * (3 - l)))) :=
                h1.trans (mul_le_mul_of_nonneg_left (h2.trans h3) (Real.exp_pos _).le)
            _ = Real.exp (-((m : ℝ) * ε ^ 2) / (2 * p + 2 * ε / 3)) := by
                rw [← Real.exp_add]
                congr 1
                have hpe : p + ε / 3 ≠ 0 := by linarith
                have h3l : 3 - l = 3 * p / (p + ε / 3) := by
                  dsimp only [l]; field_simp [hpe]; ring
                dsimp only [t]
                rw [h3l]
                dsimp only [l]
                field_simp [hp_pos.ne', hpe, hden_pos.ne']
                ring
        · let l : ℝ := ε / p
          have hl0 : 0 < l := div_pos hε hp_pos
          let t : ℝ := (m : ℝ) * l
          have ht : 0 < t := mul_pos hmR hl0
          have h1 := hmarkov_lower ht
          have h2 := ds4_ustat_mgf_bound μ hno hNge (-l)
          have hnt : ((N / 2 : ℕ) : ℝ) * (-l) = -t := by dsimp only [t, m]; ring
          rw [hnt] at h2
          have h3 := pow_le_pow_left₀ (by positivity)
            (ds4_bernoulli_bernstein_lower_mgf hp0 hl0.le) m
          rw [← Real.exp_natCast_mul] at h3
          calc P.real {ω | causalFraction4 ω ≤ p - ε}
              ≤ Real.exp (-t * ε) * Real.exp ((m : ℝ) * (p * l ^ 2 / 2)) :=
                h1.trans (mul_le_mul_of_nonneg_left (h2.trans h3) (Real.exp_pos _).le)
            _ = Real.exp (-((m : ℝ) * ε ^ 2) / (2 * p)) := by
                rw [← Real.exp_add]; congr 1; dsimp only [t, l]; field_simp [hp_pos.ne']; ring
            _ ≤ Real.exp (-((m : ℝ) * ε ^ 2) / (2 * p + 2 * ε / 3)) := by
                refine Real.exp_le_exp.mpr ?_
                rw [neg_div, neg_div, neg_le_neg_iff]
                exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
    exact ⟨hden_pos, hhoeff_up, hhoeff_lo, hhoeff_two, hbern.1, hbern.2⟩

private theorem ds4_diamond4_law_atomless (D : Diamond4) (x : Event4) : D.law {x} = 0 := by
  have hsub : ({x} : Set Event4) ⊆ nullCone4 x := fun z hz => by
    rw [mem_singleton_iff.mp hz]; simp [nullCone4]
  rw [Diamond4.law, smul_apply, smul_eq_mul, Measure.restrict_apply (measurableSet_singleton x)]
  have h0 : (volume : Measure Event4) ({x} ∩ D.region) = 0 :=
    measure_mono_null (inter_subset_left.trans hsub) (volume_nullCone4 x)
  rw [h0, mul_zero]

private theorem ds4_diamond4_comparablePairProb4 (D : Diamond4) :
    comparablePairProb4 D.law = 1 / 10 := by
  unfold comparablePairProb4
  rw [measureReal_def, D.law_comparable]
  norm_num

theorem flat_vs_deSitter4_orderingFraction_decision_rule
    (D : Diamond4) {H : ℝ} (hH : 0 < H) {p q : Event4} (hq : q.1 < 0)
    (hpq : p ∈ chronologicalPast q) {δ : ℝ} (hδ : 0 < δ) {N : ℕ}
    (hN :
      min (2 : ℝ)
        (8 * deSitter4OrderingFraction (deSitter4DiamondParam p q) +
          4 * (deSitter4OrderingFraction (deSitter4DiamondParam p q) - 1 / 10) / 3) *
        Real.log (1 / δ) ≤
      ((N / 2 : ℕ) : ℝ) *
        (deSitter4OrderingFraction (deSitter4DiamondParam p q) - 1 / 10) ^ 2) :
    (D.iidLaw N).real
      {ω : Fin N → Event4 |
        deSitter4FlatMidpoint (deSitter4DiamondParam p q) ≤ causalFraction4 ω} ≤ δ ∧
    (Measure.pi fun _ : Fin N => deSitter4DiamondLaw H p q).real
      {ω : Fin N → Event4 |
        causalFraction4 ω ≤ deSitter4FlatMidpoint (deSitter4DiamondParam p q)} ≤ δ := by
  obtain ⟨hprob_c, hatom_c, hr0, hr1, _, hcomp_c⟩ :=
    deSitter4DiamondLaw_exact_orderingFraction hH hq hpq
  let : IsProbabilityMeasure (deSitter4DiamondLaw H p q) := hprob_c
  let : IsProbabilityMeasure D.law := diamond4_law_isProbabilityMeasure D
  let r : ℝ := deSitter4DiamondParam p q
  let p2 : ℝ := deSitter4OrderingFraction r
  have hp2_lo : 1 / 10 + (4 / 75) * r < p2 :=
    (deSitter4OrderingFraction_bounds_and_limits.1 r hr0 hr1).1
  have hΔ : 0 < p2 - 1 / 10 := by nlinarith
  let ε : ℝ := (p2 - 1 / 10) / 2
  have hε : 0 < ε := half_pos hΔ
  have hmid_flat : deSitter4FlatMidpoint r = comparablePairProb4 D.law + ε := by
    rw [ds4_diamond4_comparablePairProb4 D]
    unfold deSitter4FlatMidpoint
    dsimp only [ε, p2]; ring
  have hmid_curv : deSitter4FlatMidpoint r = comparablePairProb4 (deSitter4DiamondLaw H p q) - ε :=
    by
    rw [hcomp_c]
    unfold deSitter4FlatMidpoint
    dsimp only [ε, p2, r]; ring
  by_cases hδ1 : 1 ≤ δ
  · exact ⟨(ds4_prob_real_le_one _).trans hδ1, (ds4_prob_real_le_one _).trans hδ1⟩
  · have hlog_eq : Real.exp (-Real.log (1 / δ)) = δ := by
      rw [one_div, Real.log_inv, neg_neg, Real.exp_log hδ]
    have hflat := causalFraction4_ustat_concentration D.law (ds4_diamond4_law_atomless D) N hε
    have hcurv := causalFraction4_ustat_concentration (deSitter4DiamondLaw H p q) hatom_c N hε
    change (Measure.pi fun _ : Fin N => D.law).real
        {ω : Fin N → Event4 | deSitter4FlatMidpoint r ≤ causalFraction4 ω} ≤ δ ∧
      (Measure.pi fun _ : Fin N => deSitter4DiamondLaw H p q).real
        {ω : Fin N → Event4 | causalFraction4 ω ≤ deSitter4FlatMidpoint r} ≤ δ
    have hN_p2 : min (2 : ℝ) (8 * p2 + 4 * (p2 - 1 / 10) / 3) * Real.log (1 / δ) ≤
        ((N / 2 : ℕ) : ℝ) * (p2 - 1 / 10) ^ 2 := hN
    by_cases hmin : (2 : ℝ) ≤ 8 * p2 + 4 * (p2 - 1 / 10) / 3
    · have hN' : 2 * Real.log (1 / δ) ≤ ((N / 2 : ℕ) : ℝ) * (p2 - 1 / 10) ^ 2 := by
        rwa [min_eq_left hmin] at hN_p2
      have hexp : Real.exp (-2 * ((N / 2 : ℕ) : ℝ) * ε ^ 2) ≤ δ := by
        rw [← hlog_eq]
        refine Real.exp_le_exp.mpr ?_
        dsimp only [ε]; linarith
      refine ⟨?_, ?_⟩
      · rw [hmid_flat]; exact hflat.2.1.trans hexp
      · rw [hmid_curv]; exact hcurv.2.2.1.trans hexp
    · have hle_min : 8 * p2 + 4 * (p2 - 1 / 10) / 3 ≤ 2 := le_of_not_ge hmin
      have hN' : (8 * p2 + 4 * (p2 - 1 / 10) / 3) * Real.log (1 / δ) ≤
          ((N / 2 : ℕ) : ℝ) * (p2 - 1 / 10) ^ 2 := by
        rwa [min_eq_right hle_min] at hN_p2
      have hden_curv : 2 * comparablePairProb4 (deSitter4DiamondLaw H p q) + 2 * ε / 3 =
          (8 * p2 + 4 * (p2 - 1 / 10) / 3) / 4 := by
        rw [hcomp_c]; dsimp only [ε, p2, r]; ring
      have hden_curv_pos : 0 < 2 * comparablePairProb4 (deSitter4DiamondLaw H p q) + 2 * ε / 3 :=
        hcurv.1
      have hden_flat_pos : 0 < 2 * comparablePairProb4 D.law + 2 * ε / 3 := hflat.1
      have hden_le : 2 * comparablePairProb4 D.law + 2 * ε / 3 ≤
          2 * comparablePairProb4 (deSitter4DiamondLaw H p q) + 2 * ε / 3 := by
        rw [ds4_diamond4_comparablePairProb4 D, hcomp_c]
        change 2 * (1 / 10) + 2 * ε / 3 ≤ 2 * p2 + 2 * ε / 3
        linarith
      have hexp_curv :
          Real.exp (-(((N / 2 : ℕ) : ℝ) * ε ^ 2) /
            (2 * comparablePairProb4 (deSitter4DiamondLaw H p q) + 2 * ε / 3)) ≤ δ := by
        rw [← hlog_eq]
        refine Real.exp_le_exp.mpr ?_
        rw [neg_div, neg_le_neg_iff, le_div_iff₀ hden_curv_pos, hden_curv]
        dsimp only [ε]
        linarith
      have hexp_flat :
          Real.exp (-(((N / 2 : ℕ) : ℝ) * ε ^ 2) /
            (2 * comparablePairProb4 D.law + 2 * ε / 3)) ≤ δ := by
        refine (Real.exp_le_exp.mpr ?_).trans hexp_curv
        rw [neg_div, neg_div, neg_le_neg_iff]
        exact div_le_div_of_nonneg_left (by positivity) hden_flat_pos hden_le
      refine ⟨?_, ?_⟩
      · rw [hmid_flat]; exact hflat.2.2.2.2.1.trans hexp_flat
      · rw [hmid_curv]; exact hcurv.2.2.2.2.2.trans hexp_curv

private theorem ds4_upright_param_eq {H T : ℝ} (hH : 0 < H) (hT : 0 < T) :
    deSitter4DiamondParam (deSitter4UprightPast H (T / 2)) (deSitter4UprightFuture H (T / 2)) =
      Real.tanh (H * T / 2) ^ 2 := by
  obtain ⟨_, _, _, hwaist, _, _, _⟩ := desitter4d_upright_diamond_mean_action_limit hH (half_pos hT)
  unfold deSitter4DiamondWaistArea at hwaist
  dsimp only at hwaist
  have hfac : 4 * Real.pi / H ^ 2 ≠ 0 := by positivity
  have heq : deSitter4DiamondParam
      (deSitter4UprightPast H (T / 2)) (deSitter4UprightFuture H (T / 2)) =
      Real.tanh (H * (T / 2)) ^ 2 :=
    mul_left_cancel₀ hfac hwaist
  rw [heq, mul_div_assoc]

theorem upright_deSitter4_curvature_scaling_decision_rule
    (D : Diamond4) {H T : ℝ} (hH : 0 < H) (hT : 0 < T) {δ : ℝ} (hδ : 0 < δ) {N : ℕ}
    (hN :
      2 * Real.log (1 / δ) ≤
        ((N / 2 : ℕ) : ℝ) * ((4 / 75 : ℝ) * Real.tanh (H * T / 2) ^ 2) ^ 2) :
    deSitter4CentralProperDuration H
      (deSitter4UprightPast H (T / 2)).1 (deSitter4UprightFuture H (T / 2)).1 = T ∧
    deSitter4DiamondParam
      (deSitter4UprightPast H (T / 2)) (deSitter4UprightFuture H (T / 2)) =
      Real.tanh (H * T / 2) ^ 2 ∧
    comparablePairProb4 (deSitter4UprightLaw H T) =
      deSitter4OrderingFraction (Real.tanh (H * T / 2) ^ 2) ∧
    (D.iidLaw N).real
      {ω : Fin N → Event4 |
        deSitter4FlatMidpoint (Real.tanh (H * T / 2) ^ 2) ≤ causalFraction4 ω} ≤ δ ∧
    (Measure.pi fun _ : Fin N => deSitter4UprightLaw H T).real
      {ω : Fin N → Event4 |
        causalFraction4 ω ≤ deSitter4FlatMidpoint (Real.tanh (H * T / 2) ^ 2)} ≤ δ := by
  have hdur0 := (desitter4d_upright_diamond_mean_action_limit hH (half_pos hT)).1
  have hdur : deSitter4CentralProperDuration H
      (deSitter4UprightPast H (T / 2)).1 (deSitter4UprightFuture H (T / 2)).1 = T := by
    linarith
  have hparam := ds4_upright_param_eq hH hT
  have hq : (deSitter4UprightFuture H (T / 2)).1 < 0 := deSitter4UprightFuture_neg H (T / 2)
  have hpq : deSitter4UprightPast H (T / 2) ∈ chronologicalPast (deSitter4UprightFuture H
    (T / 2)) :=
    deSitter4UprightPast_mem_chronologicalPast hH (half_pos hT)
  obtain ⟨hprob_u, _, hr0, hr1, _, hcomp⟩ := deSitter4DiamondLaw_exact_orderingFraction hH hq hpq
  have hcomp_u : comparablePairProb4 (deSitter4UprightLaw H T) =
      deSitter4OrderingFraction (Real.tanh (H * T / 2) ^ 2) := by
    unfold deSitter4UprightLaw
    rw [hcomp, hparam]
  refine ⟨hdur, hparam, hcomp_u, ?_⟩
  let : IsProbabilityMeasure (deSitter4UprightLaw H T) := hprob_u
  let : IsProbabilityMeasure D.law := diamond4_law_isProbabilityMeasure D
  by_cases hδ1 : 1 ≤ δ
  · exact ⟨(ds4_prob_real_le_one _).trans hδ1, (ds4_prob_real_le_one _).trans hδ1⟩
  · have hlog_nn : 0 ≤ Real.log (1 / δ) :=
      Real.log_nonneg ((one_le_div hδ).mpr (le_of_not_ge hδ1))
    have hgap := (deSitter4OrderingFraction_bounds_and_limits.1 _ hr0 hr1).1
    have hsq : ((4 / 75 : ℝ) * Real.tanh (H * T / 2) ^ 2) ^ 2 ≤
        (deSitter4OrderingFraction
          (deSitter4DiamondParam (deSitter4UprightPast H (T / 2))
            (deSitter4UprightFuture H (T / 2))) - 1 / 10) ^ 2 := by
      rw [hparam]
      exact pow_le_pow_left₀ (by positivity) (by rw [hparam] at hgap; linarith) 2
    have hN_dec :
        min (2 : ℝ)
          (8 * deSitter4OrderingFraction
              (deSitter4DiamondParam (deSitter4UprightPast H (T / 2))
                (deSitter4UprightFuture H (T / 2))) +
            4 * (deSitter4OrderingFraction
              (deSitter4DiamondParam (deSitter4UprightPast H (T / 2))
                (deSitter4UprightFuture H (T / 2))) - 1 / 10) / 3) *
          Real.log (1 / δ) ≤
        ((N / 2 : ℕ) : ℝ) *
          (deSitter4OrderingFraction
            (deSitter4DiamondParam (deSitter4UprightPast H (T / 2))
              (deSitter4UprightFuture H (T / 2))) - 1 / 10) ^ 2 := by
      calc _ ≤ 2 * Real.log (1 / δ) := mul_le_mul_of_nonneg_right (min_le_left _ _) hlog_nn
        _ ≤ ((N / 2 : ℕ) : ℝ) * ((4 / 75 : ℝ) * Real.tanh (H * T / 2) ^ 2) ^ 2 := hN
        _ ≤ _ := mul_le_mul_of_nonneg_left hsq (Nat.cast_nonneg _)
    have hdec := flat_vs_deSitter4_orderingFraction_decision_rule D hH hq hpq hδ hN_dec
    rw [hparam] at hdec
    exact hdec

private theorem ds4_tanh_half_sq_bounds :
    (2135 / 10000 : ℝ) < Real.tanh (1 / 2) ^ 2 ∧ Real.tanh (1 / 2) ^ 2 < (2137 / 10000 : ℝ) := by
  have he_lo : (2718 / 1000 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have he_hi : Real.exp 1 < (2719 / 1000 : ℝ) := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have htanh_eq : Real.tanh (1 / 2) = (Real.exp 1 - 1) / (Real.exp 1 + 1) := by
    rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq,
      div_div_div_cancel_right₀ (by norm_num : (2 : ℝ) ≠ 0)]
    have heh : Real.exp (1 / 2) ≠ 0 := (Real.exp_pos _).ne'
    have hmul1 : Real.exp (1 / 2) * Real.exp (1 / 2) = Real.exp 1 := by
      rw [← Real.exp_add]; norm_num
    have hmul2 : Real.exp (-(1 / 2)) * Real.exp (1 / 2) = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    have hnum : (Real.exp (1 / 2) - Real.exp (-(1 / 2))) * Real.exp (1 / 2) = Real.exp 1 - 1 := by
      rw [sub_mul, hmul1, hmul2]
    have hden : (Real.exp (1 / 2) + Real.exp (-(1 / 2))) * Real.exp (1 / 2) = Real.exp 1 + 1 := by
      rw [add_mul, hmul1, hmul2]
    rw [← hnum, ← hden, mul_div_mul_right _ _ heh]
  rw [htanh_eq, div_pow]
  have hden_pos : 0 < (Real.exp 1 + 1) ^ 2 := by positivity
  refine ⟨?_, ?_⟩
  · rw [lt_div_iff₀ hden_pos]; nlinarith
  · rw [div_lt_iff₀ hden_pos]; nlinarith

private theorem ds4_unit_curvature_prob_bounds :
    (113 / 1000 : ℝ) < deSitter4OrderingFraction (Real.tanh (1 / 2) ^ 2) ∧
    deSitter4OrderingFraction (Real.tanh (1 / 2) ^ 2) < (114 / 1000 : ℝ) := by
  let r : ℝ := Real.tanh (1 / 2) ^ 2
  have hrb := ds4_tanh_half_sq_bounds
  have hr_lo : (2135 / 10000 : ℝ) < r := hrb.1
  have hr_hi : r < (2137 / 10000 : ℝ) := hrb.2
  have hr0 : 0 < r := by linarith
  have hr1 : r < 1 := by linarith
  have hD_pos := ds4_ord_denom_pos hr0 hr1
  have hD_split := ds4_series_split (ds4_denom_hasSum hr0 hr1) 10
  have hA_split := ds4_series_split (ds4_numer_hasSum hr0 hr1) 10
  have hD_tb := ds4_tail_bound ds4CoeffD_nonneg ds4CoeffD_le_one hr0 hr1 10
  have hA_tb := ds4_tail_bound ds4CoeffA_nonneg ds4CoeffA_le_one hr0 hr1 10
  have hr4_pos : 0 < r ^ 4 := pow_pos hr0 4
  have hD_sum_eq : (∑ m ∈ Finset.range 10, ds4CoeffD m * r ^ m) =
      r ^ 4 * (1 / 4 + 1 / 3 * r + 13 / 36 * r ^ 2 + 11 / 30 * r ^ 3 +
        29 / 80 * r ^ 4 + 223 / 630 * r ^ 5) := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, ds4CoeffD, ds4Harm]
    norm_num; ring
  have hA_sum_eq : (∑ m ∈ Finset.range 10, ds4CoeffA m * r ^ m) =
      r ^ 4 * (1 / 40 + 7 / 150 * r + 79 / 1260 * r ^ 2 + 109 / 1470 * r ^ 3 +
        829 / 10080 * r ^ 4 + 997 / 11340 * r ^ 5) := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, ds4CoeffA, ds4Harm]
    norm_num; ring
  have hinv_le : (1 - r)⁻¹ ≤ (1 - (2137 / 10000 : ℝ))⁻¹ :=
    inv_anti₀ (by norm_num) (by linarith)
  have hpow_le : ∀ k : ℕ, (2135 / 10000 : ℝ) ^ k ≤ r ^ k ∧ r ^ k ≤ (2137 / 10000 : ℝ) ^ k :=
    fun k => ⟨pow_le_pow_left₀ (by norm_num) hr_lo.le k, pow_le_pow_left₀ hr0.le hr_hi.le k⟩
  have hN_lo : r ^ 4 * (1 / 40 + 7 / 150 * (2135 / 10000) + 79 / 1260 * (2135 / 10000) ^ 2 +
      109 / 1470 * (2135 / 10000) ^ 3 + 829 / 10080 * (2135 / 10000) ^ 4 +
      997 / 11340 * (2135 / 10000) ^ 5) ≤
      (-Real.log (1 - r)) ^ 2 + (7 / 3 - 8 / r) * (-Real.log (1 - r)) +
        2 * realDilog r + 8 - r / 3 := by
    rw [hA_split, hA_sum_eq]
    have ht_nn : 0 ≤ r ^ 10 * ∑' k : ℕ, ds4CoeffA (k + 10) * r ^ k :=
      mul_nonneg (pow_nonneg hr0.le 10) hA_tb.1
    have hp1 := (hpow_le 1).1; have hp2 := (hpow_le 2).1; have hp3 := (hpow_le 3).1
    have hp4 := (hpow_le 4).1; have hp5 := (hpow_le 5).1
    simp only [pow_one] at hp1
    have hbr : 1 / 40 + 7 / 150 * (2135 / 10000) + 79 / 1260 * (2135 / 10000) ^ 2 +
        109 / 1470 * (2135 / 10000) ^ 3 + 829 / 10080 * (2135 / 10000) ^ 4 +
        997 / 11340 * (2135 / 10000) ^ 5 ≤
        1 / 40 + 7 / 150 * r + 79 / 1260 * r ^ 2 + 109 / 1470 * r ^ 3 +
          829 / 10080 * r ^ 4 + 997 / 11340 * r ^ 5 := by linarith
    have hm := mul_le_mul_of_nonneg_left hbr hr4_pos.le
    linarith
  have hD_hi : (-Real.log (1 - r) - r) ^ 2 ≤
      r ^ 4 * (1 / 4 + 1 / 3 * (2137 / 10000) + 13 / 36 * (2137 / 10000) ^ 2 +
        11 / 30 * (2137 / 10000) ^ 3 + 29 / 80 * (2137 / 10000) ^ 4 +
        223 / 630 * (2137 / 10000) ^ 5 + (2137 / 10000) ^ 6 * (1 - 2137 / 10000)⁻¹) := by
    rw [hD_split, hD_sum_eq]
    have ht_le : r ^ 10 * (∑' k : ℕ, ds4CoeffD (k + 10) * r ^ k) ≤
        r ^ 4 * ((2137 / 10000) ^ 6 * (1 - 2137 / 10000)⁻¹) := by
      have hr10 : r ^ 10 = r ^ 4 * r ^ 6 := by ring
      rw [hr10, mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul (hpow_le 6).2 (hD_tb.2.trans hinv_le) hD_tb.1 (by positivity)) hr4_pos.le
    have hp1 := (hpow_le 1).2; have hp2 := (hpow_le 2).2; have hp3 := (hpow_le 3).2
    have hp4 := (hpow_le 4).2; have hp5 := (hpow_le 5).2
    simp only [pow_one] at hp1
    have hbr : 1 / 4 + 1 / 3 * r + 13 / 36 * r ^ 2 + 11 / 30 * r ^ 3 +
        29 / 80 * r ^ 4 + 223 / 630 * r ^ 5 ≤
        1 / 4 + 1 / 3 * (2137 / 10000) + 13 / 36 * (2137 / 10000) ^ 2 +
          11 / 30 * (2137 / 10000) ^ 3 + 29 / 80 * (2137 / 10000) ^ 4 +
          223 / 630 * (2137 / 10000) ^ 5 := by linarith
    have hm := mul_le_mul_of_nonneg_left hbr hr4_pos.le
    linarith
  have hN_hi : (-Real.log (1 - r)) ^ 2 + (7 / 3 - 8 / r) * (-Real.log (1 - r)) +
        2 * realDilog r + 8 - r / 3 ≤
      r ^ 4 * (1 / 40 + 7 / 150 * (2137 / 10000) + 79 / 1260 * (2137 / 10000) ^ 2 +
        109 / 1470 * (2137 / 10000) ^ 3 + 829 / 10080 * (2137 / 10000) ^ 4 +
        997 / 11340 * (2137 / 10000) ^ 5 + (2137 / 10000) ^ 6 * (1 - 2137 / 10000)⁻¹) := by
    rw [hA_split, hA_sum_eq]
    have ht_le : r ^ 10 * (∑' k : ℕ, ds4CoeffA (k + 10) * r ^ k) ≤
        r ^ 4 * ((2137 / 10000) ^ 6 * (1 - 2137 / 10000)⁻¹) := by
      have hr10 : r ^ 10 = r ^ 4 * r ^ 6 := by ring
      rw [hr10, mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul (hpow_le 6).2 (hA_tb.2.trans hinv_le) hA_tb.1 (by positivity)) hr4_pos.le
    have hp1 := (hpow_le 1).2; have hp2 := (hpow_le 2).2; have hp3 := (hpow_le 3).2
    have hp4 := (hpow_le 4).2; have hp5 := (hpow_le 5).2
    simp only [pow_one] at hp1
    have hbr : 1 / 40 + 7 / 150 * r + 79 / 1260 * r ^ 2 + 109 / 1470 * r ^ 3 +
        829 / 10080 * r ^ 4 + 997 / 11340 * r ^ 5 ≤
        1 / 40 + 7 / 150 * (2137 / 10000) + 79 / 1260 * (2137 / 10000) ^ 2 +
          109 / 1470 * (2137 / 10000) ^ 3 + 829 / 10080 * (2137 / 10000) ^ 4 +
          997 / 11340 * (2137 / 10000) ^ 5 := by linarith
    have hm := mul_le_mul_of_nonneg_left hbr hr4_pos.le
    linarith
  have hD_lo : r ^ 4 * (1 / 4 + 1 / 3 * (2135 / 10000) + 13 / 36 * (2135 / 10000) ^ 2 +
      11 / 30 * (2135 / 10000) ^ 3 + 29 / 80 * (2135 / 10000) ^ 4 +
      223 / 630 * (2135 / 10000) ^ 5) ≤
      (-Real.log (1 - r) - r) ^ 2 := by
    rw [hD_split, hD_sum_eq]
    have ht_nn : 0 ≤ r ^ 10 * ∑' k : ℕ, ds4CoeffD (k + 10) * r ^ k :=
      mul_nonneg (pow_nonneg hr0.le 10) hD_tb.1
    have hp1 := (hpow_le 1).1; have hp2 := (hpow_le 2).1; have hp3 := (hpow_le 3).1
    have hp4 := (hpow_le 4).1; have hp5 := (hpow_le 5).1
    simp only [pow_one] at hp1
    have hbr : 1 / 4 + 1 / 3 * (2135 / 10000) + 13 / 36 * (2135 / 10000) ^ 2 +
        11 / 30 * (2135 / 10000) ^ 3 + 29 / 80 * (2135 / 10000) ^ 4 +
        223 / 630 * (2135 / 10000) ^ 5 ≤
        1 / 4 + 1 / 3 * r + 13 / 36 * r ^ 2 + 11 / 30 * r ^ 3 +
          29 / 80 * r ^ 4 + 223 / 630 * r ^ 5 := by linarith
    have hm := mul_le_mul_of_nonneg_left hbr hr4_pos.le
    linarith
  change 113 / 1000 < deSitter4OrderingFraction r ∧ deSitter4OrderingFraction r < 114 / 1000
  unfold deSitter4OrderingFraction
  refine ⟨?_, ?_⟩
  · rw [lt_div_iff₀ hD_pos]
    have hnum_lt : (113 / 1000 : ℝ) *
        (1 / 4 + 1 / 3 * (2137 / 10000) + 13 / 36 * (2137 / 10000) ^ 2 +
          11 / 30 * (2137 / 10000) ^ 3 + 29 / 80 * (2137 / 10000) ^ 4 +
          223 / 630 * (2137 / 10000) ^ 5 + (2137 / 10000) ^ 6 * (1 - 2137 / 10000)⁻¹) <
        1 / 40 + 7 / 150 * (2135 / 10000) + 79 / 1260 * (2135 / 10000) ^ 2 +
          109 / 1470 * (2135 / 10000) ^ 3 + 829 / 10080 * (2135 / 10000) ^ 4 +
          997 / 11340 * (2135 / 10000) ^ 5 := by norm_num
    nlinarith
  · rw [div_lt_iff₀ hD_pos]
    have hnum_lt :
        1 / 40 + 7 / 150 * (2137 / 10000) + 79 / 1260 * (2137 / 10000) ^ 2 +
          109 / 1470 * (2137 / 10000) ^ 3 + 829 / 10080 * (2137 / 10000) ^ 4 +
          997 / 11340 * (2137 / 10000) ^ 5 + (2137 / 10000) ^ 6 * (1 - 2137 / 10000)⁻¹ <
        (114 / 1000 : ℝ) *
          (1 / 4 + 1 / 3 * (2135 / 10000) + 13 / 36 * (2135 / 10000) ^ 2 +
            11 / 30 * (2135 / 10000) ^ 3 + 29 / 80 * (2135 / 10000) ^ 4 +
            223 / 630 * (2135 / 10000) ^ 5) := by norm_num
    nlinarith

private theorem ds4_log_twenty_lt_three : Real.log 20 < 3 := by
  have he : (2718 / 1000 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have h20 : (20 : ℝ) < Real.exp 3 := by
    have hcube : (2718 / 1000 : ℝ) ^ 3 < (Real.exp 1) ^ 3 :=
      pow_lt_pow_left₀ he (by norm_num) three_ne_zero
    rw [← Real.exp_natCast_mul] at hcube
    norm_num at hcube ⊢
    linarith
  calc Real.log 20 < Real.log (Real.exp 3) := Real.log_lt_log (by norm_num) h20
    _ = 3 := Real.log_exp 3

theorem upright_deSitter4_unit_curvature_explicit_sample_size
    (D : Diamond4) {H T : ℝ} (hH : 0 < H) (hHT : H * T = 1)
    {N : ℕ} (hN : 33200 ≤ N) :
    113 / 1000 < comparablePairProb4 (deSitter4UprightLaw H T) ∧
    comparablePairProb4 (deSitter4UprightLaw H T) < 114 / 1000 ∧
    (D.iidLaw N).real
      {ω : Fin N → Event4 | (213 : ℝ) / 2000 ≤ causalFraction4 ω} ≤ 1 / 20 ∧
    (Measure.pi fun _ : Fin N => deSitter4UprightLaw H T).real
      {ω : Fin N → Event4 | causalFraction4 ω ≤ (213 : ℝ) / 2000} ≤ 1 / 20 ∧
    (D.iidLaw N).real
      {ω : Fin N → Event4 |
        deSitter4FlatMidpoint (Real.tanh (1 / 2) ^ 2) ≤ causalFraction4 ω} ≤ 1 / 20 ∧
    (Measure.pi fun _ : Fin N => deSitter4UprightLaw H T).real
      {ω : Fin N → Event4 |
        causalFraction4 ω ≤ deSitter4FlatMidpoint (Real.tanh (1 / 2) ^ 2)} ≤ 1 / 20 := by
  have hT : 0 < T := by nlinarith
  have hq : (deSitter4UprightFuture H (T / 2)).1 < 0 := deSitter4UprightFuture_neg H (T / 2)
  have hpq : deSitter4UprightPast H (T / 2) ∈ chronologicalPast (deSitter4UprightFuture H
    (T / 2)) :=
    deSitter4UprightPast_mem_chronologicalPast hH (half_pos hT)
  obtain ⟨hprob_u, hatom_u, _, _, _, hcomp⟩ := deSitter4DiamondLaw_exact_orderingFraction hH hq hpq
  have hparam : deSitter4DiamondParam (deSitter4UprightPast H (T / 2))
      (deSitter4UprightFuture H (T / 2)) = Real.tanh (1 / 2) ^ 2 := by
    rw [ds4_upright_param_eq hH hT, hHT]
  have hcomp_u : comparablePairProb4 (deSitter4UprightLaw H T) =
      deSitter4OrderingFraction (Real.tanh (1 / 2) ^ 2) := by
    unfold deSitter4UprightLaw
    rw [hcomp, hparam]
  let p2 : ℝ := deSitter4OrderingFraction (Real.tanh (1 / 2) ^ 2)
  obtain ⟨hp2_lo, hp2_hi⟩ := ds4_unit_curvature_prob_bounds
  have hm_ge : (16600 : ℝ) ≤ ((N / 2 : ℕ) : ℝ) := by
    exact_mod_cast (show 16600 ≤ N / 2 by omega)
  have hexp_three : Real.exp (-3) ≤ 1 / 20 := by
    have hlog : Real.log 20 < 3 := ds4_log_twenty_lt_three
    have h20 : (1 / 20 : ℝ) = Real.exp (-Real.log 20) := by
      rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 20), one_div]
    rw [h20]
    exact Real.exp_le_exp.mpr (by linarith)
  let : IsProbabilityMeasure D.law := diamond4_law_isProbabilityMeasure D
  let : IsProbabilityMeasure (deSitter4UprightLaw H T) := hprob_u
  have hflat_213 : (D.iidLaw N).real
      {ω : Fin N → Event4 | (213 : ℝ) / 2000 ≤ causalFraction4 ω} ≤ 1 / 20 := by
    have hconc := causalFraction4_ustat_concentration D.law (ds4_diamond4_law_atomless D) N
      (show (0 : ℝ) < 13 / 2000 by norm_num)
    have hbd := hconc.2.2.2.2.1
    rw [ds4_diamond4_comparablePairProb4 D] at hbd
    have hsum : (1 / 10 : ℝ) + 13 / 2000 = 213 / 2000 := by norm_num
    rw [hsum] at hbd
    refine hbd.trans ((Real.exp_le_exp.mpr ?_).trans hexp_three)
    have hden : 0 < 2 * (1 / 10 : ℝ) + 2 * (13 / 2000) / 3 := by norm_num
    rw [neg_div, neg_le_neg_iff, le_div_iff₀ hden]
    nlinarith
  have hmid_ge : (213 : ℝ) / 2000 ≤ deSitter4FlatMidpoint (Real.tanh (1 / 2) ^ 2) := by
    unfold deSitter4FlatMidpoint
    linarith
  have hflat_mid : (D.iidLaw N).real
      {ω : Fin N → Event4 |
        deSitter4FlatMidpoint (Real.tanh (1 / 2) ^ 2) ≤ causalFraction4 ω} ≤ 1 / 20 :=
    (measureReal_mono fun ω hω => hmid_ge.trans hω).trans hflat_213
  have hcurv_mid : (Measure.pi fun _ : Fin N => deSitter4UprightLaw H T).real
      {ω : Fin N → Event4 |
        causalFraction4 ω ≤ deSitter4FlatMidpoint (Real.tanh (1 / 2) ^ 2)} ≤ 1 / 20 := by
    let ε : ℝ := (p2 - 1 / 10) / 2
    have hε : 0 < ε := by dsimp only [ε]; linarith
    have hε_gt : (13 / 2000 : ℝ) < ε := by dsimp only [ε]; linarith
    have hconc := causalFraction4_ustat_concentration (deSitter4UprightLaw H T) hatom_u N hε
    have hbd := hconc.2.2.2.2.2
    have hsub_eq : comparablePairProb4 (deSitter4UprightLaw H T) - ε =
        deSitter4FlatMidpoint (Real.tanh (1 / 2) ^ 2) := by
      rw [hcomp_u]; unfold deSitter4FlatMidpoint; dsimp only [ε, p2]; ring
    rw [hsub_eq] at hbd
    refine hbd.trans ((Real.exp_le_exp.mpr ?_).trans hexp_three)
    have hden_pos : 0 < 2 * comparablePairProb4 (deSitter4UprightLaw H T) + 2 * ε / 3 := hconc.1
    rw [neg_div, neg_le_neg_iff, le_div_iff₀ hden_pos, hcomp_u]
    change 3 * (2 * p2 + 2 * ε / 3) ≤ ((N / 2 : ℕ) : ℝ) * ε ^ 2
    have hden_lt : 2 * p2 + 2 * ε / 3 < 349 / 1500 := by dsimp only [ε]; linarith
    have hnum_ge : 16600 * (13 / 2000 : ℝ) ^ 2 ≤ ((N / 2 : ℕ) : ℝ) * ε ^ 2 := by
      have hsq : (13 / 2000 : ℝ) ^ 2 ≤ ε ^ 2 := pow_le_pow_left₀ (by norm_num) hε_gt.le 2
      nlinarith
    nlinarith
  have hcurv_213 : (Measure.pi fun _ : Fin N => deSitter4UprightLaw H T).real
      {ω : Fin N → Event4 | causalFraction4 ω ≤ (213 : ℝ) / 2000} ≤ 1 / 20 :=
    (measureReal_mono fun ω hω => le_trans hω hmid_ge).trans hcurv_mid
  refine ⟨?_, ?_, hflat_213, hcurv_213, hflat_mid, hcurv_mid⟩
  · rw [hcomp_u]; exact hp2_lo
  · rw [hcomp_u]; exact hp2_hi

private theorem ds4_diamond4_iidLaw_fromUnit_mp (D : Diamond4) (N : ℕ) :
    MeasurePreserving (fun (ω : Fin N → Event4) i => D.fromUnit (ω i))
      (unitDiamond4.iidLaw N) (D.iidLaw N) := by
  let ψ : (Fin N → Event4) → (Fin N → Event4) := fun ω i => D.fromUnit (ω i)
  have hψm : Measurable ψ :=
    measurable_pi_iff.mpr fun i => D.measurable_fromUnit.comp (measurable_pi_apply i)
  let : IsProbabilityMeasure unitDiamond4.law := diamond4_law_isProbabilityMeasure unitDiamond4
  let : IsProbabilityMeasure D.law := diamond4_law_isProbabilityMeasure D
  refine ⟨hψm, (Measure.pi_eq fun s hs => ?_).symm⟩
  rw [Measure.map_apply hψm (MeasurableSet.univ_pi hs)]
  have hpre : ψ ⁻¹' Set.univ.pi s = Set.univ.pi (fun i => D.fromUnit ⁻¹' s i) := by
    ext ω; simp [ψ]
  rw [hpre, Diamond4.iidLaw, Measure.pi_pi]
  refine Finset.prod_congr rfl fun i _ => ?_
  exact D.fromUnit_measurePreserving.measure_preimage (hs i).nullMeasurableSet

private theorem ds4_causalFraction4_two_eval (μ : Measure Event4) [IsProbabilityMeasure μ]
    (hno : ∀ x : Event4, μ {x} = 0) {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    (Measure.pi fun _ : Fin 2 => μ).real {ω : Fin 2 → Event4 | θ ≤ causalFraction4 ω} =
      comparablePairProb4 μ ∧
    (Measure.pi fun _ : Fin 2 => μ).real {ω : Fin 2 → Event4 | causalFraction4 ω ≤ θ} =
      1 - comparablePairProb4 μ := by
  let P2 : Measure (Fin 2 → Event4) := Measure.pi fun _ : Fin 2 => μ
  let pr : (Fin 2 → Event4) → Event4 × Event4 := fun ω => (ω 0, ω 1)
  have hprm : Measurable pr := (measurable_pi_apply 0).prodMk (measurable_pi_apply 1)
  have hmap : P2.map pr = μ.prod μ := by
    have hi := ProbabilityTheory.iIndepFun_pi (μ := fun _ : Fin 2 => μ)
      (X := fun _ => id) (fun _ => measurable_id.aemeasurable)
    have hp := (ProbabilityTheory.indepFun_iff_map_prod_eq_prod_map_map
      (measurable_pi_apply (0 : Fin 2)).aemeasurable
      (measurable_pi_apply (1 : Fin 2)).aemeasurable).mp (hi.indepFun (by decide))
    simpa only [(measurePreserving_eval (fun _ : Fin 2 => μ) 0).map_eq,
      (measurePreserving_eval (fun _ : Fin 2 => μ) 1).map_eq] using! hp
  have hne_ae : ∀ᵐ ω ∂P2, ω 0 ≠ ω 1 := by
    have hdiag_m : MeasurableSet {z : Event4 × Event4 | z.1 = z.2} :=
      measurableSet_eq_fun measurable_fst measurable_snd
    have hdiag0 : (μ.prod μ) {z : Event4 × Event4 | z.1 = z.2} = 0 := by
      refine Measure.measure_prod_null_of_ae_null hdiag_m (Eventually.of_forall fun x => ?_)
      change μ (Prod.mk x ⁻¹' {z : Event4 × Event4 | z.1 = z.2}) = 0
      have hsec : Prod.mk x ⁻¹' {z : Event4 × Event4 | z.1 = z.2} = {x} := by
        ext y; simp [eq_comm]
      rw [hsec, hno x]
    rw [ae_iff]
    simp only [not_not]
    change P2 (pr ⁻¹' {z | z.1 = z.2}) = 0
    rw [← Measure.map_apply hprm hdiag_m, hmap, hdiag0]
  have hcf2 : ∀ ω : Fin 2 → Event4, ω 0 ≠ ω 1 → causalFraction4 ω = symCompScore4 (ω 0) (ω 1) := by
    intro ω hne
    have hoff : (Finset.univ : Finset (Fin 2)).offDiag = {(0, 1), (1, 0)} := by decide
    unfold causalFraction4 causalCount4
    rw [hoff, Finset.sum_pair (by decide)]
    have hfac : (2 : ℝ) / ((2 : ℕ) * ((2 : ℕ) - 1)) = 1 := by norm_num
    rw [hfac, one_mul]
    classical
    simp only [pairScore4, symCompScore4, Set.indicator_apply, Set.mem_ofPred_eq]
    by_cases h1 : Precedes4 (ω 0) (ω 1)
    · have h2 : ¬ Precedes4 (ω 1) (ω 0) := fun h2 => hne (precedes4_antisymm h1 h2)
      simp [h1, h2]
    · by_cases h2 : Precedes4 (ω 1) (ω 0)
      · simp [h1, h2]
      · simp [h1, h2]
  let S : Set (Event4 × Event4) := {z | Precedes4 z.1 z.2 ∨ Precedes4 z.2 z.1}
  have hSm : MeasurableSet S := measurableSet_symComp4
  have hae1 : {ω : Fin 2 → Event4 | θ ≤ causalFraction4 ω} =ᵐ[P2] pr ⁻¹' S := by
    filter_upwards [hne_ae] with ω hne
    simp only [mem_preimage, hcf2 ω hne, symCompScore4, S]
    classical
    rw [Set.indicator_apply]
    split_ifs with h
    · exact ⟨fun _ => h, fun _ => hθ1.le⟩
    · exact ⟨fun hle => (not_lt_of_ge hle hθ0).elim, fun hmem => (h hmem).elim⟩
  have hae2 : {ω : Fin 2 → Event4 | causalFraction4 ω ≤ θ} =ᵐ[P2] pr ⁻¹' Sᶜ := by
    filter_upwards [hne_ae] with ω hne
    simp only [mem_preimage, mem_compl_iff, hcf2 ω hne, symCompScore4, S]
    classical
    rw [Set.indicator_apply]
    split_ifs with h
    · exact ⟨fun hle => (not_lt_of_ge hle hθ1).elim, fun hn => (hn h).elim⟩
    · exact ⟨fun _ => h, fun _ => hθ0.le⟩
  refine ⟨?_, ?_⟩
  · rw [measureReal_def, measure_congr hae1, ← Measure.map_apply hprm hSm, hmap]
    rfl
  · rw [measureReal_def, measure_congr hae2, ← Measure.map_apply hprm hSm.compl, hmap,
      ← measureReal_def, probReal_compl_eq_one_sub hSm]
    rfl

private theorem ds4_ord_ctrl_flat_sum (D₁ D₂ : Diamond4) (N : ℕ) (θ : ℝ) :
    1 ≤ (D₁.iidLaw N).real {ω : Fin N → Event4 | θ ≤ causalFraction4 ω} +
        (D₂.iidLaw N).real {ω : Fin N → Event4 | causalFraction4 ω ≤ θ} := by
  let : IsProbabilityMeasure (unitDiamond4.iidLaw N) :=
    diamond4_iidLaw_isProbabilityMeasure unitDiamond4 N
  have hcf_pres : ∀ (D : Diamond4) (ω : Fin N → Event4),
      causalFraction4 (fun i => D.fromUnit (ω i)) = causalFraction4 ω := by
    intro D ω
    unfold causalFraction4 causalCount4
    congr 1
    refine Finset.sum_congr rfl fun ij _ => ?_
    classical
    simp only [pairScore4, Set.indicator_apply, Set.mem_ofPred_eq, D.fromUnit_precedes_iff]
  have hm1 : MeasurableSet {ω : Fin N → Event4 | θ ≤ causalFraction4 ω} :=
    measurableSet_le measurable_const (measurable_causalFraction4 N)
  have hm2 : MeasurableSet {ω : Fin N → Event4 | causalFraction4 ω ≤ θ} :=
    measurableSet_le (measurable_causalFraction4 N) measurable_const
  have heq1 : (D₁.iidLaw N).real {ω | θ ≤ causalFraction4 ω} =
      (unitDiamond4.iidLaw N).real {ω | θ ≤ causalFraction4 ω} := by
    have hmp := ds4_diamond4_iidLaw_fromUnit_mp D₁ N
    rw [measureReal_def, ← hmp.map_eq, Measure.map_apply hmp.measurable hm1]
    have hpre : (fun (ω : Fin N → Event4) i => D₁.fromUnit (ω i)) ⁻¹'
        {ω | θ ≤ causalFraction4 ω} = {ω | θ ≤ causalFraction4 ω} := by
      ext ω; simp [hcf_pres]
    rw [hpre, ← measureReal_def]
  have heq2 : (D₂.iidLaw N).real {ω | causalFraction4 ω ≤ θ} =
      (unitDiamond4.iidLaw N).real {ω | causalFraction4 ω ≤ θ} := by
    have hmp := ds4_diamond4_iidLaw_fromUnit_mp D₂ N
    rw [measureReal_def, ← hmp.map_eq, Measure.map_apply hmp.measurable hm2]
    have hpre : (fun (ω : Fin N → Event4) i => D₂.fromUnit (ω i)) ⁻¹'
        {ω | causalFraction4 ω ≤ θ} = {ω | causalFraction4 ω ≤ θ} := by
      ext ω; simp [hcf_pres]
    rw [hpre, ← measureReal_def]
  rw [heq1, heq2]
  have huniv : (Set.univ : Set (Fin N → Event4)) ⊆
      {ω | θ ≤ causalFraction4 ω} ∪ {ω | causalFraction4 ω ≤ θ} := fun ω _ =>
    le_total θ (causalFraction4 ω)
  calc (1 : ℝ) = (unitDiamond4.iidLaw N).real univ := by rw [probReal_univ]
    _ ≤ (unitDiamond4.iidLaw N).real
          ({ω | θ ≤ causalFraction4 ω} ∪ {ω | causalFraction4 ω ≤ θ}) := measureReal_mono huniv
    _ ≤ _ := measureReal_union_le _ _

private theorem ds4_ord_ctrl_two_point (D : Diamond4) {H T : ℝ} (hH : 0 < H) (hT : 0 < T)
    {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    (D.iidLaw 2).real {ω : Fin 2 → Event4 | θ ≤ causalFraction4 ω} = 1 / 10 ∧
    (Measure.pi fun _ : Fin 2 => deSitter4UprightLaw H T).real
      {ω : Fin 2 → Event4 | causalFraction4 ω ≤ θ} =
      1 - deSitter4OrderingFraction (Real.tanh (H * T / 2) ^ 2) := by
  let : IsProbabilityMeasure D.law := diamond4_law_isProbabilityMeasure D
  have hq := deSitter4UprightFuture_neg H (T / 2)
  have hpq := deSitter4UprightPast_mem_chronologicalPast hH (half_pos hT)
  obtain ⟨hprob_u, hatom_u, _, _, _, hcomp_u⟩ :=
    deSitter4DiamondLaw_exact_orderingFraction hH hq hpq
  let : IsProbabilityMeasure (deSitter4UprightLaw H T) := hprob_u
  have h1 := (ds4_causalFraction4_two_eval D.law (ds4_diamond4_law_atomless D) hθ0 hθ1).1
  rw [ds4_diamond4_comparablePairProb4 D] at h1
  have h2 := (ds4_causalFraction4_two_eval (deSitter4UprightLaw H T) hatom_u hθ0 hθ1).2
  have hcu : comparablePairProb4 (deSitter4UprightLaw H T) =
      deSitter4OrderingFraction (Real.tanh (H * T / 2) ^ 2) := by
    unfold deSitter4UprightLaw; rw [hcomp_u, ds4_upright_param_eq hH hT]
  rw [hcu] at h2
  exact ⟨h1, h2⟩

private theorem ds4_ord_ctrl_dirac :
    comparablePairProb4 (Measure.dirac ((0 : ℝ), (0 : Space3))) = 1 ∧
    ∀ N : ℕ, 4 ≤ N →
      (Measure.pi fun _ : Fin N => Measure.dirac ((0 : ℝ), (0 : Space3))).real
        {ω : Fin N → Event4 |
          (1 / 2 : ℝ) ≤
            |causalFraction4 ω - comparablePairProb4 (Measure.dirac ((0 : ℝ), (0 : Space3)))|} =
        1 ∧
      2 * Real.exp (-2 * ((N / 2 : ℕ) : ℝ) * ((1 / 2 : ℝ)) ^ 2) < 1 := by
  let z0 : Event4 := ((0 : ℝ), (0 : Space3))
  have hprod_d : (Measure.dirac z0).prod (Measure.dirac z0) = Measure.dirac (z0, z0) := by
    rw [Measure.prod_dirac]
    refine Measure.ext fun S hS => ?_
    have hm : Measurable fun x : Event4 => (x, z0) := measurable_id.prodMk measurable_const
    rw [Measure.map_apply hm hS, Measure.dirac_apply' _ (hm hS), Measure.dirac_apply' _ hS]
    rfl
  have hcomp_d : comparablePairProb4 (Measure.dirac z0) = 1 := by
    unfold comparablePairProb4
    rw [measureReal_def, hprod_d, Measure.dirac_apply' _ measurableSet_symComp4,
      indicator_of_mem (Or.inl (precedes4_refl z0))]
    simp
  refine ⟨hcomp_d, fun N hN4 => ?_⟩
  have hpi_d : (Measure.pi fun _ : Fin N => Measure.dirac z0) =
      Measure.dirac (fun _ : Fin N => z0) := by
    refine Measure.pi_eq (μ := fun _ : Fin N => Measure.dirac z0)
      (μ' := Measure.dirac (fun _ : Fin N => z0)) fun s hs => ?_
    rw [Measure.dirac_apply' _ (MeasurableSet.univ_pi hs)]
    have hmem_iff : (fun _ : Fin N => z0) ∈ Set.univ.pi s ↔ ∀ i : Fin N, z0 ∈ s i := by
      simp
    by_cases h : ∀ i : Fin N, z0 ∈ s i
    · rw [indicator_of_mem (hmem_iff.mpr h)]
      symm
      refine Finset.prod_eq_one fun i _ => ?_
      rw [Measure.dirac_apply' _ (hs i), indicator_of_mem (h i)]; rfl
    · rw [indicator_of_notMem (fun hm => h (hmem_iff.mp hm))]
      push Not at h
      obtain ⟨i, hi⟩ := h
      symm
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      rw [Measure.dirac_apply' _ (hs i), indicator_of_notMem hi]
  have hcf_d : causalFraction4 (fun _ : Fin N => z0) = 2 := by
    unfold causalFraction4 causalCount4
    have h1 : ∀ ij ∈ (Finset.univ : Finset (Fin N)).offDiag,
        pairScore4 ij (fun _ : Fin N => z0) = 1 := fun ij _ => by
      unfold pairScore4
      exact indicator_of_mem
        (show (fun _ : Fin N => z0) ∈ {x : Fin N → Event4 | Precedes4 (x ij.1) (x ij.2)} from
          precedes4_refl z0) (fun _ => (1 : ℝ))
    rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.offDiag_card, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one]
    have hNle : N ≤ N * N := by nlinarith
    rw [Nat.cast_sub hNle, Nat.cast_mul]
    have hNR : (4 : ℝ) ≤ N := by exact_mod_cast hN4
    have hN0 : (N : ℝ) ≠ 0 := by linarith
    have hN1 : (N : ℝ) - 1 ≠ 0 := by linarith
    have hsub : (N : ℝ) * (N : ℝ) - (N : ℝ) = (N : ℝ) * ((N : ℝ) - 1) := by ring
    rw [hsub]
    field_simp [hN0, hN1]
  have hm_set : MeasurableSet {ω : Fin N → Event4 |
      (1 / 2 : ℝ) ≤ |causalFraction4 ω - comparablePairProb4 (Measure.dirac z0)|} :=
    measurableSet_le measurable_const
      (((measurable_causalFraction4 N).sub measurable_const).abs)
  have hmem_d : (fun _ : Fin N => z0) ∈ {ω : Fin N → Event4 |
      (1 / 2 : ℝ) ≤ |causalFraction4 ω - comparablePairProb4 (Measure.dirac z0)|} := by
    change (1 / 2 : ℝ) ≤ |causalFraction4 (fun _ : Fin N => z0) -
      comparablePairProb4 (Measure.dirac z0)|
    rw [hcf_d, hcomp_d]
    norm_num
  refine ⟨?_, ?_⟩
  · rw [measureReal_def, hpi_d, Measure.dirac_apply' _ hm_set, indicator_of_mem hmem_d]
    simp
  · have hm_ge2 : (2 : ℝ) ≤ ((N / 2 : ℕ) : ℝ) := by
      exact_mod_cast (show 2 ≤ N / 2 by omega)
    have he : (2718 / 1000 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
    have hexp_le : Real.exp (-2 * ((N / 2 : ℕ) : ℝ) * ((1 / 2 : ℝ)) ^ 2) ≤ Real.exp (-1) :=
      Real.exp_le_exp.mpr (by nlinarith)
    have h2exp : 2 * Real.exp (-1) < 1 := by
      rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_one (Real.exp_pos 1)]
      linarith
    linarith

private theorem ds4_ord_ctrl_equal_vol :
    0 < equalVolumeFlatLength 1 1 ∧
    (volume : Measure Event4).real (diamond4D (equalVolumeFlatLength 1 1)) =
      (deSitter4Measure 1).real
        (openInterval (deSitter4UprightPast 1 (1 / 2)) (deSitter4UprightFuture 1 (1 / 2))) ∧
    comparablePairProb4 (diamond4DLaw (equalVolumeFlatLength 1 1)) = 1 / 10 ∧
    113 / 1000 < comparablePairProb4 (deSitter4UprightLaw 1 1) := by
  have hq := deSitter4UprightFuture_neg 1 (1 / 2)
  have hpq := deSitter4UprightPast_mem_chronologicalPast one_pos (by norm_num : (0 : ℝ) < 1 / 2)
  have hparam_pos := (ds4_ord_invariant_pos hq hpq).2.2
  have hvol_pos : 0 < deSitter4DiamondVolume 1 (deSitter4UprightPast 1 (1 / 2))
      (deSitter4UprightFuture 1 (1 / 2)) := by
    rw [ds4_ord_diamondVolume_one_eq_ds4VolP hq hpq]
    have h0 : ds4VolP 0 = 0 := by unfold ds4VolP; simp
    rw [← h0]
    exact ds4_ord_ds4VolP_strictMono ⟨le_refl 0, zero_lt_one⟩ ⟨hparam_pos.1.le, hparam_pos.2⟩
      hparam_pos.1
  have hL_pos : 0 < equalVolumeFlatLength 1 1 := by
    unfold equalVolumeFlatLength
    exact Real.rpow_pos_of_pos (by positivity) _
  have hL4 : equalVolumeFlatLength 1 1 ^ 4 =
      (24 / Real.pi) * deSitter4DiamondVolume 1
        (deSitter4UprightPast 1 (1 / 2)) (deSitter4UprightFuture 1 (1 / 2)) := by
    unfold equalVolumeFlatLength
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
  have hvol_eq : (volume : Measure Event4).real (diamond4D (equalVolumeFlatLength 1 1)) =
      (deSitter4Measure 1).real
        (openInterval (deSitter4UprightPast 1 (1 / 2)) (deSitter4UprightFuture 1 (1 / 2))) := by
    rw [volume_real_diamond4D hL_pos, hL4, measureReal_def,
      deSitter4Measure_openInterval_eq one_pos hq hpq]
    field_simp [Real.pi_pos.ne']
  have hcomp_flat : comparablePairProb4 (diamond4DLaw (equalVolumeFlatLength 1 1)) = 1 / 10 := by
    unfold comparablePairProb4
    rw [measureReal_def, diamond4D_comparable_probability hL_pos]
    norm_num
  have hcomp_ds := (upright_deSitter4_unit_curvature_explicit_sample_size unitDiamond4
    one_pos (by norm_num : (1 : ℝ) * 1 = 1) le_rfl).1
  exact ⟨hL_pos, hvol_eq, hcomp_flat, hcomp_ds⟩

private theorem ds4_ord_ctrl_tilted :
    0 < ‖witnessTip.2 - witnessTiltedPast.2‖ ∧
    deSitter4DiamondParam witnessTiltedPast witnessTip = 1 / 5 ∧
    1 / 10 + 4 / 375 < comparablePairProb4 (deSitter4DiamondLaw 1 witnessTiltedPast witnessTip) :=
      by
  have hq := witness_tilted_hypotheses.2.1
  have hpq := witness_tilted_hypotheses.2.2.1
  have hnorm := witness_tilted_hypotheses.2.2.2
  have hnorm1 : ‖witnessTip.2 - witnessTiltedPast.2‖ = 1 := by
    simp only [witnessTip, witnessTiltedPast, zero_sub, norm_neg, PiLp.norm_single, norm_one]
  have hinv : deSitter4DiamondInvariant witnessTiltedPast witnessTip = 1 / 4 := by
    unfold deSitter4DiamondInvariant
    rw [hnorm1]
    simp only [witnessTip, witnessTiltedPast]
    norm_num
  have hparam : deSitter4DiamondParam witnessTiltedPast witnessTip = 1 / 5 := by
    unfold deSitter4DiamondParam
    rw [hinv]; norm_num
  have hcomp := (deSitter4DiamondLaw_exact_orderingFraction one_pos hq hpq).2.2.2.2.2
  rw [hparam] at hcomp
  have hgap := (deSitter4OrderingFraction_bounds_and_limits.1 (1 / 5)
    (by norm_num) (by norm_num)).1
  have hval : (1 / 10 : ℝ) + 4 / 75 * (1 / 5) = 1 / 10 + 4 / 375 := by norm_num
  rw [hval] at hgap
  rw [hcomp]
  exact ⟨hnorm, hparam, hgap⟩

theorem orderingFraction_controls_and_witnesses :
    (∀ (D₁ D₂ : Diamond4) (N : ℕ) (θ : ℝ),
      1 ≤ (D₁.iidLaw N).real {ω : Fin N → Event4 | θ ≤ causalFraction4 ω} +
          (D₂.iidLaw N).real {ω : Fin N → Event4 | causalFraction4 ω ≤ θ}) ∧
    (∀ (D : Diamond4) {H T : ℝ}, 0 < H → 0 < T → ∀ {θ : ℝ}, 0 < θ → θ < 1 →
      (D.iidLaw 2).real {ω : Fin 2 → Event4 | θ ≤ causalFraction4 ω} = 1 / 10 ∧
      (Measure.pi fun _ : Fin 2 => deSitter4UprightLaw H T).real
        {ω : Fin 2 → Event4 | causalFraction4 ω ≤ θ} =
        1 - deSitter4OrderingFraction (Real.tanh (H * T / 2) ^ 2)) ∧
    (comparablePairProb4 (Measure.dirac ((0 : ℝ), (0 : Space3))) = 1 ∧
      ∀ N : ℕ, 4 ≤ N →
        (Measure.pi fun _ : Fin N => Measure.dirac ((0 : ℝ), (0 : Space3))).real
          {ω : Fin N → Event4 |
            (1 / 2 : ℝ) ≤
              |causalFraction4 ω - comparablePairProb4 (Measure.dirac ((0 : ℝ), (0 : Space3)))|} =
          1 ∧
        2 * Real.exp (-2 * ((N / 2 : ℕ) : ℝ) * ((1 / 2 : ℝ)) ^ 2) < 1) ∧
    (0 < equalVolumeFlatLength 1 1 ∧
      (volume : Measure Event4).real (diamond4D (equalVolumeFlatLength 1 1)) =
        (deSitter4Measure 1).real
          (openInterval (deSitter4UprightPast 1 (1 / 2)) (deSitter4UprightFuture 1 (1 / 2))) ∧
      comparablePairProb4 (diamond4DLaw (equalVolumeFlatLength 1 1)) = 1 / 10 ∧
      113 / 1000 < comparablePairProb4 (deSitter4UprightLaw 1 1)) ∧
    (0 < ‖witnessTip.2 - witnessTiltedPast.2‖ ∧
      deSitter4DiamondParam witnessTiltedPast witnessTip = 1 / 5 ∧
      1 / 10 + 4 / 375 < comparablePairProb4 (deSitter4DiamondLaw 1 witnessTiltedPast witnessTip)) :=
  ⟨ds4_ord_ctrl_flat_sum, fun D _ _ hH hT _ hθ0 hθ1 => ds4_ord_ctrl_two_point D hH hT hθ0 hθ1,
    ds4_ord_ctrl_dirac, ds4_ord_ctrl_equal_vol, ds4_ord_ctrl_tilted⟩

assert_no_sorry deSitter4DiamondLaw_exact_orderingFraction
assert_no_sorry deSitter4OrderingFraction_bounds_and_limits
assert_no_sorry causalFraction4_ustat_concentration
assert_no_sorry flat_vs_deSitter4_orderingFraction_decision_rule
assert_no_sorry upright_deSitter4_curvature_scaling_decision_rule
assert_no_sorry upright_deSitter4_unit_curvature_explicit_sample_size
assert_no_sorry orderingFraction_controls_and_witnesses

assert_pure_kernel deSitter4DiamondLaw_exact_orderingFraction
assert_pure_kernel deSitter4OrderingFraction_bounds_and_limits
assert_pure_kernel causalFraction4_ustat_concentration
assert_pure_kernel flat_vs_deSitter4_orderingFraction_decision_rule
assert_pure_kernel upright_deSitter4_curvature_scaling_decision_rule
assert_pure_kernel upright_deSitter4_unit_curvature_explicit_sample_size
assert_pure_kernel orderingFraction_controls_and_witnesses

assert_statement_coupled deSitter4DiamondLaw_exact_orderingFraction
  [deSitter4DiamondLaw, deSitter4DiamondParam, deSitter4OrderingFraction,
    comparablePairProb4, chronologicalPast, Chronological4]
assert_statement_coupled deSitter4OrderingFraction_bounds_and_limits
  [deSitter4OrderingFraction]
assert_statement_coupled causalFraction4_ustat_concentration
  [comparablePairProb4, causalFraction4]
assert_statement_coupled flat_vs_deSitter4_orderingFraction_decision_rule
  [deSitter4DiamondLaw, deSitter4DiamondParam, deSitter4FlatMidpoint,
    deSitter4OrderingFraction, causalFraction4]
assert_statement_coupled upright_deSitter4_curvature_scaling_decision_rule
  [deSitter4UprightLaw, deSitter4UprightPast, deSitter4UprightFuture,
    deSitter4CentralProperDuration, deSitter4DiamondParam, comparablePairProb4,
    deSitter4FlatMidpoint, deSitter4OrderingFraction, causalFraction4]
assert_statement_coupled upright_deSitter4_unit_curvature_explicit_sample_size
  [deSitter4UprightLaw, comparablePairProb4, deSitter4FlatMidpoint, causalFraction4]
assert_statement_coupled orderingFraction_controls_and_witnesses
  [deSitter4UprightLaw, deSitter4DiamondLaw, deSitter4DiamondParam,
    deSitter4OrderingFraction, comparablePairProb4, equalVolumeFlatLength,
    causalFraction4, deSitter4Measure, witnessTiltedPast, witnessTip]

end PhysProof.Pregeometry.FourDimDeSitterOrderingFractionGap
