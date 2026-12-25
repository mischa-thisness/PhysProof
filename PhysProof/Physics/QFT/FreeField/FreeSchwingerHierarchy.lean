import Mathlib
import PhysProof.Analysis.GreenFunction.MassiveGreen
import PhysProof.Combinatorics.WickAmplitude
import PhysProof.Physics.QFT.FreeField.FreeSchwingerConfigurations

/-! Free Schwinger Hierarchy — The Schwinger functions of the free massive scalar field as pairing sums of the Green function, their linear growth, and their symmetries. -/

noncomputable section
open MeasureTheory Finset
open scoped ENNReal

namespace PhysProof.FreeSchwinger
open OSSchwartz WickPairing MassiveGreen

variable {m : ℝ} {n : ℕ}

def propagator (m : ℝ) (u v : Spacetime) : ℝ := green m (‖u - v‖ ^ 2)

theorem propagator_comm (u v : Spacetime) : propagator m u v = propagator m v u := by
  rw [propagator, propagator, norm_sub_rev]

theorem propagator_nonneg (u v : Spacetime) : 0 ≤ propagator m u v := green_nonneg _ _

theorem propagator_isometry (T : Spacetime ≃ₗᵢ[ℝ] Spacetime) (u v : Spacetime) :
    propagator m (T u) (T v) = propagator m u v := by
  rw [propagator, propagator, ← map_sub, T.norm_map]

theorem propagator_sub (u v a : Spacetime) :
    propagator m (u - a) (v - a) = propagator m u v := by
  rw [propagator, propagator, sub_sub_sub_cancel_right]

theorem measurable_propagator (m : ℝ) :
    Measurable fun z : Spacetime × Spacetime => propagator m z.1 z.2 :=
  (measurable_green m).comp (by fun_prop)

theorem measurable_propagator_comp {α : Type*} [MeasurableSpace α] {f g : α → Spacetime}
    (hf : Measurable f) (hg : Measurable g) : Measurable fun z => propagator m (f z) (g z) := by
  have h := (measurable_propagator m).comp (hf.prodMk hg)
  exact h

def pointKernel (m : ℝ) (p : Fin n → Spacetime) (i j : Fin n) : ℝ := propagator m (p i) (p j)

theorem pointKernel_comm (p : Fin n → Spacetime) (i j : Fin n) :
    pointKernel m p i j = pointKernel m p j i := propagator_comm _ _

theorem pointKernel_nonneg (p : Fin n → Spacetime) (i j : Fin n) : 0 ≤ pointKernel m p i j :=
  propagator_nonneg _ _

theorem measurable_pointKernel (a b : Fin n) :
    Measurable fun x : Configuration n => pointKernel m (point x) a b :=
  measurable_propagator_comp (measurable_point a) (measurable_point b)

def density (m : ℝ) (n : ℕ) (x : Configuration n) : ℝ := wick (pointKernel m (point x)) univ

theorem density_nonneg (x : Configuration n) : 0 ≤ density m n x :=
  wick_nonneg (pointKernel_nonneg _) _

theorem measurable_density (m : ℝ) (n : ℕ) : Measurable (density m n) :=
  measurable_wick measurable_pointKernel _

section growth

def tail (u : Spacetime) : ℝ := ((1 + ‖u‖) ^ 5)⁻¹

theorem tail_pos (u : Spacetime) : 0 < tail u := by
  unfold tail
  positivity

theorem tail_le_one (u : Spacetime) : tail u ≤ 1 :=
  inv_le_one_of_one_le₀ (one_le_pow₀ (le_add_of_nonneg_right (norm_nonneg u)))

theorem measurable_tail : Measurable tail := by
  unfold tail
  fun_prop

theorem lintegral_tail_lt_top : ∫⁻ u, ENNReal.ofReal (tail u) < ∞ := by
  have h : Integrable (fun u : Spacetime => (1 + ‖u‖) ^ (-(5 : ℝ))) :=
    integrable_one_add_norm (by rw [finrank_euclideanSpace_fin]; norm_num)
  have h2 : Integrable tail := by
    refine h.congr (Filter.Eventually.of_forall fun u => ?_)
    show (1 + ‖u‖) ^ (-(5 : ℝ)) = tail u
    rw [Real.rpow_neg (by positivity), tail]
    norm_cast
  rw [← ofReal_integral_eq_lintegral_ofReal h2
    (Filter.Eventually.of_forall fun u => (tail_pos u).le)]
  exact ENNReal.ofReal_lt_top

def growthConstant (m : ℝ) : ℝ≥0∞ :=
  max 1 (max (∫⁻ u : Spacetime, ENNReal.ofReal (green m (‖u‖ ^ 2)))
    (∫⁻ u, ENNReal.ofReal (tail u)))

theorem one_le_growthConstant : 1 ≤ growthConstant m := le_max_left _ _

theorem growthConstant_lt_top (hm : 0 < m) : growthConstant m < ∞ :=
  max_lt ENNReal.one_lt_top (max_lt (lintegral_green_lt_top hm) lintegral_tail_lt_top)

theorem lintegral_propagator_tail_le (v : Spacetime) :
    ∫⁻ u, ENNReal.ofReal (propagator m u v) * ENNReal.ofReal (tail u) ≤ growthConstant m := by
  calc ∫⁻ u, ENNReal.ofReal (propagator m u v) * ENNReal.ofReal (tail u)
      ≤ ∫⁻ u, ENNReal.ofReal (green m (‖u - v‖ ^ 2)) := lintegral_mono fun u =>
        mul_le_of_le_one_right zero_le (ENNReal.ofReal_le_one.mpr (tail_le_one u))
    _ = ∫⁻ u : Spacetime, ENNReal.ofReal (green m (‖u‖ ^ 2)) :=
        lintegral_sub_right_eq_self (fun u : Spacetime => ENNReal.ofReal (green m (‖u‖ ^ 2))) v
    _ ≤ growthConstant m := (le_max_left _ _).trans (le_max_right _ _)

theorem lintegral_tail_le : ∫⁻ u, ENNReal.ofReal (tail u) ≤ growthConstant m :=
  (le_max_right _ _).trans (le_max_right _ _)

def weighted (m : ℝ) (s : Finset (Fin n)) (p : Fin n → Spacetime) : ℝ≥0∞ :=
  ENNReal.ofReal (wick (pointKernel m p) s) * ∏ i ∈ s, ENNReal.ofReal (tail (p i))

theorem measurable_weighted (s : Finset (Fin n)) : Measurable (weighted m s) := by
  refine Measurable.mul (Measurable.ennreal_ofReal (measurable_wick (fun a b =>
    measurable_propagator_comp (measurable_pi_apply a) (measurable_pi_apply b)) s)) ?_
  exact Finset.measurable_prod _ fun i _ =>
    (measurable_tail.comp (measurable_pi_apply i)).ennreal_ofReal

theorem weighted_update {s : Finset (Fin n)} {a : Fin n} (ha : a ∉ s) (p : Fin n → Spacetime)
    (z : Spacetime) : weighted m s (Function.update p a z) = weighted m s p := by
  have h : ∀ i ∈ s, Function.update p a z i = p i := fun i hi => by
    have hne : i ≠ a := fun e => ha (e ▸ hi)
    exact Function.update_of_ne hne z p
  have h1 : wick (pointKernel m (Function.update p a z)) s = wick (pointKernel m p) s :=
    wick_congr fun i hi j hj _ => by rw [pointKernel, pointKernel, h i hi, h j hj]
  have h2 : ∏ i ∈ s, ENNReal.ofReal (tail (Function.update p a z i)) =
      ∏ i ∈ s, ENNReal.ofReal (tail (p i)) :=
    Finset.prod_congr rfl fun i hi => by rw [h i hi]
  rw [weighted, weighted, h1, h2]

theorem weighted_expand {s : Finset (Fin n)} {a : Fin n} (ha : a ∈ s) (p : Fin n → Spacetime) :
    weighted m s p = ∑ b ∈ s.erase a,
      (ENNReal.ofReal (propagator m (p a) (p b)) * ENNReal.ofReal (tail (p a))) *
        (ENNReal.ofReal (tail (p b)) * weighted m ((s.erase a).erase b) p) := by
  unfold weighted
  rw [wick_eq_sum (pointKernel_comm p) ha, ENNReal.ofReal_sum_of_nonneg fun b _ =>
    mul_nonneg (pointKernel_nonneg p a b) (wick_nonneg (pointKernel_nonneg p) _), Finset.sum_mul]
  refine Finset.sum_congr rfl fun b hb => ?_
  rw [← Finset.mul_prod_erase s _ ha, ← Finset.mul_prod_erase (s.erase a) _ hb,
    ENNReal.ofReal_mul (pointKernel_nonneg p a b)]
  show ENNReal.ofReal (propagator m (p a) (p b)) * _ * _ = _
  ring

theorem lmarginal_finsetSum {ι : Type*} (t : Finset ι) (s : Finset (Fin n))
    {F : ι → (Fin n → Spacetime) → ℝ≥0∞} (hF : ∀ i, Measurable (F i)) (p : Fin n → Spacetime) :
    (∫⋯∫⁻_s, (fun q => ∑ i ∈ t, F i q) ∂fun _ => (volume : Measure Spacetime)) p =
      ∑ i ∈ t, (∫⋯∫⁻_s, F i ∂fun _ => (volume : Measure Spacetime)) p := by
  simp only [lmarginal]
  exact lintegral_finsetSum _ fun i _ => (hF i).comp measurable_updateFinset

theorem lmarginal_const_mul (s : Finset (Fin n)) (c : ℝ≥0∞)
    {F : (Fin n → Spacetime) → ℝ≥0∞} (hF : Measurable F) (p : Fin n → Spacetime) :
    (∫⋯∫⁻_s, (fun q => c * F q) ∂fun _ => (volume : Measure Spacetime)) p =
      c * (∫⋯∫⁻_s, F ∂fun _ => (volume : Measure Spacetime)) p := by
  simp only [lmarginal]
  exact lintegral_const_mul _ (hF.comp measurable_updateFinset)

theorem lmarginal_weighted_le :
    ∀ (N : ℕ) (s : Finset (Fin n)), s.card = N → ∀ p : Fin n → Spacetime,
      (∫⋯∫⁻_s, weighted m s ∂fun _ => (volume : Measure Spacetime)) p ≤
        (N.factorial : ℝ≥0∞) * growthConstant m ^ N := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro s hs p
    rcases s.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
    · rw [card_empty] at hs
      subst hs
      simp [lmarginal_empty, weighted, wick_empty]
    · have hca : (s.erase a).card + 1 = s.card := card_erase_add_one ha
      set c := growthConstant m with hc
      let G : Fin n → (Fin n → Spacetime) → ℝ≥0∞ := fun b q =>
        ENNReal.ofReal (tail (q b)) * weighted m ((s.erase a).erase b) q
      have hG : ∀ b, Measurable (G b) := fun b =>
        ((measurable_tail.comp (measurable_pi_apply b)).ennreal_ofReal).mul
          (measurable_weighted _)
      have hfirst : (fun q : Fin n → Spacetime => ∫⁻ z, weighted m s (Function.update q a z)) ≤
          fun q => ∑ b ∈ s.erase a, c * G b q := by
        intro q
        have he : ∀ z, weighted m s (Function.update q a z) = ∑ b ∈ s.erase a,
            (ENNReal.ofReal (propagator m z (q b)) * ENNReal.ofReal (tail z)) * G b q := by
          intro z
          rw [weighted_expand ha]
          refine Finset.sum_congr rfl fun b hb => ?_
          rw [Function.update_self, Function.update_of_ne (ne_of_mem_erase hb),
            weighted_update fun h => notMem_erase a s (mem_of_mem_erase h)]
        have hmz : ∀ b, Measurable fun z =>
            ENNReal.ofReal (propagator m z (q b)) * ENNReal.ofReal (tail z) := fun b =>
          (measurable_propagator_comp measurable_id measurable_const).ennreal_ofReal.mul
            measurable_tail.ennreal_ofReal
        show ∫⁻ z, weighted m s (Function.update q a z) ≤ _
        simp only [he]
        rw [lintegral_finsetSum _ fun b _ => (hmz b).mul_const _]
        refine Finset.sum_le_sum fun b _ => ?_
        rw [lintegral_mul_const _ (hmz b)]
        exact mul_le_mul_left (lintegral_propagator_tail_le (q b)) (G b q)
      have hsecond : ∀ b ∈ s.erase a,
          (∫⋯∫⁻_s.erase a, G b ∂fun _ => (volume : Measure Spacetime)) p ≤
            c * (((N - 2).factorial : ℝ≥0∞) * c ^ (N - 2)) := by
        intro b hb
        have hcb : ((s.erase a).erase b).card + 1 = (s.erase a).card := card_erase_add_one hb
        rw [lmarginal_erase' _ (hG b) hb]
        have hin : (fun q : Fin n → Spacetime => ∫⁻ z, G b (Function.update q b z)) ≤
            fun q => c * weighted m ((s.erase a).erase b) q := by
          intro q
          have he : ∀ z, G b (Function.update q b z) =
              ENNReal.ofReal (tail z) * weighted m ((s.erase a).erase b) q := by
            intro z
            show ENNReal.ofReal (tail (Function.update q b z b)) * _ = _
            rw [Function.update_self, weighted_update (notMem_erase b _)]
          show ∫⁻ z, G b (Function.update q b z) ≤ _
          simp only [he]
          rw [lintegral_mul_const _ measurable_tail.ennreal_ofReal]
          exact mul_le_mul_left lintegral_tail_le _
        refine (lmarginal_mono hin p).trans ?_
        rw [lmarginal_const_mul _ _ (measurable_weighted _)]
        exact mul_le_mul_right (ih (N - 2) (by omega) _ (by omega) p) c
      rw [lmarginal_erase' _ (measurable_weighted s) ha]
      refine (lmarginal_mono hfirst p).trans ?_
      rw [lmarginal_finsetSum _ _ fun b => (hG b).const_mul c]
      calc ∑ b ∈ s.erase a, (∫⋯∫⁻_s.erase a, (fun q => c * G b q)
              ∂fun _ => (volume : Measure Spacetime)) p
          ≤ ∑ _b ∈ s.erase a, c * (c * (((N - 2).factorial : ℝ≥0∞) * c ^ (N - 2))) := by
            refine Finset.sum_le_sum fun b hb => ?_
            rw [lmarginal_const_mul _ _ (hG b)]
            exact mul_le_mul_right (hsecond b hb) c
        _ = ((s.erase a).card : ℝ≥0∞) * ((N - 2).factorial : ℝ≥0∞) * (c * c * c ^ (N - 2)) := by
            rw [sum_const, nsmul_eq_mul]
            ring
        _ ≤ (N.factorial : ℝ≥0∞) * c ^ N := by
            rcases Nat.lt_or_ge N 2 with hN | hN
            · rw [show (s.erase a).card = 0 by omega]
              simp
            · have hpow : c * c * c ^ (N - 2) = c ^ N := by
                rw [← pow_two, ← pow_add, show 2 + (N - 2) = N by omega]
              rw [hpow]
              refine mul_le_mul_left ?_ _
              have hfac : (s.erase a).card * (N - 2).factorial ≤ N.factorial := by
                obtain ⟨M, rfl⟩ : ∃ M, N = M + 2 := ⟨N - 2, by omega⟩
                rw [show (s.erase a).card = M + 1 by omega, Nat.add_sub_cancel,
                  ← Nat.factorial_succ]
                exact Nat.factorial_le (by omega)
              exact_mod_cast hfac

theorem lintegral_density_tail_le (m : ℝ) (n : ℕ) :
    ∫⁻ x : Configuration n, ENNReal.ofReal (density m n x) *
        ∏ i, ENNReal.ofReal (tail (point x i)) ≤
      (n.factorial : ℝ≥0∞) * growthConstant m ^ n := by
  have h := lmarginal_weighted_le (m := m) n (univ : Finset (Fin n)) (by simp) fun _ => 0
  rw [lmarginal_univ] at h
  exact ((measurePreserving_point n).lintegral_comp (measurable_weighted univ)).trans_le h

theorem inv_pow_le_prod_tail (x : Configuration n) :
    ((1 + ‖x‖) ^ (n * 5))⁻¹ ≤ ∏ i, tail (point x i) := by
  unfold tail
  rw [Finset.prod_inv_distrib]
  refine inv_anti₀ (Finset.prod_pos fun i _ => by positivity) ?_
  calc ∏ i, (1 + ‖point x i‖) ^ 5 ≤ ∏ _i : Fin n, (1 + ‖x‖) ^ 5 :=
        Finset.prod_le_prod₀ (fun i _ => by positivity) fun i _ =>
          pow_le_pow_left₀ (by positivity) (by linarith [norm_point_le x i]) 5
    _ = (1 + ‖x‖) ^ (n * 5) := by
        rw [Finset.prod_const, card_univ, Fintype.card_fin, ← pow_mul, mul_comm 5 n]

theorem lintegral_density_mul_le {f : Configuration n → ℝ} {Q : ℝ} (hQ : 0 ≤ Q)
    (hf : ∀ x, (1 + ‖x‖) ^ (n * 5) * |f x| ≤ Q) :
    ∫⁻ x, ENNReal.ofReal (density m n x) * ‖f x‖ₑ ≤
      ENNReal.ofReal Q * ((n.factorial : ℝ≥0∞) * growthConstant m ^ n) := by
  refine le_trans ?_ (mul_le_mul_right (lintegral_density_tail_le m n) (ENNReal.ofReal Q))
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun x => ?_
  have h1 : |f x| ≤ Q * ∏ i, tail (point x i) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (inv_pow_le_prod_tail x) hQ)
    rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), mul_comm]
    exact hf x
  have h2 : ‖f x‖ₑ ≤ ENNReal.ofReal Q * ∏ i, ENNReal.ofReal (tail (point x i)) := by
    rw [← ENNReal.ofReal_prod_of_nonneg fun i _ => (tail_pos _).le, ← ENNReal.ofReal_mul hQ,
      Real.enorm_eq_ofReal_abs]
    exact ENNReal.ofReal_le_ofReal h1
  calc ENNReal.ofReal (density m n x) * ‖f x‖ₑ
      ≤ ENNReal.ofReal (density m n x) *
          (ENNReal.ofReal Q * ∏ i, ENNReal.ofReal (tail (point x i))) := mul_le_mul_right h2 _
    _ = _ := mul_left_comm _ _ _

end growth

section hierarchy

def schwingerMeasure (m : ℝ) (n : ℕ) : Measure (Configuration n) :=
  volume.withDensity fun x => ENNReal.ofReal (density m n x)

theorem lintegral_schwingerMeasure (g : Configuration n → ℝ≥0∞) (hg : Measurable g) :
    ∫⁻ x, g x ∂schwingerMeasure m n = ∫⁻ x, ENNReal.ofReal (density m n x) * g x :=
  lintegral_withDensity_eq_lintegral_mul _ (measurable_density m n).ennreal_ofReal hg

theorem hasTemperateGrowth_schwingerMeasure (hm : 0 < m) (n : ℕ) :
    (schwingerMeasure m n).HasTemperateGrowth := by
  refine ⟨⟨n * 5, ?_⟩⟩
  have hmeas : Measurable fun x : Configuration n => (1 + ‖x‖) ^ (-((n * 5 : ℕ) : ℝ)) := by
    fun_prop
  refine ⟨hmeas.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_enorm, lintegral_schwingerMeasure _ hmeas.enorm]
  refine lt_of_le_of_lt (lintegral_density_mul_le (Q := 1) zero_le_one fun x => ?_) ?_
  · rw [abs_of_nonneg (by positivity), Real.rpow_neg (by positivity), Real.rpow_natCast,
      mul_inv_cancel₀ (by positivity)]
  · rw [ENNReal.ofReal_one, one_mul]
    exact ENNReal.mul_lt_top (ENNReal.natCast_lt_top _)
      (ENNReal.pow_lt_top (growthConstant_lt_top hm))

def hierarchy (m : ℝ) (hm : 0 < m) : Hierarchy := fun n =>
  haveI := hasTemperateGrowth_schwingerMeasure hm n
  SchwartzMap.integralCLM ℝ (schwingerMeasure m n)

variable (hm : 0 < m)

theorem hierarchy_apply_measure (f : Test n) :
    hierarchy m hm n f = ∫ x, f x ∂schwingerMeasure m n := by
  haveI := hasTemperateGrowth_schwingerMeasure hm n
  exact SchwartzMap.integralCLM_apply ℝ f

theorem hierarchy_apply (f : Test n) : hierarchy m hm n f = ∫ x, density m n x * f x := by
  rw [hierarchy_apply_measure, schwingerMeasure, integral_withDensity_eq_integral_toReal_smul
    (measurable_density m n).ennreal_ofReal
    (Filter.Eventually.of_forall fun x => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  show (ENNReal.ofReal (density m n x)).toReal • f x = _
  rw [ENNReal.toReal_ofReal (density_nonneg x), smul_eq_mul]

theorem hierarchy_normalized : Normalized (hierarchy m hm) := by
  intro f
  have : IsEmpty (Fin (4 * 0)) := ⟨fun i => absurd i.isLt (by omega)⟩
  rw [hierarchy_apply, volume_euclideanSpace_eq_dirac, integral_dirac]
  have h : density m 0 0 = 1 := by
    rw [density, show (univ : Finset (Fin 0)) = ∅ from rfl, wick_empty]
  rw [h, one_mul]

theorem hierarchy_growth (n : ℕ) (f : Test n) :
    |hierarchy m hm n f| ≤ Real.exp (32 * (growthConstant m).toReal) *
      (n.factorial : ℝ) ^ 2 * schwartzSize (n * 5) f := by
  set c := (growthConstant m).toReal with hc
  have hc0 : 0 ≤ c := ENNReal.toReal_nonneg
  have hs := schwartzSize_nonneg (n * 5) f
  have hQ : ∀ x, (1 + ‖x‖) ^ (n * 5) * |f x| ≤ 2 ^ (n * 5) * schwartzSize (n * 5) f := by
    intro x
    have h := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (n * 5, n * 5))
      (k := n * 5) (n := 0) le_rfl (Nat.zero_le _) f x
    rw [norm_iteratedFDeriv_zero] at h
    exact h
  have hcc : growthConstant m = ENNReal.ofReal c :=
    (ENNReal.ofReal_toReal (growthConstant_lt_top hm).ne).symm
  have h1 : ‖hierarchy m hm n f‖ₑ ≤ ENNReal.ofReal (2 ^ (n * 5) * schwartzSize (n * 5) f *
      ((n.factorial : ℝ) * c ^ n)) := by
    rw [hierarchy_apply_measure]
    refine (enorm_integral_le_lintegral_enorm _).trans ?_
    rw [lintegral_schwingerMeasure _ f.continuous.measurable.enorm]
    refine (lintegral_density_mul_le (by positivity) hQ).trans_eq ?_
    rw [hcc, ENNReal.ofReal_mul (by positivity : 0 ≤ 2 ^ (n * 5) * schwartzSize (n * 5) f),
      ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ (n.factorial : ℝ)), ENNReal.ofReal_natCast,
      ENNReal.ofReal_pow hc0]
  rw [Real.enorm_eq_ofReal_abs, ENNReal.ofReal_le_ofReal_iff (by positivity)] at h1
  refine h1.trans ?_
  have h2 : (32 * c) ^ n ≤ Real.exp (32 * c) * (n.factorial : ℝ) := by
    have h := Real.pow_div_factorial_le_exp (32 * c) (by positivity) n
    rwa [div_le_iff₀ (by positivity)] at h
  calc 2 ^ (n * 5) * schwartzSize (n * 5) f * ((n.factorial : ℝ) * c ^ n)
      = (32 * c) ^ n * ((n.factorial : ℝ) * schwartzSize (n * 5) f) := by
        rw [mul_pow, show n * 5 = 5 * n from mul_comm _ _, pow_mul]
        norm_num
        ring
    _ ≤ Real.exp (32 * c) * (n.factorial : ℝ) * ((n.factorial : ℝ) * schwartzSize (n * 5) f) :=
        mul_le_mul_of_nonneg_right h2 (by positivity)
    _ = _ := by ring

theorem hierarchy_comp {Φ : Configuration n → Configuration n} (hΦ : MeasurePreserving Φ)
    (hd : ∀ x, density m n (Φ x) = density m n x) {f g : Test n} (hg : ∀ x, g x = f (Φ x)) :
    hierarchy m hm n g = hierarchy m hm n f := by
  rw [hierarchy_apply, hierarchy_apply]
  have hmeas : AEStronglyMeasurable (fun x => density m n x * f x) (volume.map Φ) :=
    ((measurable_density m n).mul f.continuous.measurable).aestronglyMeasurable
  have h := integral_map hΦ.measurable.aemeasurable hmeas
  rw [hΦ.map_eq] at h
  rw [h]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  show density m n x * g x = density m n (Φ x) * f (Φ x)
  rw [hd, hg]

theorem density_congr {x y : Configuration n}
    (h : ∀ i j, propagator m (point x i) (point x j) = propagator m (point y i) (point y j)) :
    density m n x = density m n y :=
  wick_congr fun i _ j _ _ => h i j

theorem hierarchy_translate (a : Spacetime) (f : Test n) :
    hierarchy m hm n (blockTranslate a f) = hierarchy m hm n f :=
  hierarchy_comp hm (measurePreserving_sub_right volume (blockDisp n a))
    (fun x => density_congr fun i j => by
      rw [point_sub_blockDisp, point_sub_blockDisp, propagator_sub])
    fun x => blockTranslate_apply a f x

theorem hierarchy_rotate (R : Spacetime ≃ₗᵢ[ℝ] Spacetime) {f g : Test n}
    (hg : ∀ x, g x = f (assemble fun i => R (point x i))) :
    hierarchy m hm n g = hierarchy m hm n f :=
  hierarchy_comp hm (measurePreserving_pointwise R.measurePreserving)
    (fun x => density_congr fun i j => by
      rw [point_assemble, point_assemble, propagator_isometry]) hg

theorem hierarchy_reflect (f : Test n) :
    hierarchy m hm n (timeReflect f) = hierarchy m hm n f :=
  hierarchy_comp hm (measurePreserving_timeReflectConfig n)
    (fun x => density_congr fun i j => by
      rw [point_timeReflectConfig, point_timeReflectConfig, propagator_isometry])
    fun x => timeReflect_apply f x

theorem hierarchy_permute (σ : Equiv.Perm (Fin n)) (f : Test n) :
    hierarchy m hm n (permute σ f) = hierarchy m hm n f := by
  refine hierarchy_comp hm (measurePreserving_blockPermConfig σ) (fun x => ?_)
    fun x => permute_apply σ f x
  have h : pointKernel m (point (blockPermConfig n σ x)) =
      fun a b => pointKernel m (point x) (σ.symm.toEmbedding a) (σ.symm.toEmbedding b) := by
    funext a b
    simp only [pointKernel, point_blockPermConfig, Equiv.coe_toEmbedding]
  rw [density, h, ← wick_map, Finset.map_univ_equiv, density]

end hierarchy

end PhysProof.FreeSchwinger
