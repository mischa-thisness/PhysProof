import PhysProof.Linter
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import PhysProof.Physics.QFT.Constructive.LatticeFreeFieldEuclideanLimitPropagator

/-! Lattice Free Field, Riemann Sums — Sums of a decaying continuous function over a cubic lattice, times the cell volume, tend to its integral as the spacing goes to zero. -/

noncomputable section

namespace PhysProof.LatticeFreeField

open MeasureTheory Filter Topology Real

variable {d : ℕ} {a : ℝ}

def siteFloor (a : ℝ) (y : Space d) : Fin d → ℤ := fun i => ⌊y i / a⌋

def decayWeight (d : ℕ) (x : Space d) : ℝ := ((1 + ‖x‖) ^ (d + 1))⁻¹

theorem measurable_siteFloor (a : ℝ) : Measurable (siteFloor (d := d) a) := by
  refine measurable_pi_iff.mpr fun i => ?_
  exact Int.measurable_floor.comp
    (by fun_prop : Continuous fun y : Space d => y i / a).measurable

theorem siteFloor_preimage (ha : 0 < a) (n : Fin d → ℤ) :
    siteFloor (d := d) a ⁻¹' {n} = (@WithLp.ofLp 2 (Fin d → ℝ)) ⁻¹'
      Set.univ.pi fun i => Set.Ico (a * (n i : ℝ)) (a * (n i + 1)) := by
  ext y
  simp only [Set.mem_preimage, Set.mem_singleton_iff, funext_iff, siteFloor, Set.mem_pi,
    Set.mem_univ, forall_true_left, Set.mem_Ico, Int.floor_eq_iff]
  refine forall_congr' fun i => ?_
  rw [le_div_iff₀ ha, div_lt_iff₀ ha, mul_comm a, mul_comm a]

theorem volume_siteFloor_preimage (ha : 0 < a) (n : Fin d → ℤ) :
    volume.real (siteFloor (d := d) a ⁻¹' {n}) = a ^ d := by
  rw [Measure.real, siteFloor_preimage ha, (PiLp.volume_preserving_ofLp (Fin d)).measure_preimage
    (MeasurableSet.univ_pi fun i => measurableSet_Ico).nullMeasurableSet, Real.volume_pi_Ico_toReal]
  · have h : ∀ i, a * ((n i : ℝ) + 1) - a * (n i : ℝ) = a := fun i => by ring
    simp [h]
  · intro i
    simp only
    nlinarith

theorem hasSum_lattice {H : (Fin d → ℤ) → ℂ} (ha : 0 < a)
    (hH : Integrable fun y : Space d => H (siteFloor a y)) :
    HasSum (fun n => (a : ℂ) ^ d * H n) (∫ y : Space d, H (siteFloor a y)) := by
  have hm : ∀ n, MeasurableSet (siteFloor (d := d) a ⁻¹' {n}) := fun n =>
    measurable_siteFloor a (measurableSet_singleton n)
  have hd : Pairwise (Function.onFun Disjoint fun n => siteFloor (d := d) a ⁻¹' {n}) :=
    fun n k hnk => Disjoint.preimage _ (Set.disjoint_singleton.mpr hnk)
  have hU : ⋃ n, siteFloor (d := d) a ⁻¹' {n} = Set.univ := by
    ext y
    simp
  have h := hasSum_integral_iUnion hm hd (hH.integrableOn)
  rw [hU, setIntegral_univ] at h
  refine h.congr_fun fun n => ?_
  have e : ∫ y in siteFloor (d := d) a ⁻¹' {n}, H (siteFloor a y) =
      ∫ y in siteFloor (d := d) a ⁻¹' {n}, H n :=
    setIntegral_congr_fun (hm n) fun y hy => by
      rw [Set.mem_preimage, Set.mem_singleton_iff] at hy
      simp only [hy]
  rw [e, MeasureTheory.setIntegral_const, volume_siteFloor_preimage ha, Complex.real_smul]
  push_cast
  rfl

theorem norm_sub_site_le (ha : 0 < a) (y : Space d) :
    ‖y - latticePoint a (siteFloor a y)‖ ≤ d * a := by
  refine abs_le_of_sq_le_sq' (a := ‖y - latticePoint a (siteFloor a y)‖) ?_ (by positivity) |>.2
  rw [EuclideanSpace.real_norm_sq_eq]
  have h : ∀ i ∈ (Finset.univ : Finset (Fin d)),
      (y - latticePoint a (siteFloor a y)) i ^ 2 ≤ a ^ 2 := fun i _ => by
    have e : (y - latticePoint a (siteFloor a y)) i = y i - a * ⌊y i / a⌋ := rfl
    have h1 := Int.floor_le (y i / a)
    have h2 := Int.lt_floor_add_one (y i / a)
    rw [le_div_iff₀ ha] at h1
    rw [div_lt_iff₀ ha] at h2
    rw [e]
    exact pow_le_pow_left₀ (by linarith) (by linarith) 2
  refine (Finset.sum_le_card_nsmul _ _ _ h).trans ?_
  rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_pow]
  gcongr
  rcases Nat.eq_zero_or_pos d with hd | hd
  · simp [hd]
  · have : (1 : ℝ) ≤ d := by exact_mod_cast hd
    nlinarith

theorem decayWeight_nonneg (x : Space d) : 0 ≤ decayWeight d x := by
  unfold decayWeight
  positivity

theorem decayWeight_site_le (ha : 0 < a) (y : Space d) :
    decayWeight d (latticePoint a (siteFloor a y)) ≤ (1 + d * a) ^ (d + 1) * decayWeight d y := by
  have h1 := norm_sub_site_le ha y
  have h2 : ‖y‖ ≤ ‖latticePoint a (siteFloor a y)‖ + d * a := by
    have h3 := norm_add_le (latticePoint a (siteFloor a y)) (y - latticePoint a (siteFloor a y))
    rw [add_sub_cancel] at h3
    linarith
  have h4 : 1 + ‖y‖ ≤ (1 + d * a) * (1 + ‖latticePoint a (siteFloor a y)‖) := by
    have h5 : 0 ≤ d * a * ‖latticePoint a (siteFloor a y)‖ := by positivity
    linarith
  have h6 := pow_le_pow_left₀ (by positivity) h4 (d + 1)
  rw [mul_pow] at h6
  unfold decayWeight
  rw [inv_le_iff_one_le_mul₀ (by positivity), mul_right_comm, ← div_eq_mul_inv,
    one_le_div (by positivity)]
  exact h6

theorem integrable_decayWeight (d : ℕ) : Integrable (decayWeight d) := by
  have h := integrable_one_add_norm (E := Space d) (μ := volume) (r := (d + 1 : ℕ))
    (by rw [finrank_euclideanSpace_fin]; push_cast; linarith)
  refine h.congr (Eventually.of_forall fun x => ?_)
  simp only [decayWeight]
  rw [Real.rpow_neg (by positivity), Real.rpow_natCast]

theorem continuous_decayWeight (d : ℕ) : Continuous (decayWeight d) := by
  unfold decayWeight
  exact Continuous.inv₀ (by fun_prop) fun x => by positivity

variable {h : Space d → ℂ} {C : ℝ}

theorem measurable_site_comp (a : ℝ) (h : Space d → ℂ) :
    Measurable fun y : Space d => h (latticePoint a (siteFloor a y)) :=
  (measurable_of_countable fun n : Fin d → ℤ => h (latticePoint a n)).comp (measurable_siteFloor a)

theorem norm_site_comp_le (ha : 0 < a) (hC : ∀ x, ‖h x‖ ≤ C * decayWeight d x) (hC0 : 0 ≤ C)
    (y : Space d) :
    ‖h (latticePoint a (siteFloor a y))‖ ≤ C * ((1 + d * a) ^ (d + 1) * decayWeight d y) :=
  (hC _).trans (mul_le_mul_of_nonneg_left (decayWeight_site_le ha y) hC0)

theorem integrable_site_comp (ha : 0 < a) (hC : ∀ x, ‖h x‖ ≤ C * decayWeight d x) (hC0 : 0 ≤ C) :
    Integrable fun y : Space d => h (latticePoint a (siteFloor a y)) :=
  (((integrable_decayWeight d).const_mul _).const_mul C).mono'
    (measurable_site_comp a h).aestronglyMeasurable
    (Eventually.of_forall (norm_site_comp_le ha hC hC0))

theorem hasSum_site (ha : 0 < a) (hC : ∀ x, ‖h x‖ ≤ C * decayWeight d x) (hC0 : 0 ≤ C) :
    HasSum (fun n => (a : ℂ) ^ d * h (latticePoint a n))
      (∫ y : Space d, h (latticePoint a (siteFloor a y))) :=
  hasSum_lattice (H := fun n => h (latticePoint a n)) ha (integrable_site_comp ha hC hC0)

theorem summable_site (ha : 0 < a) (hC : ∀ x, ‖h x‖ ≤ C * decayWeight d x) (hC0 : 0 ≤ C) :
    Summable fun n => ‖h (latticePoint a n)‖ := by
  have h1 := (hasSum_site ha hC hC0).summable
  have hne : (a : ℂ) ^ d ≠ 0 := pow_ne_zero _ (Complex.ofReal_ne_zero.mpr ha.ne')
  exact ((summable_mul_left_iff hne).mp h1).norm

theorem site_tendsto (y : Space d) :
    Tendsto (fun a : ℝ => latticePoint a (siteFloor a y)) (𝓝[>] 0) (𝓝 y) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h0 : Tendsto (fun a : ℝ => (d : ℝ) * a) (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous fun a : ℝ => (d : ℝ) * a := by fun_prop
    have := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    simpa using this
  refine squeeze_zero' (Eventually.of_forall fun a => norm_nonneg _) ?_ h0
  filter_upwards [self_mem_nhdsWithin] with a ha
  rw [norm_sub_rev]
  exact norm_sub_site_le ha y

theorem riemannSum_tendsto (hc : Continuous h) (hC : ∀ x, ‖h x‖ ≤ C * decayWeight d x)
    (hC0 : 0 ≤ C) :
    Tendsto (fun a : ℝ => (a : ℂ) ^ d * ∑' n : Fin d → ℤ, h (latticePoint a n)) (𝓝[>] 0)
      (𝓝 (∫ x, h x)) := by
  have key : Tendsto (fun a : ℝ => ∫ y : Space d, h (latticePoint a (siteFloor a y))) (𝓝[>] 0)
      (𝓝 (∫ x, h x)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun y => C * ((1 + d) ^ (d + 1) * decayWeight d y))
      (Eventually.of_forall fun a => (measurable_site_comp a h).aestronglyMeasurable) ?_
      (((integrable_decayWeight d).const_mul _).const_mul C) ?_
    · filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with a ha
      refine Eventually.of_forall fun y => (norm_site_comp_le ha.1 hC hC0 y).trans ?_
      have h1 := decayWeight_nonneg y
      have h2 : (d : ℝ) * a ≤ d := mul_le_of_le_one_right (Nat.cast_nonneg d) ha.2.le
      have h3 : 0 ≤ (d : ℝ) * a := mul_nonneg (Nat.cast_nonneg d) ha.1.le
      gcongr
    · exact Eventually.of_forall fun y => (hc.tendsto y).comp (site_tendsto y)
  refine key.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with a ha
  rw [← tsum_mul_left]
  exact (hasSum_site ha hC hC0).tsum_eq.symm

end PhysProof.LatticeFreeField

assert_no_sorry PhysProof.LatticeFreeField.riemannSum_tendsto
assert_pure_kernel PhysProof.LatticeFreeField.riemannSum_tendsto
